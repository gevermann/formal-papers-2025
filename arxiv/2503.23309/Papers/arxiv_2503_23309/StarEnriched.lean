module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioan Trifoi, "Fixed points theorems for
   $b$-enriched multivalued nonexpansive mappings and *-$b$-enriched nonexpansive mappings",
   arXiv:2503.23309, https://arxiv.org/abs/2503.23309. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Papers.arxiv_2503_23309.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# \*-$b$-Enriched Nonexpansive Mappings: Existence, Structure, and Convergence

This module formalizes Definition 7, Observation 1, Lemma 5, Theorems 5–9, and Remarks 2–4 of
Ioan Trifoi, *"Fixed points theorems for $b$-enriched multivalued nonexpansive mappings and
\*-\(b\)-enriched nonexpansive mappings"* (`arXiv:2503.23309`), under standard Lean axioms.

## Main declarations

- `IsStarEnrichedNonexpansiveWithOn`, `IsStarEnrichedNonexpansiveOn`, `IsStarNonexpansiveOn`:
  \*-$b$-enriched nonexpansive and \*-nonexpansive multivalued mappings (`Definition 7`,
  `Observation 1`).
- `isStarEnrichedNonexpansiveWithOn_zero_iff`,
  `isStarEnrichedNonexpansiveWithOn_iff_averagedSetMap`: equivalence between
  \*-$0$-enriched and \*-nonexpansive mappings, and reduction to $T_{1/(b+1)}$.
- `multivaluedFixedPtsOn_bestApproxOp_averagedSetMap`: fixed-point identity
  $F(P_T) = F(P_{T_\mu})$ for $\mu \ne 0$.
- `bestApproxSelector`, `bestApproxOp_eq_singleton_of_chebyshev`,
  `bestApproxSelector_averagedSetMap_eq`, `isNonexpansiveOn_bestApproxSelector_averagedSetMap`:
  single-valuedness and nonexpansiveness of the averaged best-approximation selector
  $P_{T_\mu} = (1 - \mu) I + \mu P_T$ on real normed spaces.
- `isClosed_and_convex_fixedPts_starEnriched`,
  `isClosed_and_convex_fixedPts_starEnriched_hilbert`: closedness and convexity of $F(T)$
  (`\label{closed and convex fixed point}` and Remark 2).
- `exists_fixedPt_starEnriched_hilbert`, `exists_two_fixedPts_starEnriched_hilbert`,
  `exists_counterexample_starEnriched_unbounded`: fixed-point existence on bounded closed convex
  subsets of a Hilbert space, non-uniqueness (`Remark 3`), and
  counterexample for unbounded `C`.
- `IsBestApproxKrasnoselskiiSeq`, `exists_bestApproxKrasnoselskiiSeq`,
  `exists_fixedPt_tendsto_starEnriched_of_nonempty`,
  `exists_fixedPt_tendsto_starEnriched_hemicompact`: strong convergence under hemicompactness.
- `bestApproxKrasnoselskiiSeq_mem_averagedSetMap`, `bestApproxKrasnoselskiiSeq_eq_iterate`:
  Picard-iteration equivalence for $U_\theta = (1 - \theta) I + \theta T$.
- `exists_fixedPt_tendsto_weak_starEnriched_of_nonempty`,
  `exists_theta_fixedPt_tendsto_weak_starEnriched_of_nonempty`,
  `exists_counterexample_weak_convergence1_proof_singleton_claim`,
  `exists_fixedPt_tendsto_weak_starEnriched`: weak convergence theorems and counterexample to
  the intermediate
  singleton claim in the source proof of `\label{weak convergence1}`.
- `exists_witness_starEnriched_not_starNonexpansive`: joint intended-domain witness of a
  \*-$1$-enriched multivalued nonexpansive mapping on `EuclideanSpace ℝ (Fin 2)` with
  non-singleton closed convex values that is not \*-nonexpansive.

## Source correspondence

- Definition 7: `IsStarEnrichedNonexpansiveWithOn`,
  `IsStarEnrichedNonexpansiveOn`
- Observation 1: `IsStarNonexpansiveOn`, `isStarEnrichedNonexpansiveWithOn_zero_iff`
- Lemma 5: `multivaluedFixedPtsOn_bestApproxOp_averagedSetMap`
- Theorem 5, Remark 2:
  `isClosed_and_convex_fixedPts_starEnriched`, `isClosed_and_convex_fixedPts_starEnriched_hilbert`
- Theorem 6, Remark 3: `exists_fixedPt_starEnriched_hilbert`,
  `exists_two_fixedPts_starEnriched_hilbert`, `exists_counterexample_starEnriched_unbounded`
- Theorem 7: `exists_fixedPt_tendsto_starEnriched_of_nonempty`,
  `exists_fixedPt_tendsto_starEnriched_hemicompact`,
  `exists_theta_fixedPt_tendsto_starEnriched_hemicompact`
- Remark 4: `bestApproxKrasnoselskiiSeq_mem_averagedSetMap`,
  `bestApproxKrasnoselskiiSeq_eq_iterate`
- Theorem 8:
  `exists_fixedPt_tendsto_weak_starEnriched_of_nonempty`,
  `exists_theta_fixedPt_tendsto_weak_starEnriched_of_nonempty`,
  `exists_counterexample_weak_convergence1_proof_singleton_claim`
- Theorem 9: `exists_fixedPt_tendsto_weak_starEnriched`,
  `exists_theta_fixedPt_tendsto_weak_starEnriched`

## Formalization Notes

1. In `\label{existence theorem}`, and `\label{weak convergence2}`,
   boundedness of the closed convex subset $C \subseteq H$ is tacitly used in the source proofs
   (to guarantee weak compactness of $C$ in `\label{existence theorem}`, and $F(T) \neq \emptyset$
   via `\label{existence theorem}` in `\label{strong convergence}` and `\label{weak convergence2}`).
   Without boundedness of $C$ (and without $F(T) \neq \emptyset$ in `\label{strong convergence}`),
   the translation $T(x) = \{x + 1\}$ on $C = [0, \infty) \subseteq \mathbb{R}$ is
   \*-$0$-enriched nonexpansive and hemicompact with $F(T) = \emptyset$, and every
   best-approximation Krasnoselskii sequence fails to converge
   (`exists_counterexample_starEnriched_unbounded`).
2. In the proof of `\label{weak convergence1}`, the deduction that `∃ p ∈ F(T), T p = {p}`
   forces `F(T) = {p}` is false (witnessed on `C = [0, 1]` by `T(0) = {0}` and `T(x) = [0, 1]`
   for `x > 0` in `exists_counterexample_weak_convergence1_proof_singleton_claim`). The theorem
   itself holds whenever `F(T)` is nonempty (without boundedness of `C` or singleton values at
   fixed points) for all `0 < θ < 1 / (b + 1)`
   (`exists_fixedPt_tendsto_weak_starEnriched_of_nonempty`).
-/

@[expose] public section

open Bornology Filter Set
open scoped InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2503_23309

/-! ### Definition 7, Observation 1, and Lemma 5 -/

section StarEnrichedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A multivalued mapping `T : E → Set E` is **\*-$b$-enriched nonexpansive** on `C ⊆ E` if
$b \ge 0$ and for all `x, y ∈ C` and every best-approximation element `u_x ∈ P_T(x)`, there exists
`u_y ∈ P_T(y)` such that `‖b • (x - y) + (u_x - u_y)‖ ≤ (b + 1) * ‖x - y‖`. -/
def IsStarEnrichedNonexpansiveWithOn (b : ℝ) (C : Set E) (T : E → Set E) : Prop :=
  0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃ux⦄, ux ∈ bestApproxOp T x →
    ∃ uy ∈ bestApproxOp T y, ‖b • (x - y) + (ux - uy)‖ ≤ (b + 1) * ‖x - y‖

/-- Definitional equality for `IsStarEnrichedNonexpansiveWithOn`. -/
theorem isStarEnrichedNonexpansiveWithOn_def (b : ℝ) (C : Set E) (T : E → Set E) :
    IsStarEnrichedNonexpansiveWithOn b C T =
      (0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃ux⦄, ux ∈ bestApproxOp T x →
        ∃ uy ∈ bestApproxOp T y, ‖b • (x - y) + (ux - uy)‖ ≤ (b + 1) * ‖x - y‖) := rfl

/-- Characterization of `IsStarEnrichedNonexpansiveWithOn`. -/
@[simp, grind =]
theorem isStarEnrichedNonexpansiveWithOn_iff {b : ℝ} {C : Set E} {T : E → Set E} :
    IsStarEnrichedNonexpansiveWithOn b C T ↔
      0 ≤ b ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃ux⦄, ux ∈ bestApproxOp T x →
        ∃ uy ∈ bestApproxOp T y, ‖b • (x - y) + (ux - uy)‖ ≤ (b + 1) * ‖x - y‖ := Iff.rfl

/-- A multivalued mapping `T : E → Set E` is \*-$b$-enriched nonexpansive on `C` for some
$b \ge 0$. -/
def IsStarEnrichedNonexpansiveOn (C : Set E) (T : E → Set E) : Prop :=
  ∃ b, IsStarEnrichedNonexpansiveWithOn b C T

/-- Definitional equality for `IsStarEnrichedNonexpansiveOn`. -/
theorem isStarEnrichedNonexpansiveOn_def (C : Set E) (T : E → Set E) :
    IsStarEnrichedNonexpansiveOn C T = (∃ b, IsStarEnrichedNonexpansiveWithOn b C T) := rfl

/-- Characterization of `IsStarEnrichedNonexpansiveOn`. -/
@[simp, grind =]
theorem isStarEnrichedNonexpansiveOn_iff {C : Set E} {T : E → Set E} :
    IsStarEnrichedNonexpansiveOn C T ↔ ∃ b, IsStarEnrichedNonexpansiveWithOn b C T := Iff.rfl

/-- A multivalued mapping `T : E → Set E` is **\*-nonexpansive** on `C` if for all `x, y ∈ C`
and `ux ∈ P_T(x)`, there exists `uy ∈ P_T(y)` with `‖ux - uy‖ ≤ ‖x - y‖`. -/
def IsStarNonexpansiveOn (C : Set E) (T : E → Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃ux⦄, ux ∈ bestApproxOp T x →
    ∃ uy ∈ bestApproxOp T y, ‖ux - uy‖ ≤ ‖x - y‖

omit [NormedSpace ℝ E] in
/-- Definitional equality for `IsStarNonexpansiveOn`. -/
theorem isStarNonexpansiveOn_def (C : Set E) (T : E → Set E) :
    IsStarNonexpansiveOn C T =
      (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃ux⦄, ux ∈ bestApproxOp T x →
        ∃ uy ∈ bestApproxOp T y, ‖ux - uy‖ ≤ ‖x - y‖) := rfl

omit [NormedSpace ℝ E] in
/-- Characterization of `IsStarNonexpansiveOn`. -/
@[simp, grind =]
theorem isStarNonexpansiveOn_iff {C : Set E} {T : E → Set E} :
    IsStarNonexpansiveOn C T ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃ux⦄, ux ∈ bestApproxOp T x →
        ∃ uy ∈ bestApproxOp T y, ‖ux - uy‖ ≤ ‖x - y‖ := Iff.rfl

/-- A multivalued mapping `T` is \*-$0$-enriched nonexpansive on `C` if and only if it is
\*-nonexpansive on `C`. -/
theorem isStarEnrichedNonexpansiveWithOn_zero_iff {C : Set E} {T : E → Set E} :
    IsStarEnrichedNonexpansiveWithOn 0 C T ↔ IsStarNonexpansiveOn C T := by
  simp [isStarEnrichedNonexpansiveWithOn_iff, isStarNonexpansiveOn_iff]

/-- Equivalence between \*-$b$-enriched nonexpansiveness of `T` on `C` ($b \ge 0$) and
\*-nonexpansiveness of `averagedSetMap (1 / (b + 1)) T` on `C`. -/
theorem isStarEnrichedNonexpansiveWithOn_iff_averagedSetMap {b : ℝ} (hb : 0 ≤ b)
    {C : Set E} {T : E → Set E} :
    IsStarEnrichedNonexpansiveWithOn b C T ↔
      IsStarNonexpansiveOn C (averagedSetMap (1 / (b + 1)) T) := by
  have hb1 : 0 < b + 1 := by linarith
  set μ : ℝ := 1 / (b + 1)
  have hμ₀ : 0 < μ := by positivity
  have hμb : μ * b = 1 - μ := by
    simp only [μ]; field_simp; ring
  rw [isStarEnrichedNonexpansiveWithOn_iff, isStarNonexpansiveOn_iff]
  constructor
  · rintro ⟨_, hT⟩ x hx y hy vx hvx
    rw [bestApproxOp_averagedSetMap hμ₀ T x] at hvx
    rcases hvx with ⟨ux, hux, rfl⟩
    obtain ⟨uy, huy, hle⟩ := hT hx hy hux
    refine ⟨(1 - μ) • y + μ • uy, ?_, ?_⟩
    · rw [bestApproxOp_averagedSetMap hμ₀ T y]
      exact ⟨uy, huy, rfl⟩
    · have hsub : ((1 - μ) • x + μ • ux) - ((1 - μ) • y + μ • uy) =
          μ • (b • (x - y) + (ux - uy)) := by
        rw [smul_add, smul_smul, hμb]
        module
      rw [hsub, norm_smul_of_nonneg hμ₀.le]
      calc μ * ‖b • (x - y) + (ux - uy)‖
          ≤ μ * ((b + 1) * ‖x - y‖) := mul_le_mul_of_nonneg_left hle hμ₀.le
        _ = ‖x - y‖ := by
            rw [← mul_assoc]
            simp only [μ]
            field_simp
  · intro hS
    refine ⟨hb, fun x hx y hy ux hux ↦ ?_⟩
    have hvx : (1 - μ) • x + μ • ux ∈ bestApproxOp (averagedSetMap μ T) x := by
      rw [bestApproxOp_averagedSetMap hμ₀ T x]
      exact ⟨ux, hux, rfl⟩
    obtain ⟨vy, hvy, hle⟩ := hS hx hy hvx
    rw [bestApproxOp_averagedSetMap hμ₀ T y] at hvy
    rcases hvy with ⟨uy, huy, rfl⟩
    refine ⟨uy, huy, ?_⟩
    have hsub : ((1 - μ) • x + μ • ux) - ((1 - μ) • y + μ • uy) =
        μ • (b • (x - y) + (ux - uy)) := by
      rw [smul_add, smul_smul, hμb]
      module
    rw [hsub, norm_smul_of_nonneg hμ₀.le] at hle
    calc ‖b • (x - y) + (ux - uy)‖
        = (b + 1) * (μ * ‖b • (x - y) + (ux - uy)‖) := by
          simp only [μ]; field_simp
      _ ≤ (b + 1) * ‖x - y‖ := mul_le_mul_of_nonneg_left hle hb1.le

/-- For any subset `C` and $\mu \ne 0$, the best approximation operators of `T` and
`averagedSetMap μ T` share the same fixed points in `C`: `F(P_{T_\mu}) = F(P_T)`. -/
theorem multivaluedFixedPtsOn_bestApproxOp_averagedSetMap {μ : ℝ} (hμ : μ ≠ 0) (C : Set E)
    (T : E → Set E) :
    multivaluedFixedPtsOn C (bestApproxOp (averagedSetMap μ T)) =
      multivaluedFixedPtsOn C (bestApproxOp T) := by
  rw [multivaluedFixedPtsOn_bestApproxOp, multivaluedFixedPtsOn_bestApproxOp,
    multivaluedFixedPtsOn_averagedSetMap hμ]

end StarEnrichedDefs

/-! ### Best-Approximation Selector on Chebyshev Sets -/

section BestApproxSelector

section General

variable {E : Type*} [NormedAddCommGroup E]

/-- Canonical selector choosing a point from `bestApproxOp T x`. When `T x` is a Chebyshev set,
this is the unique element of `bestApproxOp T x`. -/
noncomputable def bestApproxSelector (T : E → Set E) (x : E) : E :=
  Classical.epsilon fun z ↦ z ∈ bestApproxOp T x

/-- When `T x` is a Chebyshev set, `bestApproxSelector T x` belongs to `bestApproxOp T x`. -/
theorem bestApproxSelector_mem_of_chebyshev {T : E → Set E} {x : E}
    (hcheb : NormedSpace.IsChebyshev (T x)) :
    bestApproxSelector T x ∈ bestApproxOp T x := by
  classical
  have hex : ∃ z, z ∈ bestApproxOp T x := (hcheb x).exists
  exact Classical.epsilon_spec hex

/-- When `T x` is a Chebyshev set, `bestApproxOp T x` is the singleton
`{bestApproxSelector T x}`. -/
theorem bestApproxOp_eq_singleton_of_chebyshev {T : E → Set E} {x : E}
    (hcheb : NormedSpace.IsChebyshev (T x)) :
    bestApproxOp T x = {bestApproxSelector T x} := by
  ext z
  simp only [mem_singleton_iff]
  constructor
  · intro hz
    have hsel := bestApproxSelector_mem_of_chebyshev hcheb
    exact (NormedSpace.isChebyshev_iff.mp hcheb x).unique (mem_bestApproxOp_iff.mp hz)
      (mem_bestApproxOp_iff.mp hsel)
  · rintro rfl
    exact bestApproxSelector_mem_of_chebyshev hcheb

/-- When `T x` is a Chebyshev set, `bestApproxSelector T x` lies in `T x`. -/
theorem bestApproxSelector_mem_value_of_chebyshev {T : E → Set E} {x : E}
    (hcheb : NormedSpace.IsChebyshev (T x)) :
    bestApproxSelector T x ∈ T x :=
  bestApproxOp_subset T x (bestApproxSelector_mem_of_chebyshev hcheb)

/-- When `T x` is a Chebyshev set at `x ∈ C`, `x` is fixed by `bestApproxSelector T` if and only
if `x ∈ T x`. -/
theorem isFixedPt_bestApproxSelector_iff {C : Set E} {T : E → Set E}
    (hcheb : ∀ x ∈ C, NormedSpace.IsChebyshev (T x)) {x : E} (hx : x ∈ C) :
    Function.IsFixedPt (bestApproxSelector T) x ↔ x ∈ T x := by
  rw [Function.IsFixedPt, ← mem_bestApproxOp_self_iff T x,
    bestApproxOp_eq_singleton_of_chebyshev (hcheb x hx), mem_singleton_iff, eq_comm]

/-- When `T x` is a Chebyshev set for every `x ∈ C`, the fixed-point set of `bestApproxSelector T`
on `C` coincides with `multivaluedFixedPtsOn C T`. -/
theorem fixedPointsOn_bestApproxSelector {C : Set E} {T : E → Set E}
    (hcheb : ∀ x ∈ C, NormedSpace.IsChebyshev (T x)) :
    fixedPointsOn C (bestApproxSelector T) = multivaluedFixedPtsOn C T := by
  ext x
  simp only [mem_fixedPointsOn_iff, mem_multivaluedFixedPtsOn_iff]
  exact and_congr_right fun hx ↦ isFixedPt_bestApproxSelector_iff hcheb hx

end General

section RealNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, when both `T x` and `averagedSetMap μ T x` (`μ > 0`) are
Chebyshev sets, `bestApproxSelector (averagedSetMap μ T) x = (1 - μ) • x + μ • P_T(x)`. -/
theorem bestApproxSelector_averagedSetMap_eq {μ : ℝ} (hμ : 0 < μ) {T : E → Set E} {x : E}
    (hchebT : NormedSpace.IsChebyshev (T x))
    (hchebS : NormedSpace.IsChebyshev (averagedSetMap μ T x)) :
    bestApproxSelector (averagedSetMap μ T) x = (1 - μ) • x + μ • bestApproxSelector T x := by
  have h1 : bestApproxSelector (averagedSetMap μ T) x ∈
      bestApproxOp (averagedSetMap μ T) x :=
    bestApproxSelector_mem_of_chebyshev hchebS
  rw [bestApproxOp_averagedSetMap hμ T x, averagedSetMap_apply,
    bestApproxOp_eq_singleton_of_chebyshev hchebT, Set.image_singleton] at h1
  simpa using h1

/-- If `T` is \*-$b$-enriched nonexpansive on `C` and the averaged values
`averagedSetMap (1 / (b + 1)) T x` are Chebyshev for `x ∈ C`, then
`bestApproxSelector (averagedSetMap (1 / (b + 1)) T)` is nonexpansive on `C`. -/
theorem isNonexpansiveOn_bestApproxSelector_averagedSetMap {b : ℝ} {C : Set E} {T : E → Set E}
    (hT : IsStarEnrichedNonexpansiveWithOn b C T)
    (hchebS : ∀ x ∈ C, NormedSpace.IsChebyshev (averagedSetMap (1 / (b + 1)) T x)) :
    IsNonexpansiveOn C (bestApproxSelector (averagedSetMap (1 / (b + 1)) T)) := by
  have hS := (isStarEnrichedNonexpansiveWithOn_iff_averagedSetMap hT.1).mp hT
  intro x hx y hy
  have hux : bestApproxSelector (averagedSetMap (1 / (b + 1)) T) x ∈
      bestApproxOp (averagedSetMap (1 / (b + 1)) T) x :=
    bestApproxSelector_mem_of_chebyshev (hchebS x hx)
  obtain ⟨uy, huy, hle⟩ := hS hx hy hux
  rw [bestApproxOp_eq_singleton_of_chebyshev (hchebS y hy), mem_singleton_iff] at huy
  rwa [huy] at hle

end RealNormed

end BestApproxSelector

/-! ### Auxiliary Averaging Parameters and Chebyshev Helpers -/

private lemma starEnriched_avg_param {b : ℝ} (hb₀ : 0 ≤ b) :
    0 < 1 / (b + 1) ∧ 1 / (b + 1) ≤ 1 := by
  have hb1 : 0 < b + 1 := by linarith
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) hb1.le⟩

private lemma krasnoselskii_avg_param {b θ : ℝ} (hb₀ : 0 ≤ b) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1 / (b + 1)) :
    let μ : ℝ := 1 / (b + 1)
    let lam : ℝ := (b + 1) * θ
    0 < μ ∧ μ ≤ 1 ∧ 0 < lam ∧ lam < 1 ∧ θ = lam * μ := by
  have hb1 : 0 < b + 1 := by linarith
  obtain ⟨hμ₀, hμ₁⟩ := starEnriched_avg_param hb₀
  have hlam₀ : 0 < (b + 1) * θ := mul_pos hb1 hθ₀
  have hlam₁ : (b + 1) * θ < 1 := by
    calc (b + 1) * θ < (b + 1) * (1 / (b + 1)) := mul_lt_mul_of_pos_left hθ₁ hb1
      _ = 1 := mul_one_div_cancel hb1.ne'
  have hθ_eq : θ = (b + 1) * θ * (1 / (b + 1)) := by field_simp
  exact ⟨hμ₀, hμ₁, hlam₀, hlam₁, hθ_eq⟩

private lemma half_inv_avg_param {b : ℝ} (hb₀ : 0 ≤ b) :
    let θ : ℝ := 1 / (2 * (b + 1))
    0 < θ ∧ θ < 1 / (b + 1) ∧ θ < 1 := by
  have hb1 : 0 < b + 1 := by linarith
  have hθ₀ : 0 < 1 / (2 * (b + 1)) := by positivity
  have hθ_lt : 1 / (2 * (b + 1)) < 1 / (b + 1) :=
    one_div_lt_one_div_of_lt hb1 (by linarith)
  exact ⟨hθ₀, hθ_lt, hθ_lt.trans_le (starEnriched_avg_param hb₀).2⟩

private lemma isChebyshev_closedConvexValuedOn_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) :
    ∀ x ∈ C, NormedSpace.IsChebyshev (T x) := fun _ hx ↦
  isChebyshev_of_hilbert (hTcc.nonempty hx) (hTcc.isClosed hx) (hTcc.convex hx)

private lemma isChebyshev_averagedSetMap_of_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) {μ : ℝ} (hμ : μ ≠ 0) :
    ∀ x ∈ C, NormedSpace.IsChebyshev (averagedSetMap μ T x) := fun x hx ↦
  isChebyshev_of_hilbert ((nonempty_averagedSetMap_iff μ T x).mpr (hTcc.nonempty hx))
    (isClosed_averagedSetMap hμ (hTcc.isClosed hx)) (convex_averagedSetMap (hTcc.convex hx))

/-! ### Closedness, Convexity, and Existence of Fixed Points -/

section Theorems5And6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `E` be a strictly convex real normed space, `C` a weakly compact convex subset of `E`,
and `T : C → CC(C)` a \*-$b$-enriched nonexpansive mapping. Then `F(T)` is closed and convex. -/
theorem isClosed_and_convex_fixedPts_starEnriched [StrictConvexSpace ℝ E] {C : Set E}
    (hCwc : IsCompact (toWeakSpace ℝ E '' C)) (hCconv : Convex ℝ C)
    {b : ℝ} {T : E → Set E} (hTcc : IsClosedConvexValuedOn C T)
    (hT : IsStarEnrichedNonexpansiveWithOn b C T) :
    IsClosed (multivaluedFixedPtsOn C T) ∧ Convex ℝ (multivaluedFixedPtsOn C T) := by
  obtain ⟨hμ₀, hμ₁⟩ := starEnriched_avg_param hT.1
  let μ : ℝ := 1 / (b + 1)
  let S : E → Set E := averagedSetMap μ T
  have hScc : IsClosedConvexValuedOn C S :=
    isClosedConvexValuedOn_averagedSetMap hCconv ⟨hμ₀.le, hμ₁⟩ hμ₀.ne' hTcc
  have hCcl : IsClosed C := by
    have hpre : C = (toWeakSpaceCLM ℝ E) ⁻¹' (toWeakSpace ℝ E '' C) := by
      ext z
      simp [toWeakSpaceCLM_eq_toWeakSpace, (toWeakSpace ℝ E).injective.eq_iff]
    rw [hpre]
    exact hCwc.isClosed.preimage (toWeakSpaceCLM ℝ E).continuous
  have hchebS : ∀ x ∈ C, NormedSpace.IsChebyshev (S x) := fun x hx ↦ by
    have hS_wcl : IsClosed (toWeakSpace ℝ E '' S x) := by
      have : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
      have heq : toWeakSpace ℝ E '' S x = closure (toWeakSpace ℝ E '' S x) := by
        rw [← (hScc.convex hx).toWeakSpace_closure ℝ, (hScc.isClosed hx).closure_eq]
      rw [heq]
      exact isClosed_closure
    have hS_wc : IsCompact (toWeakSpace ℝ E '' S x) :=
      hCwc.of_isClosed_subset hS_wcl (Set.image_mono (hScc.subset hx))
    exact isChebyshev_of_isCompact_toWeakSpace (hScc.nonempty hx) (hScc.convex hx) hS_wc
  let PS : E → E := bestApproxSelector S
  have hPS_ne : IsNonexpansiveOn C PS :=
    isNonexpansiveOn_bestApproxSelector_averagedSetMap hT hchebS
  have hF_eq : fixedPointsOn C PS = multivaluedFixedPtsOn C T := by
    rw [fixedPointsOn_bestApproxSelector hchebS, multivaluedFixedPtsOn_averagedSetMap hμ₀.ne']
  rw [← hF_eq]
  exact ⟨hPS_ne.isClosed_fixedPointsOn hCcl, hPS_ne.convex_fixedPointsOn hCconv⟩

/-- Hilbert-space specialization: if `C` is a closed, convex, bounded (hence weakly compact) subset
of a real Hilbert space `H` and `T : C → CC(C)` is \*-$b$-enriched nonexpansive, then `F(T)`
is closed and convex. -/
theorem isClosed_and_convex_fixedPts_starEnriched_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    (hCbdd : IsBounded C) {b : ℝ} {T : H → Set H} (hTcc : IsClosedConvexValuedOn C T)
    (hT : IsStarEnrichedNonexpansiveWithOn b C T) :
    IsClosed (multivaluedFixedPtsOn C T) ∧ Convex ℝ (multivaluedFixedPtsOn C T) := by
  have : UniformConvexSpace H := uniformConvexSpace_of_hilbert H
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hCwc : IsCompact (toWeakSpace ℝ H '' C) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl hCcl hCconv hCbdd
  exact isClosed_and_convex_fixedPts_starEnriched hCwc hCconv hTcc hT

/-- Fixed-point existence for \*-$b$-enriched nonexpansive mappings in a Hilbert space: if `C` is
a nonempty, closed, bounded, convex subset of a real Hilbert space `H` and `T : C → CC(C)` is
\*-$b$-enriched nonexpansive, then `F(T)` is nonempty. -/
theorem exists_fixedPt_starEnriched_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hCbdd : IsBounded C) {b : ℝ} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) (hT : IsStarEnrichedNonexpansiveWithOn b C T) :
    (multivaluedFixedPtsOn C T).Nonempty := by
  have : UniformConvexSpace H := uniformConvexSpace_of_hilbert H
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  obtain ⟨hμ₀, hμ₁⟩ := starEnriched_avg_param hT.1
  let μ : ℝ := 1 / (b + 1)
  let S : H → Set H := averagedSetMap μ T
  have hScc : IsClosedConvexValuedOn C S :=
    isClosedConvexValuedOn_averagedSetMap hCconv ⟨hμ₀.le, hμ₁⟩ hμ₀.ne' hTcc
  have hchebS : ∀ x ∈ C, NormedSpace.IsChebyshev (S x) :=
    isChebyshev_averagedSetMap_of_hilbert hTcc hμ₀.ne'
  let PS : H → H := bestApproxSelector S
  have hPS_maps : Set.MapsTo PS C C := fun x hx ↦
    hScc.subset hx (bestApproxSelector_mem_value_of_chebyshev (hchebS x hx))
  have hPS_ne : IsNonexpansiveOn C PS :=
    isNonexpansiveOn_bestApproxSelector_averagedSetMap hT hchebS
  obtain ⟨p, hp⟩ := hPS_ne.nonempty_fixedPointsOn hCne hCbdd hCcl hCconv hPS_maps
  rw [fixedPointsOn_bestApproxSelector hchebS, multivaluedFixedPtsOn_averagedSetMap hμ₀.ne'] at hp
  exact ⟨p, hp⟩

/-- Non-uniqueness witness: the mapping `T(x) = [0, 1]` on `C = [0, 1] ⊆ ℝ` satisfies all
hypotheses of fixed-point existence with `b = 0`, yet admits two
distinct fixed points `0 ≠ 1`. -/
theorem exists_two_fixedPts_starEnriched_hilbert :
    ∃ (C : Set ℝ) (T : ℝ → Set ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ IsBounded C ∧ IsClosedConvexValuedOn C T ∧
      IsStarEnrichedNonexpansiveWithOn 0 C T ∧
      (0 : ℝ) ∈ multivaluedFixedPtsOn C T ∧ (1 : ℝ) ∈ multivaluedFixedPtsOn C T ∧
      (0 : ℝ) ≠ 1 := by
  let C : Set ℝ := Set.Icc (0 : ℝ) 1
  let T : ℝ → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
  refine ⟨C, T, ⟨0, by norm_num [C]⟩, isClosed_Icc, convex_Icc 0 1, isCompact_Icc.isBounded,
    fun _ _ ↦ ⟨Subset.rfl, ⟨0, by norm_num [T]⟩, isClosed_Icc, convex_Icc 0 1⟩, ?_,
    ⟨⟨by norm_num [C], by norm_num [T]⟩, ⟨by norm_num [C], by norm_num [T]⟩, by norm_num⟩⟩
  refine ⟨le_rfl, fun x hx y hy ux hux ↦ ?_⟩
  have hux_eq : ux = x := by
    rw [mem_bestApproxOp_iff] at hux
    have hinf : Metric.infDist x (T x) = 0 := Metric.infDist_zero_of_mem hx
    rw [hinf, dist_eq_zero] at hux
    exact hux.2.symm
  refine ⟨y, ?_, ?_⟩
  · rw [mem_bestApproxOp_self_iff]
    exact hy
  · simp [hux_eq]

end Theorems5And6

/-! ### Best-Approximation Krasnoselskii Iterations and Theorems 7, 8, and 9 -/

section Theorems7To9

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Best-approximation Krasnoselskii iteration `x_{n+1} = (1 - θ) x_n + θ y_n` with
`y_n ∈ P_T(x_n)`. -/
def IsBestApproxKrasnoselskiiSeq (C : Set H) (T : H → Set H) (x₀ : H) (θ : ℝ)
    (x y : ℕ → H) : Prop :=
  x 0 = x₀ ∧ ∀ n : ℕ, x n ∈ C ∧ y n ∈ bestApproxOp T (x n) ∧ x (n + 1) = (1 - θ) • x n + θ • y n

omit [CompleteSpace H] in
/-- Definitional equality for `IsBestApproxKrasnoselskiiSeq`. -/
theorem isBestApproxKrasnoselskiiSeq_def (C : Set H) (T : H → Set H) (x₀ : H) (θ : ℝ)
    (x y : ℕ → H) :
    IsBestApproxKrasnoselskiiSeq C T x₀ θ x y =
      (x 0 = x₀ ∧ ∀ n : ℕ, x n ∈ C ∧ y n ∈ bestApproxOp T (x n) ∧
        x (n + 1) = (1 - θ) • x n + θ • y n) := rfl

omit [CompleteSpace H] in
/-- Characterization of `IsBestApproxKrasnoselskiiSeq`. -/
@[simp, grind =]
theorem isBestApproxKrasnoselskiiSeq_iff {C : Set H} {T : H → Set H} {x₀ : H} {θ : ℝ}
    {x y : ℕ → H} :
    IsBestApproxKrasnoselskiiSeq C T x₀ θ x y ↔
      x 0 = x₀ ∧ ∀ n : ℕ, x n ∈ C ∧ y n ∈ bestApproxOp T (x n) ∧
        x (n + 1) = (1 - θ) • x n + θ • y n := Iff.rfl

/-- Existence of a best-approximation Krasnoselskii sequence starting at `x₀ ∈ C` whenever `C` is
convex, `θ ∈ [0, 1]`, and `T : C → CC(C)` in a real Hilbert space `H`. -/
theorem exists_bestApproxKrasnoselskiiSeq {C : Set H} (hCconv : Convex ℝ C) {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) {x₀ : H} (hx₀ : x₀ ∈ C)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x y : ℕ → H, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y := by
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  have hchebT := isChebyshev_closedConvexValuedOn_hilbert hTcc
  let P : H → H := bestApproxSelector T
  have hP_maps : Set.MapsTo P C C := fun u hu ↦
    hTcc.subset hu (bestApproxSelector_mem_value_of_chebyshev (hchebT u hu))
  let U : H → H := krasnoselskiiAvg θ P
  have hU_maps : Set.MapsTo U C C := mapsTo_krasnoselskiiAvg hCconv hP_maps hθ
  refine ⟨fun n ↦ U^[n] x₀, fun n ↦ P (U^[n] x₀), rfl, fun n ↦ ?_⟩
  have hxnC : U^[n] x₀ ∈ C := hU_maps.iterate n hx₀
  refine ⟨hxnC, bestApproxSelector_mem_of_chebyshev (hchebT (U^[n] x₀) hxnC), ?_⟩
  change U^[n + 1] x₀ = (1 - θ) • U^[n] x₀ + θ • P (U^[n] x₀)
  rw [Function.iterate_succ_apply']
  rfl

/-- Counterexample showing boundedness of `C` is necessary for fixed-point existence and
weak/strong Krasnoselskii convergence: on `C = [0, ∞) ⊆ ℝ`,
`T(x) = {x + 1}` takes nonempty closed convex values in `C`, is \*-$0$-enriched nonexpansive and
hemicompact on the unbounded set `C` with `F(T) = ∅`, and admits Krasnoselskii sequences that
fail to converge weakly or strongly to any fixed point. -/
theorem exists_counterexample_starEnriched_unbounded :
    ∃ (C : Set ℝ) (T : ℝ → Set ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ ¬ Bornology.IsBounded C ∧
      IsClosedConvexValuedOn C T ∧ IsStarEnrichedNonexpansiveWithOn 0 C T ∧
      IsMultivaluedHemicompactOn C T ∧ multivaluedFixedPtsOn C T = ∅ ∧
      ∀ ⦃θ : ℝ⦄, 0 < θ → θ < 1 → ∀ ⦃x₀ : ℝ⦄, x₀ ∈ C →
        ∃ x y : ℕ → ℝ, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y ∧
          ¬ (∃ q ∈ multivaluedFixedPtsOn C T,
            Tendsto (fun n ↦ toWeakSpace ℝ ℝ (x n)) atTop (nhds (toWeakSpace ℝ ℝ q))) ∧
          ¬ (∃ q ∈ multivaluedFixedPtsOn C T, Tendsto x atTop (nhds q)) := by
  let C : Set ℝ := Set.Ici (0 : ℝ)
  let T : ℝ → Set ℝ := fun u ↦ {u + 1}
  have hCconv : Convex ℝ C := convex_Ici 0
  have hTcc : IsClosedConvexValuedOn C T := fun u hu ↦ by
    refine ⟨fun z hz ↦ ?_, ⟨u + 1, rfl⟩, isClosed_singleton, convex_singleton _⟩
    simp only [T, mem_singleton_iff] at hz
    subst hz
    simp only [C, mem_Ici] at hu ⊢
    linarith
  have hF : multivaluedFixedPtsOn C T = ∅ := by
    ext u
    simp only [mem_multivaluedFixedPtsOn_iff, T, mem_singleton_iff, mem_empty_iff_false,
      iff_false, not_and]
    intro _; linarith
  refine ⟨C, T, ⟨0, by simp [C]⟩, isClosed_Ici, hCconv, ?_, hTcc, ?_, ?_, hF, ?_⟩
  · intro hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hmem : max R 0 + 1 ∈ C := by
      simp only [C, mem_Ici]
      linarith [le_max_right R 0]
    have hle := hR (max R 0 + 1) hmem
    rw [Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hle
    linarith [le_max_left R 0]
  · refine ⟨le_rfl, fun u _ v _ ux hux ↦ ?_⟩
    simp only [bestApproxOp_apply, T, NormedSpace.metricProjSet_singleton, mem_singleton_iff]
      at hux ⊢
    subst hux
    refine ⟨v + 1, rfl, ?_⟩
    simp only [zero_smul, zero_add, one_mul]
    ring_nf; exact le_rfl
  · intro s _ hinf
    exfalso
    have hconst : (fun n ↦ Metric.infDist (s n) (T (s n))) = fun _ ↦ (1 : ℝ) := by
      ext n
      simp only [T, Metric.infDist_singleton, dist_eq_norm]
      norm_num
    rw [hconst] at hinf
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hinf
    norm_num at h10
  · intro θ hθ₀ hθ₁ x₀ hx₀
    obtain ⟨x, y, hseq⟩ :=
      exists_bestApproxKrasnoselskiiSeq hCconv hTcc hx₀ ⟨hθ₀.le, hθ₁.le⟩
    refine ⟨x, y, hseq, ?_, ?_⟩
    · rintro ⟨q, hqF, _⟩
      rw [hF] at hqF
      exact hqF
    · rintro ⟨q, hqF, _⟩
      rw [hF] at hqF
      exact hqF

private lemma bestApprox_krasnoselskii_fejer_and_residual {C : Set H} {b : ℝ} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) (hT : IsStarEnrichedNonexpansiveWithOn b C T)
    (hFne : (multivaluedFixedPtsOn C T).Nonempty)
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) :
    let μ : ℝ := 1 / (b + 1)
    let lam : ℝ := (b + 1) * θ
    let PS : H → H := bestApproxSelector (averagedSetMap μ T)
    (∀ n : ℕ, x (n + 1) = (1 - lam) • x n + lam • PS (x n)) ∧
      IsNonexpansiveOn C PS ∧
      Metric.IsFejerMonotone (multivaluedFixedPtsOn C T) x ∧
      Tendsto (fun n ↦ ‖x n - PS (x n)‖) atTop (nhds 0) ∧
      Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) := by
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  obtain ⟨hμ₀, -, hlam₀, hlam₁, hθ_eq⟩ := krasnoselskii_avg_param hT.1 hθ₀ hθ₁
  set μ : ℝ := 1 / (b + 1)
  set lam : ℝ := (b + 1) * θ
  let S : H → Set H := averagedSetMap μ T
  let PS : H → H := bestApproxSelector S
  have hchebT : ∀ u ∈ C, NormedSpace.IsChebyshev (T u) :=
    isChebyshev_closedConvexValuedOn_hilbert hTcc
  have hchebS : ∀ u ∈ C, NormedSpace.IsChebyshev (S u) :=
    isChebyshev_averagedSetMap_of_hilbert hTcc hμ₀.ne'
  have hPS_ne : IsNonexpansiveOn C PS :=
    isNonexpansiveOn_bestApproxSelector_averagedSetMap hT hchebS
  have hy_eq : ∀ n : ℕ, y n = bestApproxSelector T (x n) := fun n ↦ by
    have hyn := (hseq.2 n).2.1
    rw [bestApproxOp_eq_singleton_of_chebyshev (hchebT (x n) (hseq.2 n).1), mem_singleton_iff]
      at hyn
    exact hyn
  have hPS_eq : ∀ n : ℕ, PS (x n) = (1 - μ) • x n + μ • y n := fun n ↦ by
    rw [hy_eq n]
    exact bestApproxSelector_averagedSetMap_eq hμ₀ (hchebT (x n) (hseq.2 n).1)
      (hchebS (x n) (hseq.2 n).1)
  have hx_succ : ∀ n : ℕ, x (n + 1) = (1 - lam) • x n + lam • PS (x n) := fun n ↦ by
    rw [(hseq.2 n).2.2, hPS_eq n, hθ_eq]
    have hlamμ : (1 - lam) + lam * (1 - μ) = 1 - lam * μ := by ring
    calc (1 - lam * μ) • x n + (lam * μ) • y n
        = ((1 - lam) + lam * (1 - μ)) • x n + (lam * μ) • y n := by rw [hlamμ]
      _ = (1 - lam) • x n + lam • ((1 - μ) • x n + μ • y n) := by module
  have hPS_fix : ∀ p ∈ multivaluedFixedPtsOn C T, PS p = p := fun p hp ↦ by
    have hpS : p ∈ multivaluedFixedPtsOn C S := by
      rwa [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne']
    exact ((isFixedPt_bestApproxSelector_iff hchebS hp.1).mpr hpS.2).eq
  have hfejer : Metric.IsFejerMonotone (multivaluedFixedPtsOn C T) x := by
    intro p hp n
    rw [dist_eq_norm, dist_eq_norm, hx_succ n]
    have hsub : (1 - lam) • x n + lam • PS (x n) - p =
        (1 - lam) • (x n - p) + lam • (PS (x n) - PS p) := by
      rw [hPS_fix p hp]; module
    have hle_PS : ‖PS (x n) - PS p‖ ≤ ‖x n - p‖ := hPS_ne (hseq.2 n).1 hp.1
    rw [hsub]
    calc ‖(1 - lam) • (x n - p) + lam • (PS (x n) - PS p)‖
        ≤ ‖(1 - lam) • (x n - p)‖ + ‖lam • (PS (x n) - PS p)‖ := norm_add_le _ _
      _ = (1 - lam) * ‖x n - p‖ + lam * ‖PS (x n) - PS p‖ := by
          rw [norm_smul_of_nonneg (sub_nonneg.mpr hlam₁.le), norm_smul_of_nonneg hlam₀.le]
      _ ≤ (1 - lam) * ‖x n - p‖ + lam * ‖x n - p‖ := by gcongr
      _ = ‖x n - p‖ := by ring
  obtain ⟨p₀, hp₀⟩ := hFne
  have hsq_rec : ∀ n : ℕ, ‖x (n + 1) - p₀‖ ^ 2 ≤
      ‖x n - p₀‖ ^ 2 - lam * (1 - lam) * ‖x n - PS (x n)‖ ^ 2 := fun n ↦ by
    rw [hx_succ n]
    have hsub : (1 - lam) • x n + lam • PS (x n) - p₀ =
        (1 - lam) • (x n - p₀) + lam • (PS (x n) - p₀) := by module
    have hdiff : (x n - p₀) - (PS (x n) - p₀) = x n - PS (x n) := by abel
    rw [hsub, norm_combo_sq lam (x n - p₀) (PS (x n) - p₀), hdiff]
    have hle_PS : ‖PS (x n) - p₀‖ ≤ ‖x n - p₀‖ := by
      simpa only [hPS_fix p₀ hp₀] using hPS_ne (hseq.2 n).1 hp₀.1
    have hPS_sq : ‖PS (x n) - p₀‖ ^ 2 ≤ ‖x n - p₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_PS 2
    nlinarith [hlam₀]
  have hb_nonneg : ∀ n : ℕ, 0 ≤ lam * (1 - lam) * ‖x n - PS (x n)‖ ^ 2 := fun _ ↦ by positivity
  have hqf := quasi_fejer_additive (u := fun n ↦ ‖x n - p₀‖ ^ 2)
    (b := fun n ↦ lam * (1 - lam) * ‖x n - PS (x n)‖ ^ 2) (ε := fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _) hb_nonneg (fun _ ↦ le_rfl)
    (fun n ↦ by simpa only [add_zero] using hsq_rec n) summable_zero
  have htend_sq : Tendsto (fun n ↦ ‖x n - PS (x n)‖ ^ 2) atTop (nhds 0) := by
    have hpos : 0 < lam * (1 - lam) := mul_pos hlam₀ (sub_pos.mpr hlam₁)
    have hdiv := hqf.2.1.div_const (lam * (1 - lam))
    simpa [mul_div_cancel_left₀ _ hpos.ne', zero_div] using hdiv
  have htend_PS : Tendsto (fun n ↦ ‖x n - PS (x n)‖) atTop (nhds 0) := by
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp htend_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have htend_inf : Tendsto (fun n ↦ Metric.infDist (x n) (T (x n))) atTop (nhds 0) := by
    have hrel : ∀ n : ℕ, Metric.infDist (x n) (T (x n)) = μ⁻¹ * ‖x n - PS (x n)‖ := fun n ↦ by
      have hd : Metric.infDist (x n) (T (x n)) = ‖x n - y n‖ := by
        rw [← dist_eq_norm, (mem_bestApproxOp_iff.mp (hseq.2 n).2.1).2]
      have hsub : x n - PS (x n) = μ • (x n - y n) := by
        rw [hPS_eq n]; module
      rw [hd, hsub, norm_smul_of_nonneg hμ₀.le, inv_mul_cancel_left₀ hμ₀.ne']
    simp_rw [hrel]
    simpa using htend_PS.const_mul μ⁻¹
  exact ⟨hx_succ, hPS_ne, hfejer, htend_PS, htend_inf⟩

/-- Strong convergence of best-approximation Krasnoselskii iterations under hemicompactness and
nonemptiness of `F(T)`: if `T : C → CC(C)` is \*-$b$-enriched nonexpansive and hemicompact on a
subset `C` of a Hilbert space `H` with `F(T)` nonempty, then for any `0 < θ < 1 / (b + 1)` every
best-approximation Krasnoselskii sequence `(x, y)` converges strongly to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_starEnriched_of_nonempty {C : Set H} {b : ℝ} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) (hT : IsStarEnrichedNonexpansiveWithOn b C T)
    (hFne : (multivaluedFixedPtsOn C T).Nonempty) (hHemi : IsMultivaluedHemicompactOn C T)
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) :
    ∃ q ∈ multivaluedFixedPtsOn C T, Tendsto x atTop (nhds q) := by
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  obtain ⟨hμ₀, -⟩ := starEnriched_avg_param hT.1
  let μ : ℝ := 1 / (b + 1)
  let PS : H → H := bestApproxSelector (averagedSetMap μ T)
  have hchebS := isChebyshev_averagedSetMap_of_hilbert hTcc hμ₀.ne'
  obtain ⟨-, hPS_ne, hfejer, htend_PS, htend_inf⟩ :=
    bestApprox_krasnoselskii_fejer_and_residual hTcc hT hFne hθ₀ hθ₁ hseq
  obtain ⟨q, hqC, φ, hφ, hq_tend⟩ := hHemi x (fun n ↦ (hseq.2 n).1) htend_inf
  have hφ_within : Tendsto (x ∘ φ) atTop (nhdsWithin q C) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_tend, Eventually.of_forall fun k ↦ (hseq.2 (φ k)).1⟩
  have hPS_tend : Tendsto (fun k ↦ PS (x (φ k))) atTop (nhds (PS q)) :=
    (hPS_ne.continuousOn q hqC).tendsto.comp hφ_within
  have hsub_tend : Tendsto (fun k ↦ x (φ k) - PS (x (φ k))) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (htend_PS.comp hφ.tendsto_atTop)
  have hq_PS : q - PS q = 0 := tendsto_nhds_unique (hq_tend.sub hPS_tend) hsub_tend
  have hq_fix : Function.IsFixedPt PS q := (sub_eq_zero.mp hq_PS).symm
  have hqS : q ∈ multivaluedFixedPtsOn C (averagedSetMap μ T) :=
    ⟨hqC, (isFixedPt_bestApproxSelector_iff hchebS hqC).mp hq_fix⟩
  have hqF : q ∈ multivaluedFixedPtsOn C T := by
    rwa [multivaluedFixedPtsOn_averagedSetMap hμ₀.ne'] at hqS
  obtain ⟨l, _, hl⟩ := hfejer.exists_tendsto_dist hqF
  have hl_sub : Tendsto (fun k ↦ dist (x (φ k)) q) atTop (nhds 0) :=
    tendsto_iff_dist_tendsto_zero.mp hq_tend
  have hl0 : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hl_sub
  rw [hl0] at hl
  exact ⟨q, hqF, tendsto_iff_dist_tendsto_zero.mpr hl⟩

/-- Strong convergence of best-approximation Krasnoselskii iterations under boundedness and
hemicompactness: if `C` is closed, bounded, convex in a Hilbert space `H` and `T : C → CC(C)` is
\*-$b$-enriched nonexpansive and hemicompact, then for every `0 < θ < 1 / (b + 1)` every
best-approximation Krasnoselskii sequence `(x, y)` converges strongly to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_starEnriched_hemicompact {C : Set H} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hCbdd : IsBounded C) {b : ℝ} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) (hT : IsStarEnrichedNonexpansiveWithOn b C T)
    (hHemi : IsMultivaluedHemicompactOn C T) {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1 / (b + 1)) {x y : ℕ → H} (hseq : IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) :
    ∃ q ∈ multivaluedFixedPtsOn C T, Tendsto x atTop (nhds q) := by
  have hCne : C.Nonempty := ⟨x 0, (hseq.2 0).1⟩
  have hFne : (multivaluedFixedPtsOn C T).Nonempty :=
    exists_fixedPt_starEnriched_hilbert hCne hCcl hCconv hCbdd hTcc hT
  exact exists_fixedPt_tendsto_starEnriched_of_nonempty hTcc hT hFne hHemi hθ₀ hθ₁ hseq

/-- Existential step-size form of strong convergence under boundedness and hemicompactness: there
exists `θ ∈ (0, 1)` such that for every `x₀ ∈ C`, a best-approximation Krasnoselskii iteration
exists and every such sequence converges strongly to a fixed point of `T`. -/
theorem exists_theta_fixedPt_tendsto_starEnriched_hemicompact {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) (hCbdd : IsBounded C) {b : ℝ} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) (hT : IsStarEnrichedNonexpansiveWithOn b C T)
    (hHemi : IsMultivaluedHemicompactOn C T) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃x₀ : H⦄, x₀ ∈ C →
      (∃ x y : ℕ → H, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) ∧
      ∀ ⦃x y : ℕ → H⦄, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y →
        ∃ q ∈ multivaluedFixedPtsOn C T, Tendsto x atTop (nhds q) := by
  have hFne : (multivaluedFixedPtsOn C T).Nonempty :=
    exists_fixedPt_starEnriched_hilbert hCne hCcl hCconv hCbdd hTcc hT
  obtain ⟨hθ₀, hθ_lt, hθ₁⟩ := half_inv_avg_param hT.1
  refine ⟨1 / (2 * (b + 1)), ⟨hθ₀, hθ₁⟩, fun x₀ hx₀ ↦ ?_⟩
  exact ⟨exists_bestApproxKrasnoselskiiSeq hCconv hTcc hx₀ ⟨hθ₀.le, hθ₁.le⟩, fun x y hseq ↦
    exists_fixedPt_tendsto_starEnriched_of_nonempty hTcc hT hFne hHemi hθ₀ hθ_lt hseq⟩

omit [CompleteSpace H] in
/-- Any best-approximation Krasnoselskii sequence `(x, y)` satisfies
`x (n + 1) ∈ averagedSetMap θ T (x n)`, and for `0 < θ` also
`x (n + 1) ∈ bestApproxOp (averagedSetMap θ T) (x n)`. -/
theorem bestApproxKrasnoselskiiSeq_mem_averagedSetMap {C : Set H} {T : H → Set H} {x₀ : H}
    {θ : ℝ} (hθ₀ : 0 < θ) {x y : ℕ → H} (hseq : IsBestApproxKrasnoselskiiSeq C T x₀ θ x y)
    (n : ℕ) :
    x (n + 1) ∈ averagedSetMap θ T (x n) ∧
      x (n + 1) ∈ bestApproxOp (averagedSetMap θ T) (x n) := by
  have hyn : y n ∈ bestApproxOp T (x n) := (hseq.2 n).2.1
  have hstep : x (n + 1) = (1 - θ) • x n + θ • y n := (hseq.2 n).2.2
  refine ⟨⟨y n, bestApproxOp_subset T (x n) hyn, hstep.symm⟩, ?_⟩
  rw [bestApproxOp_averagedSetMap hθ₀ T (x n)]
  exact ⟨y n, hyn, hstep.symm⟩

/-- Every best-approximation Krasnoselskii sequence `(x, y)` for `T : C → CC(C)` with `0 < θ`
is the Picard iteration `x n = (bestApproxSelector (averagedSetMap θ T))^[n] x₀` of the best
approximation selector for $U_\theta = (1 - \theta) I + \theta T$. -/
theorem bestApproxKrasnoselskiiSeq_eq_iterate {C : Set H} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ)
    {x y : ℕ → H} (hseq : IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) (n : ℕ) :
    x n = (bestApproxSelector (averagedSetMap θ T))^[n] x₀ := by
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  have hchebU := isChebyshev_averagedSetMap_of_hilbert hTcc hθ₀.ne'
  induction n with
  | zero => exact hseq.1
  | succ k ih =>
      have hmem := (bestApproxKrasnoselskiiSeq_mem_averagedSetMap hθ₀ hseq k).2
      rw [bestApproxOp_eq_singleton_of_chebyshev (hchebU (x k) (hseq.2 k).1), mem_singleton_iff]
        at hmem
      rw [Function.iterate_succ_apply', ← ih, hmem]

/-- Weak convergence of best-approximation Krasnoselskii iterations on a closed convex subset
`C` of a Hilbert space `H` (without requiring boundedness of `C` or singleton values at fixed
points): if `T : C → CC(C)` is \*-$b$-enriched nonexpansive and `F(T)` is nonempty, then for any
`0 < θ < 1 / (b + 1)` every best-approximation Krasnoselskii sequence `(x, y)` converges weakly
to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_weak_starEnriched_of_nonempty {C : Set H} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {b : ℝ} {T : H → Set H} (hTcc : IsClosedConvexValuedOn C T)
    (hT : IsStarEnrichedNonexpansiveWithOn b C T) (hFne : (multivaluedFixedPtsOn C T).Nonempty)
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) :
    ∃ q ∈ multivaluedFixedPtsOn C T,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (toWeakSpace ℝ H q)) := by
  have : StrictConvexSpace ℝ H :=
    @strictConvexSpace_of_uniformConvexSpace H _ _ (uniformConvexSpace_of_hilbert H)
  obtain ⟨hμ₀, -⟩ := starEnriched_avg_param hT.1
  let μ : ℝ := 1 / (b + 1)
  let S : H → Set H := averagedSetMap μ T
  let PS : H → H := bestApproxSelector S
  have hchebS := isChebyshev_averagedSetMap_of_hilbert hTcc hμ₀.ne'
  obtain ⟨-, hPS_ne, hfejer, htend_PS, -⟩ :=
    bestApprox_krasnoselskii_fejer_and_residual hTcc hT hFne hθ₀ hθ₁ hseq
  have hC_wcl : IsClosed (toWeakSpace ℝ H '' C) := by
    have : LocallyConvexSpace ℝ H := NormedSpace.toLocallyConvexSpace' ℝ
    have heq : toWeakSpace ℝ H '' C = closure (toWeakSpace ℝ H '' C) := by
      rw [← hCconv.toWeakSpace_closure ℝ, hCcl.closure_eq]
    rw [heq]
    exact isClosed_closure
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p₀ : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (nhds (toWeakSpace ℝ H p₀)) →
      p₀ ∈ multivaluedFixedPtsOn C T := by
    intro φ hφ p₀ hp₀_wlim
    have hp₀C : p₀ ∈ C := by
      have hmem : toWeakSpace ℝ H p₀ ∈ toWeakSpace ℝ H '' C :=
        hC_wcl.mem_of_tendsto hp₀_wlim
          (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hseq.2 (φ k)).1)
      rcases hmem with ⟨z, hzC, hzp⟩
      exact (toWeakSpace ℝ H).injective hzp ▸ hzC
    refine ⟨hp₀C, ?_⟩
    rw [← mem_averagedSetMap_self_iff hμ₀.ne' T p₀,
      ← isFixedPt_bestApproxSelector_iff hchebS hp₀C]
    change PS p₀ = p₀
    by_contra hp₀_ne
    have hopial := liminf_norm_sub_lt_of_tendsto_toWeakSpace hp₀_wlim hp₀_ne
    have hle_ev : ∀ k : ℕ, ‖x (φ k) - PS p₀‖ ≤
        ‖x (φ k) - PS (x (φ k))‖ + ‖x (φ k) - p₀‖ := fun k ↦ by
      have htri : ‖x (φ k) - PS p₀‖ ≤
          ‖x (φ k) - PS (x (φ k))‖ + ‖PS (x (φ k)) - PS p₀‖ := by
        calc ‖x (φ k) - PS p₀‖
            = ‖(x (φ k) - PS (x (φ k))) + (PS (x (φ k)) - PS p₀)‖ := by
              congr 1; abel
          _ ≤ ‖x (φ k) - PS (x (φ k))‖ + ‖PS (x (φ k)) - PS p₀‖ := norm_add_le _ _
      exact htri.trans (add_le_add le_rfl (hPS_ne (hseq.2 (φ k)).1 hp₀C))
    have hbdd_range : IsBounded (range fun k ↦ x (φ k)) :=
      hp₀_wlim.isBounded_range_of_toWeakSpace
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd_range
    have herr_tend : Tendsto (fun k ↦ ‖x (φ k) - PS (x (φ k))‖) atTop (nhds 0) :=
      htend_PS.comp hφ.tendsto_atTop
    have hliminf_le : Filter.liminf (fun k ↦ ‖x (φ k) - PS p₀‖) atTop ≤
        Filter.liminf (fun k ↦ ‖x (φ k) - p₀‖) atTop := by
      have hbdd_PS : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖x (φ k) - PS p₀‖) :=
        isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg _⟩
      have hcobdd_p0 : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖x (φ k) - p₀‖) :=
        isCoboundedUnder_ge_of_le atTop (fun k ↦
          (norm_sub_le (x (φ k)) p₀).trans (add_le_add (hM _ (mem_range_self k)) le_rfl))
      have hbdd_p0 : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ‖x (φ k) - p₀‖) :=
        isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg _⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev_eps : ∀ᶠ k in atTop, ‖x (φ k) - PS (x (φ k))‖ < ε :=
        (tendsto_order.mp herr_tend).2 ε hε
      have hcobdd_add : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖x (φ k) - p₀‖ + ε) :=
        isCoboundedUnder_ge_of_le atTop (fun k ↦
          add_le_add_left
            ((norm_sub_le (x (φ k)) p₀).trans (add_le_add (hM _ (mem_range_self k)) le_rfl)) ε)
      have h1 : Filter.liminf (fun k ↦ ‖x (φ k) - PS p₀‖) atTop ≤
          Filter.liminf (fun k ↦ ‖x (φ k) - p₀‖ + ε) atTop :=
        Filter.liminf_le_liminf
          (hev_eps.mono fun k hk ↦ (hle_ev k).trans (by linarith)) hbdd_PS hcobdd_add
      have h2 : Filter.liminf (fun k ↦ ‖x (φ k) - p₀‖ + ε) atTop =
          Filter.liminf (fun k ↦ ‖x (φ k) - p₀‖) atTop + ε :=
        liminf_add_const atTop (fun k ↦ ‖x (φ k) - p₀‖) ε hcobdd_p0 hbdd_p0
      linarith
    linarith
  obtain ⟨q, ⟨hqF, hq_wlim⟩, _⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace hFne hcluster
  exact ⟨q, hqF, hq_wlim⟩

/-- Existential step-size form of weak convergence when `F(T)` is nonempty: there exists
`θ ∈ (0, 1)` such that for every `x₀ ∈ C`, a best-approximation Krasnoselskii iteration exists
and every such sequence converges weakly to a fixed point of `T`. -/
theorem exists_theta_fixedPt_tendsto_weak_starEnriched_of_nonempty {C : Set H} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {b : ℝ} {T : H → Set H} (hTcc : IsClosedConvexValuedOn C T)
    (hT : IsStarEnrichedNonexpansiveWithOn b C T) (hFne : (multivaluedFixedPtsOn C T).Nonempty) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃x₀ : H⦄, x₀ ∈ C →
      (∃ x y : ℕ → H, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) ∧
      ∀ ⦃x y : ℕ → H⦄, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y →
        ∃ q ∈ multivaluedFixedPtsOn C T,
          Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (toWeakSpace ℝ H q)) := by
  obtain ⟨hθ₀, hθ_lt, hθ₁⟩ := half_inv_avg_param hT.1
  refine ⟨1 / (2 * (b + 1)), ⟨hθ₀, hθ₁⟩, fun x₀ hx₀ ↦ ?_⟩
  exact ⟨exists_bestApproxKrasnoselskiiSeq hCconv hTcc hx₀ ⟨hθ₀.le, hθ₁.le⟩, fun x y hseq ↦
    exists_fixedPt_tendsto_weak_starEnriched_of_nonempty hCcl hCconv hTcc hT hFne hθ₀ hθ_lt hseq⟩

/-- Counterexample refuting the deduction `∃ p ∈ F(T), T p = {p} ⇒ F(T) = {p}` in the proof of
`\label{weak convergence1}`: on `C = [0, 1] ⊆ ℝ`, define `T(0) = {0}` and `T(x) = [0, 1]` for
`x ≠ 0`. Then `T : C → CC(C)` is \*-$0$-enriched nonexpansive, `0 ∈ F(T)` with `T(0) = {0}`, yet
`1 ∈ F(T)` so `F(T) ≠ {0}`. -/
theorem exists_counterexample_weak_convergence1_proof_singleton_claim :
    ∃ (C : Set ℝ) (T : ℝ → Set ℝ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ IsBounded C ∧
      IsClosedConvexValuedOn C T ∧ IsStarEnrichedNonexpansiveWithOn 0 C T ∧
      ∃ p ∈ multivaluedFixedPtsOn C T, T p = {p} ∧ multivaluedFixedPtsOn C T ≠ {p} := by
  classical
  let C : Set ℝ := Set.Icc (0 : ℝ) 1
  let T : ℝ → Set ℝ := fun x ↦ if x = 0 then {(0 : ℝ)} else Set.Icc (0 : ℝ) 1
  refine ⟨C, T, ⟨0, by norm_num [C]⟩, isClosed_Icc, convex_Icc 0 1, isCompact_Icc.isBounded,
    ?_, ?_, 0, ?_, ?_, ?_⟩
  · intro x _
    by_cases hx0 : x = 0
    · simp only [T, hx0, ↓reduceIte]
      exact ⟨fun z hz ↦ by simp only [mem_singleton_iff] at hz; subst hz; norm_num [C],
        ⟨0, rfl⟩, isClosed_singleton, convex_singleton 0⟩
    · simp only [T, hx0, ↓reduceIte]
      exact ⟨Subset.rfl, ⟨0, by norm_num⟩, isClosed_Icc, convex_Icc 0 1⟩
  · refine ⟨le_rfl, fun x hx y hy ux hux ↦ ?_⟩
    have hP : ∀ z ∈ C, bestApproxOp T z = {z} := fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0
        simp [T]
      · have hzT : z ∈ T z := by simp only [T, hz0, ↓reduceIte]; exact hz
        ext w
        simp only [mem_bestApproxOp_iff, Metric.infDist_zero_of_mem hzT, dist_eq_zero,
          mem_singleton_iff]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ by subst h; exact ⟨hzT, rfl⟩⟩
    rw [hP x hx, mem_singleton_iff] at hux
    subst hux
    refine ⟨y, ?_, ?_⟩
    · rw [hP y hy, mem_singleton_iff]
    · simp
  · refine ⟨by norm_num [C], ?_⟩
    simp [T]
  · simp [T]
  · intro heq
    have h1 : (1 : ℝ) ∈ multivaluedFixedPtsOn C T := by
      refine ⟨by norm_num [C], ?_⟩
      simp [T]
    rw [heq, mem_singleton_iff] at h1
    norm_num at h1

/-- Weak convergence of best-approximation Krasnoselskii iterations on closed, bounded, convex
subsets of a Hilbert space `H`: if `C` is closed, bounded, convex and `T : C → CC(C)` is
\*-$b$-enriched nonexpansive, then for any `0 < θ < 1 / (b + 1)` every best-approximation
Krasnoselskii sequence `(x, y)` converges weakly to a fixed point of `T`. -/
theorem exists_fixedPt_tendsto_weak_starEnriched {C : Set H} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) (hCbdd : IsBounded C) {b : ℝ} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) (hT : IsStarEnrichedNonexpansiveWithOn b C T)
    {x₀ : H} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / (b + 1))
    {x y : ℕ → H} (hseq : IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) :
    ∃ q ∈ multivaluedFixedPtsOn C T,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (toWeakSpace ℝ H q)) := by
  have hCne : C.Nonempty := ⟨x 0, (hseq.2 0).1⟩
  have hFne : (multivaluedFixedPtsOn C T).Nonempty :=
    exists_fixedPt_starEnriched_hilbert hCne hCcl hCconv hCbdd hTcc hT
  exact exists_fixedPt_tendsto_weak_starEnriched_of_nonempty hCcl hCconv hTcc hT hFne hθ₀ hθ₁ hseq

/-- Existential step-size form of weak convergence on bounded closed convex subsets of a Hilbert
space `H`: there exists `θ ∈ (0, 1)` such that for any `x₀ ∈ C`, a best-approximation
Krasnoselskii sequence exists and every such sequence converges weakly to a fixed point of `T`. -/
theorem exists_theta_fixedPt_tendsto_weak_starEnriched {C : Set H} (hCne : C.Nonempty)
    (hCcl : IsClosed C) (hCconv : Convex ℝ C) (hCbdd : IsBounded C) {b : ℝ} {T : H → Set H}
    (hTcc : IsClosedConvexValuedOn C T) (hT : IsStarEnrichedNonexpansiveWithOn b C T) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃x₀ : H⦄, x₀ ∈ C →
      (∃ x y : ℕ → H, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y) ∧
      ∀ ⦃x y : ℕ → H⦄, IsBestApproxKrasnoselskiiSeq C T x₀ θ x y →
        ∃ q ∈ multivaluedFixedPtsOn C T,
          Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (nhds (toWeakSpace ℝ H q)) := by
  have hFne : (multivaluedFixedPtsOn C T).Nonempty :=
    exists_fixedPt_starEnriched_hilbert hCne hCcl hCconv hCbdd hTcc hT
  obtain ⟨hθ₀, hθ_lt, hθ₁⟩ := half_inv_avg_param hT.1
  refine ⟨1 / (2 * (b + 1)), ⟨hθ₀, hθ₁⟩, fun x₀ hx₀ ↦ ?_⟩
  exact ⟨exists_bestApproxKrasnoselskiiSeq hCconv hTcc hx₀ ⟨hθ₀.le, hθ₁.le⟩, fun x y hseq ↦
    exists_fixedPt_tendsto_weak_starEnriched_of_nonempty hCcl hCconv hTcc hT hFne hθ₀ hθ_lt hseq⟩

end Theorems7To9

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section Witness

private def starWitnessClamp (u : ℝ) : ℝ := max (-1) (min 1 (-3 * u))

private lemma starWitnessClamp_cases (u : ℝ) :
    (u ≤ -1 / 3 ∧ starWitnessClamp u = 1) ∨
      (-1 / 3 ≤ u ∧ u ≤ 1 / 3 ∧ starWitnessClamp u = -3 * u) ∨
      (1 / 3 ≤ u ∧ starWitnessClamp u = -1) := by
  dsimp [starWitnessClamp]
  rcases le_total u (-1 / 3) with hu1 | hu1
  · left; exact ⟨hu1, by rw [min_eq_left (by linarith), max_eq_right (by norm_num)]⟩
  · rcases le_total u (1 / 3) with hu2 | hu2
    · right; left; exact ⟨hu1, hu2, by rw [min_eq_right (by linarith), max_eq_right (by linarith)]⟩
    · right; right; exact ⟨hu2, by rw [min_eq_right (by linarith), max_eq_left (by linarith)]⟩

private lemma add_starWitnessClamp_abs_sub_le (u v : ℝ) :
    |(u + starWitnessClamp u) - (v + starWitnessClamp v)| ≤ 2 * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (u + _) (v + _), abs_sub_comm u v]
    exact this v u (le_of_not_ge huv)
  rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_le]
  rcases starWitnessClamp_cases u with ⟨hu1, hgu⟩ | ⟨hu1, hu2, hgu⟩ | ⟨hu1, hgu⟩ <;>
    rcases starWitnessClamp_cases v with ⟨hv1, hgv⟩ | ⟨hv1, hv2, hgv⟩ | ⟨hv1, hgv⟩ <;>
    rw [hgu, hgv] <;>
    constructor <;> linarith

private lemma unitClamp_cases (u : ℝ) :
    (u ≤ 0 ∧ max 0 (min 1 u) = 0) ∨
      (0 ≤ u ∧ u ≤ 1 ∧ max 0 (min 1 u) = u) ∨
      (1 ≤ u ∧ max 0 (min 1 u) = 1) := by
  rcases le_total u 0 with hu0 | hu0
  · left; exact ⟨hu0, by rw [min_eq_right (by linarith), max_eq_left hu0]⟩
  · rcases le_total u 1 with hu1 | hu1
    · right; left; exact ⟨hu0, hu1, by rw [min_eq_right hu1, max_eq_right hu0]⟩
    · right; right; exact ⟨hu1, by rw [min_eq_left hu1, max_eq_right (by norm_num)]⟩

private lemma add_unitClamp_abs_sub_le (u v : ℝ) :
    |(u + max 0 (min 1 u)) - (v + max 0 (min 1 v))| ≤ 2 * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (u + _) (v + _), abs_sub_comm u v]
    exact this v u (le_of_not_ge huv)
  rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv), abs_le]
  rcases unitClamp_cases u with ⟨hu0, hgu⟩ | ⟨hu0, hu1, hgu⟩ | ⟨hu1, hgu⟩ <;>
    rcases unitClamp_cases v with ⟨hv0, hgv⟩ | ⟨hv0, hv1, hgv⟩ | ⟨hv1, hgv⟩ <;>
    rw [hgu, hgv] <;>
    constructor <;> linarith

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: on the closed ball
`C = Metric.closedBall 0 3`, the multivalued mapping
`T(x) = {(starWitnessClamp (x 0), t) | t ∈ [0, 1]}` maps `C → CC(C)` with non-singleton convex
values, is hemicompact and \*-$1$-enriched nonexpansive, is not \*-nonexpansive (`b = 0`), and
admits a fixed point `p ∈ F(T)` with `T p ≠ {p}`. -/
theorem exists_witness_starEnriched_not_starNonexpansive :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ IsBounded C ∧
      IsClosedConvexValuedOn C T ∧ IsStarEnrichedNonexpansiveWithOn 1 C T ∧
      IsMultivaluedHemicompactOn C T ∧ ¬ IsStarNonexpansiveOn C T ∧
      ∃ p ∈ multivaluedFixedPtsOn C T, T p ≠ {p} := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ {y | y 0 = starWitnessClamp (x 0) ∧ y 1 ∈ Set.Icc (0 : ℝ) 1}
  have hCball : C = {x : EuclideanSpace ℝ (Fin 2) | ∑ i : Fin 2, x i ^ 2 ≤ 3 ^ 2} :=
    EuclideanSpace.closedBall_zero_eq 3 (by norm_num)
  have hTcc : IsClosedConvexValuedOn C T := fun x _ ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [hCball, mem_ofPred, Fin.sum_univ_two]
      have hy0_bd : |y 0| ≤ 1 := by
        rw [hy.1]
        dsimp [starWitnessClamp]
        exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hy0_sq : y 0 ^ 2 ≤ 1 := by nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
      have hy1_sq : y 1 ^ 2 ≤ 1 := by nlinarith [hy.2.1, hy.2.2]
      linarith
    · refine ⟨!₂[starWitnessClamp (x 0), 0], ?_⟩
      simp [T]
    · have heq : T x = (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ⁻¹' {starWitnessClamp (x 0)} ∩
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ⁻¹' Set.Icc (0 : ℝ) 1 := by
        ext y; simp [T]
      rw [heq]
      exact (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨?_, convex_Icc (0 : ℝ) 1 hy₁.2 hy₂.2 ha hb hab⟩
      change a * y₁ 0 + b * y₂ 0 = starWitnessClamp (x 0)
      rw [hy₁.1, hy₂.1, ← add_mul, hab, one_mul]
  have hbest_eq : ∀ ⦃x⦄, x ∈ C → ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ bestApproxOp T x ↔
      u 0 = starWitnessClamp (x 0) ∧ u 1 = max 0 (min 1 (x 1)) := fun x hx u ↦ by
    set c : ℝ := max 0 (min 1 (x 1))
    let q : EuclideanSpace ℝ (Fin 2) := !₂[starWitnessClamp (x 0), c]
    have hqT : q ∈ T x := by
      refine ⟨rfl, ?_⟩
      dsimp [q, c]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hc_min : ∀ t ∈ Set.Icc (0 : ℝ) 1, (x 1 - c) ^ 2 ≤ (x 1 - t) ^ 2 := fun t ht ↦ by
      rcases unitClamp_cases (x 1) with ⟨hx1, hcx⟩ | ⟨hx0, hx1, hcx⟩ | ⟨hx1, hcx⟩
      · have hcx' : c = 0 := hcx
        rw [hcx']; nlinarith [ht.1]
      · have hcx' : c = x 1 := hcx
        rw [hcx']; simp [sq_nonneg]
      · have hcx' : c = 1 := hcx
        rw [hcx']; nlinarith [ht.2]
    have hdist_le : ∀ w ∈ T x, dist x q ≤ dist x w := fun w hw ↦ by
      rw [← sq_le_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
        EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : dist (x 0) (q 0) = dist (x 0) (w 0) := by
        simp [q, hw.1]
      have h0sq : dist (x 0) (q 0) ^ 2 = dist (x 0) (w 0) ^ 2 := by rw [h0]
      have h1 : dist (x 1) (q 1) ^ 2 ≤ dist (x 1) (w 1) ^ 2 := by
        simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq, sq_abs]
        exact hc_min (w 1) hw.2
      linarith
    have hq_best : q ∈ bestApproxOp T x := by
      rw [mem_bestApproxOp_iff]
      exact ⟨hqT, le_antisymm ((Metric.le_infDist ⟨q, hqT⟩).mpr hdist_le)
        (Metric.infDist_le_dist_of_mem hqT)⟩
    have hcheb : NormedSpace.IsChebyshev (T x) :=
      isChebyshev_closedConvexValuedOn_hilbert hTcc x hx
    constructor
    · intro hu
      have huq : u = q := (NormedSpace.isChebyshev_iff.mp hcheb x).unique
        (mem_bestApproxOp_iff.mp hu) (mem_bestApproxOp_iff.mp hq_best)
      subst huq
      exact ⟨rfl, rfl⟩
    · rintro ⟨hu0, hu1⟩
      have huq : u = q := by
        ext i
        fin_cases i <;> simp [q, hu0, hu1]
      rwa [huq]
  have hT1 : IsStarEnrichedNonexpansiveWithOn 1 C T := by
    refine ⟨by norm_num, fun x hx y hy ux hux ↦ ?_⟩
    rw [hbest_eq hx ux] at hux
    let uy : EuclideanSpace ℝ (Fin 2) := !₂[starWitnessClamp (y 0), max 0 (min 1 (y 1))]
    refine ⟨uy, (hbest_eq hy uy).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      ← dist_zero_right ((1 : ℝ) • (x - y) + (ux - uy)), ← dist_zero_right (x - y),
      EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.zero_apply]
    have h0 : |((1 : ℝ) • (x - y) + (ux - uy)) 0| ≤ 2 * |(x - y) 0| := by
      have heq : ((1 : ℝ) • (x - y) + (ux - uy)) 0 =
          (x 0 + starWitnessClamp (x 0)) - (y 0 + starWitnessClamp (y 0)) := by
        simp [uy, hux.1]; ring
      rw [heq]
      exact add_starWitnessClamp_abs_sub_le (x 0) (y 0)
    have h1 : |((1 : ℝ) • (x - y) + (ux - uy)) 1| ≤ 2 * |(x - y) 1| := by
      have heq : ((1 : ℝ) • (x - y) + (ux - uy)) 1 =
          (x 1 + max 0 (min 1 (x 1))) - (y 1 + max 0 (min 1 (y 1))) := by
        simp [uy, hux.2]; ring
      rw [heq]
      exact add_unitClamp_abs_sub_le (x 1) (y 1)
    have hs0 : dist (((1 : ℝ) • (x - y) + (ux - uy)) 0) 0 ^ 2 ≤ 4 * dist ((x - y) 0) 0 ^ 2 := by
      simp only [dist_zero_right, Real.norm_eq_abs]
      nlinarith [sq_abs (((1 : ℝ) • (x - y) + (ux - uy)) 0), sq_abs ((x - y) 0),
        abs_nonneg (((1 : ℝ) • (x - y) + (ux - uy)) 0)]
    have hs1 : dist (((1 : ℝ) • (x - y) + (ux - uy)) 1) 0 ^ 2 ≤ 4 * dist ((x - y) 1) 0 ^ 2 := by
      simp only [dist_zero_right, Real.norm_eq_abs]
      nlinarith [sq_abs (((1 : ℝ) • (x - y) + (ux - uy)) 1), sq_abs ((x - y) 1),
        abs_nonneg (((1 : ℝ) • (x - y) + (ux - uy)) 1)]
    rw [show ((1 : ℝ) + 1) ^ 2 = 4 by norm_num]
    linarith
  have hnot0 : ¬ IsStarNonexpansiveOn C T := by
    intro h0
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 3 : ℝ), 0]
    have hxC : x ∈ C := Metric.mem_closedBall_self (by norm_num)
    have hyC : y ∈ C := by
      rw [hCball, mem_ofPred, Fin.sum_univ_two]
      simp [y]
      norm_num
    have hx_best : (0 : EuclideanSpace ℝ (Fin 2)) ∈ bestApproxOp T x := by
      rw [hbest_eq hxC 0]
      norm_num [x, starWitnessClamp]
    obtain ⟨uy, huy, hle⟩ := h0 hxC hyC hx_best
    rw [hbest_eq hyC uy] at huy
    have huy0 : uy 0 = -1 := by
      rw [huy.1]
      norm_num [y, starWitnessClamp]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [← dist_zero_right ((0 : EuclideanSpace ℝ (Fin 2)) - uy),
      ← dist_zero_right (x - y), EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two] at hsq
    simp only [PiLp.zero_apply] at hsq
    have hlhs0 : dist (((0 : EuclideanSpace ℝ (Fin 2)) - uy) 0) 0 ^ 2 = 1 := by
      simp [huy0]
    have hrhs0 : dist ((x - y) 0) 0 ^ 2 = 1 / 9 := by
      simp [x, y]; norm_num
    have hrhs1 : dist ((x - y) 1) 0 ^ 2 = 0 := by
      simp [x, y]
    rw [hlhs0, hrhs0, hrhs1] at hsq
    nlinarith [sq_nonneg (dist (((0 : EuclideanSpace ℝ (Fin 2)) - uy) 1) 0)]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1 / 2]
  have hpC : p ∈ C := by
    rw [hCball, mem_ofPred, Fin.sum_univ_two]
    simp [p]
    norm_num
  have hpT : p ∈ T p := by
    refine ⟨?_, ?_⟩
    · norm_num [p, starWitnessClamp]
    · simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]
      norm_num
  have hpne : T p ≠ {p} := by
    intro heq
    let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
    have hq₀T : q₀ ∈ T p := by
      refine ⟨?_, by simp [q₀]⟩
      norm_num [q₀, p, starWitnessClamp]
    rw [heq, mem_singleton_iff] at hq₀T
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hq₀T
    norm_num [q₀, p] at h1
  exact ⟨C, T, ⟨0, Metric.mem_closedBall_self (by norm_num)⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 3, Metric.isBounded_closedBall, hTcc, hT1,
    isMultivaluedHemicompactOn_of_isCompact (isCompact_closedBall 0 3) T,
    hnot0, p, ⟨hpC, hpT⟩, hpne⟩

end Witness

end Papers.arxiv_2503_23309
