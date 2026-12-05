module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roblêdo Mak's Miranda Sette, "Summable Orbits
   and the Minimal Caristi Potential", arXiv:2512.18153 (v2),
   https://arxiv.org/abs/2512.18153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Orbit-Summability Fixed Point Criterion

This module formalizes the preliminaries and the main dynamical fixed point criterion of Sette,
*Summable Orbits and the Minimal Caristi Potential* (`arXiv:2512.18153v2`), Sections 2 and 3, under
standard Lean axioms.

For a self-map `f : M → M` on a metric space `M`, we define the `n`-th orbit gap function
`d_f^n(x) = d(f^[n] x, f^[n + 1] x)`, the finite partial displacement sums
`φ_f^N(x) = ∑_{n = 0}^N edist (f^[n] x) (f^[n + 1] x)`, and the extended nonnegative orbit
potential `φ_f(x) = ∑'_{n = 0}^∞ edist (f^[n] x) (f^[n + 1] x) ∈ ℝ≥0∞`. We prove the exact
one-step cocycle identity `φ_f(x) = edist x (f x) + φ_f(f x)` and show that lower semicontinuity
of all orbit gaps `d_f^n` implies lower semicontinuity of `φ_f` (both in `ℝ≥0∞` and after coercion
to `EReal`). On a complete metric space, whenever `φ_f` itself is lower semicontinuous, `f` admits
a fixed point if and only if some point has a summable forward orbit (`HasSummableOrbit f x`), in
which case that orbit converges to a fixed point of `f`. We formalize Example 3.1 showing that
lower semicontinuity of `φ_f` is strictly weaker than lower semicontinuity of every orbit gap
`d_f^n`, and complement the theory with witnesses on `ℝ` demonstrating discontinuous applicability
and sharpness of the lower semicontinuity hypothesis.

## Main declarations

* `Papers.arxiv_2512_18153.orbitGap`: the `n`-th orbit gap `x ↦ dist (f^[n] x) (f^[n + 1] x)`.
* `Papers.arxiv_2512_18153.orbitPartialSum`: partial orbit displacement sum over `0 ≤ n ≤ N` in
  `ℝ≥0∞`.
* `Papers.arxiv_2512_18153.orbitPotential`: total forward-orbit displacement series in `ℝ≥0∞`,
  with shift identity `orbitPotential_eq_edist_add_apply`, tail identity `orbitPotential_iterate`,
  and fixed-point characterization `orbitPotential_eq_zero_iff_isFixedPt`.
* `Papers.arxiv_2512_18153.lowerSemicontinuous_orbitPotential`,
  `Papers.arxiv_2512_18153.lowerSemicontinuous_coe_ereal_orbitPotential`: lower semicontinuity of
  the orbit potential in `ℝ≥0∞` and `EReal` from lower semicontinuity of all orbit gaps.
* `Papers.arxiv_2512_18153.isProper_iff_lt_top`,
  `Papers.arxiv_2512_18153.isProper_coe_ereal_orbitPotential_iff`: properness helpers bridging
  `orbitPotential` to `TauCeti.IsProper`.
* `Papers.arxiv_2512_18153.HasSummableOrbit`,
  `Papers.arxiv_2512_18153.exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top`,
  `Papers.arxiv_2512_18153.orbit_summability_fixed_point`,
  `Papers.arxiv_2512_18153.orbit_summability_fixed_point_lt_top`,
  `Papers.arxiv_2512_18153.orbit_summability_fixed_point_summable`: Definition 3.1 and Theorem
  3.1 (the Orbit-Summability Fixed Point Criterion under `LowerSemicontinuous (orbitPotential f)`).
* `Papers.arxiv_2512_18153.separatorSet`, `Papers.arxiv_2512_18153.separatorMap`,
  `Papers.arxiv_2512_18153.exists_separator_lsc_orbitPotential_not_lsc_orbitGap`: Example 3.1
  separating lower semicontinuity of `orbitPotential` from lower semicontinuity of `orbitGap`.
* `Papers.arxiv_2512_18153.discontinuousOrbitWitness`,
  `Papers.arxiv_2512_18153.nonLscOrbitWitness`: benchmark witnesses on `ℝ` for discontinuous
  applicability and sharpness of the lower semicontinuity hypothesis.

## Source correspondence

From `summable_orbits.tex` (`arXiv:2512.18153v2`, Sections 2–3):

* Section 2 preliminaries (lines 97–105): `orbitGap`, `orbitPotential`, `TauCeti.IsProper`.
* Lemma 2.1 (`\label{lem:cocycle}`, lines 107–125): `orbitPotential_eq_edist_add_apply`,
  `orbitPotential_iterate`.
* Lemma 2.2 (`\label{lem:lsc}`, lines 127–136): `lowerSemicontinuous_orbitPotential`,
  `lowerSemicontinuous_coe_ereal_orbitPotential`.
* Definition 3.1 (lines 146–151): `HasSummableOrbit`.
* Theorem 3.1 (`\label{thm:main}`, lines 153–175):
  `exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top`, `orbit_summability_fixed_point`,
  `orbit_summability_fixed_point_lt_top`, `orbit_summability_fixed_point_summable`.
* Example 3.1 (`\label{ex:separator}`, lines 186–210): `separatorSet`, `separatorMap`,
  `continuous_orbitPotential_separatorMap`, `not_lowerSemicontinuous_orbitGap_separatorMap`,
  `exists_separator_lsc_orbitPotential_not_lsc_orbitGap`.

## Formalization notes

None.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_18153

/-! ### Lower semicontinuity helper for nonnegative functions -/

private lemma lowerSemicontinuous_ofReal_comp_iff {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    LowerSemicontinuous (fun x ↦ ENNReal.ofReal (g x)) ↔ LowerSemicontinuous g := by
  constructor
  · intro hlsc x y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact Eventually.of_forall fun z ↦ hy0.trans_le (hg z)
    · have hy' : ENNReal.ofReal y < ENNReal.ofReal (g x) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy0).mpr hy
      exact (hlsc x (ENNReal.ofReal y) hy').mono fun z hz ↦
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy0).mp hz
  · intro hlsc
    exact ENNReal.continuous_ofReal.comp_lowerSemicontinuous hlsc fun _ _ h ↦
      ENNReal.ofReal_le_ofReal h

/-! ### Orbit gap, partial orbit displacement sums, and orbit potential -/

section OrbitPotential

variable {M : Type*} [MetricSpace M]

/-- The `n`-th orbit gap `x ↦ dist (f^[n] x) (f^[n + 1] x)` of a self-map `f : M → M`. -/
def orbitGap (f : M → M) (n : ℕ) (x : M) : ℝ :=
  dist (f^[n] x) (f^[n + 1] x)

/-- Function-level unfolding of `orbitGap`. -/
theorem orbitGap_def (f : M → M) (n : ℕ) :
    orbitGap f n = fun x ↦ dist (f^[n] x) (f^[n + 1] x) := by
  rfl

@[simp, grind =]
theorem orbitGap_apply (f : M → M) (n : ℕ) (x : M) :
    orbitGap f n x = dist (f^[n] x) (f^[n + 1] x) := by
  rfl

/-- The zeroth orbit gap equals the one-step displacement `dist x (f x)`. -/
theorem orbitGap_zero (f : M → M) (x : M) : orbitGap f 0 x = dist x (f x) := by
  simp

/-- Shifting the iterate index by one composes `orbitGap` with `f` on the right. -/
theorem orbitGap_succ (f : M → M) (n : ℕ) (x : M) :
    orbitGap f (n + 1) x = orbitGap f n (f x) := by
  simp only [orbitGap_apply, Function.iterate_succ_apply]

/-- Addition of iterate indices in `orbitGap` evaluates `orbitGap f m` at `f^[n] x`. -/
theorem orbitGap_add (f : M → M) (m n : ℕ) (x : M) :
    orbitGap f (m + n) x = orbitGap f m (f^[n] x) := by
  rw [orbitGap_apply, orbitGap_apply, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.add_right_comm]

/-- Every orbit gap is nonnegative. -/
theorem orbitGap_nonneg (f : M → M) (n : ℕ) (x : M) : 0 ≤ orbitGap f n x := by
  exact dist_nonneg

/-- Embedding `orbitGap f n x` into `ℝ≥0∞` recovers `edist (f^[n] x) (f^[n + 1] x)`. -/
theorem ofReal_orbitGap_eq_edist (f : M → M) (n : ℕ) (x : M) :
    ENNReal.ofReal (orbitGap f n x) = edist (f^[n] x) (f^[n + 1] x) := by
  exact (edist_dist (f^[n] x) (f^[n + 1] x)).symm

/-- Every orbit gap vanishes at a fixed point of `f`. -/
theorem orbitGap_eq_zero_of_isFixedPt {f : M → M} {n : ℕ} {p : M} (hp : IsFixedPt f p) :
    orbitGap f n p = 0 := by
  simp [(hp.iterate n).eq, (hp.iterate (n + 1)).eq]

/-- Lower semicontinuity of `x ↦ edist (f^[n] x) (f^[n + 1] x)` is equivalent to lower
semicontinuity of `orbitGap f n`. -/
theorem lowerSemicontinuous_edist_iterate_iff {f : M → M} {n : ℕ} :
    LowerSemicontinuous (fun x : M ↦ edist (f^[n] x) (f^[n + 1] x)) ↔
      LowerSemicontinuous (orbitGap f n) := by
  simp_rw [← ofReal_orbitGap_eq_edist]
  exact lowerSemicontinuous_ofReal_comp_iff (orbitGap_nonneg f n)

/-- Partial sum `∑_{n = 0}^N edist (f^[n] x) (f^[n + 1] x)` of forward-orbit displacements in
`ℝ≥0∞`. -/
noncomputable def orbitPartialSum (f : M → M) (N : ℕ) (x : M) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range (N + 1), edist (f^[n] x) (f^[n + 1] x)

/-- Function-level unfolding of `orbitPartialSum`. -/
theorem orbitPartialSum_def (f : M → M) (N : ℕ) :
    orbitPartialSum f N = fun x ↦ ∑ n ∈ Finset.range (N + 1), edist (f^[n] x) (f^[n + 1] x) := by
  rfl

@[simp, grind =]
theorem orbitPartialSum_apply (f : M → M) (N : ℕ) (x : M) :
    orbitPartialSum f N x = ∑ n ∈ Finset.range (N + 1), edist (f^[n] x) (f^[n + 1] x) := by
  rfl

/-- At `N = 0`, `orbitPartialSum` reduces to `edist x (f x)`. -/
theorem orbitPartialSum_zero (f : M → M) (x : M) :
    orbitPartialSum f 0 x = edist x (f x) := by
  simp

/-- Stepping `N` to `N + 1` appends the `(N + 1)`-th extended orbit gap. -/
theorem orbitPartialSum_succ (f : M → M) (N : ℕ) (x : M) :
    orbitPartialSum f (N + 1) x =
      orbitPartialSum f N x + edist (f^[N + 1] x) (f^[N + 2] x) := by
  simp only [orbitPartialSum_apply, Finset.sum_range_succ]

/-- Representation of `orbitPartialSum f N x` as `ENNReal.ofReal` of the real finite gap sum. -/
theorem orbitPartialSum_eq_ofReal_sum_orbitGap (f : M → M) (N : ℕ) (x : M) :
    orbitPartialSum f N x = ENNReal.ofReal (∑ n ∈ Finset.range (N + 1), orbitGap f n x) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ orbitGap_nonneg f n x)]
  simp_rw [orbitPartialSum_apply, ofReal_orbitGap_eq_edist]

/-- Every finite partial orbit sum in a metric space is strictly less than `⊤`. -/
theorem orbitPartialSum_lt_top (f : M → M) (N : ℕ) (x : M) :
    orbitPartialSum f N x < ⊤ := by
  rw [orbitPartialSum_eq_ofReal_sum_orbitGap]
  exact ENNReal.ofReal_lt_top

/-- Every finite partial orbit sum in a metric space is finite (`≠ ⊤`). -/
theorem orbitPartialSum_ne_top (f : M → M) (N : ℕ) (x : M) :
    orbitPartialSum f N x ≠ ⊤ :=
  (orbitPartialSum_lt_top f N x).ne

/-- `orbitPartialSum f N x` is monotone in the truncation horizon `N`. -/
theorem monotone_orbitPartialSum (f : M → M) (x : M) :
    Monotone (fun N : ℕ ↦ orbitPartialSum f N x) := by
  intro m n hmn
  simp only [orbitPartialSum_apply]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hmn 1))

/-- If every orbit gap `orbitGap f n` is lower semicontinuous, then each partial orbit sum
`orbitPartialSum f N` is lower semicontinuous. -/
theorem lowerSemicontinuous_orbitPartialSum {f : M → M}
    (hlsc : ∀ n : ℕ, LowerSemicontinuous (orbitGap f n)) (N : ℕ) :
    LowerSemicontinuous (orbitPartialSum f N) := by
  rw [orbitPartialSum_def]
  exact lowerSemicontinuous_sum fun n _ ↦ lowerSemicontinuous_edist_iterate_iff.mpr (hlsc n)

/-- The extended nonnegative orbit potential `φ_f(x) = ∑'_{n = 0}^∞ edist (f^[n] x) (f^[n + 1] x)`
measuring total displacement along the forward orbit of `x` under `f`. -/
noncomputable def orbitPotential (f : M → M) (x : M) : ℝ≥0∞ :=
  ∑' n : ℕ, edist (f^[n] x) (f^[n + 1] x)

/-- Function-level unfolding of `orbitPotential`. -/
theorem orbitPotential_def (f : M → M) :
    orbitPotential f = fun x ↦ ∑' n : ℕ, edist (f^[n] x) (f^[n + 1] x) := by
  rfl

@[simp, grind =]
theorem orbitPotential_apply (f : M → M) (x : M) :
    orbitPotential f x = ∑' n : ℕ, edist (f^[n] x) (f^[n + 1] x) := by
  rfl

/-- Every finite partial orbit sum is bounded above by `orbitPotential f x`. -/
theorem orbitPartialSum_le_orbitPotential (f : M → M) (N : ℕ) (x : M) :
    orbitPartialSum f N x ≤ orbitPotential f x := by
  simp only [orbitPartialSum_apply, orbitPotential_apply]
  exact CompleteLattice.summable.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ zero_le

/-- The partial sums `orbitPartialSum f N x` converge to `orbitPotential f x` as `N → ∞`. -/
theorem tendsto_orbitPartialSum_orbitPotential (f : M → M) (x : M) :
    Tendsto (fun N : ℕ ↦ orbitPartialSum f N x) atTop (𝓝 (orbitPotential f x)) := by
  simpa only [orbitPartialSum_apply, orbitPotential_apply, Function.comp_def] using
    (ENNReal.tendsto_nat_tsum fun n : ℕ ↦ edist (f^[n] x) (f^[n + 1] x)).comp
      (tendsto_add_atTop_nat 1)

/-- `orbitPotential f x` is the supremum of its partial sums `orbitPartialSum f N x`. -/
theorem orbitPotential_eq_iSup_orbitPartialSum (f : M → M) (x : M) :
    orbitPotential f x = ⨆ N : ℕ, orbitPartialSum f N x :=
  tendsto_nhds_unique (tendsto_orbitPartialSum_orbitPotential f x)
    (tendsto_atTop_iSup (monotone_orbitPartialSum f x))

/-- Representation of `orbitPotential f x` as the `ℝ≥0∞`-series of
`ENNReal.ofReal (orbitGap f n x)`. -/
theorem orbitPotential_eq_tsum_ofReal_orbitGap (f : M → M) (x : M) :
    orbitPotential f x = ∑' n : ℕ, ENNReal.ofReal (orbitGap f n x) := by
  simp_rw [orbitPotential_apply, ofReal_orbitGap_eq_edist]

/-- Finiteness of `orbitPotential f x` is equivalent to real summability of `n ↦ orbitGap f n x`. -/
theorem orbitPotential_lt_top_iff_summable_orbitGap {f : M → M} {x : M} :
    orbitPotential f x < ⊤ ↔ Summable (fun n : ℕ ↦ orbitGap f n x) := by
  constructor
  · intro hx
    have hsum : Summable (fun n : ℕ ↦ (edist (f^[n] x) (f^[n + 1] x)).toReal) :=
      ENNReal.summable_toReal hx.ne
    simpa only [← dist_edist, orbitGap_apply] using hsum
  · intro hsum
    rw [orbitPotential_eq_tsum_ofReal_orbitGap]
    exact hsum.tsum_ofReal_lt_top

/-- Finiteness of `orbitPotential f x` is equivalent to summability of the consecutive iterate
distances `n ↦ dist (f^[n] x) (f^[n + 1] x)`. -/
theorem orbitPotential_lt_top_iff_summable_dist {f : M → M} {x : M} :
    orbitPotential f x < ⊤ ↔ Summable (fun n : ℕ ↦ dist (f^[n] x) (f^[n + 1] x)) :=
  orbitPotential_lt_top_iff_summable_orbitGap

/-- Whenever `orbitPotential f x < ⊤`, the real series `∑' n, orbitGap f n x` equals
`(orbitPotential f x).toReal`. -/
theorem tsum_orbitGap_eq_toReal_orbitPotential {f : M → M} {x : M} (hx : orbitPotential f x < ⊤) :
    (∑' n : ℕ, orbitGap f n x) = (orbitPotential f x).toReal := by
  have hne : ∀ n : ℕ, edist (f^[n] x) (f^[n + 1] x) ≠ ⊤ := ne_top_of_tsum_ne_top hx.ne
  rw [orbitPotential_apply, ENNReal.tsum_toReal_eq hne]
  simp_rw [← dist_edist, orbitGap_apply]

/-- Evaluating `orbitPotential f` at the `n`-th iterate `f^[n] x` gives the tail series starting
at index `n`. -/
theorem orbitPotential_iterate (f : M → M) (n : ℕ) (x : M) :
    orbitPotential f (f^[n] x) = ∑' j : ℕ, edist (f^[j + n] x) (f^[j + n + 1] x) := by
  simp only [orbitPotential_apply]
  refine tsum_congr fun j ↦ ?_
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_right_comm]

/-- Exact one-step identity `φ_f(x) = edist x (f x) + φ_f(f x)` in `ℝ≥0∞`, valid unconditionally
whether `φ_f(x)` is finite or `⊤`. -/
theorem orbitPotential_eq_edist_add_apply (f : M → M) (x : M) :
    orbitPotential f x = edist x (f x) + orbitPotential f (f x) := by
  rw [orbitPotential_apply, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [Function.iterate_zero_apply, zero_add, Function.iterate_succ_apply,
    orbitPotential_apply]

/-- The one-step extended distance `edist x (f x)` never exceeds `orbitPotential f x`. -/
theorem edist_le_orbitPotential (f : M → M) (x : M) :
    edist x (f x) ≤ orbitPotential f x := by
  rw [orbitPotential_eq_edist_add_apply]
  exact le_self_add

/-- The orbit potential vanishes at every fixed point of `f`. -/
theorem orbitPotential_of_isFixedPt {f : M → M} {p : M} (hp : IsFixedPt f p) :
    orbitPotential f p = 0 := by
  simp_rw [orbitPotential_eq_tsum_ofReal_orbitGap, orbitGap_eq_zero_of_isFixedPt hp,
    ENNReal.ofReal_zero, tsum_zero]

/-- A point `p` has zero orbit potential if and only if `p` is a fixed point of `f`. -/
theorem orbitPotential_eq_zero_iff_isFixedPt {f : M → M} {p : M} :
    orbitPotential f p = 0 ↔ IsFixedPt f p := by
  refine ⟨fun h0 ↦ ?_, orbitPotential_of_isFixedPt⟩
  have hed : edist p (f p) = 0 := le_antisymm (h0 ▸ edist_le_orbitPotential f p) zero_le
  exact (edist_eq_zero.mp hed).symm

/-- If every orbit gap `orbitGap f n` is lower semicontinuous on `M`, then `orbitPotential f` is
lower semicontinuous on `M`. -/
theorem lowerSemicontinuous_orbitPotential {f : M → M}
    (hlsc : ∀ n : ℕ, LowerSemicontinuous (orbitGap f n)) :
    LowerSemicontinuous (orbitPotential f) := by
  rw [orbitPotential_def]
  exact lowerSemicontinuous_tsum fun n ↦ lowerSemicontinuous_edist_iterate_iff.mpr (hlsc n)

/-- If `orbitPotential f` is lower semicontinuous on `M`, then its coercion to `EReal` is lower
semicontinuous on `M`. -/
theorem lowerSemicontinuous_coe_ereal_orbitPotential_of_lsc {f : M → M}
    (hlsc : LowerSemicontinuous (orbitPotential f)) :
    LowerSemicontinuous (fun x : M ↦ (orbitPotential f x : EReal)) :=
  continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlsc EReal.coe_ennreal_strictMono.monotone

/-- If every orbit gap `orbitGap f n` is lower semicontinuous on `M`, then the `EReal`-valued
orbit potential `x ↦ (orbitPotential f x : EReal)` is lower semicontinuous on `M`. -/
theorem lowerSemicontinuous_coe_ereal_orbitPotential {f : M → M}
    (hlsc : ∀ n : ℕ, LowerSemicontinuous (orbitGap f n)) :
    LowerSemicontinuous (fun x : M ↦ (orbitPotential f x : EReal)) :=
  lowerSemicontinuous_coe_ereal_orbitPotential_of_lsc (lowerSemicontinuous_orbitPotential hlsc)

end OrbitPotential

/-! ### Proper extended-real functions via `TauCeti.IsProper` -/

section ProperHelpers

/-- Characterization of `TauCeti.IsProper` using strict inequality `φ x < ⊤`. -/
theorem isProper_iff_lt_top {M : Type*} {φ : M → EReal} :
    TauCeti.IsProper φ ↔ (∀ x : M, φ x ≠ ⊥) ∧ ∃ x : M, φ x < ⊤ := by
  rw [TauCeti.isProper_iff]
  simp only [lt_top_iff_ne_top]

/-- A proper `EReal`-valued function is strictly less than `⊤` at at least one point. -/
theorem isProper_exists_lt_top {M : Type*} {φ : M → EReal} (hφ : TauCeti.IsProper φ) :
    ∃ x : M, φ x < ⊤ :=
  (isProper_iff_lt_top.mp hφ).2

/-- The domain of a proper function is necessarily nonempty. -/
theorem isProper_nonempty {M : Type*} {φ : M → EReal} (hφ : TauCeti.IsProper φ) :
    Nonempty M := by
  obtain ⟨x, _⟩ := hφ.exists_ne_top
  exact ⟨x⟩

/-- If `x` has finite orbit potential under `f`, then the `EReal`-coerced orbit potential
`y ↦ (orbitPotential f y : EReal)` is proper. -/
theorem isProper_coe_ereal_orbitPotential_of_lt_top {M : Type*} [MetricSpace M] {f : M → M}
    {x : M} (hx : orbitPotential f x < ⊤) :
    TauCeti.IsProper (fun y : M ↦ (orbitPotential f y : EReal)) :=
  isProper_iff_lt_top.mpr
    ⟨fun y ↦ EReal.coe_ennreal_ne_bot (orbitPotential f y),
      ⟨x, EReal.coe_ennreal_top ▸ EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hx⟩⟩

/-- The `EReal`-coerced orbit potential is proper if and only if some orbit has finite potential. -/
theorem isProper_coe_ereal_orbitPotential_iff {M : Type*} [MetricSpace M] {f : M → M} :
    TauCeti.IsProper (fun x : M ↦ (orbitPotential f x : EReal)) ↔
      ∃ x : M, orbitPotential f x < ⊤ := by
  rw [isProper_iff_lt_top]
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨fun y ↦ EReal.coe_ennreal_ne_bot _, ⟨x, ?_⟩⟩⟩
  · obtain ⟨x, hx⟩ := h.2
    exact ⟨x, EReal.coe_ennreal_lt_coe_ennreal_iff.mp (EReal.coe_ennreal_top.symm ▸ hx)⟩
  · exact EReal.coe_ennreal_top ▸ EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hx

end ProperHelpers

/-! ### Summable orbits and the Orbit-Summability Fixed Point Criterion -/

section OrbitSummabilityTheorem

/-- A point `x : M` has a summable orbit under `f : M → M` if its total forward-orbit
displacement `orbitPotential f x` is finite. -/
def HasSummableOrbit {M : Type*} [MetricSpace M] (f : M → M) (x : M) : Prop :=
  orbitPotential f x < ⊤

/-- Function-level unfolding of `HasSummableOrbit`. -/
theorem hasSummableOrbit_def {M : Type*} [MetricSpace M] (f : M → M) :
    HasSummableOrbit f = fun x : M ↦ orbitPotential f x < ⊤ := by
  rfl

@[simp, grind =]
theorem hasSummableOrbit_iff {M : Type*} [MetricSpace M] {f : M → M} {x : M} :
    HasSummableOrbit f x ↔ orbitPotential f x < ⊤ := by
  rfl

/-- Having a summable orbit is equivalent to real summability of `n ↦ orbitGap f n x`. -/
theorem hasSummableOrbit_iff_summable_orbitGap {M : Type*} [MetricSpace M] {f : M → M} {x : M} :
    HasSummableOrbit f x ↔ Summable (fun n : ℕ ↦ orbitGap f n x) :=
  orbitPotential_lt_top_iff_summable_orbitGap

/-- Having a summable orbit is equivalent to real summability of consecutive iterate distances. -/
theorem hasSummableOrbit_iff_summable_dist {M : Type*} [MetricSpace M] {f : M → M} {x : M} :
    HasSummableOrbit f x ↔ Summable (fun n : ℕ ↦ dist (f^[n] x) (f^[n + 1] x)) :=
  orbitPotential_lt_top_iff_summable_dist

/-- Every fixed point of `f` has a summable orbit. -/
theorem hasSummableOrbit_of_isFixedPt {M : Type*} [MetricSpace M] {f : M → M} {p : M}
    (hp : IsFixedPt f p) : HasSummableOrbit f p := by
  rw [hasSummableOrbit_iff, orbitPotential_of_isFixedPt hp]
  exact ENNReal.zero_lt_top

/-- Whenever `orbitPotential f x < ⊤`, the forward orbit `n ↦ f^[n] x` is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_orbitPotential_lt_top {M : Type*} [MetricSpace M] {f : M → M} {x : M}
    (hx : orbitPotential f x < ⊤) :
    CauchySeq (fun n : ℕ ↦ f^[n] x) := by
  exact cauchySeq_of_edist_le_of_tsum_ne_top (fun n ↦ edist (f^[n] x) (f^[n + 1] x))
    (fun _ ↦ le_rfl) hx.ne

/-- Whenever `orbitPotential f x < ⊤`, the tail potentials `orbitPotential f (f^[n] x)` converge
to `0` as `n → ∞`. -/
theorem tendsto_orbitPotential_iterate_zero {M : Type*} [MetricSpace M] {f : M → M} {x : M}
    (hx : orbitPotential f x < ⊤) :
    Tendsto (fun n : ℕ ↦ orbitPotential f (f^[n] x)) atTop (𝓝 0) := by
  simp_rw [orbitPotential_iterate]
  exact ENNReal.tendsto_sum_nat_add (fun k ↦ edist (f^[k] x) (f^[k + 1] x)) hx.ne

/-- In a complete metric space, if `orbitPotential f` is lower semicontinuous and
`orbitPotential f x < ⊤`, then the forward orbit `n ↦ f^[n] x` converges to a fixed point of `f`. -/
theorem exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top {M : Type*} [MetricSpace M]
    [CompleteSpace M] {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f)) {x : M}
    (hx : orbitPotential f x < ⊤) :
    ∃ p : M, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 p) ∧ IsFixedPt f p := by
  obtain ⟨p, hp_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_iterate_of_orbitPotential_lt_top hx)
  refine ⟨p, hp_lim, ?_⟩
  have hp_zero : orbitPotential f p = 0 := by
    by_contra hne
    have hp_pos : 0 < orbitPotential f p := pos_iff_ne_zero.mpr hne
    obtain ⟨ε, hε0, hεp⟩ := exists_between hp_pos
    have hgt : ∀ᶠ n : ℕ in atTop, ε < orbitPotential f (f^[n] x) :=
      hp_lim.eventually (hlsc p ε hεp)
    have hlt : ∀ᶠ n : ℕ in atTop, orbitPotential f (f^[n] x) < ε :=
      (tendsto_orbitPotential_iterate_zero hx).eventually (gt_mem_nhds hε0)
    obtain ⟨n, hn_gt, hn_lt⟩ := (hgt.and hlt).exists
    exact (hn_gt.trans hn_lt).false
  exact orbitPotential_eq_zero_iff_isFixedPt.mp hp_zero

/-- Summable-gap formulation of forward-orbit convergence: if `orbitPotential f` is lower
semicontinuous and `n ↦ orbitGap f n x` is summable in a complete metric space, then `n ↦ f^[n] x`
converges to a fixed point of `f`. -/
theorem exists_tendsto_iterate_and_isFixedPt_of_summable_orbitGap {M : Type*} [MetricSpace M]
    [CompleteSpace M] {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f)) {x : M}
    (hx : Summable (fun n : ℕ ↦ orbitGap f n x)) :
    ∃ p : M, Tendsto (fun n : ℕ ↦ f^[n] x) atTop (𝓝 p) ∧ IsFixedPt f p :=
  exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top hlsc
    (orbitPotential_lt_top_iff_summable_orbitGap.mpr hx)

/-- Orbit-Summability Fixed Point Criterion: on a complete metric space, if `orbitPotential f` is
lower semicontinuous, then `f` has a fixed point if and only if some point has a summable orbit. -/
theorem orbit_summability_fixed_point {M : Type*} [MetricSpace M] [CompleteSpace M] {f : M → M}
    (hlsc : LowerSemicontinuous (orbitPotential f)) :
    (∃ p : M, IsFixedPt f p) ↔ ∃ x : M, HasSummableOrbit f x := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, hasSummableOrbit_of_isFixedPt hp⟩
  · rintro ⟨x, hx⟩
    obtain ⟨p, _, hp⟩ := exists_tendsto_iterate_and_isFixedPt_of_orbitPotential_lt_top hlsc hx
    exact ⟨p, hp⟩

/-- Extended-real potential form of the Orbit-Summability Fixed Point Criterion: on a complete
metric space, if `orbitPotential f` is lower semicontinuous, then `f` has a fixed point if and
only if there exists a point `x : M` with `orbitPotential f x < ⊤`. -/
theorem orbit_summability_fixed_point_lt_top {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f)) :
    (∃ p : M, IsFixedPt f p) ↔ ∃ x : M, orbitPotential f x < ⊤ :=
  orbit_summability_fixed_point hlsc

/-- Real-series form of the Orbit-Summability Fixed Point Criterion: on a complete metric space,
assuming `orbitPotential f` is lower semicontinuous, `f` has a fixed point if and only if some
forward orbit has summable consecutive displacements `n ↦ dist (f^[n] x) (f^[n + 1] x)`. -/
theorem orbit_summability_fixed_point_summable {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → M} (hlsc : LowerSemicontinuous (orbitPotential f)) :
    (∃ p : M, f p = p) ↔ ∃ x : M, Summable (fun n : ℕ ↦ dist (f^[n] x) (f^[n + 1] x)) := by
  simpa only [IsFixedPt, hasSummableOrbit_iff_summable_dist] using
    orbit_summability_fixed_point hlsc

/-- Sufficient-condition corollary of the Orbit-Summability Fixed Point Criterion assuming lower
semicontinuity of every individual orbit gap `orbitGap f n`. -/
theorem orbit_summability_fixed_point_of_lsc_orbitGap {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → M} (hlsc : ∀ n : ℕ, LowerSemicontinuous (orbitGap f n)) :
    (∃ p : M, IsFixedPt f p) ↔ ∃ x : M, HasSummableOrbit f x :=
  orbit_summability_fixed_point (lowerSemicontinuous_orbitPotential hlsc)

end OrbitSummabilityTheorem

/-! ### Separator example: `orbitPotential` lower semicontinuous while `orbitGap 0` is not -/

section SeparatorExample

/-- First sequence `n ↦ 1 / (n + 1)` forming the harmonic points of the separator space. -/
noncomputable def separatorSeqA (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- Function-level unfolding of `separatorSeqA`. -/
theorem separatorSeqA_def : separatorSeqA = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem separatorSeqA_apply (n : ℕ) : separatorSeqA n = 1 / ((n : ℝ) + 1) := by
  rfl

/-- Second sequence `n ↦ 1 / (n + 1) + 4⁻¹ ^ (n + 1)` forming the perturbed points of the
separator space. -/
noncomputable def separatorSeqB (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) + (4 : ℝ)⁻¹ ^ (n + 1)

/-- Function-level unfolding of `separatorSeqB`. -/
theorem separatorSeqB_def :
    separatorSeqB = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + (4 : ℝ)⁻¹ ^ (n + 1) := by
  rfl

@[simp, grind =]
theorem separatorSeqB_apply (n : ℕ) :
    separatorSeqB n = 1 / ((n : ℝ) + 1) + (4 : ℝ)⁻¹ ^ (n + 1) := by
  rfl

/-- Closed subset of `ℝ` consisting of `{0, 2}` together with the ranges of `separatorSeqA` and
`separatorSeqB`. -/
noncomputable def separatorSet : Set ℝ :=
  {0, 2} ∪ Set.range separatorSeqA ∪ Set.range separatorSeqB

/-- Set-level unfolding of `separatorSet`. -/
theorem separatorSet_def :
    separatorSet = ({0, 2} ∪ Set.range separatorSeqA ∪ Set.range separatorSeqB) := by
  rfl

private lemma separatorSeqA_pos (n : ℕ) : 0 < separatorSeqA n := by
  rw [separatorSeqA_apply]
  positivity

private lemma separatorSeqA_le_one (n : ℕ) : separatorSeqA n ≤ 1 := by
  rw [separatorSeqA_apply, div_le_one (by positivity)]
  linarith

private lemma separatorSeqA_strictAnti : StrictAnti separatorSeqA := by
  intro m n hmn
  rw [separatorSeqA_apply, separatorSeqA_apply]
  have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
  exact one_div_lt_one_div_of_lt (by positivity) hlt

private lemma separatorSeqA_injective : Function.Injective separatorSeqA :=
  separatorSeqA_strictAnti.injective

private lemma separatorSeqB_pos (n : ℕ) : 0 < separatorSeqB n := by
  rw [separatorSeqB_apply]
  positivity

private lemma separatorSeqB_lt_two (n : ℕ) : separatorSeqB n < 2 := by
  rw [separatorSeqB_apply]
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := separatorSeqA_le_one n
  have h2 : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (4 : ℝ)⁻¹ := by
    calc
      (4 : ℝ)⁻¹ ^ (n + 1) = (4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹ := by rw [pow_succ]
      _ ≤ 1 * (4 : ℝ)⁻¹ := by
        have hpow : (4 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      _ = (4 : ℝ)⁻¹ := one_mul _
  linarith

private lemma separatorSeqB_strictAnti : StrictAnti separatorSeqB := by
  intro m n hmn
  rw [separatorSeqB_apply, separatorSeqB_apply]
  have hA : 1 / ((n : ℝ) + 1) < 1 / ((m : ℝ) + 1) := separatorSeqA_strictAnti hmn
  have hpow : (4 : ℝ)⁻¹ ^ (n + 1) < (4 : ℝ)⁻¹ ^ (m + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.add_lt_add_right hmn 1)
  linarith

private lemma mul_succ_lt_four_pow_add_two : ∀ n : ℕ, (n + 1) * (n + 2) < 4 ^ (n + 2)
  | 0 => by norm_num
  | n + 1 => by
      have ih := mul_succ_lt_four_pow_add_two n
      have hstep : (n + 1 + 1) * (n + 1 + 2) ≤ 4 * ((n + 1) * (n + 2)) := by nlinarith
      have hpow : 4 ^ (n + 1 + 2) = 4 * 4 ^ (n + 2) := by ring
      linarith

private lemma separatorSeqB_succ_lt_separatorSeqA (n : ℕ) :
    separatorSeqB (n + 1) < separatorSeqA n := by
  rw [separatorSeqB_apply, separatorSeqA_apply]
  have hnat : (((n + 1) * (n + 2) : ℕ) : ℝ) < ((4 ^ (n + 2) : ℕ) : ℝ) := by
    exact_mod_cast mul_succ_lt_four_pow_add_two n
  have hcast : ((n : ℝ) + 1) * ((n : ℝ) + 2) < (4 : ℝ) ^ (n + 2) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hnat
  have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv : (4 : ℝ)⁻¹ ^ (n + 2) < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [inv_pow, one_div]
    exact inv_strictAnti₀ (mul_pos hpos1 hpos2) hcast
  have hdiff :
      1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    field_simp
    ring
  have hcast2 : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast2]
  linarith

/-- The harmonic sequence `separatorSeqA` and the perturbed sequence `separatorSeqB` have disjoint
ranges. -/
theorem separatorSeqA_ne_separatorSeqB (m n : ℕ) : separatorSeqA m ≠ separatorSeqB n := by
  intro heq
  rcases le_or_gt n m with hnm | hmn
  · have hle : separatorSeqA m ≤ separatorSeqA n := separatorSeqA_strictAnti.antitone hnm
    have hlt : separatorSeqA n < separatorSeqB n := by
      rw [separatorSeqA_apply, separatorSeqB_apply]
      have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 1) := by positivity
      linarith
    linarith
  · have hle : separatorSeqB n ≤ separatorSeqB (m + 1) :=
      separatorSeqB_strictAnti.antitone (Nat.succ_le_of_lt hmn)
    have hlt : separatorSeqB (m + 1) < separatorSeqA m := separatorSeqB_succ_lt_separatorSeqA m
    linarith

private lemma tendsto_separatorSeqA : Tendsto separatorSeqA atTop (𝓝 (0 : ℝ)) := by
  simpa only [separatorSeqA_def] using tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_separatorSeqB : Tendsto separatorSeqB atTop (𝓝 (0 : ℝ)) := by
  have hpow : Tendsto (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa only [separatorSeqB_def, separatorSeqA_apply, add_zero] using
    tendsto_separatorSeqA.add hpow

private lemma isClosed_insert_zero_range {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 (0 : ℝ))) :
    IsClosed (insert (0 : ℝ) (Set.range u)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
  have hxu : ∀ n : ℕ, u n ≠ x := fun n h ↦ hx (Or.inr ⟨n, h⟩)
  have hpos : 0 < |x| / 2 := half_pos (abs_pos.mpr hx0)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (|x| / 2) hpos
  let S : Finset ℝ := insert (|x| / 2) ((Finset.range N).image fun n ↦ dist x (u n))
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let r : ℝ := S.min' hS_ne
  have hr_pos : 0 < r := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hpos
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy'
      exact dist_pos.mpr (Ne.symm (hxu n))
  refine ⟨r, hr_pos, fun y hy hmem ↦ ?_⟩
  have hry : dist y x < r := Metric.mem_ball.mp hy
  have hr_half : r ≤ |x| / 2 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
  rcases hmem with rfl | ⟨n, rfl⟩
  · have hdist : dist (0 : ℝ) x = |x| := by rw [Real.dist_eq, zero_sub, abs_neg]
    linarith
  · rcases lt_or_ge n N with hn | hn
    · have hle : r ≤ dist x (u n) :=
        Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr hn)))
      rw [dist_comm] at hry
      linarith
    · have hu_small : dist (u n) 0 < |x| / 2 := hN n hn
      have htri : dist x 0 ≤ dist x (u n) + dist (u n) 0 := dist_triangle x (u n) 0
      have hx_dist : dist x 0 = |x| := by rw [Real.dist_eq, sub_zero]
      rw [dist_comm] at hry
      linarith

/-- `separatorSet` is closed in `ℝ`. -/
theorem isClosed_separatorSet : IsClosed separatorSet := by
  have hEq :
      separatorSet =
        ({2} : Set ℝ) ∪ insert 0 (Set.range separatorSeqA) ∪
          insert 0 (Set.range separatorSeqB) := by
    ext x
    simp only [separatorSet_def, mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rw [hEq]
  exact (isClosed_singleton.union (isClosed_insert_zero_range tendsto_separatorSeqA)).union
    (isClosed_insert_zero_range tendsto_separatorSeqB)

/-- `0` belongs to `separatorSet`. -/
theorem mem_separatorSet_zero : (0 : ℝ) ∈ separatorSet :=
  Or.inl (Or.inl (Or.inl rfl))

/-- `2` belongs to `separatorSet`. -/
theorem mem_separatorSet_two : (2 : ℝ) ∈ separatorSet :=
  Or.inl (Or.inl (Or.inr rfl))

/-- Every harmonic term `separatorSeqA n` belongs to `separatorSet`. -/
theorem mem_separatorSet_seqA (n : ℕ) : separatorSeqA n ∈ separatorSet :=
  Or.inl (Or.inr ⟨n, rfl⟩)

/-- Every perturbed term `separatorSeqB n` belongs to `separatorSet`. -/
theorem mem_separatorSet_seqB (n : ℕ) : separatorSeqB n ∈ separatorSet :=
  Or.inr ⟨n, rfl⟩

/-- Self-map on `separatorSet` sending `separatorSeqA n ↦ separatorSeqB n` and every other point
(`0`, `2`, `separatorSeqB n`) to `2`. -/
noncomputable def separatorMap (x : separatorSet) : separatorSet := by
  classical
  exact if h : ∃ n : ℕ, x.1 = separatorSeqA n then
    ⟨separatorSeqB h.choose, mem_separatorSet_seqB h.choose⟩
  else
    ⟨2, mem_separatorSet_two⟩

/-- Value of `separatorMap` at `2`. -/
theorem separatorMap_two :
    separatorMap ⟨2, mem_separatorSet_two⟩ = ⟨2, mem_separatorSet_two⟩ := by
  classical
  unfold separatorMap
  split_ifs with h
  · exfalso
    obtain ⟨n, hn⟩ := h
    linarith [separatorSeqA_le_one n]
  · rfl

/-- `2` is a fixed point of `separatorMap`. -/
theorem isFixedPt_separatorMap_two :
    IsFixedPt separatorMap ⟨2, mem_separatorSet_two⟩ :=
  separatorMap_two

/-- Value of `separatorMap` at `0`. -/
theorem separatorMap_zero :
    separatorMap ⟨0, mem_separatorSet_zero⟩ = ⟨2, mem_separatorSet_two⟩ := by
  classical
  unfold separatorMap
  split_ifs with h
  · exfalso
    obtain ⟨n, hn⟩ := h
    linarith [separatorSeqA_pos n]
  · rfl

/-- Value of `separatorMap` at `separatorSeqA n`. -/
theorem separatorMap_seqA (n : ℕ) :
    separatorMap ⟨separatorSeqA n, mem_separatorSet_seqA n⟩ =
      ⟨separatorSeqB n, mem_separatorSet_seqB n⟩ := by
  classical
  unfold separatorMap
  split_ifs with h
  · have hchoose : h.choose = n := separatorSeqA_injective h.choose_spec.symm
    exact Subtype.ext (congrArg separatorSeqB hchoose)
  · exfalso
    exact h ⟨n, rfl⟩

/-- Value of `separatorMap` at `separatorSeqB n`. -/
theorem separatorMap_seqB (n : ℕ) :
    separatorMap ⟨separatorSeqB n, mem_separatorSet_seqB n⟩ = ⟨2, mem_separatorSet_two⟩ := by
  classical
  unfold separatorMap
  split_ifs with h
  · exfalso
    obtain ⟨m, hm⟩ := h
    exact separatorSeqA_ne_separatorSeqB m n hm.symm
  · rfl

/-- Exact closed form of the orbit potential of `separatorMap`: for every `y ∈ separatorSet`,
`orbitPotential separatorMap y = ENNReal.ofReal (2 - y.1)`. -/
theorem orbitPotential_separatorMap_eq (y : separatorSet) :
    orbitPotential separatorMap y = ENNReal.ofReal (2 - y.1) := by
  rcases y with ⟨x, hx⟩
  rcases hx with ((rfl | rfl) | ⟨n, rfl⟩) | ⟨n, rfl⟩
  · rw [orbitPotential_eq_edist_add_apply, separatorMap_zero,
      orbitPotential_of_isFixedPt isFixedPt_separatorMap_two, add_zero, edist_dist]
    have hdist : dist (⟨0, mem_separatorSet_zero⟩ : separatorSet)
        ⟨2, mem_separatorSet_two⟩ = 2 := by
      change dist (0 : ℝ) 2 = 2
      rw [Real.dist_eq]
      norm_num
    rw [hdist]
    norm_num
  · rw [orbitPotential_of_isFixedPt isFixedPt_separatorMap_two]
    norm_num
  · have hB : orbitPotential separatorMap ⟨separatorSeqB n, mem_separatorSet_seqB n⟩ =
        ENNReal.ofReal (2 - separatorSeqB n) := by
      rw [orbitPotential_eq_edist_add_apply, separatorMap_seqB,
        orbitPotential_of_isFixedPt isFixedPt_separatorMap_two, add_zero, edist_dist]
      have hdist : dist (⟨separatorSeqB n, mem_separatorSet_seqB n⟩ : separatorSet)
          ⟨2, mem_separatorSet_two⟩ = 2 - separatorSeqB n := by
        change dist (separatorSeqB n) 2 = 2 - separatorSeqB n
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [separatorSeqB_lt_two n])]
      rw [hdist]
    rw [orbitPotential_eq_edist_add_apply, separatorMap_seqA, hB, edist_dist]
    have hdistAB : dist (⟨separatorSeqA n, mem_separatorSet_seqA n⟩ : separatorSet)
        ⟨separatorSeqB n, mem_separatorSet_seqB n⟩ = separatorSeqB n - separatorSeqA n := by
      change dist (separatorSeqA n) (separatorSeqB n) = separatorSeqB n - separatorSeqA n
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos]
      rw [separatorSeqB_apply, separatorSeqA_apply]
      have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 1) := by positivity
      linarith
    have hnonneg1 : 0 ≤ separatorSeqB n - separatorSeqA n := by
      rw [separatorSeqB_apply, separatorSeqA_apply]
      have hpos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ (n + 1) := by positivity
      linarith
    have hnonneg2 : 0 ≤ 2 - separatorSeqB n := by linarith [separatorSeqB_lt_two n]
    rw [hdistAB, ← ENNReal.ofReal_add hnonneg1 hnonneg2]
    ring_nf
  · rw [orbitPotential_eq_edist_add_apply, separatorMap_seqB,
      orbitPotential_of_isFixedPt isFixedPt_separatorMap_two, add_zero, edist_dist]
    have hdist : dist (⟨separatorSeqB n, mem_separatorSet_seqB n⟩ : separatorSet)
        ⟨2, mem_separatorSet_two⟩ = 2 - separatorSeqB n := by
      change dist (separatorSeqB n) 2 = 2 - separatorSeqB n
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [separatorSeqB_lt_two n])]
    rw [hdist]

/-- The orbit potential `orbitPotential separatorMap` is continuous on `separatorSet`. -/
theorem continuous_orbitPotential_separatorMap :
    Continuous (orbitPotential separatorMap) := by
  have hfun : orbitPotential separatorMap = fun y : separatorSet ↦ ENNReal.ofReal (2 - y.1) := by
    ext y
    exact orbitPotential_separatorMap_eq y
  rw [hfun]
  exact ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)

/-- The orbit potential `orbitPotential separatorMap` is lower semicontinuous on `separatorSet`. -/
theorem lowerSemicontinuous_orbitPotential_separatorMap :
    LowerSemicontinuous (orbitPotential separatorMap) :=
  continuous_orbitPotential_separatorMap.lowerSemicontinuous

/-- Every point of `separatorSet` has a summable orbit under `separatorMap`. -/
theorem hasSummableOrbit_separatorMap (y : separatorSet) :
    HasSummableOrbit separatorMap y := by
  rw [hasSummableOrbit_iff, orbitPotential_separatorMap_eq]
  exact ENNReal.ofReal_lt_top

/-- The zeroth orbit gap `orbitGap separatorMap 0` fails to be lower semicontinuous at `0`. -/
theorem not_lowerSemicontinuous_orbitGap_separatorMap :
    ¬ LowerSemicontinuous (orbitGap separatorMap 0) := by
  intro hlsc
  let z₀ : separatorSet := ⟨0, mem_separatorSet_zero⟩
  have h0 : (1 : ℝ) < orbitGap separatorMap 0 z₀ := by
    rw [orbitGap_zero, separatorMap_zero]
    change (1 : ℝ) < dist (0 : ℝ) 2
    rw [Real.dist_eq]
    norm_num
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hlsc z₀ 1 h0)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp tendsto_separatorSeqA r hr_pos
  have hdist_a : dist (⟨separatorSeqA n, mem_separatorSet_seqA n⟩ : separatorSet) z₀ < r := by
    change dist (separatorSeqA n) 0 < r
    exact hn n le_rfl
  have hgt : (1 : ℝ) < orbitGap separatorMap 0 ⟨separatorSeqA n, mem_separatorSet_seqA n⟩ :=
    hr_sub (Metric.mem_ball.mpr hdist_a)
  have hval :
      orbitGap separatorMap 0 ⟨separatorSeqA n, mem_separatorSet_seqA n⟩ = (4 : ℝ)⁻¹ ^ (n + 1) := by
    rw [orbitGap_zero, separatorMap_seqA]
    change dist (separatorSeqA n) (separatorSeqB n) = (4 : ℝ)⁻¹ ^ (n + 1)
    rw [separatorSeqA_apply, separatorSeqB_apply, Real.dist_eq]
    have hsub :
        1 / ((n : ℝ) + 1) - (1 / ((n : ℝ) + 1) + (4 : ℝ)⁻¹ ^ (n + 1)) =
          -((4 : ℝ)⁻¹ ^ (n + 1)) := by ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
  have hle : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (4 : ℝ)⁻¹ := by
    calc
      (4 : ℝ)⁻¹ ^ (n + 1) = (4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹ := by rw [pow_succ]
      _ ≤ 1 * (4 : ℝ)⁻¹ := by
        have hpow : (4 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      _ = (4 : ℝ)⁻¹ := one_mul _
  linarith

/-- Separation theorem: there exists a complete metric subspace `S ⊆ ℝ` and a self-map
`f : S → S` whose orbit potential `orbitPotential f` is lower semicontinuous (with every orbit
summable and a fixed point guaranteed by `orbit_summability_fixed_point`), even though
`orbitGap f 0` is not lower semicontinuous. -/
theorem exists_separator_lsc_orbitPotential_not_lsc_orbitGap :
    ∃ (S : Set ℝ) (f : S → S),
      CompleteSpace S ∧
        LowerSemicontinuous (orbitPotential f) ∧
        ¬ LowerSemicontinuous (orbitGap f 0) ∧
        (∀ x : S, HasSummableOrbit f x) ∧
        ∃ p : S, IsFixedPt f p :=
  have : CompleteSpace separatorSet := isClosed_separatorSet.completeSpace_coe
  ⟨separatorSet, separatorMap, inferInstance,
    lowerSemicontinuous_orbitPotential_separatorMap,
    not_lowerSemicontinuous_orbitGap_separatorMap,
    hasSummableOrbit_separatorMap,
    (orbit_summability_fixed_point lowerSemicontinuous_orbitPotential_separatorMap).mpr
      ⟨⟨0, mem_separatorSet_zero⟩, hasSummableOrbit_separatorMap ⟨0, mem_separatorSet_zero⟩⟩⟩

end SeparatorExample

/-! ### Discontinuous positive witness and lower-semicontinuity sharpness witness -/

section Witnesses

/-- Concrete discontinuous map `f : ℝ → ℝ` given by `f(1) = 1` and `f(x) = 0` for `x ≠ 1`,
exhibiting a genuinely discontinuous self-map whose orbit gaps are all lower semicontinuous and
whose orbits are all summable. -/
noncomputable def discontinuousOrbitWitness (x : ℝ) : ℝ :=
  if x = 1 then 1 else 0

/-- Function-level unfolding of `discontinuousOrbitWitness`. -/
theorem discontinuousOrbitWitness_def :
    discontinuousOrbitWitness = fun x : ℝ ↦ if x = 1 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem discontinuousOrbitWitness_apply (x : ℝ) :
    discontinuousOrbitWitness x = if x = 1 then 1 else 0 := by
  rfl

/-- `discontinuousOrbitWitness` is not continuous on `ℝ`. -/
theorem not_continuous_discontinuousOrbitWitness :
    ¬ Continuous discontinuousOrbitWitness := by
  intro hcont
  have hopen : IsOpen (discontinuousOrbitWitness ⁻¹' Ioi (1 / 2 : ℝ)) :=
    isOpen_Ioi.preimage hcont
  have hpre : discontinuousOrbitWitness ⁻¹' Ioi (1 / 2 : ℝ) = ({1} : Set ℝ) := by
    ext x
    by_cases hx : x = 1 <;> simp [hx]
    norm_num
  rw [hpre] at hopen
  have hnhds : ({1} : Set ℝ) ∈ 𝓝 (1 : ℝ) := hopen.mem_nhds rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : 1 + r / 2 ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |(1 + r / 2) - 1| = r / 2 := by
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have heq : 1 + r / 2 = 1 := hr_sub hmem
  linarith

private lemma isFixedPt_discontinuousOrbitWitness_apply (x : ℝ) :
    IsFixedPt discontinuousOrbitWitness (discontinuousOrbitWitness x) := by
  by_cases hx : x = 1 <;> simp [IsFixedPt, hx]

/-- Every orbit gap `orbitGap discontinuousOrbitWitness n` is lower semicontinuous on `ℝ`. -/
theorem lowerSemicontinuous_orbitGap_discontinuousOrbitWitness (n : ℕ) :
    LowerSemicontinuous (orbitGap discontinuousOrbitWitness n) := by
  cases n with
  | zero =>
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro y
      rcases lt_or_ge y 0 with hy | hy
      · have huniv : orbitGap discontinuousOrbitWitness 0 ⁻¹' Ioi y = univ :=
          eq_univ_of_forall fun x ↦ hy.trans_le (orbitGap_nonneg _ 0 x)
        rw [huniv]
        exact isOpen_univ
      · have hset :
            orbitGap discontinuousOrbitWitness 0 ⁻¹' Ioi y =
              ({1}ᶜ : Set ℝ) ∩ (fun x : ℝ ↦ |x|) ⁻¹' Ioi y := by
          ext x
          by_cases hx : x = 1
          · simp [hx, hy]
          · simp [hx]
        rw [hset]
        exact isClosed_singleton.isOpen_compl.inter (isOpen_Ioi.preimage continuous_abs)
  | succ m =>
      have hzero : orbitGap discontinuousOrbitWitness (m + 1) = fun _ : ℝ ↦ 0 := by
        ext x
        rw [orbitGap_succ]
        exact orbitGap_eq_zero_of_isFixedPt (isFixedPt_discontinuousOrbitWitness_apply x)
      rw [hzero]
      exact lowerSemicontinuous_const

/-- Every point `x : ℝ` has finite orbit potential under `discontinuousOrbitWitness`. -/
theorem orbitPotential_discontinuousOrbitWitness_lt_top (x : ℝ) :
    orbitPotential discontinuousOrbitWitness x < ⊤ := by
  rw [orbitPotential_eq_edist_add_apply,
    orbitPotential_of_isFixedPt (isFixedPt_discontinuousOrbitWitness_apply x), add_zero]
  exact edist_lt_top x (discontinuousOrbitWitness x)

/-- Existential witness that the Orbit-Summability Fixed Point Criterion applies to genuinely
discontinuous maps on `ℝ`. -/
theorem exists_discontinuous_orbitSummable_witness :
    ∃ f : ℝ → ℝ, ¬ Continuous f ∧ (∀ n : ℕ, LowerSemicontinuous (orbitGap f n)) ∧
      LowerSemicontinuous (orbitPotential f) ∧
      (∀ x : ℝ, orbitPotential f x < ⊤) ∧ ∃ p : ℝ, IsFixedPt f p :=
  ⟨discontinuousOrbitWitness, not_continuous_discontinuousOrbitWitness,
    lowerSemicontinuous_orbitGap_discontinuousOrbitWitness,
    lowerSemicontinuous_orbitPotential lowerSemicontinuous_orbitGap_discontinuousOrbitWitness,
    orbitPotential_discontinuousOrbitWitness_lt_top,
    (orbit_summability_fixed_point
      (lowerSemicontinuous_orbitPotential
        lowerSemicontinuous_orbitGap_discontinuousOrbitWitness)).mpr
      ⟨0, orbitPotential_discontinuousOrbitWitness_lt_top 0⟩⟩

/-- Sharpness witness `g : ℝ → ℝ` defined by `g(x) = x / 2` for `x > 0` and `g(x) = 1` for
`x ≤ 0`, which admits a summable orbit starting at `1` in the complete space `ℝ` yet has no fixed
point because neither `orbitGap g 0` nor `orbitPotential g` is lower semicontinuous at `0`. -/
noncomputable def nonLscOrbitWitness (x : ℝ) : ℝ :=
  if 0 < x then x / 2 else 1

/-- Function-level unfolding of `nonLscOrbitWitness`. -/
theorem nonLscOrbitWitness_def :
    nonLscOrbitWitness = fun x : ℝ ↦ if 0 < x then x / 2 else 1 := by
  rfl

@[simp, grind =]
theorem nonLscOrbitWitness_apply (x : ℝ) :
    nonLscOrbitWitness x = if 0 < x then x / 2 else 1 := by
  rfl

private lemma iterate_nonLscOrbitWitness_of_pos {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, nonLscOrbitWitness^[n] x = x * (1 / 2 : ℝ) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Function.iterate_succ_apply', iterate_nonLscOrbitWitness_of_pos hx n,
        nonLscOrbitWitness_apply]
      have hpos : (0 : ℝ) < x * (1 / 2 : ℝ) ^ n := by positivity
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hpos).elim]
      ring

private lemma orbitPotential_nonLscOrbitWitness_of_pos {x : ℝ} (hx : 0 < x) :
    orbitPotential nonLscOrbitWitness x = ENNReal.ofReal x := by
  have hgap : ∀ n : ℕ, orbitGap nonLscOrbitWitness n x = (1 / 2 : ℝ) ^ n * (x / 2) := fun n ↦ by
    rw [orbitGap_apply, iterate_nonLscOrbitWitness_of_pos hx n,
      iterate_nonLscOrbitWitness_of_pos hx (n + 1), Real.dist_eq]
    have hdiff : x * (1 / 2 : ℝ) ^ n - x * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n * (x / 2) := by
      ring
    rw [hdiff, abs_of_nonneg (by positivity)]
  have hsum : Summable (fun n : ℕ ↦ orbitGap nonLscOrbitWitness n x) := by
    simp_rw [hgap]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (x / 2)
  rw [orbitPotential_eq_tsum_ofReal_orbitGap,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ orbitGap_nonneg _ n x) hsum]
  congr 1
  simp_rw [hgap]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

/-- The orbit of `1` under `nonLscOrbitWitness` has finite total displacement. -/
theorem orbitPotential_nonLscOrbitWitness_one_lt_top :
    orbitPotential nonLscOrbitWitness 1 < ⊤ := by
  rw [orbitPotential_nonLscOrbitWitness_of_pos zero_lt_one]
  exact ENNReal.ofReal_lt_top

/-- `nonLscOrbitWitness` admits no fixed points in `ℝ`. -/
theorem not_isFixedPt_nonLscOrbitWitness (p : ℝ) :
    ¬ IsFixedPt nonLscOrbitWitness p := by
  rw [IsFixedPt, nonLscOrbitWitness_apply]
  split_ifs with hp <;> linarith

/-- The zeroth orbit gap `orbitGap nonLscOrbitWitness 0` is not lower semicontinuous on `ℝ`. -/
theorem not_lowerSemicontinuous_orbitGap_nonLscOrbitWitness :
    ¬ LowerSemicontinuous (orbitGap nonLscOrbitWitness 0) := by
  intro hlsc
  have h0 : (1 / 2 : ℝ) < orbitGap nonLscOrbitWitness 0 0 := by
    rw [orbitGap_zero, nonLscOrbitWitness_apply, Real.dist_eq]
    norm_num
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hlsc 0 (1 / 2) h0)
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_mem : δ ∈ Metric.ball (0 : ℝ) r := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
  have hgt : (1 / 2 : ℝ) < orbitGap nonLscOrbitWitness 0 δ := hr_sub hδ_mem
  have hval : orbitGap nonLscOrbitWitness 0 δ = δ / 2 := by
    rw [orbitGap_apply, Function.iterate_zero_apply, zero_add, Function.iterate_one,
      nonLscOrbitWitness_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot hδ_pos).elim, Real.dist_eq]
    have hsub : δ - δ / 2 = δ / 2 := by ring
    rw [hsub, abs_of_pos (half_pos hδ_pos)]
  linarith

/-- The orbit potential `orbitPotential nonLscOrbitWitness` is not lower semicontinuous on `ℝ`. -/
theorem not_lowerSemicontinuous_orbitPotential_nonLscOrbitWitness :
    ¬ LowerSemicontinuous (orbitPotential nonLscOrbitWitness) := by
  intro hlsc
  have hval0 : orbitPotential nonLscOrbitWitness 0 = 2 := by
    rw [orbitPotential_eq_edist_add_apply, nonLscOrbitWitness_apply,
      ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (0 : ℝ) h).elim,
      orbitPotential_nonLscOrbitWitness_of_pos zero_lt_one, edist_dist]
    have hdist : dist (0 : ℝ) 1 = 1 := by rw [Real.dist_eq]; norm_num
    rw [hdist, ENNReal.ofReal_one]
    norm_num
  have h0 : (1 : ℝ≥0∞) < orbitPotential nonLscOrbitWitness 0 := by
    rw [hval0]
    exact ENNReal.one_lt_two
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hlsc 0 1 h0)
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_mem : δ ∈ Metric.ball (0 : ℝ) r := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
  have hgt : (1 : ℝ≥0∞) < orbitPotential nonLscOrbitWitness δ := hr_sub hδ_mem
  rw [orbitPotential_nonLscOrbitWitness_of_pos hδ_pos] at hgt
  have hle : ENNReal.ofReal δ ≤ ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  rw [ENNReal.ofReal_one] at hle
  exact (hgt.trans_le hle).false

/-- Sharpness of the lower semicontinuity hypothesis in `orbit_summability_fixed_point`: on the
complete metric space `ℝ`, there exists a map with a summable forward orbit
(`orbitPotential g 1 < ⊤`) and no fixed point when `orbitPotential g` (and `orbitGap g 0`) fails
to be lower semicontinuous. -/
theorem exists_orbitSummable_without_fixedPt_of_not_lsc :
    ∃ g : ℝ → ℝ, (∃ x : ℝ, orbitPotential g x < ⊤) ∧
      ¬ LowerSemicontinuous (orbitPotential g) ∧
      ¬ LowerSemicontinuous (orbitGap g 0) ∧
      ∀ p : ℝ, ¬ IsFixedPt g p :=
  ⟨nonLscOrbitWitness, ⟨1, orbitPotential_nonLscOrbitWitness_one_lt_top⟩,
    not_lowerSemicontinuous_orbitPotential_nonLscOrbitWitness,
    not_lowerSemicontinuous_orbitGap_nonLscOrbitWitness,
    not_isFixedPt_nonLscOrbitWitness⟩

end Witnesses

end Papers.arxiv_2512_18153
