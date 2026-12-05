module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_11110.Basic

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypertriangle Domains, Face Slices, and Oriented Simplex Integrals

This module develops the geometry, measure theory, and iterated integral calculus of multi-parameter
hypertriangle domains `T(t)` and their coordinate projections `T_v(t)` on `Fin N → ℝ` under
standard Lean axioms. It establishes the dual corner vector, bounding hypercubes, face-slice
intersection identities, single-point hyperplane collapse at zero coordinate sum, and the unified
iterated hypertriangle integral together with its Fubini representation and continuous mixed partial
derivatives.

## Main declarations

* `Papers.arxiv_2511_11110.subProj` and `Papers.arxiv_2511_11110.subEmbed`: restriction to and
  coordinate splicing from a subset `v : Finset (Fin N)` of coordinates.
* `Papers.arxiv_2511_11110.coordSum` and `Papers.arxiv_2511_11110.dualCorner`: total coordinate
  sum `∑ i, x i` and dual corner `i ↦ - ∑ l ≠ i, t l`, with ordering and hyperplane degeneracy
  characterizations.
* `Papers.arxiv_2511_11110.hypertriangle`, `Papers.arxiv_2511_11110.hypertriangleSub`,
  `Papers.arxiv_2511_11110.boundingCube`, `Papers.arxiv_2511_11110.boundingSubCube`, and
  `Papers.arxiv_2511_11110.faceSlice`: full and lower-dimensional hypertriangle integration
  domains in both coordinate-sum regimes, their bounding hypercubes, sequential inequality
  characterizations, corner classifications, and face slices.
* `Papers.arxiv_2511_11110.hypertriangle_inter_faceSlice_empty` and
  `Papers.arxiv_2511_11110.volume_hypertriangle_inter_faceSlice_eq_zero`: exact set-theoretic
  and Lebesgue measure classification of hypertriangle intersections with boundary face slices.
* `Papers.arxiv_2511_11110.orientedSimplexIntegral`,
  `Papers.arxiv_2511_11110.setIntegral_hypertriangleSub_of_nonneg`,
  `Papers.arxiv_2511_11110.neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg`,
  `Papers.arxiv_2511_11110.hasContMixedPartialsOn_orientedSimplexIntegral`, and
  `Papers.arxiv_2511_11110.mixedPartial_orientedSimplexIntegral_self`: unified oriented iterated
  hypertriangle integral, Fubini identification with set integrals over `T_v(t)`, permutation
  invariance of coordinate peeling, and continuous mixed partial derivative recovery.

## Source correspondence

* Section 3.2 definitions and sequential domain representations (`versio6.tex`, lines 711–766 and
  919–941): `subProj`, `subEmbed`, `coordSum`, `dualCorner`, `hypertriangleNonneg`,
  `hypertriangleNeg`, `hypertriangle`, `hypertriangleSubNonneg`, `hypertriangleSubNeg`,
  `hypertriangleSub`, `boundingCube`, `boundingSubCube`, `faceSlice`,
  `mem_hypertriangleNonneg_iff_iterated`, `mem_hypertriangleSubNonneg_iff_iterated`,
  `mem_hypertriangleNeg_iff_iterated`, `mem_hypertriangleSubNeg_iff_iterated`.
* Example 3.5 and corner allocation analysis (`versio6.tex`, lines 739–744, 810–812, and 968):
  `exists_dualCorner_eq_iff_coordSum_eq_zero`, `dualCorner_eq_self_of_coordSum_eq_zero`,
  `tendsto_dualCorner_of_coordSum_zero`, `hypertriangle_eq_singleton_of_coordSum_eq_zero`,
  `coordSplice_dualCorner_mem_hypertriangle_of_card_eq_one`,
  `coordSplice_dualCorner_mem_sdiff_of_pos`, `coordSplice_dualCorner_mem_sdiff_of_neg`.
* Lemma 3.6 (`\label{lemma:intersection}`, `versio6.tex`, lines 768–800):
  `hypertriangle_inter_faceSlice_empty`,
  `hypertriangle_inter_faceSlice_eq_singleton_of_card_eq_one`,
  `hypertriangle_inter_faceSlice_eq_empty_of_pos`,
  `hypertriangle_inter_faceSlice_eq_empty_of_neg`,
  `volume_hypertriangle_inter_faceSlice_eq_zero`.
* Section 4 proof of Theorem 4.3, iterated hypertriangle integral and mixed partial derivatives
  (`versio6.tex`, lines 1178–1216): `orientedSimplexIntegral`,
  `setIntegral_hypertriangleSub_of_nonneg`,
  `neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg`,
  `orientedSimplexIntegral_eq_intervalIntegral_erase`,
  `hasContMixedPartialsOn_orientedSimplexIntegral`,
  `mixedPartial_orientedSimplexIntegral_subset`,
  `mixedPartial_orientedSimplexIntegral_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11110

/-! ### Subset coordinate projections, embeddings, coordinate sum, and dual corner -/

section SubCoordAndDualCorner

/-- Restriction `x_v` of an `N`-dimensional vector `x : Fin N → ℝ` to a coordinate subset
`v : Finset (Fin N)`. -/
def subProj {N : ℕ} (v : Finset (Fin N)) (x : Fin N → ℝ) : v → ℝ := fun j ↦ x j.1
theorem subProj_def {N : ℕ} (v : Finset (Fin N)) (x : Fin N → ℝ) :
    subProj v x = fun j ↦ x j.1 := by rfl
@[simp, grind =] theorem subProj_apply {N : ℕ} (v : Finset (Fin N)) (x : Fin N → ℝ) (j : v) :
    subProj v x j = x j.1 := by rfl

/-- Coordinate embedding `z_{-v} : u_v` placing `u : v → ℝ` on coordinates in `v` and keeping `z`
on coordinates outside `v`. -/
def subEmbed {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if hi : i ∈ v then u ⟨i, hi⟩ else z i
theorem subEmbed_def {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ) (z : Fin N → ℝ) :
    subEmbed v u z = fun i ↦ if hi : i ∈ v then u ⟨i, hi⟩ else z i := by rfl
@[grind =] theorem subEmbed_apply {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ) (z : Fin N → ℝ)
    (i : Fin N) : subEmbed v u z i = if hi : i ∈ v then u ⟨i, hi⟩ else z i := by rfl
@[simp, grind =] theorem subEmbed_apply_of_mem {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ)
    (z : Fin N → ℝ) {i : Fin N} (hi : i ∈ v) : subEmbed v u z i = u ⟨i, hi⟩ := by
  simp [subEmbed_apply, hi]
@[simp, grind =] theorem subEmbed_apply_of_notMem {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ)
    (z : Fin N → ℝ) {i : Fin N} (hi : i ∉ v) : subEmbed v u z i = z i := by
  simp [subEmbed_apply, hi]

@[simp, grind =] theorem subProj_subEmbed {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ)
    (z : Fin N → ℝ) : subProj v (subEmbed v u z) = u := by ext ⟨j, hj⟩; simp [hj]
@[simp, grind =] theorem subEmbed_subProj {N : ℕ} (v : Finset (Fin N)) (x z : Fin N → ℝ) :
    subEmbed v (subProj v x) z = coordSplice v x z := by ext i; by_cases hi : i ∈ v <;> simp [hi]
/-- Re-embedding the subset projection of `x` back into `x` yields `x`. -/
@[grind =] theorem subEmbed_subProj_self {N : ℕ} (v : Finset (Fin N)) (x : Fin N → ℝ) :
    subEmbed v (subProj v x) x = x := by simp
@[simp, grind =] theorem subEmbed_empty {N : ℕ} (u : (∅ : Finset (Fin N)) → ℝ) (z : Fin N → ℝ) :
    subEmbed ∅ u z = z := by ext i; simp
@[simp, grind =] theorem subProj_coordSplice_left {N : ℕ} (v : Finset (Fin N)) (x y : Fin N → ℝ) :
    subProj v (coordSplice v x y) = subProj v x := by ext ⟨j, hj⟩; simp [hj]

theorem subProj_coordSplice_of_disjoint {N : ℕ} {v w : Finset (Fin N)} (hvw : Disjoint v w)
    (x y : Fin N → ℝ) : subProj v (coordSplice w x y) = subProj v y := by
  ext ⟨j, hj⟩; simp [Finset.disjoint_left.mp hvw hj]

theorem subEmbed_congr_compl {N : ℕ} {v : Finset (Fin N)} (u : v → ℝ) {z₁ z₂ : Fin N → ℝ}
    (hz : ∀ i ∉ v, z₁ i = z₂ i) : subEmbed v u z₁ = subEmbed v u z₂ := by
  ext i; by_cases hi : i ∈ v <;> simp [hi, hz i]

@[simp, grind =] theorem subEmbed_coordSplice_right {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ)
    (x z : Fin N → ℝ) : subEmbed v u (coordSplice v x z) = subEmbed v u z :=
  subEmbed_congr_compl u fun i hi ↦ by simp [hi]

theorem subEmbed_injective {N : ℕ} (v : Finset (Fin N)) (z : Fin N → ℝ) :
    Function.Injective (fun u : v → ℝ ↦ subEmbed v u z) :=
  fun _ _ h ↦ by simpa using congrArg (subProj v) h

@[simp, grind =] theorem update_subEmbed_of_mem {N : ℕ} {v : Finset (Fin N)} (u : v → ℝ)
    (z : Fin N → ℝ) {i : Fin N} (hi : i ∈ v) (c : ℝ) :
    Function.update (subEmbed v u z) i c = subEmbed v (Function.update u ⟨i, hi⟩ c) z := by
  ext j; by_cases hji : j = i
  · subst hji; simp [hi]
  · by_cases hjv : j ∈ v
    · have hne : (⟨j, hjv⟩ : v) ≠ ⟨i, hi⟩ := fun h ↦ hji (congrArg Subtype.val h)
      simp [Function.update, hji, hjv, hne]
    · simp [Function.update, hji, hjv]

@[simp, grind =] theorem update_subEmbed_of_notMem {N : ℕ} {v : Finset (Fin N)} (u : v → ℝ)
    (z : Fin N → ℝ) {i : Fin N} (hi : i ∉ v) (c : ℝ) :
    Function.update (subEmbed v u z) i c = subEmbed v u (Function.update z i c) := by
  ext j; by_cases hji : j = i
  · subst hji; simp [hi]
  · by_cases hjv : j ∈ v <;> simp [Function.update, hji, hjv]

/-- Coordinate projection `subProj v` is continuous. -/
@[fun_prop] theorem continuous_subProj {N : ℕ} (v : Finset (Fin N)) : Continuous (subProj v) :=
  continuous_pi fun j ↦ continuous_apply j.1

/-- Coordinate embedding `subEmbed v` preserves continuity in both arguments. -/
@[fun_prop] theorem continuous_subEmbed {X : Type*} [TopologicalSpace X] {N : ℕ}
    (v : Finset (Fin N)) {u : X → v → ℝ} {z : X → Fin N → ℝ} (hu : Continuous u)
    (hz : Continuous z) : Continuous (fun x ↦ subEmbed v (u x) (z x)) := by
  rw [continuous_pi_iff]; intro i; by_cases hi : i ∈ v
  · have h : (fun x ↦ subEmbed v (u x) (z x) i) = fun x ↦ u x ⟨i, hi⟩ :=
      funext fun x ↦ subEmbed_apply_of_mem v (u x) (z x) hi
    rw [h]; exact (continuous_apply ⟨i, hi⟩).comp hu
  · have h : (fun x ↦ subEmbed v (u x) (z x) i) = fun x ↦ z x i :=
      funext fun x ↦ subEmbed_apply_of_notMem v (u x) (z x) hi
    rw [h]; exact (continuous_apply i).comp hz

theorem continuous_subEmbed_left {N : ℕ} (v : Finset (Fin N)) (z : Fin N → ℝ) :
    Continuous (fun u : v → ℝ ↦ subEmbed v u z) :=
  continuous_subEmbed v continuous_id continuous_const
theorem continuous_subEmbed_right {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ) :
    Continuous (fun z : Fin N → ℝ ↦ subEmbed v u z) :=
  continuous_subEmbed v continuous_const continuous_id

/-- Coordinate projection `subProj v` is measurable. -/
@[fun_prop] theorem measurable_subProj {N : ℕ} (v : Finset (Fin N)) : Measurable (subProj v) :=
  (continuous_subProj v).measurable

/-- Coordinate embedding `subEmbed v` preserves measurability in both arguments. -/
@[fun_prop] theorem measurable_subEmbed {X : Type*} [MeasurableSpace X] {N : ℕ}
    (v : Finset (Fin N)) {u : X → v → ℝ} {z : X → Fin N → ℝ} (hu : Measurable u)
    (hz : Measurable z) : Measurable (fun x ↦ subEmbed v (u x) (z x)) := by
  rw [measurable_pi_iff]; intro i; by_cases hi : i ∈ v
  · have h : (fun x ↦ subEmbed v (u x) (z x) i) = fun x ↦ u x ⟨i, hi⟩ :=
      funext fun x ↦ subEmbed_apply_of_mem v (u x) (z x) hi
    rw [h]; exact (measurable_pi_apply ⟨i, hi⟩).comp hu
  · have h : (fun x ↦ subEmbed v (u x) (z x) i) = fun x ↦ z x i :=
      funext fun x ↦ subEmbed_apply_of_notMem v (u x) (z x) hi
    rw [h]; exact (measurable_pi_apply i).comp hz

theorem measurable_subEmbed_left {N : ℕ} (v : Finset (Fin N)) (z : Fin N → ℝ) :
    Measurable (fun u : v → ℝ ↦ subEmbed v u z) :=
  measurable_subEmbed v measurable_id measurable_const
theorem measurable_subEmbed_right {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ) :
    Measurable (fun z : Fin N → ℝ ↦ subEmbed v u z) :=
  measurable_subEmbed v measurable_const measurable_id

/-- Sum `∑ i, x i` of all coordinates of `x : Fin N → ℝ`. -/
def coordSum {N : ℕ} (x : Fin N → ℝ) : ℝ := ∑ i : Fin N, x i
theorem coordSum_def {N : ℕ} (x : Fin N → ℝ) : coordSum x = ∑ i : Fin N, x i := by rfl
@[simp, grind =] theorem coordSum_zero {N : ℕ} : coordSum (0 : Fin N → ℝ) = 0 := by simp [coordSum]
theorem coordSum_add {N : ℕ} (x y : Fin N → ℝ) : coordSum (x + y) = coordSum x + coordSum y := by
  simp [coordSum, Finset.sum_add_distrib]
theorem coordSum_neg {N : ℕ} (x : Fin N → ℝ) : coordSum (-x) = -coordSum x := by
  simp [coordSum, Finset.sum_neg_distrib]
theorem coordSum_sub {N : ℕ} (x y : Fin N → ℝ) : coordSum (x - y) = coordSum x - coordSum y := by
  simp [coordSum, Finset.sum_sub_distrib]
@[fun_prop] theorem continuous_coordSum {N : ℕ} : Continuous (coordSum (N := N)) := by
  unfold coordSum; fun_prop
@[fun_prop] theorem measurable_coordSum {N : ℕ} : Measurable (coordSum (N := N)) :=
  continuous_coordSum.measurable

/-- Splitting `coordSum (subEmbed v u z)` into the sum over `v` and the complementary sum over
`vᶜ`. -/
theorem coordSum_subEmbed {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ) (z : Fin N → ℝ) :
    coordSum (subEmbed v u z) = (∑ j : v, u j) + ∑ l ∈ vᶜ, z l := by
  rw [coordSum, ← Finset.sum_add_sum_compl v]; congr 1
  · rw [← Finset.sum_coe_sort v]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [hj]
  · exact Finset.sum_congr rfl fun l hl ↦ by simp [Finset.mem_compl.mp hl]

/-- Dual corner vector `i ↦ - ∑_{l ≠ i} t_l` opposite to `t` across the hyperplane
`coordSum x = 0`. -/
def dualCorner {N : ℕ} (t : Fin N → ℝ) : Fin N → ℝ := fun i ↦ -∑ l ∈ Finset.univ.erase i, t l
theorem dualCorner_def {N : ℕ} (t : Fin N → ℝ) :
    dualCorner t = fun i ↦ -∑ l ∈ Finset.univ.erase i, t l := by rfl

@[simp, grind =] theorem dualCorner_apply {N : ℕ} (t : Fin N → ℝ) (i : Fin N) :
    dualCorner t i = -∑ l ∈ Finset.univ.erase i, t l := by rfl
@[simp] theorem dualCorner_neg {N : ℕ} (t : Fin N → ℝ) : dualCorner (-t) = -dualCorner t := by
  ext i; simp [dualCorner, Finset.sum_neg_distrib]

/-- Every coordinate of `dualCorner t` shifts `t i` by `-coordSum t`. -/
theorem dualCorner_apply_eq_sub_coordSum {N : ℕ} (t : Fin N → ℝ) (i : Fin N) :
    dualCorner t i = t i - coordSum t := by
  have hsum : coordSum t = t i + ∑ l ∈ Finset.univ.erase i, t l := by
    rw [coordSum, ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)]
  linarith [dualCorner_apply t i]

/-- Updating coordinate `i` of `t` to `c` yields coordinate sum `c - dualCorner t i`. -/
theorem coordSum_update_eq_sub_dualCorner {N : ℕ} (t : Fin N → ℝ) (i : Fin N) (c : ℝ) :
    coordSum (Function.update t i c) = c - dualCorner t i := by
  rw [coordSum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    dualCorner_apply]
  have herase : (∑ x ∈ Finset.univ.erase i, Function.update t i c x) =
      ∑ x ∈ Finset.univ.erase i, t x :=
    Finset.sum_congr rfl fun x hx ↦ by simp [Function.update, Finset.ne_of_mem_erase hx]
  linarith

/-- `dualCorner t i` does not depend on coordinate `i` of `t`. -/
@[grind =] theorem dualCorner_update_self {N : ℕ} (t : Fin N → ℝ) (i : Fin N) (c : ℝ) :
    dualCorner (Function.update t i c) i = dualCorner t i := by
  rw [dualCorner_apply, dualCorner_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun l hl ↦ by
    simp [Function.update, Finset.ne_of_mem_erase hl])

theorem dualCorner_le_of_coordSum_nonneg {N : ℕ} {t : Fin N → ℝ} (ht : 0 ≤ coordSum t)
    (i : Fin N) : dualCorner t i ≤ t i := by linarith [dualCorner_apply_eq_sub_coordSum t i]
theorem dualCorner_lt_of_coordSum_pos {N : ℕ} {t : Fin N → ℝ} (ht : 0 < coordSum t)
    (i : Fin N) : dualCorner t i < t i := by linarith [dualCorner_apply_eq_sub_coordSum t i]
theorem le_dualCorner_of_coordSum_nonpos {N : ℕ} {t : Fin N → ℝ} (ht : coordSum t ≤ 0)
    (i : Fin N) : t i ≤ dualCorner t i := by linarith [dualCorner_apply_eq_sub_coordSum t i]
theorem lt_dualCorner_of_coordSum_neg {N : ℕ} {t : Fin N → ℝ} (ht : coordSum t < 0)
    (i : Fin N) : t i < dualCorner t i := by linarith [dualCorner_apply_eq_sub_coordSum t i]

/-- In positive dimension, `dualCorner t ≤ t` componentwise if and only if `0 ≤ coordSum t`. -/
theorem dualCorner_le_iff {N : ℕ} [NeZero N] {t : Fin N → ℝ} :
    (∀ i, dualCorner t i ≤ t i) ↔ 0 ≤ coordSum t :=
  ⟨fun h ↦ by linarith [h 0, dualCorner_apply_eq_sub_coordSum t 0],
    dualCorner_le_of_coordSum_nonneg⟩

/-- In positive dimension, `t ≤ dualCorner t` componentwise if and only if `coordSum t ≤ 0`. -/
theorem le_dualCorner_iff {N : ℕ} [NeZero N] {t : Fin N → ℝ} :
    (∀ i, t i ≤ dualCorner t i) ↔ coordSum t ≤ 0 :=
  ⟨fun h ↦ by linarith [h 0, dualCorner_apply_eq_sub_coordSum t 0],
    le_dualCorner_of_coordSum_nonpos⟩

/-- Degeneracy characterization: in positive dimension, `dualCorner t` agrees with `t` in at least
one coordinate if and only if `coordSum t = 0`. -/
theorem exists_dualCorner_eq_iff_coordSum_eq_zero {N : ℕ} [NeZero N] {t : Fin N → ℝ} :
    (∃ i, dualCorner t i = t i) ↔ coordSum t = 0 :=
  ⟨fun ⟨i, hi⟩ ↦ by linarith [dualCorner_apply_eq_sub_coordSum t i],
    fun ht ↦ ⟨0, by linarith [dualCorner_apply_eq_sub_coordSum t 0]⟩⟩

/-- When `coordSum t = 0`, `dualCorner t` coincides with `t` in all coordinates. -/
theorem dualCorner_eq_self_of_coordSum_eq_zero {N : ℕ} {t : Fin N → ℝ} (ht : coordSum t = 0) :
    dualCorner t = t := by ext i; linarith [dualCorner_apply_eq_sub_coordSum t i]
@[simp] theorem dualCorner_eq_self_iff {N : ℕ} [NeZero N] {t : Fin N → ℝ} :
    dualCorner t = t ↔ coordSum t = 0 :=
  ⟨fun h ↦ exists_dualCorner_eq_iff_coordSum_eq_zero.mp ⟨0, congrFun h 0⟩,
    dualCorner_eq_self_of_coordSum_eq_zero⟩

/-- Splicing `dualCorner t` onto `w` and `t` onto `wᶜ` scales `coordSum t` by `1 - |w|`. -/
theorem coordSum_coordSplice_dualCorner {N : ℕ} (w : Finset (Fin N)) (t : Fin N → ℝ) :
    coordSum (coordSplice w (dualCorner t) t) = (1 - (w.card : ℝ)) * coordSum t := by
  have hterm : ∀ i : Fin N,
      coordSplice w (dualCorner t) t i = t i - if i ∈ w then coordSum t else 0 := fun i ↦ by
    by_cases hi : i ∈ w
    · simp only [coordSplice_of_mem _ _ hi, dualCorner_apply_eq_sub_coordSum, hi, ↓reduceIte]
    · simp only [coordSplice_of_notMem _ _ hi, hi, ↓reduceIte, sub_zero]
  rw [coordSum, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← coordSum,
    ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]; ring

/-- Continuity of the dual corner map `t ↦ dualCorner t`. -/
@[fun_prop] theorem continuous_dualCorner {N : ℕ} : Continuous (dualCorner (N := N)) := by
  rw [continuous_pi_iff]; intro i
  have h : (fun t : Fin N → ℝ ↦ dualCorner t i) = fun t ↦ t i - coordSum t :=
    funext fun t ↦ dualCorner_apply_eq_sub_coordSum t i
  rw [h]; exact (continuous_apply i).sub continuous_coordSum

/-- As `g a → t` with `coordSum t = 0`, the dual corner `dualCorner (g a)` converges to `t`. -/
theorem tendsto_dualCorner_of_coordSum_zero {α : Type*} {N : ℕ} {l : Filter α}
    {g : α → Fin N → ℝ} {t : Fin N → ℝ} (hg : Filter.Tendsto g l (nhds t))
    (ht : coordSum t = 0) : Filter.Tendsto (fun a ↦ dualCorner (g a)) l (nhds t) := by
  have h := (continuous_dualCorner.tendsto t).comp hg
  rwa [dualCorner_eq_self_of_coordSum_eq_zero ht] at h

/-- Whenever `coordSum (g a) → 0`, the difference `dualCorner (g a) - g a` converges to `0`. -/
theorem tendsto_dualCorner_sub_self_of_coordSum_zero {α : Type*} {N : ℕ} {l : Filter α}
    {g : α → Fin N → ℝ} (hsum : Filter.Tendsto (fun a ↦ coordSum (g a)) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ dualCorner (g a) - g a) l (nhds 0) := by
  rw [tendsto_pi_nhds]; intro i
  have h : (fun a ↦ (dualCorner (g a) - g a) i) = fun a ↦ -coordSum (g a) := by
    ext a; rw [Pi.sub_apply, dualCorner_apply_eq_sub_coordSum]; ring
  rw [h]; simpa using hsum.neg

end SubCoordAndDualCorner

/-! ### Hypertriangle domains, bounding hypercubes, sequential inequalities, and corners -/

section Hypertriangles

/-- Full hypertriangle domain `{x : Fin N → ℝ | (∀ l, x l ≤ t l) ∧ 0 ≤ coordSum x}` for the
nonnegative coordinate-sum regime `0 ≤ coordSum t`. -/
def hypertriangleNonneg {N : ℕ} (t : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | (∀ l, x l ≤ t l) ∧ 0 ≤ coordSum x}
theorem hypertriangleNonneg_def {N : ℕ} (t : Fin N → ℝ) :
    hypertriangleNonneg t = {x | (∀ l, x l ≤ t l) ∧ 0 ≤ coordSum x} := by rfl
@[simp, grind =] theorem mem_hypertriangleNonneg_iff {N : ℕ} {t x : Fin N → ℝ} :
    x ∈ hypertriangleNonneg t ↔ (∀ l, x l ≤ t l) ∧ 0 ≤ coordSum x := by rfl

/-- Full hypertriangle domain `{x : Fin N → ℝ | (∀ l, t l ≤ x l) ∧ coordSum x ≤ 0}` for the
negative coordinate-sum regime `coordSum t < 0`. -/
def hypertriangleNeg {N : ℕ} (t : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | (∀ l, t l ≤ x l) ∧ coordSum x ≤ 0}
theorem hypertriangleNeg_def {N : ℕ} (t : Fin N → ℝ) :
    hypertriangleNeg t = {x | (∀ l, t l ≤ x l) ∧ coordSum x ≤ 0} := by rfl
@[simp, grind =] theorem mem_hypertriangleNeg_iff {N : ℕ} {t x : Fin N → ℝ} :
    x ∈ hypertriangleNeg t ↔ (∀ l, t l ≤ x l) ∧ coordSum x ≤ 0 := by rfl
private theorem mem_hypertriangleNeg_iff_neg {N : ℕ} {t x : Fin N → ℝ} :
    x ∈ hypertriangleNeg t ↔ -x ∈ hypertriangleNonneg (-t) := by
  simp [mem_hypertriangleNeg_iff, mem_hypertriangleNonneg_iff, coordSum_neg]

/-- Unified hypertriangle domain `T(t)` branching on `0 ≤ coordSum t` versus `coordSum t < 0`. -/
noncomputable def hypertriangle {N : ℕ} (t : Fin N → ℝ) : Set (Fin N → ℝ) :=
  if 0 ≤ coordSum t then hypertriangleNonneg t else hypertriangleNeg t
theorem hypertriangle_def {N : ℕ} (t : Fin N → ℝ) :
    hypertriangle t = if 0 ≤ coordSum t then hypertriangleNonneg t else hypertriangleNeg t := by rfl
theorem hypertriangle_of_nonneg {N : ℕ} {t : Fin N → ℝ} (ht : 0 ≤ coordSum t) :
    hypertriangle t = hypertriangleNonneg t := by simp [hypertriangle, ht]
theorem hypertriangle_of_neg {N : ℕ} {t : Fin N → ℝ} (ht : coordSum t < 0) :
    hypertriangle t = hypertriangleNeg t := by simp [hypertriangle, not_le.mpr ht]

/-- Lower-dimensional hypertriangle domain `T_v(t)` on `v → ℝ` in the regime `0 ≤ coordSum t`. -/
def hypertriangleSubNonneg {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) : Set (v → ℝ) :=
  {u | (∀ j : v, u j ≤ t j.1) ∧ 0 ≤ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l}
theorem hypertriangleSubNonneg_def {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    hypertriangleSubNonneg v t =
      {u | (∀ j : v, u j ≤ t j.1) ∧ 0 ≤ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l} := by rfl
@[simp, grind =] theorem mem_hypertriangleSubNonneg_iff {N : ℕ} {v : Finset (Fin N)}
    {t : Fin N → ℝ} {u : v → ℝ} : u ∈ hypertriangleSubNonneg v t ↔
      (∀ j : v, u j ≤ t j.1) ∧ 0 ≤ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l := by rfl

/-- Lower-dimensional hypertriangle domain `T_v(t)` on `v → ℝ` in the regime `coordSum t < 0`. -/
def hypertriangleSubNeg {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) : Set (v → ℝ) :=
  {u | (∀ j : v, t j.1 ≤ u j) ∧ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l ≤ 0}
theorem hypertriangleSubNeg_def {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    hypertriangleSubNeg v t =
      {u | (∀ j : v, t j.1 ≤ u j) ∧ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l ≤ 0} := by rfl
@[simp, grind =] theorem mem_hypertriangleSubNeg_iff {N : ℕ} {v : Finset (Fin N)}
    {t : Fin N → ℝ} {u : v → ℝ} : u ∈ hypertriangleSubNeg v t ↔
      (∀ j : v, t j.1 ≤ u j) ∧ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l ≤ 0 := by rfl
private theorem mem_hypertriangleSubNeg_iff_neg {N : ℕ} {v : Finset (Fin N)} {t : Fin N → ℝ}
    {u : v → ℝ} : u ∈ hypertriangleSubNeg v t ↔ -u ∈ hypertriangleSubNonneg v (-t) := by
  simp only [mem_hypertriangleSubNeg_iff, mem_hypertriangleSubNonneg_iff, Pi.neg_apply,
    neg_le_neg_iff, Finset.sum_neg_distrib]
  exact and_congr Iff.rfl ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Unified lower-dimensional hypertriangle domain `T_v(t)` on `v → ℝ`. -/
noncomputable def hypertriangleSub {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) : Set (v → ℝ) :=
  if 0 ≤ coordSum t then hypertriangleSubNonneg v t else hypertriangleSubNeg v t
theorem hypertriangleSub_def {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    hypertriangleSub v t =
      if 0 ≤ coordSum t then hypertriangleSubNonneg v t else hypertriangleSubNeg v t := by rfl
theorem hypertriangleSub_of_nonneg {N : ℕ} (v : Finset (Fin N)) {t : Fin N → ℝ}
    (ht : 0 ≤ coordSum t) : hypertriangleSub v t = hypertriangleSubNonneg v t := by
  simp [hypertriangleSub, ht]
theorem hypertriangleSub_of_neg {N : ℕ} (v : Finset (Fin N)) {t : Fin N → ℝ}
    (ht : coordSum t < 0) : hypertriangleSub v t = hypertriangleSubNeg v t := by
  simp [hypertriangleSub, not_le.mpr ht]

/-- Bounding hypercube `R(t)` of `hypertriangle t`, equal to `[dualCorner t, t]` when
`0 ≤ coordSum t` and `[t, dualCorner t]` when `coordSum t < 0`. -/
noncomputable def boundingCube {N : ℕ} (t : Fin N → ℝ) : Set (Fin N → ℝ) :=
  if 0 ≤ coordSum t then hyperrect (dualCorner t) t else hyperrect t (dualCorner t)
theorem boundingCube_def {N : ℕ} (t : Fin N → ℝ) :
    boundingCube t =
      if 0 ≤ coordSum t then hyperrect (dualCorner t) t else hyperrect t (dualCorner t) := by rfl
theorem boundingCube_of_nonneg {N : ℕ} {t : Fin N → ℝ} (ht : 0 ≤ coordSum t) :
    boundingCube t = hyperrect (dualCorner t) t := by simp [boundingCube, ht]
theorem boundingCube_of_neg {N : ℕ} {t : Fin N → ℝ} (ht : coordSum t < 0) :
    boundingCube t = hyperrect t (dualCorner t) := by simp [boundingCube, not_le.mpr ht]

/-- Lower-dimensional bounding hypercube `R_v(t)` on `v → ℝ` containing `hypertriangleSub v t`. -/
noncomputable def boundingSubCube {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) : Set (v → ℝ) :=
  if 0 ≤ coordSum t then Set.Icc (subProj v (dualCorner t)) (subProj v t)
  else Set.Icc (subProj v t) (subProj v (dualCorner t))
theorem boundingSubCube_def {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    boundingSubCube v t =
      if 0 ≤ coordSum t then Set.Icc (subProj v (dualCorner t)) (subProj v t)
      else Set.Icc (subProj v t) (subProj v (dualCorner t)) := by rfl
theorem boundingSubCube_of_nonneg {N : ℕ} (v : Finset (Fin N)) {t : Fin N → ℝ}
    (ht : 0 ≤ coordSum t) :
    boundingSubCube v t = Set.Icc (subProj v (dualCorner t)) (subProj v t) := by
  simp [boundingSubCube, ht]
theorem boundingSubCube_of_neg {N : ℕ} (v : Finset (Fin N)) {t : Fin N → ℝ}
    (ht : coordSum t < 0) :
    boundingSubCube v t = Set.Icc (subProj v t) (subProj v (dualCorner t)) := by
  simp [boundingSubCube, not_le.mpr ht]

/-- Boundary face slice `{x | x_v ∈ R_v(t), x_w = dualCorner t_w, x_{(v ∪ w)ᶜ} = t_{(v ∪ w)ᶜ}}`
associated with coordinate subsets `v` and `w`. -/
def faceSlice {N : ℕ} (v w : Finset (Fin N)) (t : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | subProj v x ∈ boundingSubCube v t ∧ (∀ i ∈ w, x i = dualCorner t i) ∧
    (∀ i ∈ (v ∪ w)ᶜ, x i = t i)}
theorem faceSlice_def {N : ℕ} (v w : Finset (Fin N)) (t : Fin N → ℝ) :
    faceSlice v w t =
      {x | subProj v x ∈ boundingSubCube v t ∧ (∀ i ∈ w, x i = dualCorner t i) ∧
        (∀ i ∈ (v ∪ w)ᶜ, x i = t i)} := by rfl
@[simp, grind =] theorem mem_faceSlice_iff {N : ℕ} {v w : Finset (Fin N)} {t x : Fin N → ℝ} :
    x ∈ faceSlice v w t ↔
      subProj v x ∈ boundingSubCube v t ∧ (∀ i ∈ w, x i = dualCorner t i) ∧
        (∀ i ∈ (v ∪ w)ᶜ, x i = t i) := by rfl

private theorem subEmbed_mem_hypertriangleNonneg_iff {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ)
    (t : Fin N → ℝ) : subEmbed v u t ∈ hypertriangleNonneg t ↔ u ∈ hypertriangleSubNonneg v t := by
  simp only [mem_hypertriangleNonneg_iff, mem_hypertriangleSubNonneg_iff, coordSum_subEmbed]
  refine and_congr ⟨fun h j ↦ by simpa [j.2] using h j.1, fun h l ↦ ?_⟩ Iff.rfl
  by_cases hl : l ∈ v
  · simpa [hl] using h ⟨l, hl⟩
  · simp [hl]

private theorem subEmbed_mem_hypertriangleNeg_iff {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ)
    (t : Fin N → ℝ) : subEmbed v u t ∈ hypertriangleNeg t ↔ u ∈ hypertriangleSubNeg v t := by
  rw [mem_hypertriangleNeg_iff_neg, mem_hypertriangleSubNeg_iff_neg,
    ← subEmbed_mem_hypertriangleNonneg_iff]
  have hneg : -subEmbed v u t = subEmbed v (-u) (-t) := by ext i; by_cases hi : i ∈ v <;> simp [hi]
  rw [hneg]

/-- Embedding `u : v → ℝ` with complementary coordinates fixed to `t` belongs to `hypertriangle t`
if and only if `u ∈ hypertriangleSub v t`. -/
@[simp, grind =] theorem subEmbed_mem_hypertriangle_iff {N : ℕ} (v : Finset (Fin N)) (u : v → ℝ)
    (t : Fin N → ℝ) : subEmbed v u t ∈ hypertriangle t ↔ u ∈ hypertriangleSub v t := by
  by_cases ht : 0 ≤ coordSum t
  · rw [hypertriangle_of_nonneg ht, hypertriangleSub_of_nonneg v ht]
    exact subEmbed_mem_hypertriangleNonneg_iff v u t
  · have ht_neg := not_le.mp ht
    rw [hypertriangle_of_neg ht_neg, hypertriangleSub_of_neg v ht_neg]
    exact subEmbed_mem_hypertriangleNeg_iff v u t

@[simp, grind =] theorem subProj_univ_mem_hypertriangleSub_iff {N : ℕ} (t x : Fin N → ℝ) :
    subProj Finset.univ x ∈ hypertriangleSub Finset.univ t ↔ x ∈ hypertriangle t := by
  rw [← subEmbed_mem_hypertriangle_iff]; simp

/-- `hypertriangleNonneg t` is contained in `[dualCorner t, t]`. -/
theorem hypertriangleNonneg_subset_hyperrect {N : ℕ} (t : Fin N → ℝ) :
    hypertriangleNonneg t ⊆ hyperrect (dualCorner t) t := by
  intro x ⟨hle, hsum⟩; rw [mem_hyperrect_iff]; intro i
  have hxsum : coordSum x = x i + ∑ l ∈ Finset.univ.erase i, x l := by
    rw [coordSum, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
  have herase_le := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ.erase i) ↦ hle l
  exact ⟨by linarith [dualCorner_apply t i], hle i⟩

/-- `hypertriangleNeg t` is contained in `[t, dualCorner t]`. -/
theorem hypertriangleNeg_subset_hyperrect {N : ℕ} (t : Fin N → ℝ) :
    hypertriangleNeg t ⊆ hyperrect t (dualCorner t) := by
  intro x hx
  have hrect := mem_hyperrect_iff.mp
    (hypertriangleNonneg_subset_hyperrect (-t) (mem_hypertriangleNeg_iff_neg.mp hx))
  rw [mem_hyperrect_iff]; intro i
  have hi := hrect i; simp only [dualCorner_neg, Pi.neg_apply] at hi
  exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

/-- The hypertriangle `hypertriangle t` is always contained in `boundingCube t`. -/
theorem hypertriangle_subset_boundingCube {N : ℕ} (t : Fin N → ℝ) :
    hypertriangle t ⊆ boundingCube t := by
  by_cases ht : 0 ≤ coordSum t
  · simpa [hypertriangle, boundingCube, ht] using hypertriangleNonneg_subset_hyperrect t
  · simpa [hypertriangle, boundingCube, ht] using hypertriangleNeg_subset_hyperrect t

/-- `hypertriangleSubNonneg v t` is contained in `[subProj v (dualCorner t), subProj v t]`. -/
theorem hypertriangleSubNonneg_subset_Icc {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    hypertriangleSubNonneg v t ⊆ Set.Icc (subProj v (dualCorner t)) (subProj v t) := by
  intro u hu
  have hx := mem_hyperrect_iff.mp
    (hypertriangleNonneg_subset_hyperrect t ((subEmbed_mem_hypertriangleNonneg_iff v u t).mpr hu))
  exact ⟨fun j ↦ by simpa [j.2] using (hx j.1).1, hu.1⟩

/-- `hypertriangleSubNeg v t` is contained in `[subProj v t, subProj v (dualCorner t)]`. -/
theorem hypertriangleSubNeg_subset_Icc {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    hypertriangleSubNeg v t ⊆ Set.Icc (subProj v t) (subProj v (dualCorner t)) := by
  intro u hu
  have hx := mem_hyperrect_iff.mp
    (hypertriangleNeg_subset_hyperrect t ((subEmbed_mem_hypertriangleNeg_iff v u t).mpr hu))
  exact ⟨hu.1, fun j ↦ by simpa [j.2] using (hx j.1).2⟩

/-- The lower-dimensional hypertriangle `hypertriangleSub v t` is always contained in
`boundingSubCube v t`. -/
theorem hypertriangleSub_subset_boundingSubCube {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    hypertriangleSub v t ⊆ boundingSubCube v t := by
  by_cases ht : 0 ≤ coordSum t
  · simpa [hypertriangleSub, boundingSubCube, ht] using hypertriangleSubNonneg_subset_Icc v t
  · simpa [hypertriangleSub, boundingSubCube, ht] using hypertriangleSubNeg_subset_Icc v t

theorem isClosed_hypertriangleNonneg {N : ℕ} (t : Fin N → ℝ) :
    IsClosed (hypertriangleNonneg t) := by
  have heq : hypertriangleNonneg t = Set.Iic t ∩ {x : Fin N → ℝ | 0 ≤ coordSum x} := by
    ext x; simp [hypertriangleNonneg, Pi.le_def]
  exact heq ▸ isClosed_Iic.inter (isClosed_le continuous_const continuous_coordSum)
theorem isClosed_hypertriangleNeg {N : ℕ} (t : Fin N → ℝ) : IsClosed (hypertriangleNeg t) := by
  have heq : hypertriangleNeg t = Neg.neg ⁻¹' hypertriangleNonneg (-t) :=
    Set.ext fun _ ↦ mem_hypertriangleNeg_iff_neg
  exact heq ▸ (isClosed_hypertriangleNonneg (-t)).preimage continuous_neg
theorem isClosed_hypertriangle {N : ℕ} (t : Fin N → ℝ) : IsClosed (hypertriangle t) := by
  by_cases ht : 0 ≤ coordSum t <;> simp only [hypertriangle, ht, ↓reduceIte]
  · exact isClosed_hypertriangleNonneg t
  · exact isClosed_hypertriangleNeg t
theorem isClosed_boundingCube {N : ℕ} (t : Fin N → ℝ) : IsClosed (boundingCube t) := by
  by_cases ht : 0 ≤ coordSum t
  · rw [boundingCube_of_nonneg ht, hyperrect_def]; exact isClosed_Icc
  · rw [boundingCube_of_neg (not_le.mp ht), hyperrect_def]; exact isClosed_Icc
theorem isCompact_boundingCube {N : ℕ} (t : Fin N → ℝ) : IsCompact (boundingCube t) := by
  by_cases ht : 0 ≤ coordSum t <;> simp [boundingCube, ht, isCompact_hyperrect]
theorem isCompact_hypertriangle {N : ℕ} (t : Fin N → ℝ) : IsCompact (hypertriangle t) :=
  (isCompact_boundingCube t).of_isClosed_subset (isClosed_hypertriangle t)
    (hypertriangle_subset_boundingCube t)
theorem measurableSet_hypertriangle {N : ℕ} (t : Fin N → ℝ) : MeasurableSet (hypertriangle t) :=
  (isClosed_hypertriangle t).measurableSet
theorem measurableSet_boundingCube {N : ℕ} (t : Fin N → ℝ) : MeasurableSet (boundingCube t) :=
  (isClosed_boundingCube t).measurableSet

theorem isClosed_hypertriangleSubNonneg {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    IsClosed (hypertriangleSubNonneg v t) := by
  have heq : hypertriangleSubNonneg v t =
      Set.Iic (subProj v t) ∩ {u : v → ℝ | 0 ≤ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l} := by
    ext u; simp [hypertriangleSubNonneg, Pi.le_def]
  have hcont : Continuous (fun u : v → ℝ ↦ (∑ j : v, u j) + ∑ l ∈ vᶜ, t l) := by fun_prop
  exact heq ▸ isClosed_Iic.inter (isClosed_le continuous_const hcont)
theorem isClosed_hypertriangleSubNeg {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    IsClosed (hypertriangleSubNeg v t) := by
  have heq : hypertriangleSubNeg v t = Neg.neg ⁻¹' hypertriangleSubNonneg v (-t) :=
    Set.ext fun _ ↦ mem_hypertriangleSubNeg_iff_neg
  exact heq ▸ (isClosed_hypertriangleSubNonneg v (-t)).preimage continuous_neg
theorem isClosed_hypertriangleSub {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    IsClosed (hypertriangleSub v t) := by
  by_cases ht : 0 ≤ coordSum t <;> simp only [hypertriangleSub, ht, ↓reduceIte]
  · exact isClosed_hypertriangleSubNonneg v t
  · exact isClosed_hypertriangleSubNeg v t
theorem isClosed_boundingSubCube {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    IsClosed (boundingSubCube v t) := by
  by_cases ht : 0 ≤ coordSum t <;> simp [boundingSubCube, ht, isClosed_Icc]

/-- The bounding subcube `boundingSubCube v t` is compact in `v → ℝ`. -/
theorem isCompact_boundingSubCube {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    IsCompact (boundingSubCube v t) := by
  by_cases ht : 0 ≤ coordSum t <;> simp [boundingSubCube, ht, isCompact_Icc]
/-- The lower-dimensional hypertriangle `hypertriangleSub v t` is compact in `v → ℝ`. -/
theorem isCompact_hypertriangleSub {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    IsCompact (hypertriangleSub v t) :=
  (isCompact_boundingSubCube v t).of_isClosed_subset (isClosed_hypertriangleSub v t)
    (hypertriangleSub_subset_boundingSubCube v t)
/-- The bounding subcube `boundingSubCube v t` is Borel measurable in `v → ℝ`. -/
theorem measurableSet_boundingSubCube {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    MeasurableSet (boundingSubCube v t) := (isClosed_boundingSubCube v t).measurableSet
/-- The lower-dimensional hypertriangle `hypertriangleSub v t` is Borel measurable in `v → ℝ`. -/
theorem measurableSet_hypertriangleSub {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    MeasurableSet (hypertriangleSub v t) := (isClosed_hypertriangleSub v t).measurableSet

/-- Base vertex `t` always belongs to `hypertriangle t`. -/
theorem self_mem_hypertriangle {N : ℕ} (t : Fin N → ℝ) : t ∈ hypertriangle t := by
  by_cases ht : 0 ≤ coordSum t
  · simp [hypertriangle, ht]
  · simp [hypertriangle, ht, (not_le.mp ht).le]
theorem subProj_self_mem_hypertriangleSub {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    subProj v t ∈ hypertriangleSub v t := by
  rw [← subEmbed_mem_hypertriangle_iff, subEmbed_subProj_self]; exact self_mem_hypertriangle t

private theorem volume_subsingleton_eq_zero {N : ℕ} {v : Finset (Fin N)} (hv : v.Nonempty)
    {S : Set (v → ℝ)} (hS : S.Subsingleton) : MeasureTheory.volume S = 0 := by
  rcases hS.eq_empty_or_singleton with rfl | ⟨u₀, rfl⟩
  · simp
  · obtain ⟨i₀, hi₀⟩ := hv
    rw [← Set.Icc_self u₀, Real.volume_Icc_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀⟩ : v)) (by simp)

/-- When `coordSum t = 0`, `boundingCube t` collapses to the singleton `{t}`. -/
theorem boundingCube_eq_singleton_of_coordSum_eq_zero {N : ℕ} {t : Fin N → ℝ}
    (ht : coordSum t = 0) : boundingCube t = {t} := by
  rw [boundingCube_of_nonneg ht.ge, dualCorner_eq_self_of_coordSum_eq_zero ht, hyperrect_def,
    Set.Icc_self]

/-- When `coordSum t = 0`, `hypertriangle t` collapses to the singleton `{t}`. -/
theorem hypertriangle_eq_singleton_of_coordSum_eq_zero {N : ℕ} {t : Fin N → ℝ}
    (ht : coordSum t = 0) : hypertriangle t = {t} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (self_mem_hypertriangle t))
  exact boundingCube_eq_singleton_of_coordSum_eq_zero ht ▸ hypertriangle_subset_boundingCube t

/-- When `coordSum t = 0`, `boundingSubCube v t` collapses to `{subProj v t}`. -/
theorem boundingSubCube_eq_singleton_of_coordSum_eq_zero {N : ℕ} (v : Finset (Fin N))
    {t : Fin N → ℝ} (ht : coordSum t = 0) : boundingSubCube v t = {subProj v t} := by
  rw [boundingSubCube_of_nonneg v ht.ge, dualCorner_eq_self_of_coordSum_eq_zero ht, Set.Icc_self]

/-- When `coordSum t = 0`, `hypertriangleSub v t` collapses to `{subProj v t}`. -/
theorem hypertriangleSub_eq_singleton_of_coordSum_eq_zero {N : ℕ} (v : Finset (Fin N))
    {t : Fin N → ℝ} (ht : coordSum t = 0) : hypertriangleSub v t = {subProj v t} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr (subProj_self_mem_hypertriangleSub v t))
  exact boundingSubCube_eq_singleton_of_coordSum_eq_zero v ht ▸
    hypertriangleSub_subset_boundingSubCube v t

/-- When `v` is nonempty and `coordSum t = 0`, `hypertriangleSub v t` has `|v|`-dimensional
Lebesgue measure zero. -/
theorem volume_hypertriangleSub_eq_zero_of_coordSum_eq_zero {N : ℕ} {v : Finset (Fin N)}
    (hv : v.Nonempty) {t : Fin N → ℝ} (ht : coordSum t = 0) :
    MeasureTheory.volume (hypertriangleSub v t) = 0 := by
  rw [hypertriangleSub_eq_singleton_of_coordSum_eq_zero v ht]
  exact volume_subsingleton_eq_zero hv Set.subsingleton_singleton

/-- When `v` is nonempty and `coordSum t = 0`, `boundingSubCube v t` has `|v|`-dimensional
Lebesgue measure zero. -/
theorem volume_boundingSubCube_eq_zero_of_coordSum_eq_zero {N : ℕ} {v : Finset (Fin N)}
    (hv : v.Nonempty) {t : Fin N → ℝ} (ht : coordSum t = 0) :
    MeasureTheory.volume (boundingSubCube v t) = 0 := by
  rw [boundingSubCube_eq_singleton_of_coordSum_eq_zero v ht]
  exact volume_subsingleton_eq_zero hv Set.subsingleton_singleton

/-- Every spliced corner `coordSplice w (dualCorner t) t` belongs to `boundingCube t`. -/
theorem coordSplice_dualCorner_mem_boundingCube {N : ℕ} (w : Finset (Fin N)) (t : Fin N → ℝ) :
    coordSplice w (dualCorner t) t ∈ boundingCube t := by
  by_cases ht : 0 ≤ coordSum t
  · rw [boundingCube_of_nonneg ht]
    have hle := dualCorner_le_of_coordSum_nonneg ht
    exact coordSplice_mem_hyperrect w (left_mem_hyperrect hle) (right_mem_hyperrect hle)
  · have ht_neg := not_le.mp ht; rw [boundingCube_of_neg ht_neg]
    have hle := le_dualCorner_of_coordSum_nonpos ht_neg.le
    exact coordSplice_mem_hyperrect w (right_mem_hyperrect hle) (left_mem_hyperrect hle)

/-- Every adjacent corner `coordSplice w (dualCorner t) t` with `|w| = 1` lies on the hyperplane
`coordSum = 0`. -/
theorem coordSum_coordSplice_dualCorner_of_card_eq_one {N : ℕ} {w : Finset (Fin N)}
    (hw : w.card = 1) (t : Fin N → ℝ) : coordSum (coordSplice w (dualCorner t) t) = 0 := by
  rw [coordSum_coordSplice_dualCorner, hw]; ring

/-- Every adjacent corner `coordSplice w (dualCorner t) t` with `|w| = 1` belongs to
`hypertriangle t`. -/
theorem coordSplice_dualCorner_mem_hypertriangle_of_card_eq_one {N : ℕ} {w : Finset (Fin N)}
    (hw : w.card = 1) (t : Fin N → ℝ) : coordSplice w (dualCorner t) t ∈ hypertriangle t := by
  have hsum := coordSum_coordSplice_dualCorner_of_card_eq_one hw t
  have hcube := coordSplice_dualCorner_mem_boundingCube w t
  by_cases ht : 0 ≤ coordSum t
  · rw [boundingCube_of_nonneg ht, mem_hyperrect_iff] at hcube
    exact (hypertriangle_of_nonneg ht).symm ▸ ⟨fun i ↦ (hcube i).2, hsum.ge⟩
  · have ht_neg := not_le.mp ht; rw [boundingCube_of_neg ht_neg, mem_hyperrect_iff] at hcube
    exact (hypertriangle_of_neg ht_neg).symm ▸ ⟨fun i ↦ (hcube i).1, hsum.le⟩

/-- When `0 < coordSum t` and `2 ≤ w.card`, the corner `coordSplice w (dualCorner t) t` lies in
`boundingCube t \ hypertriangle t`. -/
theorem coordSplice_dualCorner_mem_sdiff_of_pos {N : ℕ} {w : Finset (Fin N)} {t : Fin N → ℝ}
    (ht : 0 < coordSum t) (hw : 2 ≤ w.card) :
    coordSplice w (dualCorner t) t ∈ boundingCube t \ hypertriangle t := by
  refine ⟨coordSplice_dualCorner_mem_boundingCube w t, ?_⟩
  rw [hypertriangle_of_nonneg ht.le, mem_hypertriangleNonneg_iff]
  rintro ⟨_, hsum⟩; rw [coordSum_coordSplice_dualCorner] at hsum
  have hw_cast : (2 : ℝ) ≤ (w.card : ℝ) := by exact_mod_cast hw
  linarith [mul_neg_of_neg_of_pos (by linarith : 1 - (w.card : ℝ) < 0) ht]

/-- Symmetric corner exclusion when `coordSum t < 0`: for `2 ≤ w.card`, the corner
`coordSplice w (dualCorner t) t` lies in `boundingCube t \ hypertriangle t`. -/
theorem coordSplice_dualCorner_mem_sdiff_of_neg {N : ℕ} {w : Finset (Fin N)} {t : Fin N → ℝ}
    (ht : coordSum t < 0) (hw : 2 ≤ w.card) :
    coordSplice w (dualCorner t) t ∈ boundingCube t \ hypertriangle t := by
  refine ⟨coordSplice_dualCorner_mem_boundingCube w t, ?_⟩
  rw [hypertriangle_of_neg ht, mem_hypertriangleNeg_iff]
  rintro ⟨_, hsum⟩; rw [coordSum_coordSplice_dualCorner] at hsum
  have hw_cast : (2 : ℝ) ≤ (w.card : ℝ) := by exact_mod_cast hw
  linarith [mul_pos_of_neg_of_neg (by linarith : 1 - (w.card : ℝ) < 0) ht]

private theorem sum_fintype_split_lt_gt {α : Type*} [Fintype α] [LinearOrder α] (f : α → ℝ)
    (j : α) :
    (∑ q : α, f q) =
      (∑ q ∈ Finset.univ.filter (· < j), f q) + f j + (∑ q ∈ Finset.univ.filter (j < ·), f q) := by
  have hpart : (Finset.univ : Finset α).erase j =
      Finset.univ.filter (· < j) ∪ Finset.univ.filter (j < ·) := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j), hpart, Finset.sum_union hdisj]
  ring

private theorem sum_gt_add_sum_compl_eq {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) (j : v) :
    (∑ q ∈ Finset.univ.filter (j < ·), t q.1) + (∑ l ∈ vᶜ, t l) =
      ∑ l ∈ (v.filter (· ≤ j.1))ᶜ, t l := by
  have hmap : (Finset.univ.filter (j < ·)).map (Function.Embedding.subtype (· ∈ v)) =
      v.filter (j.1 < ·) := by
    ext l
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, ha, hja, h⟩ ↦ h ▸ ⟨ha, hja⟩, fun ⟨hl, hjl⟩ ↦ ⟨l, hl, hjl, rfl⟩⟩
  have hsum_gt : (∑ q ∈ Finset.univ.filter (j < ·), t q.1) = ∑ l ∈ v.filter (j.1 < ·), t l := by
    rw [← hmap, Finset.sum_map]; rfl
  have hdisj : Disjoint (v.filter (j.1 < ·)) vᶜ :=
    Finset.disjoint_left.mpr fun _ hl1 hl2 ↦ Finset.mem_compl.mp hl2 (Finset.mem_filter.mp hl1).1
  have hunion : v.filter (j.1 < ·) ∪ vᶜ = (v.filter (· ≤ j.1))ᶜ := by
    ext l; by_cases hlv : l ∈ v <;> simp [hlv, not_le]
  rw [hsum_gt, ← Finset.sum_union hdisj, hunion]

/-- Sequential iterated-inequality characterization of `hypertriangleSubNonneg v t` for nonempty
`v`. -/
theorem mem_hypertriangleSubNonneg_iff_iterated {N : ℕ} {v : Finset (Fin N)} (hv : v.Nonempty)
    {t : Fin N → ℝ} {u : v → ℝ} :
    u ∈ hypertriangleSubNonneg v t ↔
      ∀ j : v,
        -(∑ q ∈ Finset.univ.filter (· < j), u q) - (∑ l ∈ (v.filter (· ≤ j.1))ᶜ, t l) ≤ u j ∧
          u j ≤ t j.1 := by
  constructor
  · rintro ⟨hle, hsum⟩ j
    have hgt_le : ∑ q ∈ Finset.univ.filter (j < ·), u q ≤
        ∑ q ∈ Finset.univ.filter (j < ·), t q.1 := Finset.sum_le_sum fun q _ ↦ hle q
    exact ⟨by linarith [sum_fintype_split_lt_gt u j, sum_gt_add_sum_compl_eq v t j], hle j⟩
  · intro h; refine ⟨fun j ↦ (h j).2, ?_⟩
    let jmax : v := ⟨v.max' hv, v.max'_mem hv⟩
    have hjmax := (h jmax).1
    have hgt_empty : (Finset.univ : Finset v).filter (jmax < ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun q _ ↦ not_lt_of_ge (v.le_max' q.1 q.2)
    have hfilter_eq : v.filter (· ≤ jmax.1) = v :=
      Finset.filter_eq_self.mpr fun l hl ↦ v.le_max' l hl
    have hsplit := sum_fintype_split_lt_gt u jmax
    rw [hgt_empty, Finset.sum_empty] at hsplit; rw [hfilter_eq] at hjmax; linarith

/-- Sequential iterated-inequality characterization of `hypertriangleSubNeg v t` for nonempty
`v`. -/
theorem mem_hypertriangleSubNeg_iff_iterated {N : ℕ} {v : Finset (Fin N)} (hv : v.Nonempty)
    {t : Fin N → ℝ} {u : v → ℝ} :
    u ∈ hypertriangleSubNeg v t ↔
      ∀ j : v,
        t j.1 ≤ u j ∧
          u j ≤ -(∑ q ∈ Finset.univ.filter (· < j), u q) - (∑ l ∈ (v.filter (· ≤ j.1))ᶜ, t l) := by
  rw [mem_hypertriangleSubNeg_iff_neg, mem_hypertriangleSubNonneg_iff_iterated hv]
  refine forall_congr' fun j ↦ ?_
  simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Sequential iterated-inequality characterization of the full hypertriangle
`hypertriangleNonneg t`. -/
theorem mem_hypertriangleNonneg_iff_iterated {N : ℕ} {t x : Fin N → ℝ} :
    x ∈ hypertriangleNonneg t ↔
      ∀ i : Fin N,
        -(∑ l ∈ Finset.univ.filter (· < i), x l) - (∑ l ∈ Finset.univ.filter (i < ·), t l) ≤ x i ∧
          x i ≤ t i := by
  constructor
  · rintro ⟨hle, hsum⟩ i
    have hgt_le : ∑ l ∈ Finset.univ.filter (i < ·), x l ≤
        ∑ l ∈ Finset.univ.filter (i < ·), t l := Finset.sum_le_sum fun l _ ↦ hle l
    unfold coordSum at hsum
    exact ⟨by linarith [sum_fintype_split_lt_gt x i], hle i⟩
  · intro h; refine ⟨fun i ↦ (h i).2, ?_⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [coordSum]
    · let imax : Fin N := ⟨N - 1, by omega⟩
      have himax := (h imax).1
      have hgt_empty : (Finset.univ : Finset (Fin N)).filter (imax < ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro l _; change ¬ N - 1 < l.1; omega
      have hsplit := sum_fintype_split_lt_gt x imax
      rw [hgt_empty, Finset.sum_empty] at hsplit himax; unfold coordSum; linarith

/-- Sequential iterated-inequality characterization of the full hypertriangle
`hypertriangleNeg t`. -/
theorem mem_hypertriangleNeg_iff_iterated {N : ℕ} {t x : Fin N → ℝ} :
    x ∈ hypertriangleNeg t ↔
      ∀ i : Fin N,
        t i ≤ x i ∧
          x i ≤ -(∑ l ∈ Finset.univ.filter (· < i), x l) -
            (∑ l ∈ Finset.univ.filter (i < ·), t l) := by
  rw [mem_hypertriangleNeg_iff_neg, mem_hypertriangleNonneg_iff_iterated]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

end Hypertriangles

/-! ### Face-slice intersections and Lebesgue measure vanishing -/

section FaceSliceIntersections

/-- Intersection of `hypertriangle t` with the `w = ∅` face slice `faceSlice v ∅ t` isolates points
with `subProj v x ∈ hypertriangleSub v t` and `x = t` outside `v`. -/
theorem hypertriangle_inter_faceSlice_empty {N : ℕ} (v : Finset (Fin N)) (t : Fin N → ℝ) :
    hypertriangle t ∩ faceSlice v ∅ t =
      {x | subProj v x ∈ hypertriangleSub v t ∧ ∀ i ∉ v, x i = t i} := by
  ext x; constructor
  · rintro ⟨hxT, _, _, hcompl⟩
    have hcompl' : ∀ i ∉ v, x i = t i := fun i hi ↦ hcompl i (by simp [hi])
    have hx_eq : subEmbed v (subProj v x) t = x := by
      rw [subEmbed_subProj]; ext i; by_cases hi : i ∈ v <;> simp [hi, hcompl' i]
    exact ⟨by rwa [← subEmbed_mem_hypertriangle_iff, hx_eq], hcompl'⟩
  · rintro ⟨hproj, hcompl⟩
    have hx_eq : subEmbed v (subProj v x) t = x := by
      rw [subEmbed_subProj]; ext i; by_cases hi : i ∈ v <;> simp [hi, hcompl i]
    refine ⟨by rwa [← hx_eq, subEmbed_mem_hypertriangle_iff],
      hypertriangleSub_subset_boundingSubCube v t hproj, fun _ h ↦ absurd h (by simp),
      fun i hi ↦ hcompl i (by simpa using hi)⟩

private theorem coordSum_eq_of_mem_faceSlice {N : ℕ} {v w : Finset (Fin N)} (hw_sub : w ⊆ vᶜ)
    {t x : Fin N → ℝ} (hx : x ∈ faceSlice v w t) :
    coordSum x = (∑ i ∈ v, (x i - t i)) + (1 - (w.card : ℝ)) * coordSum t := by
  obtain ⟨_, hxw, hxcompl⟩ := hx
  have hdisj_vw : Disjoint v w := Finset.disjoint_left.mpr fun _ hiv hiw ↦
    Finset.mem_compl.mp (hw_sub hiw) hiv
  have hpart : ∀ g : Fin N → ℝ,
      (∑ i : Fin N, g i) = (∑ i ∈ v, g i) + (∑ i ∈ w, g i) + (∑ i ∈ (v ∪ w)ᶜ, g i) := fun g ↦ by
    rw [← Finset.sum_union hdisj_vw, Finset.sum_add_sum_compl (v ∪ w)]
  have hw_eq : (∑ i ∈ w, x i) = (∑ i ∈ w, t i) - (w.card : ℝ) * coordSum t := by
    have hcongr : ∀ i ∈ w, x i = t i - coordSum t := fun i hi ↦ by
      rw [hxw i hi, dualCorner_apply_eq_sub_coordSum]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcompl_eq : (∑ i ∈ (v ∪ w)ᶜ, x i) = ∑ i ∈ (v ∪ w)ᶜ, t i :=
    Finset.sum_congr rfl fun i hi ↦ hxcompl i hi
  have hv_sub := Finset.sum_sub_distrib (s := v) x t
  unfold coordSum at *; linarith [hpart x, hpart t]

private theorem eq_coordSplice_and_mul_eq_zero_of_mem_inter_faceSlice {N : ℕ}
    {v w : Finset (Fin N)} (hw_sub : w ⊆ vᶜ) (hw : w.Nonempty) {t x : Fin N → ℝ}
    (hx : x ∈ hypertriangle t ∩ faceSlice v w t) :
    x = coordSplice w (dualCorner t) t ∧ (1 - (w.card : ℝ)) * coordSum t = 0 := by
  obtain ⟨hxT, hxF⟩ := hx
  have hsum_eq := coordSum_eq_of_mem_faceSlice hw_sub hxF
  obtain ⟨_, hxw, hxcompl⟩ := hxF
  have hw_card : (1 : ℝ) ≤ (w.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hw
  have hv_eq : (∀ i ∈ v, x i = t i) ∧ (1 - (w.card : ℝ)) * coordSum t = 0 := by
    by_cases ht : 0 ≤ coordSum t
    · rw [hypertriangle_of_nonneg ht, mem_hypertriangleNonneg_iff] at hxT
      have hle : ∀ i ∈ v, x i - t i ≤ 0 := fun i _ ↦ sub_nonpos.mpr (hxT.1 i)
      have hterm2 := mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - (w.card : ℝ) ≤ 0) ht
      have hzero1 : ∑ i ∈ v, (x i - t i) = 0 := by
        linarith [Finset.sum_nonpos hle, hxT.2]
      exact ⟨fun i hi ↦ sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hle).mp hzero1 i hi),
        by linarith [hxT.2]⟩
    · have ht_neg := not_le.mp ht
      rw [hypertriangle_of_neg ht_neg, mem_hypertriangleNeg_iff] at hxT
      have hge : ∀ i ∈ v, 0 ≤ x i - t i := fun i _ ↦ sub_nonneg.mpr (hxT.1 i)
      have hterm2 := mul_nonneg_of_nonpos_of_nonpos (by linarith : 1 - (w.card : ℝ) ≤ 0) ht_neg.le
      have hzero1 : ∑ i ∈ v, (x i - t i) = 0 := by
        linarith [Finset.sum_nonneg hge, hxT.2]
      exact ⟨fun i hi ↦ sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hge).mp hzero1 i hi),
        by linarith [hxT.2]⟩
  refine ⟨?_, hv_eq.2⟩; ext i; by_cases hiw : i ∈ w
  · simp [hiw, hxw i hiw]
  · by_cases hiv : i ∈ v
    · simp [hiw, hv_eq.1 i hiv]
    · simp [hiw, hxcompl i (by simp [hiv, hiw])]

/-- When `w ⊆ vᶜ` and `w.card = 1`, `hypertriangle t ∩ faceSlice v w t` is the singleton
`{coordSplice w (dualCorner t) t}`. -/
theorem hypertriangle_inter_faceSlice_eq_singleton_of_card_eq_one {N : ℕ} {v w : Finset (Fin N)}
    (hw_sub : w ⊆ vᶜ) (hw : w.card = 1) (t : Fin N → ℝ) :
    hypertriangle t ∩ faceSlice v w t = {coordSplice w (dualCorner t) t} := by
  have hw_ne : w.Nonempty := Finset.card_pos.mp (by omega)
  have hmem := coordSplice_dualCorner_mem_hypertriangle_of_card_eq_one hw t
  refine Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr
    (eq_coordSplice_and_mul_eq_zero_of_mem_inter_faceSlice hw_sub hw_ne hx).1)
    (Set.singleton_subset_iff.mpr ⟨hmem, ?_⟩)
  have hdisj : Disjoint v w := Finset.disjoint_left.mpr fun _ hiv hiw ↦
    Finset.mem_compl.mp (hw_sub hiw) hiv
  rw [mem_faceSlice_iff, subProj_coordSplice_of_disjoint hdisj]
  refine ⟨hypertriangleSub_subset_boundingSubCube v t (subProj_self_mem_hypertriangleSub v t),
    fun i hi ↦ by simp [hi], fun i hi ↦ ?_⟩
  have hiw : i ∉ w := fun h ↦ Finset.mem_compl.mp hi (Finset.mem_union_right v h)
  simp [hiw]

/-- When `w ⊆ vᶜ`, `2 ≤ w.card`, and `0 < coordSum t`, `hypertriangle t ∩ faceSlice v w t` is
empty. -/
theorem hypertriangle_inter_faceSlice_eq_empty_of_pos {N : ℕ} {v w : Finset (Fin N)}
    (hw_sub : w ⊆ vᶜ) (hw : 2 ≤ w.card) {t : Fin N → ℝ} (ht : 0 < coordSum t) :
    hypertriangle t ∩ faceSlice v w t = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  have hmul := (eq_coordSplice_and_mul_eq_zero_of_mem_inter_faceSlice hw_sub
    (Finset.card_pos.mp (by omega)) hx).2
  have hw_cast : (2 : ℝ) ≤ (w.card : ℝ) := by exact_mod_cast hw
  linarith [mul_neg_of_neg_of_pos (by linarith : 1 - (w.card : ℝ) < 0) ht]

/-- Symmetric empty-intersection theorem when `coordSum t < 0`: for `w ⊆ vᶜ` and `2 ≤ w.card`,
`hypertriangle t ∩ faceSlice v w t = ∅`. -/
theorem hypertriangle_inter_faceSlice_eq_empty_of_neg {N : ℕ} {v w : Finset (Fin N)}
    (hw_sub : w ⊆ vᶜ) (hw : 2 ≤ w.card) {t : Fin N → ℝ} (ht : coordSum t < 0) :
    hypertriangle t ∩ faceSlice v w t = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  have hmul := (eq_coordSplice_and_mul_eq_zero_of_mem_inter_faceSlice hw_sub
    (Finset.card_pos.mp (by omega)) hx).2
  have hw_cast : (2 : ℝ) ≤ (w.card : ℝ) := by exact_mod_cast hw
  linarith [mul_pos_of_neg_of_neg (by linarith : 1 - (w.card : ℝ) < 0) ht]

/-- Degenerate intersection when `coordSum t = 0`: for any `v` and `w`,
`hypertriangle t ∩ faceSlice v w t = {t}`. -/
theorem hypertriangle_inter_faceSlice_eq_singleton_of_coordSum_eq_zero {N : ℕ}
    (v w : Finset (Fin N)) {t : Fin N → ℝ} (ht : coordSum t = 0) :
    hypertriangle t ∩ faceSlice v w t = {t} := by
  rw [hypertriangle_eq_singleton_of_coordSum_eq_zero ht]
  refine Set.Subset.antisymm Set.inter_subset_left (Set.singleton_subset_iff.mpr ⟨rfl, ?_⟩)
  rw [mem_faceSlice_iff, boundingSubCube_eq_singleton_of_coordSum_eq_zero v ht,
    dualCorner_eq_self_of_coordSum_eq_zero ht]
  exact ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- For nonempty `v` and nonempty `w ⊆ vᶜ`, the `|v|`-dimensional Lebesgue measure of the `v`-slice
preimage of `hypertriangle t ∩ faceSlice v w t` vanishes in every coordinate-sum regime. -/
theorem volume_hypertriangle_inter_faceSlice_eq_zero {N : ℕ} {v w : Finset (Fin N)}
    (hv : v.Nonempty) (hw_sub : w ⊆ vᶜ) (hw : w.Nonempty) (t : Fin N → ℝ) :
    MeasureTheory.volume
      {u : v → ℝ | subEmbed v u (coordSplice w (dualCorner t) t) ∈
        hypertriangle t ∩ faceSlice v w t} = 0 := by
  refine volume_subsingleton_eq_zero hv fun u₁ hu₁ u₂ hu₂ ↦ ?_
  have h₁ := (eq_coordSplice_and_mul_eq_zero_of_mem_inter_faceSlice hw_sub hw hu₁).1
  have h₂ := (eq_coordSplice_and_mul_eq_zero_of_mem_inter_faceSlice hw_sub hw hu₂).1
  exact subEmbed_injective v (coordSplice w (dualCorner t) t) (h₁.trans h₂.symm)

end FaceSliceIntersections

/-! ### Unified oriented iterated hypertriangle integral and mixed partial derivatives -/

section OrientedSimplexIntegral

private noncomputable def singleSimplexIntegral {N : ℕ} (i : Fin N) (g : (Fin N → ℝ) → ℝ)
    (t : Fin N → ℝ) : ℝ := ∫ c in dualCorner t i..t i, g (Function.update t i c)

private theorem continuous_singleSimplexIntegral {N : ℕ} (i : Fin N) {g : (Fin N → ℝ) → ℝ}
    (hg : Continuous g) : Continuous (singleSimplexIntegral i g) := by
  have h_upper : Continuous (fun t : Fin N → ℝ ↦ ∫ c in (0 : ℝ)..t i,
      g (Function.update t i c)) := by fun_prop
  have h_lower : Continuous (fun t : Fin N → ℝ ↦ ∫ c in (0 : ℝ)..dualCorner t i,
      g (Function.update t i c)) := by fun_prop
  have heq : singleSimplexIntegral i g = fun t ↦
      (∫ c in (0 : ℝ)..t i, g (Function.update t i c)) -
        ∫ c in (0 : ℝ)..dualCorner t i, g (Function.update t i c) := by
    ext t
    have hc : Continuous (fun c : ℝ ↦ g (Function.update t i c)) :=
      hg.comp (continuous_const.update i continuous_id)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (dualCorner t i))
      (hc.intervalIntegrable (μ := MeasureTheory.volume) (dualCorner t i) (t i))
    unfold singleSimplexIntegral; linarith
  rw [heq]; exact h_upper.sub h_lower

/-- Unified oriented iterated hypertriangle integral `F_v(t)` over coordinate subset `v`, equal to
`f t` for `v = ∅` and obtained by folding single-coordinate integrals from `dualCorner t i` to
`t i` across `v` sorted in ascending order. -/
noncomputable def orientedSimplexIntegral {N : ℕ} (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ) :
    (Fin N → ℝ) → ℝ := (v.sort (· ≤ ·)).foldr singleSimplexIntegral f
theorem orientedSimplexIntegral_def {N : ℕ} (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ) :
    orientedSimplexIntegral v f = (v.sort (· ≤ ·)).foldr
      (fun i g t ↦ ∫ c in dualCorner t i..t i, g (Function.update t i c)) f := by rfl
@[simp, grind =] theorem orientedSimplexIntegral_empty {N : ℕ} (f : (Fin N → ℝ) → ℝ) :
    orientedSimplexIntegral ∅ f = f := by simp [orientedSimplexIntegral]
@[simp] theorem orientedSimplexIntegral_singleton {N : ℕ} (i : Fin N) (f : (Fin N → ℝ) → ℝ)
    (t : Fin N → ℝ) :
    orientedSimplexIntegral {i} f t = ∫ c in dualCorner t i..t i, f (Function.update t i c) := by
  simp [orientedSimplexIntegral, singleSimplexIntegral]

/-- Inserting an index `m` strictly smaller than all elements of `w` peels `m` as the outermost
interval integral of `orientedSimplexIntegral`. -/
theorem orientedSimplexIntegral_insert_of_lt {N : ℕ} {w : Finset (Fin N)} {m : Fin N}
    (hm : ∀ j ∈ w, m < j) (f : (Fin N → ℝ) → ℝ) (t : Fin N → ℝ) :
    orientedSimplexIntegral (insert m w) f t =
      ∫ c in dualCorner t m..t m, orientedSimplexIntegral w f (Function.update t m c) := by
  have hnotMem : m ∉ w := fun h ↦ lt_irrefl m (hm m h)
  have hle : ∀ j ∈ w, m ≤ j := fun j hj ↦ (hm j hj).le
  rw [orientedSimplexIntegral, Finset.sort_insert (· ≤ ·) hle hnotMem, List.foldr_cons]; rfl

/-- Continuity of `orientedSimplexIntegral v f` whenever `f` is continuous on `Fin N → ℝ`. -/
@[fun_prop] theorem continuous_orientedSimplexIntegral {N : ℕ} (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) : Continuous (orientedSimplexIntegral v f) := by
  unfold orientedSimplexIntegral
  induction v.sort (· ≤ ·) with
  | nil => exact hf
  | cons i _ ih => exact continuous_singleSimplexIntegral i ih

private theorem setIntegral_prod_Icc_fiber {Y : Type*} [MeasureTheory.MeasureSpace Y]
    [MeasureTheory.SigmaFinite (MeasureTheory.volume : MeasureTheory.Measure Y)]
    {a b : ℝ} {Q : ℝ → Set Y} (hQ : ∀ c ∈ Set.Icc a b, MeasurableSet (Q c))
    {S : Set (ℝ × Y)} (hS : MeasurableSet S)
    (hS_iff : ∀ c y, (c, y) ∈ S ↔ c ∈ Set.Icc a b ∧ y ∈ Q c)
    {G : ℝ × Y → ℝ} (hG : MeasureTheory.IntegrableOn G S MeasureTheory.volume) :
    (∫ p in S, G p) = ∫ c in Set.Icc a b, ∫ y in Q c, G (c, y) := by
  have hind : MeasureTheory.Integrable (S.indicator G)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact (MeasureTheory.integrable_indicator_iff hS).mpr hG
  rw [← MeasureTheory.integral_indicator hS, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod _ hind]
  have hinner : (fun c : ℝ ↦ ∫ y : Y, S.indicator G (c, y)) =
      (Set.Icc a b).indicator (fun c ↦ ∫ y in Q c, G (c, y)) := by
    ext c; by_cases hc : c ∈ Set.Icc a b
    · have hfiber : (fun y : Y ↦ S.indicator G (c, y)) = (Q c).indicator (fun y ↦ G (c, y)) := by
        ext y; by_cases hy : y ∈ Q c
        · rw [Set.indicator_of_mem ((hS_iff c y).mpr ⟨hc, hy⟩), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem fun h ↦ hy ((hS_iff c y).mp h).2, Set.indicator_of_notMem hy]
      rw [hfiber, MeasureTheory.integral_indicator (hQ c hc), Set.indicator_of_mem hc]
    · have hfiber : ∀ y : Y, S.indicator G (c, y) = 0 :=
        fun y ↦ Set.indicator_of_notMem (fun h ↦ hc ((hS_iff c y).mp h).1) _
      simp_rw [hfiber]; rw [MeasureTheory.integral_zero, Set.indicator_of_notMem hc]
  rw [hinner, MeasureTheory.integral_indicator measurableSet_Icc]

private def uniqueUnitEquiv {N : ℕ} {v : Finset (Fin N)} {i : Fin N} (hiv : i ∈ v) :
    {k : v // k.1 = i} ≃ Unit where
  toFun _ := (); invFun _ := ⟨⟨i, hiv⟩, rfl⟩
  left_inv := fun ⟨⟨_, _⟩, hji⟩ ↦ by subst hji; rfl
  right_inv := fun () ↦ rfl
private def eraseCoordEquiv {N : ℕ} (v : Finset (Fin N)) (i : Fin N) :
    {k : v // k.1 ≠ i} ≃ ↥(v.erase i) where
  toFun k := ⟨k.1.1, Finset.mem_erase.mpr ⟨k.2, k.1.2⟩⟩
  invFun q := ⟨⟨q.1, Finset.mem_of_mem_erase q.2⟩, Finset.ne_of_mem_erase q.2⟩
  left_inv _ := rfl; right_inv _ := rfl
private noncomputable def singleCoordEquiv {N : ℕ} {v : Finset (Fin N)} {i : Fin N}
    (hiv : i ∈ v) : ℝ ≃ᵐ ({k : v // k.1 = i} → ℝ) :=
  (MeasurableEquiv.funUnique Unit ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : {k : v // k.1 = i} ↦ ℝ) (uniqueUnitEquiv hiv).symm)
private noncomputable def restCoordEquiv {N : ℕ} (v : Finset (Fin N)) (i : Fin N) :
    (↥(v.erase i) → ℝ) ≃ᵐ ({k : v // k.1 ≠ i} → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : {k : v // k.1 ≠ i} ↦ ℝ) (eraseCoordEquiv v i).symm
private noncomputable def coordSplitPairEquiv {N : ℕ} {v : Finset (Fin N)} {i : Fin N}
    (hiv : i ∈ v) :
    ℝ × (↥(v.erase i) → ℝ) ≃ᵐ ({k : v // k.1 = i} → ℝ) × ({k : v // k.1 ≠ i} → ℝ) where
  toEquiv := Equiv.prodCongr (singleCoordEquiv hiv).toEquiv (restCoordEquiv v i).toEquiv
  measurable_toFun := ((singleCoordEquiv hiv).measurable.comp measurable_fst).prodMk
    ((restCoordEquiv v i).measurable.comp measurable_snd)
  measurable_invFun := ((singleCoordEquiv hiv).symm.measurable.comp measurable_fst).prodMk
    ((restCoordEquiv v i).symm.measurable.comp measurable_snd)
private noncomputable def coordSplitEquiv {N : ℕ} {v : Finset (Fin N)} {i : Fin N} (hiv : i ∈ v) :
    ℝ × (↥(v.erase i) → ℝ) ≃ᵐ (v → ℝ) :=
  (coordSplitPairEquiv hiv).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : v ↦ ℝ) (fun k : v ↦ k.1 = i)).symm
private theorem volume_preserving_coordSplitEquiv {N : ℕ} {v : Finset (Fin N)} {i : Fin N}
    (hiv : i ∈ v) : MeasureTheory.MeasurePreserving (coordSplitEquiv hiv)
      MeasureTheory.volume MeasureTheory.volume := by
  have h₁ := (MeasureTheory.volume_preserving_piEquivPiSubtypeProd
    (fun _ : v ↦ ℝ) (fun k : v ↦ k.1 = i)).symm
  have h₂a := (MeasureTheory.volume_preserving_funUnique Unit ℝ).symm
  have h₂b := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : {k : v // k.1 = i} ↦ ℝ) (uniqueUnitEquiv hiv).symm
  have h₃ := MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : {k : v // k.1 ≠ i} ↦ ℝ) (eraseCoordEquiv v i).symm
  rw [MeasureTheory.Measure.volume_eq_prod] at h₁ ⊢; exact h₁.comp ((h₂b.comp h₂a).prod h₃)
private theorem subEmbed_coordSplitEquiv {N : ℕ} {v : Finset (Fin N)} {i : Fin N} (hiv : i ∈ v)
    (c : ℝ) (u' : ↥(v.erase i) → ℝ) (t : Fin N → ℝ) :
    subEmbed v (coordSplitEquiv hiv (c, u')) t =
      subEmbed (v.erase i) u' (Function.update t i c) := by
  ext j; by_cases hji : j = i
  · subst hji
    simp [coordSplitEquiv, coordSplitPairEquiv, singleCoordEquiv, MeasurableEquiv.coe_mk,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, uniqueUnitEquiv, hiv]
  · by_cases hjv : j ∈ v
    · have hj_er : j ∈ v.erase i := Finset.mem_erase.mpr ⟨hji, hjv⟩
      simp [coordSplitEquiv, coordSplitPairEquiv, restCoordEquiv, MeasurableEquiv.coe_mk,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eraseCoordEquiv, hjv, hj_er, hji]
    · simp [hjv, Function.update, hji]
private theorem coordSplitEquiv_mem_hypertriangleSubNonneg_iff {N : ℕ} {v : Finset (Fin N)}
    {i : Fin N} (hiv : i ∈ v) (t : Fin N → ℝ) (c : ℝ) (u' : ↥(v.erase i) → ℝ) :
    coordSplitEquiv hiv (c, u') ∈ hypertriangleSubNonneg v t ↔
      c ∈ Set.Icc (dualCorner t i) (t i) ∧
        u' ∈ hypertriangleSubNonneg (v.erase i) (Function.update t i c) := by
  rw [← subEmbed_mem_hypertriangleNonneg_iff, subEmbed_coordSplitEquiv]
  have hni : i ∉ v.erase i := Finset.notMem_erase i v
  refine ⟨fun hx ↦ ⟨?_, (subEmbed_mem_hypertriangleNonneg_iff _ _ _).mp ⟨fun l ↦ ?_, hx.2⟩⟩,
    fun ⟨hc, hu'⟩ ↦ ?_⟩
  · simpa [hni] using (mem_hyperrect_iff.mp (hypertriangleNonneg_subset_hyperrect t hx)) i
  · by_cases hli : l = i
    · subst hli; simp [hni]
    · simpa [Function.update, hli] using hx.1 l
  · have hxu := (subEmbed_mem_hypertriangleNonneg_iff _ _ _).mpr hu'
    refine ⟨fun l ↦ ?_, hxu.2⟩; by_cases hli : l = i
    · subst hli; simpa [hni] using hc.2
    · simpa [Function.update, hli] using hxu.1 l
private theorem coordSplitEquiv_mem_hypertriangleSubNeg_iff {N : ℕ} {v : Finset (Fin N)}
    {i : Fin N} (hiv : i ∈ v) (t : Fin N → ℝ) (c : ℝ) (u' : ↥(v.erase i) → ℝ) :
    coordSplitEquiv hiv (c, u') ∈ hypertriangleSubNeg v t ↔
      c ∈ Set.Icc (t i) (dualCorner t i) ∧
        u' ∈ hypertriangleSubNeg (v.erase i) (Function.update t i c) := by
  rw [← subEmbed_mem_hypertriangleNeg_iff, subEmbed_coordSplitEquiv]
  have hni : i ∉ v.erase i := Finset.notMem_erase i v
  refine ⟨fun hx ↦ ⟨?_, (subEmbed_mem_hypertriangleNeg_iff _ _ _).mp ⟨fun l ↦ ?_, hx.2⟩⟩,
    fun ⟨hc, hu'⟩ ↦ ?_⟩
  · simpa [hni] using (mem_hyperrect_iff.mp (hypertriangleNeg_subset_hyperrect t hx)) i
  · by_cases hli : l = i
    · subst hli; simp [hni]
    · simpa [Function.update, hli] using hx.1 l
  · have hxu := (subEmbed_mem_hypertriangleNeg_iff _ _ _).mpr hu'
    refine ⟨fun l ↦ ?_, hxu.2⟩; by_cases hli : l = i
    · subst hli; simpa [hni] using hc.1
    · simpa [Function.update, hli] using hxu.1 l
private theorem setIntegral_hypertriangleSub_peel_aux {N : ℕ} {v : Finset (Fin N)} {i : Fin N}
    (hiv : i ∈ v) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (t : Fin N → ℝ) {a b : ℝ}
    {Q : ℝ → Set (↥(v.erase i) → ℝ)} (hQ : ∀ c ∈ Set.Icc a b, MeasurableSet (Q c))
    (hiff : ∀ c u', coordSplitEquiv hiv (c, u') ∈ hypertriangleSub v t ↔
      c ∈ Set.Icc a b ∧ u' ∈ Q c) :
    (∫ u in hypertriangleSub v t, f (subEmbed v u t)) =
      ∫ c in Set.Icc a b, ∫ u' in Q c, f (subEmbed (v.erase i) u' (Function.update t i c)) := by
  have he := volume_preserving_coordSplitEquiv hiv
  have hint_v : MeasureTheory.IntegrableOn (fun u : v → ℝ ↦ f (subEmbed v u t))
      (hypertriangleSub v t) MeasureTheory.volume :=
    (hf.comp (continuous_subEmbed_left v t)).continuousOn.integrableOn_compact
      (isCompact_hypertriangleSub v t)
  rw [← he.setIntegral_preimage_emb (coordSplitEquiv hiv).measurableEmbedding]
  have hint_pre : MeasureTheory.IntegrableOn
      (fun p : ℝ × (↥(v.erase i) → ℝ) ↦ f (subEmbed v (coordSplitEquiv hiv p) t))
      (coordSplitEquiv hiv ⁻¹' hypertriangleSub v t) MeasureTheory.volume :=
    (he.integrableOn_comp_preimage (coordSplitEquiv hiv).measurableEmbedding).mpr hint_v
  rw [setIntegral_prod_Icc_fiber hQ
    ((coordSplitEquiv hiv).measurable (measurableSet_hypertriangleSub v t))
    (fun c u' ↦ hiff c u') hint_pre]
  simp_rw [subEmbed_coordSplitEquiv]
private theorem setIntegral_hypertriangleSub_peel_of_nonneg {N : ℕ} {v : Finset (Fin N)}
    {i : Fin N} (hiv : i ∈ v) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) {t : Fin N → ℝ}
    (ht : 0 ≤ coordSum t) :
    (∫ u in hypertriangleSub v t, f (subEmbed v u t)) =
      ∫ c in dualCorner t i..t i,
        ∫ u' in hypertriangleSub (v.erase i) (Function.update t i c),
          f (subEmbed (v.erase i) u' (Function.update t i c)) := by
  have hiff : ∀ c u', coordSplitEquiv hiv (c, u') ∈ hypertriangleSub v t ↔
      c ∈ Set.Icc (dualCorner t i) (t i) ∧
        u' ∈ hypertriangleSub (v.erase i) (Function.update t i c) := fun c u' ↦ by
    rw [hypertriangleSub_of_nonneg v ht, coordSplitEquiv_mem_hypertriangleSubNonneg_iff]
    refine ⟨fun ⟨hc, hu'⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hu'⟩ ↦ ⟨hc, ?_⟩⟩ <;>
      have hsum_c : 0 ≤ coordSum (Function.update t i c) := by
        linarith [coordSum_update_eq_sub_dualCorner t i c, hc.1]
    · rwa [hypertriangleSub_of_nonneg _ hsum_c]
    · rwa [← hypertriangleSub_of_nonneg _ hsum_c]
  rw [setIntegral_hypertriangleSub_peel_aux hiv hf t
    (fun c _ ↦ measurableSet_hypertriangleSub (v.erase i) (Function.update t i c)) hiff,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (dualCorner_le_of_coordSum_nonneg ht i)]
private theorem neg_one_pow_mul_setIntegral_peel_of_neg {N : ℕ} {v : Finset (Fin N)} {i : Fin N}
    (hiv : i ∈ v) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) {t : Fin N → ℝ} (ht : coordSum t < 0)
    {G : ℝ → ℝ} (hG : ∀ c ∈ Set.Ioo (t i) (dualCorner t i), (-1 : ℝ) ^ (v.erase i).card *
      (∫ u' in hypertriangleSub (v.erase i) (Function.update t i c),
        f (subEmbed (v.erase i) u' (Function.update t i c))) = G c) :
    (-1 : ℝ) ^ v.card * (∫ u in hypertriangleSub v t, f (subEmbed v u t)) =
      ∫ c in dualCorner t i..t i, G c := by
  have hiff : ∀ c u', coordSplitEquiv hiv (c, u') ∈ hypertriangleSub v t ↔
      c ∈ Set.Icc (t i) (dualCorner t i) ∧
        u' ∈ hypertriangleSubNeg (v.erase i) (Function.update t i c) := fun c u' ↦ by
    rw [hypertriangleSub_of_neg v ht, coordSplitEquiv_mem_hypertriangleSubNeg_iff]
  rw [setIntegral_hypertriangleSub_peel_aux hiv hf t
    (fun c _ ↦ (isClosed_hypertriangleSubNeg (v.erase i) (Function.update t i c)).measurableSet)
    hiff, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcongr : ∀ c ∈ Set.Ioo (t i) (dualCorner t i),
      (∫ u' in hypertriangleSubNeg (v.erase i) (Function.update t i c),
          f (subEmbed (v.erase i) u' (Function.update t i c))) =
        (-1 : ℝ) ^ (v.erase i).card * G c := fun c hc ↦ by
    have hsum_c : coordSum (Function.update t i c) < 0 := by
      linarith [coordSum_update_eq_sub_dualCorner t i c, hc.2]
    rw [← hypertriangleSub_of_neg _ hsum_c, ← hG c hc, ← mul_assoc, ← mul_pow]; norm_num
  have hsq : (-1 : ℝ) ^ (v.erase i).card * (-1 : ℝ) ^ (v.erase i).card = 1 := by
    rw [← mul_pow]; norm_num
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_dualCorner_of_coordSum_nonpos ht.le i),
    (Finset.card_erase_add_one hiv).symm, pow_succ]
  have hsign : ∀ x : ℝ, (-1 : ℝ) ^ (v.erase i).card * -1 * ((-1 : ℝ) ^ (v.erase i).card * x) =
      -x := fun x ↦ by
    calc (-1 : ℝ) ^ (v.erase i).card * -1 * ((-1 : ℝ) ^ (v.erase i).card * x)
        = -(((-1 : ℝ) ^ (v.erase i).card * (-1 : ℝ) ^ (v.erase i).card) * x) := by ring
      _ = -x := by rw [hsq, one_mul]
  rw [hsign, intervalIntegral.integral_symm, neg_neg]

/-- In the nonnegative coordinate-sum regime `0 ≤ coordSum t`, the `|v|`-dimensional set integral
over `hypertriangleSub v t` equals `orientedSimplexIntegral v f t`. -/
theorem setIntegral_hypertriangleSub_of_nonneg {N : ℕ} (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) {t : Fin N → ℝ} (ht : 0 ≤ coordSum t) :
    (∫ u in hypertriangleSub v t, f (subEmbed v u t)) = orientedSimplexIntegral v f t := by
  induction hn : v.card generalizing v t with
  | zero =>
      rw [Finset.card_eq_zero.mp hn]
      have huniv : hypertriangleSub (∅ : Finset (Fin N)) t = Set.univ := by
        ext u; simpa [hypertriangleSub_of_nonneg _ ht, hypertriangleSubNonneg, ← coordSum_def]
      let u₀ : (∅ : Finset (Fin N)) → ℝ := isEmptyElim
      rw [huniv, MeasureTheory.setIntegral_univ,
        MeasureTheory.Measure.volume_pi_eq_dirac u₀, MeasureTheory.integral_dirac]
      simp
  | succ k ih =>
      have hv : v.Nonempty := Finset.card_pos.mp (by omega)
      let m := v.min' hv
      have hm_mem : m ∈ v := v.min'_mem hv
      have hm_lt : ∀ j ∈ v.erase m, m < j := fun j hj ↦
        lt_of_le_of_ne (v.min'_le j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
      rw [setIntegral_hypertriangleSub_peel_of_nonneg hm_mem hf ht]
      conv_rhs => rw [← Finset.insert_erase hm_mem, orientedSimplexIntegral_insert_of_lt hm_lt]
      refine intervalIntegral.integral_congr fun c hc ↦ ?_
      rw [Set.uIcc_of_le (dualCorner_le_of_coordSum_nonneg ht m)] at hc
      exact ih (v.erase m) (by linarith [coordSum_update_eq_sub_dualCorner t m c, hc.1])
        (by rw [Finset.card_erase_of_mem hm_mem, hn]; rfl)

/-- In the negative coordinate-sum regime `coordSum t < 0`, `(-1)^{|v|}` times the `|v|`-dimensional
set integral over `hypertriangleSub v t` equals `orientedSimplexIntegral v f t`. -/
theorem neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg {N : ℕ} (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) {t : Fin N → ℝ} (ht : coordSum t < 0) :
    (-1 : ℝ) ^ v.card * (∫ u in hypertriangleSub v t, f (subEmbed v u t)) =
      orientedSimplexIntegral v f t := by
  induction hn : v.card generalizing v t with
  | zero =>
      rw [Finset.card_eq_zero.mp hn]
      have huniv : hypertriangleSub (∅ : Finset (Fin N)) t = Set.univ := by
        ext u
        simpa [hypertriangleSub_of_neg _ ht, hypertriangleSubNeg, ← coordSum_def] using ht.le
      let u₀ : (∅ : Finset (Fin N)) → ℝ := isEmptyElim
      rw [huniv, MeasureTheory.setIntegral_univ]
      simp only [pow_zero, one_mul, subEmbed_empty, orientedSimplexIntegral_empty]
      rw [MeasureTheory.Measure.volume_pi_eq_dirac u₀, MeasureTheory.integral_dirac]
  | succ k ih =>
      have hv : v.Nonempty := Finset.card_pos.mp (by omega)
      let m := v.min' hv
      have hm_mem : m ∈ v := v.min'_mem hv
      have hm_lt : ∀ j ∈ v.erase m, m < j := fun j hj ↦
        lt_of_le_of_ne (v.min'_le j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
      have hcard : (v.erase m).card = k := by rw [Finset.card_erase_of_mem hm_mem, hn]; rfl
      rw [← hn, neg_one_pow_mul_setIntegral_peel_of_neg hm_mem hf ht
        (G := fun c ↦ orientedSimplexIntegral (v.erase m) f (Function.update t m c))]
      · conv_rhs => rw [← Finset.insert_erase hm_mem, orientedSimplexIntegral_insert_of_lt hm_lt]
      · intro c hc
        simpa [hcard] using ih (v.erase m)
          (by linarith [coordSum_update_eq_sub_dualCorner t m c, hc.2]) hcard

theorem setIntegral_hypertriangleSub_of_neg {N : ℕ} (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) {t : Fin N → ℝ} (ht : coordSum t < 0) :
    (∫ u in hypertriangleSub v t, f (subEmbed v u t)) =
      (-1 : ℝ) ^ v.card * orientedSimplexIntegral v f t := by
  rw [← neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg v hf ht, ← mul_assoc, ← mul_pow]
  norm_num

/-- Permutation-invariant single-coordinate peeling: for every `i ∈ v` and continuous `f`,
`orientedSimplexIntegral v f t` peels coordinate `i` as the outermost interval integral from
`- ∑_{l ≠ i} t_l` to `t i`, regardless of the position of `i` in `v`. -/
theorem orientedSimplexIntegral_eq_intervalIntegral_erase {N : ℕ} {v : Finset (Fin N)}
    {i : Fin N} (hiv : i ∈ v) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (t : Fin N → ℝ) :
    orientedSimplexIntegral v f t =
      ∫ c in (-∑ l ∈ Finset.univ.erase i, t l)..t i,
        orientedSimplexIntegral (v.erase i) f (Function.update t i c) := by
  rw [← dualCorner_apply]
  by_cases ht : 0 ≤ coordSum t
  · rw [← setIntegral_hypertriangleSub_of_nonneg v hf ht,
      setIntegral_hypertriangleSub_peel_of_nonneg hiv hf ht]
    refine intervalIntegral.integral_congr fun c hc ↦ ?_
    rw [Set.uIcc_of_le (dualCorner_le_of_coordSum_nonneg ht i)] at hc
    have hsum_c : 0 ≤ coordSum (Function.update t i c) := by
      linarith [coordSum_update_eq_sub_dualCorner t i c, hc.1]
    exact setIntegral_hypertriangleSub_of_nonneg (v.erase i) hf hsum_c
  · have ht_neg := not_le.mp ht
    rw [← neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg v hf ht_neg]
    exact neg_one_pow_mul_setIntegral_peel_of_neg hiv hf ht_neg fun c hc ↦
      neg_one_pow_mul_setIntegral_hypertriangleSub_of_neg (v.erase i) hf
        (by linarith [coordSum_update_eq_sub_dualCorner t i c, hc.2])

/-- Differentiating `orientedSimplexIntegral w' f` along any coordinate `i ∈ w'` yields
`orientedSimplexIntegral (w'.erase i) f` at every point `x : Fin N → ℝ`. -/
theorem hasDerivAt_orientedSimplexIntegral {N : ℕ} {w' : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ w') {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (x : Fin N → ℝ) :
    HasDerivAt (fun y ↦ orientedSimplexIntegral w' f (Function.update x i y))
      (orientedSimplexIntegral (w'.erase i) f x) (x i) := by
  let g : ℝ → ℝ := fun c ↦ orientedSimplexIntegral (w'.erase i) f (Function.update x i c)
  have hg : Continuous g :=
    (continuous_orientedSimplexIntegral (w'.erase i) hf).comp
      (continuous_const.update i continuous_id)
  have hfun : (fun y ↦ orientedSimplexIntegral w' f (Function.update x i y)) =
      fun y ↦ ∫ c in dualCorner x i..y, g c := by
    ext y
    rw [orientedSimplexIntegral_eq_intervalIntegral_erase hi hf (Function.update x i y),
      ← dualCorner_apply, dualCorner_update_self, Function.update_self]
    exact intervalIntegral.integral_congr fun c _ ↦ by simp [g, Function.update_idem]
  rw [hfun]
  simpa [g, Function.update_eq_self] using
    (hg.integral_hasStrictDerivAt (dualCorner x i) (x i)).hasDerivAt

private theorem hasDerivAt_orientedSimplexIntegral_sdiff_step {N : ℕ} {v w : Finset (Fin N)}
    {i : Fin N} (hi : i ∈ v) (hiw : i ∉ w) {f : (Fin N → ℝ) → ℝ} (hf : Continuous f)
    (x : Fin N → ℝ) :
    HasDerivAt (fun y ↦ orientedSimplexIntegral (v \ w) f (Function.update x i y))
      (orientedSimplexIntegral (v \ insert i w) f x) (x i) := by
  have hivw : i ∈ v \ w := Finset.mem_sdiff.mpr ⟨hi, hiw⟩
  have hsdiff : (v \ w).erase i = v \ insert i w := by
    ext j; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]; tauto
  exact hsdiff ▸ hasDerivAt_orientedSimplexIntegral hivw hf x

/-- For any continuous `f : (Fin N → ℝ) → ℝ` and `v : Finset (Fin N)`, `orientedSimplexIntegral v f`
has continuous mixed partial derivatives along `v` on all of `Set.univ`. -/
theorem hasContMixedPartialsOn_orientedSimplexIntegral {N : ℕ} (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    HasContMixedPartialsOn v (orientedSimplexIntegral v f) Set.univ :=
  hasContMixedPartialsOn_of_family isOpen_univ (Set.Subset.refl Set.univ)
    (D := fun w ↦ orientedSimplexIntegral (v \ w) f) (fun _ _ ↦ by simp)
    (fun w _ ↦ (continuous_orientedSimplexIntegral (v \ w) hf).continuousOn)
    (fun w _ i hi hiw x _ ↦ hasDerivAt_orientedSimplexIntegral_sdiff_step hi hiw hf x)

/-- Subset mixed partial derivative formula: for `w ⊆ v` and continuous `f`,
`mixedPartial w (orientedSimplexIntegral v f) = orientedSimplexIntegral (v \ w) f`. -/
theorem mixedPartial_orientedSimplexIntegral_subset {N : ℕ} {v w : Finset (Fin N)}
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hw : w ⊆ v) :
    mixedPartial w (orientedSimplexIntegral v f) = orientedSimplexIntegral (v \ w) f := by
  ext x
  exact mixedPartial_eq_of_family (u := v) (f := orientedSimplexIntegral v f) isOpen_univ
    (D := fun q ↦ orientedSimplexIntegral (v \ q) f) (fun _ _ ↦ by simp)
    (fun q _ i hi hiq y _ ↦ hasDerivAt_orientedSimplexIntegral_sdiff_step hi hiq hf y)
    w hw x trivial

/-- Full mixed partial derivative recovery: for continuous `f`, taking `mixedPartial v` of
`orientedSimplexIntegral v f` recovers `f` everywhere on `Fin N → ℝ`. -/
theorem mixedPartial_orientedSimplexIntegral_self {N : ℕ} (v : Finset (Fin N))
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) :
    mixedPartial v (orientedSimplexIntegral v f) = f := by
  rw [mixedPartial_orientedSimplexIntegral_subset hf (Finset.Subset.refl v), sdiff_self,
    Finset.bot_eq_empty, orientedSimplexIntegral_empty]

end OrientedSimplexIntegral

end Papers.arxiv_2511_11110

end
