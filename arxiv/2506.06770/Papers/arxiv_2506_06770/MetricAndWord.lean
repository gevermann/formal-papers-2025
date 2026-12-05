module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig, "Almost-invariant elements of
   group actions on Lip$_0$ spaces", arXiv:2506.06770, https://arxiv.org/abs/2506.06770v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomáš Raunig,
"Almost-invariant elements of group actions on Lip_0 spaces", arXiv:2506.06770 (v1),
https://arxiv.org/abs/2506.06770v1. Original paper copyright (c) 2025 Tomáš Raunig, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2506_06770/README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.Topology.MetricSpace.SeparatedSet
public import Mathlib.GroupTheory.FreeGroup.Reduce

import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Bi-Lipschitz Equivalence, Group Word-Metric Geometry, and Finite-Rank Kernel Approximation

This module develops foundational metric, geometric-group-theoretic, and functional-analytic tools
for the study of almost-invariant Lipschitz functions on groups and metric spaces, all scoped inside
`namespace Papers.arxiv_2506_06770`:

1. **Bi-Lipschitz equivalence of pseudometric spaces (`AreBiLipschitzEquiv`)**:
   equivalence-relation structure, separation and cardinality invariants, and the geometric
   non-equivalence between one-ended (`ℕ` and `{n : ℕ // 1 ≤ n}`) and two-ended (`ℤ`) discrete
   half-lines and lines.
2. **Group structure, isometric translations, and word-metric geometry on `Group.WithWordDist`**:
   group operations and `withWordDistMulEquiv`, left-translation isometry, uniform `1`-separation,
   conjugation-invariance and right-translation isometry, the isometric identification of
   `Group.WithWordDist Group.intSymmetricGenSet` with `ℤ`, reduced-word lengths and one-ended
   forward cyclic semigroup orbits in `FreeGroup S`, and `1`-Lipschitz quotient projections with
   distance-preserving lifts on `FreeGroup S ⧸ N`.
3. **Finite-rank operator kernel approximation (`exists_mem_ker_norm_sub_le`)**:
   uniform linear-bound approximation of vectors in a seminormed space by kernel elements of a
   finite-rank continuous linear map into a normed space.

## Main declarations

* `Papers.arxiv_2506_06770.AreBiLipschitzEquiv`,
  `Papers.arxiv_2506_06770.AreBiLipschitzEquiv.refl`,
  `Papers.arxiv_2506_06770.AreBiLipschitzEquiv.symm`,
  `Papers.arxiv_2506_06770.AreBiLipschitzEquiv.trans`,
  `Papers.arxiv_2506_06770.AreBiLipschitzEquiv.eq_of_dist_eq_zero`,
  `Papers.arxiv_2506_06770.AreBiLipschitzEquiv.infinite_iff`,
  `Papers.arxiv_2506_06770.not_areBiLipschitzEquiv_nat_int`,
  `Papers.arxiv_2506_06770.not_areBiLipschitzEquiv_pnat_int`.
* `Papers.arxiv_2506_06770.instGroupWithWordDist`,
  `Papers.arxiv_2506_06770.withWordDistMulEquiv`,
  `Papers.arxiv_2506_06770.instIsIsometricSMulWithWordDist`,
  `Papers.arxiv_2506_06770.one_le_dist_withWordDist_of_ne`,
  `Papers.arxiv_2506_06770.wordLength_conj_eq`,
  `Papers.arxiv_2506_06770.wordDist_mul_right`,
  `Papers.arxiv_2506_06770.isIsometricSMul_op_withWordDist`,
  `Papers.arxiv_2506_06770.wordLength_intSymmetricGenSet`,
  `Papers.arxiv_2506_06770.withWordDistIntIsometryEquiv`.
* `Papers.arxiv_2506_06770.wordLength_range_of`,
  `Papers.arxiv_2506_06770.areBiLipschitzEquiv_range_pow_mul_nat`,
  `Papers.arxiv_2506_06770.not_areBiLipschitzEquiv_range_pow_mul_int`,
  `Papers.arxiv_2506_06770.not_areBiLipschitzEquiv_pnatOrbit_int`,
  `Papers.arxiv_2506_06770.wordLength_quotient_le`,
  `Papers.arxiv_2506_06770.wordDist_quotient_le`,
  `Papers.arxiv_2506_06770.exists_quotient_eq_and_wordDist_eq`.
* `Papers.arxiv_2506_06770.exists_mem_ker_norm_sub_le`.

## Source correspondence

Corresponds to `clanek.tex` (`arXiv:2506.06770v1`):
* `\label{thm:KYDfreeWord}`, `\label{cor:KYD_FreeAdj}` — `instFactClosureRangeOf`,
  `wordLength_range_of`, `instFactClosureIntSymmetricGenSet`,
  `wordLength_intSymmetricGenSet`, `withWordDistIntIsometryEquiv`.
* `\label{prop:KYD_onFactor}` — `instFactClosureRangeQuotientMk`,
  `wordDist_quotient_le`, `exists_quotient_eq_and_wordDist_eq`.
* `\label{lma:LA_approxByKernel}` — `exists_mem_ker_norm_sub_le`.
* `\label{lma:badZ}`, `\label{thm:badGroup}` —
  `AreBiLipschitzEquiv`, `AreBiLipschitzEquiv.eq_of_dist_eq_zero`,
  `AreBiLipschitzEquiv.infinite_iff`, `not_areBiLipschitzEquiv_nat_int`,
  `not_areBiLipschitzEquiv_pnat_int`, `areBiLipschitzEquiv_range_pow_mul_nat`,
  `areBiLipschitzEquiv_pnatOrbit_nat`,
  `not_areBiLipschitzEquiv_range_pow_mul_int`,
  `not_areBiLipschitzEquiv_pnatOrbit_int`.
* `\label{sect:quasimorphisms}`, `\label{prop:InvVsPQM}` —
  `instIsIsometricSMulWithWordDist`, `one_le_dist_withWordDist_of_ne`,
  `isSeparatedBy_one_univ_withWordDist`, `isUniformlySeparated_univ_withWordDist`,
  `wordLength_conj_eq`, `wordDist_mul_right`, `isIsometricSMul_op_withWordDist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_06770

open Function Set Group
open scoped NNReal Pointwise

/-! ### 1. Bi-Lipschitz Equivalence of Pseudometric Spaces -/

/-- Two pseudometric spaces `X` and `Y` are *bi-Lipschitz equivalent* if there exist distortion
constants `K₁, K₂ : ℝ≥0` and a bijection `e : X ≃ Y` such that `e` is globally
`(K₁, K₂)`-bi-Lipschitz. -/
def AreBiLipschitzEquiv (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ (K₁ K₂ : ℝ≥0) (e : X ≃ Y), BiLipschitzWith K₁ K₂ e

/-- Definitional unfolding of `AreBiLipschitzEquiv`. -/
theorem areBiLipschitzEquiv_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    AreBiLipschitzEquiv X Y = ∃ (K₁ K₂ : ℝ≥0) (e : X ≃ Y), BiLipschitzWith K₁ K₂ e := rfl

/-- Logical characterization of `AreBiLipschitzEquiv`. -/
@[simp, grind =]
theorem areBiLipschitzEquiv_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    AreBiLipschitzEquiv X Y ↔ ∃ (K₁ K₂ : ℝ≥0) (e : X ≃ Y), BiLipschitzWith K₁ K₂ e := Iff.rfl

/-- Reflexivity of `AreBiLipschitzEquiv`. -/
theorem AreBiLipschitzEquiv.refl (X : Type*) [PseudoMetricSpace X] : AreBiLipschitzEquiv X X :=
  ⟨1, 1, Equiv.refl X, BiLipschitzWith.id⟩

/-- Symmetry of `AreBiLipschitzEquiv`, swapping the lower and upper distortion constants along
`Equiv.symm`. -/
theorem AreBiLipschitzEquiv.symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h : AreBiLipschitzEquiv X Y) : AreBiLipschitzEquiv Y X :=
  let ⟨K₁, K₂, e, he⟩ := h
  ⟨K₂, K₁, e.symm, e.biLipschitzWith_symm he⟩

/-- Transitivity of `AreBiLipschitzEquiv` under composition of bi-Lipschitz equivalences. -/
theorem AreBiLipschitzEquiv.trans {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (h₁ : AreBiLipschitzEquiv X Y) (h₂ : AreBiLipschitzEquiv Y Z) :
    AreBiLipschitzEquiv X Z :=
  let ⟨K₁, K₂, e₁, he₁⟩ := h₁
  let ⟨L₁, L₂, e₂, he₂⟩ := h₂
  ⟨K₁ * L₁, L₂ * K₂, e₁.trans e₂, he₂.comp he₁⟩

/-- Every isometric equivalence `X ≃ᵢ Y` induces a `(1, 1)`-bi-Lipschitz equivalence between `X`
and `Y`. -/
theorem AreBiLipschitzEquiv.ofIsometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : AreBiLipschitzEquiv X Y :=
  ⟨1, 1, e.toEquiv, e.isometry.biLipschitzWith⟩

/-- Every `(K₁, K₂)`-bi-Lipschitz bijection `e : X ≃ Y` restricts on any subset `s : Set X` to a
bi-Lipschitz equivalence between `s` and `e '' s`. -/
theorem AreBiLipschitzEquiv.image_of_biLipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K₁ K₂ : ℝ≥0} {e : X ≃ Y} (he : BiLipschitzWith K₁ K₂ e) (s : Set X) :
    AreBiLipschitzEquiv s (e '' s) :=
  ⟨K₁, K₂, e.image s, biLipschitzWith_iff_dist.mpr fun x y ↦ biLipschitzWith_iff_dist.mp he x.1 y.1⟩

/-- Every `(K₁, K₂)`-bi-Lipschitz map `f : X → Y` out of a metric space `X` induces a bi-Lipschitz
equivalence between `X` and `Set.range f`. -/
theorem AreBiLipschitzEquiv.range_of_biLipschitzWith {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {K₁ K₂ : ℝ≥0} {f : X → Y} (hf : BiLipschitzWith K₁ K₂ f) :
    AreBiLipschitzEquiv X (Set.range f) :=
  ⟨K₁, K₂, Equiv.ofInjective f hf.injective,
    biLipschitzWith_iff_dist.mpr fun x y ↦ biLipschitzWith_iff_dist.mp hf x y⟩

/-- If a pseudometric space `X` is bi-Lipschitz equivalent to a separated metric space `Y`, then
zero-distance points in `X` are equal. -/
theorem AreBiLipschitzEquiv.eq_of_dist_eq_zero {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    (h : AreBiLipschitzEquiv X Y) : ∀ x y : X, dist x y = 0 → x = y := by
  obtain ⟨_, K₂, e, he⟩ := h
  intro x y hd
  have hle := (biLipschitzWith_iff_dist.mp he x y).2
  rw [hd, mul_zero] at hle
  exact e.injective (dist_le_zero.mp hle)

/-- Bi-Lipschitz equivalence preserves infiniteness of the underlying types. -/
theorem AreBiLipschitzEquiv.infinite_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h : AreBiLipschitzEquiv X Y) : Infinite X ↔ Infinite Y :=
  let ⟨_, _, e, _⟩ := h; e.infinite_iff

private lemma isometry_equivNegInt : Isometry (Equiv.neg ℤ) :=
  Isometry.of_dist_eq fun x y ↦ by
    simp only [Equiv.neg_apply, Int.dist_eq, Int.cast_neg]
    rw [show -(x : ℝ) - -(y : ℝ) = -((x : ℝ) - (y : ℝ)) by ring, abs_neg]

/-- **One-ended vs two-ended bi-Lipschitz non-equivalence**: the discrete half-line `ℕ` (with its
standard distance `|(m : ℝ) - (n : ℝ)|`) is not bi-Lipschitz equivalent to the discrete line `ℤ`. -/
theorem not_areBiLipschitzEquiv_nat_int : ¬ AreBiLipschitzEquiv ℕ ℤ := by
  intro h
  classical
  obtain ⟨K₁, K₂, e₀, he₀⟩ := h.symm
  let L : ℕ := max (Nat.ceil (max (K₁ : ℝ) (K₂ : ℝ))) 1
  have hL_one : 1 ≤ L := le_max_right _ _
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_one
  have hK₁_le : (K₁ : ℝ) ≤ (L : ℝ) :=
    (le_max_left (K₁ : ℝ) (K₂ : ℝ)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ 1)))
  have hK₂_le : (K₂ : ℝ) ≤ (L : ℝ) :=
    (le_max_right (K₁ : ℝ) (K₂ : ℝ)).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ 1)))
  let N₀ : ℕ := e₀ 0
  let R : ℕ := (L + 1) ^ 2 * (N₀ + L + 10)
  have hwlog : ∃ e : ℤ ≃ ℕ, BiLipschitzWith K₁ K₂ e ∧ e 0 = N₀ ∧ e (R : ℤ) ≤ e (-(R : ℤ)) := by
    rcases le_total (e₀ (R : ℤ)) (e₀ (-(R : ℤ))) with hle | hle
    · exact ⟨e₀, he₀, rfl, hle⟩
    · refine ⟨(Equiv.neg ℤ).trans e₀, biLipschitzWith_iff_dist.mpr fun x y ↦ ?_,
        by simp [N₀], by simpa using hle⟩
      have hxy := biLipschitzWith_iff_dist.mp he₀ (-x) (-y)
      have hneg : dist (-x) (-y) = dist x y := isometry_equivNegInt.dist_eq x y
      simpa only [Equiv.trans_apply, Equiv.neg_apply, hneg] using hxy
  obtain ⟨e, he, he0, hR_le⟩ := hwlog
  have hR_cast : (R : ℝ) = ((L : ℝ) + 1) ^ 2 * ((N₀ : ℝ) + (L : ℝ) + 10) := by
    dsimp [R]; push_cast; ring
  have hN₀_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg _
  have hN₀_lt : N₀ < e (R : ℤ) := by
    by_contra! hle
    have hde : dist (e (R : ℤ)) (e 0) ≤ (N₀ : ℝ) := by
      rw [he0, Nat.dist_eq]
      have h1 : (0 : ℝ) ≤ (e (R : ℤ) : ℝ) := Nat.cast_nonneg _
      have h2 : (e (R : ℤ) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hle
      rw [abs_of_nonpos (by linarith)]; linarith
    have hbound : (R : ℝ) ≤ (L : ℝ) * (N₀ : ℝ) :=
      calc (R : ℝ) = dist (R : ℤ) (0 : ℤ) := by simp
        _ ≤ (K₁ : ℝ) * dist (e (R : ℤ)) (e 0) := (biLipschitzWith_iff_dist.mp he (R : ℤ) 0).1
        _ ≤ (L : ℝ) * (N₀ : ℝ) := mul_le_mul hK₁_le hde dist_nonneg hL_pos.le
    nlinarith
  have hex : ∃ t : ℕ, e (R : ℤ) ≤ e (-(t : ℤ)) := ⟨R, hR_le⟩
  let t : ℕ := Nat.find hex
  have ht_spec : e (R : ℤ) ≤ e (-(t : ℤ)) := Nat.find_spec hex
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have : e (R : ℤ) ≤ N₀ := by simpa [Nat.lt_one_iff.mp ht0, he0] using ht_spec
    exact not_lt_of_ge this hN₀_lt
  have ht_prev : e (-((t - 1 : ℕ) : ℤ)) < e (R : ℤ) :=
    not_le.mp (Nat.find_min hex (Nat.sub_lt ht_pos zero_lt_one))
  have hstep_dist : dist (-(t : ℤ)) (-((t - 1 : ℕ) : ℤ)) = 1 := by
    rw [Int.dist_eq, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_sub ht_pos, Nat.cast_one, show -(t : ℝ) - -((t : ℝ) - 1) = -1 by ring]
    norm_num
  have hstep_lip : dist (e (-(t : ℤ))) (e (-((t - 1 : ℕ) : ℤ))) ≤ (L : ℝ) := by
    have hlip := (biLipschitzWith_iff_dist.mp he (-(t : ℤ)) (-((t - 1 : ℕ) : ℤ))).2
    rw [hstep_dist, mul_one] at hlip
    exact hlip.trans hK₂_le
  have hclose : dist (e (R : ℤ)) (e (-(t : ℤ))) ≤ (L : ℝ) := by
    have h1 : (e (-((t - 1 : ℕ) : ℤ)) : ℝ) < (e (R : ℤ) : ℝ) := Nat.cast_lt.mpr ht_prev
    have h2 : (e (R : ℤ) : ℝ) ≤ (e (-(t : ℤ)) : ℝ) := Nat.cast_le.mpr ht_spec
    have hd1 : dist (e (R : ℤ)) (e (-(t : ℤ))) = (e (-(t : ℤ)) : ℝ) - (e (R : ℤ) : ℝ) := by
      rw [dist_comm, Nat.dist_eq, abs_of_nonneg (by linarith)]
    have hd2 : dist (e (-(t : ℤ))) (e (-((t - 1 : ℕ) : ℤ))) =
        (e (-(t : ℤ)) : ℝ) - (e (-((t - 1 : ℕ) : ℤ)) : ℝ) := by
      rw [Nat.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hfar : (R : ℝ) ≤ dist (R : ℤ) (-(t : ℤ)) := by
    rw [Int.dist_eq]
    have hRt : (0 : ℝ) ≤ (R : ℝ) + (t : ℝ) := by positivity
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
    push_cast; rw [sub_neg_eq_add, abs_of_nonneg hRt]; linarith
  have hR_le_sq : (R : ℝ) ≤ (L : ℝ) * (L : ℝ) :=
    calc (R : ℝ) ≤ dist (R : ℤ) (-(t : ℤ)) := hfar
      _ ≤ (K₁ : ℝ) * dist (e (R : ℤ)) (e (-(t : ℤ))) :=
        (biLipschitzWith_iff_dist.mp he (R : ℤ) (-(t : ℤ))).1
      _ ≤ (L : ℝ) * (L : ℝ) := mul_le_mul hK₁_le hclose dist_nonneg hL_pos.le
  nlinarith

private def natIsometryEquivPNat : ℕ ≃ᵢ {n : ℕ // 1 ≤ n} where
  toFun n := ⟨n + 1, Nat.le_add_left 1 n⟩
  invFun x := x.1 - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv x := Subtype.ext (Nat.sub_add_cancel x.2)
  isometry_toFun := Isometry.of_dist_eq fun m n ↦ by
    change dist (m + 1) (n + 1) = dist m n
    simp only [Nat.dist_eq, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]

/-- The positive natural numbers `{n : ℕ // 1 ≤ n}` (with the subspace metric inherited from `ℕ`)
are not bi-Lipschitz equivalent to `ℤ`. -/
theorem not_areBiLipschitzEquiv_pnat_int : ¬ AreBiLipschitzEquiv {n : ℕ // 1 ≤ n} ℤ :=
  fun h ↦ not_areBiLipschitzEquiv_nat_int
    ((AreBiLipschitzEquiv.ofIsometryEquiv natIsometryEquivPNat).trans h)

/-! ### 2. Group Structure, Isometric Translations, and Word Metrics on `Group.WithWordDist` -/

section WithWordDistGroup

variable {G : Type*} [Group G]

/-- Group structure on `Group.WithWordDist A` transported directly from `G` via `ofGroup` and
`toGroup`. -/
scoped instance instGroupWithWordDist (A : Set G) : Group (WithWordDist A) where
  one := .ofGroup 1
  mul x y := .ofGroup (x.toGroup * y.toGroup)
  inv x := .ofGroup x.toGroup⁻¹
  div x y := .ofGroup (x.toGroup / y.toGroup)
  npow n x := .ofGroup (x.toGroup ^ n)
  zpow z x := .ofGroup (x.toGroup ^ z)
  mul_assoc x y z := WithWordDist.ext (mul_assoc x.toGroup y.toGroup z.toGroup)
  one_mul x := WithWordDist.ext (one_mul x.toGroup)
  mul_one x := WithWordDist.ext (mul_one x.toGroup)
  npow_zero x := WithWordDist.ext (pow_zero x.toGroup)
  npow_succ n x := WithWordDist.ext (pow_succ x.toGroup n)
  inv_mul_cancel x := WithWordDist.ext (inv_mul_cancel x.toGroup)
  div_eq_mul_inv x y := WithWordDist.ext (div_eq_mul_inv x.toGroup y.toGroup)
  zpow_zero' x := WithWordDist.ext (DivInvMonoid.zpow_zero' x.toGroup)
  zpow_succ' n x := WithWordDist.ext (DivInvMonoid.zpow_succ' n x.toGroup)
  zpow_neg' n x := WithWordDist.ext (DivInvMonoid.zpow_neg' n x.toGroup)

section WithWordDistLemmas

variable {A : Set G}

@[scoped simp, grind =] lemma withWordDist_toGroup_one : (1 : WithWordDist A).toGroup = 1 := rfl
@[scoped simp, grind =] lemma withWordDist_toGroup_mul (x y : WithWordDist A) :
    (x * y).toGroup = x.toGroup * y.toGroup := rfl
@[scoped simp, grind =] lemma withWordDist_toGroup_inv (x : WithWordDist A) :
    x⁻¹.toGroup = x.toGroup⁻¹ := rfl
@[scoped simp, grind =] lemma withWordDist_toGroup_div (x y : WithWordDist A) :
    (x / y).toGroup = x.toGroup / y.toGroup := rfl
@[scoped simp, grind =] lemma withWordDist_toGroup_pow (x : WithWordDist A) (n : ℕ) :
    (x ^ n).toGroup = x.toGroup ^ n := rfl
@[scoped simp, grind =] lemma withWordDist_toGroup_zpow (x : WithWordDist A) (z : ℤ) :
    (x ^ z).toGroup = x.toGroup ^ z := rfl
@[scoped simp, grind =] lemma withWordDist_ofGroup_one :
    WithWordDist.ofGroup (A := A) 1 = 1 := rfl
@[scoped simp, grind =] lemma withWordDist_ofGroup_mul (g h : G) :
    WithWordDist.ofGroup (A := A) (g * h) = .ofGroup g * .ofGroup h := rfl
@[scoped simp, grind =] lemma withWordDist_ofGroup_inv (g : G) :
    WithWordDist.ofGroup (A := A) g⁻¹ = (.ofGroup g)⁻¹ := rfl
@[scoped simp, grind =] lemma withWordDist_ofGroup_div (g h : G) :
    WithWordDist.ofGroup (A := A) (g / h) = .ofGroup g / .ofGroup h := rfl
@[scoped simp, grind =] lemma withWordDist_ofGroup_pow (g : G) (n : ℕ) :
    WithWordDist.ofGroup (A := A) (g ^ n) = (.ofGroup g) ^ n := rfl
@[scoped simp, grind =] lemma withWordDist_ofGroup_zpow (g : G) (z : ℤ) :
    WithWordDist.ofGroup (A := A) (g ^ z) = (.ofGroup g) ^ z := rfl
@[scoped simp, grind =] lemma withWordDist_smul_def (x y : WithWordDist A) : x • y = x * y := rfl

/-- Canonical multiplicative isomorphism between `Group.WithWordDist A` and the underlying group
`G`. -/
def withWordDistMulEquiv (A : Set G) : WithWordDist A ≃* G where
  toFun := WithWordDist.toGroup
  invFun := WithWordDist.ofGroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `withWordDistMulEquiv`. -/
lemma withWordDistMulEquiv_def (A : Set G) :
    withWordDistMulEquiv A =
      { toFun := WithWordDist.toGroup
        invFun := WithWordDist.ofGroup
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] lemma withWordDistMulEquiv_apply (x : WithWordDist A) :
    withWordDistMulEquiv A x = x.toGroup := rfl
@[simp, grind =] lemma withWordDistMulEquiv_symm_apply (g : G) :
    (withWordDistMulEquiv A).symm g = .ofGroup g := rfl

end WithWordDistLemmas

end WithWordDistGroup

section ChangeGen

variable {G : Type*}

/-- Identity bijection between `Group.WithWordDist A` and `Group.WithWordDist B` across two
generating sets on the same carrier `G`. -/
def withWordDistChangeGenEquiv (A B : Set G) : WithWordDist A ≃ WithWordDist B where
  toFun x := .ofGroup x.toGroup
  invFun y := .ofGroup y.toGroup
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `withWordDistChangeGenEquiv`. -/
lemma withWordDistChangeGenEquiv_def (A B : Set G) :
    withWordDistChangeGenEquiv A B =
      { toFun := fun x ↦ .ofGroup x.toGroup
        invFun := fun y ↦ .ofGroup y.toGroup
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =] lemma withWordDistChangeGenEquiv_apply (A B : Set G) (x : WithWordDist A) :
    withWordDistChangeGenEquiv A B x = .ofGroup x.toGroup := rfl
@[simp, grind =] lemma withWordDistChangeGenEquiv_symm_apply (A B : Set G) (y : WithWordDist B) :
    (withWordDistChangeGenEquiv A B).symm y = .ofGroup y.toGroup := rfl

end ChangeGen

section WithWordDistMetric

variable {G : Type*} [Group G]

/-- Left multiplication on `Group.WithWordDist A` acts by isometries when `Subgroup.closure A = ⊤`.
-/
scoped instance instIsIsometricSMulWithWordDist (A : Set G) [Fact (Subgroup.closure A = ⊤)] :
    IsIsometricSMul (WithWordDist A) (WithWordDist A) where
  isometry_smul c := Isometry.of_dist_eq fun x y ↦ by
    simp only [withWordDist_smul_def, dist_withWordDist, withWordDist_toGroup_mul,
      wordDist_mul_left]

/-- Any two distinct elements of `Group.WithWordDist A` have word distance at least `1`. -/
theorem one_le_dist_withWordDist_of_ne (A : Set G) [hA : Fact (Subgroup.closure A = ⊤)]
    (x y : WithWordDist A) (hxy : x ≠ y) : 1 ≤ dist x y := by
  rw [dist_withWordDist, wordDist_def]
  have hne_one : x.toGroup⁻¹ * y.toGroup ≠ 1 := fun heq ↦
    hxy (WithWordDist.ext (inv_mul_eq_one.mp heq))
  have hmem : x.toGroup⁻¹ * y.toGroup ∈ Subgroup.closure A := hA.out ▸ Subgroup.mem_top _
  have hpos : 1 ≤ wordLength A (x.toGroup⁻¹ * y.toGroup) := by
    by_contra! hlt
    exact hne_one ((wordLength_eq_zero_iff hmem).mp (Nat.lt_one_iff.mp hlt))
  exact_mod_cast hpos

/-- The ambient carrier `Set.univ` of `Group.WithWordDist A` is `1`-separated. -/
theorem isSeparatedBy_one_univ_withWordDist (A : Set G) [Fact (Subgroup.closure A = ⊤)] :
    _root_.Metric.IsSeparatedBy 1 (Set.univ : Set (WithWordDist A)) :=
  _root_.Metric.isSeparatedBy_iff.mpr fun x _ y _ hxy ↦ one_le_dist_withWordDist_of_ne A x y hxy

/-- The ambient carrier `Set.univ` of `Group.WithWordDist A` is uniformly separated. -/
theorem isUniformlySeparated_univ_withWordDist (A : Set G) [Fact (Subgroup.closure A = ⊤)] :
    _root_.Metric.IsUniformlySeparated (Set.univ : Set (WithWordDist A)) :=
  (isSeparatedBy_one_univ_withWordDist A).isUniformlySeparated one_pos

/-- For any two finite generating sets `A, B ⊆ G`, the identity change-of-generators bijection
`withWordDistChangeGenEquiv A B` is bi-Lipschitz for some positive distortion constants. -/
theorem exists_biLipschitzWith_changeGenEquiv (A B : Set G)
    [hA : Fact (Subgroup.closure A = ⊤)] [hB : Fact (Subgroup.closure B = ⊤)]
    (hA_fin : A.Finite) (hB_fin : B.Finite) :
    ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ (withWordDistChangeGenEquiv A B) := by
  obtain ⟨K₁, _, hK₁⟩ := exists_wordLength_le_mul_wordLength hB.out hB_fin hA.out
  obtain ⟨K₂, _, hK₂⟩ := exists_wordLength_le_mul_wordLength hA.out hA_fin hB.out
  refine ⟨(K₁ : ℝ≥0), (K₂ : ℝ≥0), biLipschitzWith_iff_dist.mpr fun x y ↦ ?_⟩
  simp only [withWordDistChangeGenEquiv_apply, dist_withWordDist, wordDist_def, NNReal.coe_natCast]
  exact ⟨by exact_mod_cast hK₁ (x.toGroup⁻¹ * y.toGroup),
    by exact_mod_cast hK₂ (x.toGroup⁻¹ * y.toGroup)⟩

end WithWordDistMetric

/-! ### 2a. Conjugation-Invariant Generating Sets and Right-Invariant Word Metrics -/

section ConjugationInvariant

variable {G : Type*} [Group G]

private lemma conj_mem_symmUnit {A : Set G} (hConj : ∀ (g : G), ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (g : G) {s : G} (hs : s ∈ symmUnit A) : g * s * g⁻¹ ∈ symmUnit A := by
  rcases mem_symmUnit_iff.mp hs with hA | hinv | rfl
  · exact subset_symmUnit A (hConj g s hA)
  · refine mem_symmUnit_iff.mpr (Or.inr (Or.inl ?_))
    rw [show (g * s * g⁻¹)⁻¹ = g * s⁻¹ * g⁻¹ by group]
    exact hConj g s⁻¹ hinv
  · simp

private lemma conj_list_prod (g : G) :
    ∀ w : List G, (w.map fun s ↦ g * s * g⁻¹).prod = g * w.prod * g⁻¹
  | [] => by simp
  | s :: t => by rw [List.map_cons, List.prod_cons, List.prod_cons, conj_list_prod g t]; group

private lemma isWordOver_conj {A : Set G} (hConj : ∀ (g : G), ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (g : G) {w : List G} {x : G} (hw : Monoid.IsWordOver (symmUnit A) w x) :
    Monoid.IsWordOver (symmUnit A) (w.map fun s ↦ g * s * g⁻¹) (g * x * g⁻¹) :=
  ⟨fun _ hu ↦ let ⟨s, hs, hsu⟩ := List.mem_map.mp hu; hsu ▸ conj_mem_symmUnit hConj g (hw.1 s hs),
    by rw [conj_list_prod, hw.2]⟩

private lemma wordLength_conj_le {A : Set G} (hConj : ∀ (g : G), ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (g x : G) : wordLength A (g * x * g⁻¹) ≤ wordLength A x := by
  by_cases hx : x ∈ Submonoid.closure (symmUnit A)
  · obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hx
    exact (Monoid.setWordLength_le_length (isWordOver_conj hConj g hw)).trans_eq
      (by simp [hlen, wordLength_def])
  · have hgx : g * x * g⁻¹ ∉ Submonoid.closure (symmUnit A) := fun hmem ↦ by
      obtain ⟨w, hw⟩ := Monoid.mem_closure_iff_exists_isWordOver.mp hmem
      have hw' := isWordOver_conj hConj g⁻¹ hw
      rw [show g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x by group] at hw'
      exact hx hw'.mem_closure
    rw [wordLength_def, Monoid.setWordLength_eq_zero_of_notMem_closure hgx]
    exact Nat.zero_le _

/-- When `A ⊆ G` is invariant under conjugation, `Group.wordLength A` is conjugation-invariant:
`|g x g⁻¹|_A = |x|_A` for all `g, x : G`. -/
theorem wordLength_conj_eq {A : Set G} (hConj : ∀ (g : G), ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (g x : G) : wordLength A (g * x * g⁻¹) = wordLength A x := by
  refine le_antisymm (wordLength_conj_le hConj g x) ?_
  have hrev := wordLength_conj_le hConj g⁻¹ (g * x * g⁻¹)
  rwa [show g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x by group] at hrev

/-- When `A ⊆ G` is invariant under conjugation, `Group.wordDist A` is right-invariant:
`wordDist A (x * z) (y * z) = wordDist A x y` for all `z, x, y : G`. -/
theorem wordDist_mul_right {A : Set G} (hConj : ∀ (g : G), ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (z x y : G) : wordDist A (x * z) (y * z) = wordDist A x y := by
  rw [wordDist_def, wordDist_def, show (x * z)⁻¹ * (y * z) = z⁻¹ * (x⁻¹ * y) * (z⁻¹)⁻¹ by group,
    wordLength_conj_eq hConj]

/-- When `A ⊆ G` is a conjugation-invariant generating set of `G`, right multiplication on
`Group.WithWordDist A` (expressed via `MulOpposite`) acts by isometries. -/
theorem isIsometricSMul_op_withWordDist (A : Set G) [Fact (Subgroup.closure A = ⊤)]
    (hConj : ∀ (g : G), ∀ a ∈ A, g * a * g⁻¹ ∈ A) :
    IsIsometricSMul (WithWordDist A)ᵐᵒᵖ (WithWordDist A) where
  isometry_smul c := Isometry.of_dist_eq fun x y ↦ by
    simp only [MulOpposite.smul_eq_mul_unop, dist_withWordDist, withWordDist_toGroup_mul]
    exact wordDist_mul_right hConj (MulOpposite.unop c).toGroup x.toGroup y.toGroup

end ConjugationInvariant

/-! ### 2b. Standard Word Metric on `Multiplicative ℤ` -/

section IntWordMetric

/-- `Group.intSymmetricGenSet` generates `Multiplicative ℤ`. -/
scoped instance instFactClosureIntSymmetricGenSet :
    Fact (Subgroup.closure intSymmetricGenSet = ⊤) :=
  ⟨isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top⟩

private lemma natAbs_toAdd_prod_le_length :
    ∀ {w : List (Multiplicative ℤ)}, (∀ a ∈ w, a ∈ symmUnit intSymmetricGenSet) →
      (Multiplicative.toAdd w.prod).natAbs ≤ w.length
  | [], _ => by simp
  | a :: t, hw => by
    rw [List.prod_cons, toAdd_mul, List.length_cons]
    have ha_le : (Multiplicative.toAdd a).natAbs ≤ 1 := by
      rcases mem_symmUnit_iff.mp (hw a List.mem_cons_self) with hA | hinv | rfl
      · rcases mem_intSymmetricGenSet.mp hA with rfl | rfl <;> simp
      · rcases mem_intSymmetricGenSet.mp hinv with h1 | h1
        · rw [show a = Multiplicative.ofAdd (-1) by rw [← inv_inv a, h1, ← ofAdd_neg]]; simp
        · rw [show a = Multiplicative.ofAdd 1 by rw [← inv_inv a, h1, ← ofAdd_neg, neg_neg]]; simp
      · simp
    have ht_le := natAbs_toAdd_prod_le_length fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    have htri := Int.natAbs_add_le (Multiplicative.toAdd a) (Multiplicative.toAdd t.prod)
    omega

/-- The word length of `x : Multiplicative ℤ` with respect to `Group.intSymmetricGenSet` (`{±1}`)
equals `|Multiplicative.toAdd x|`. -/
theorem wordLength_intSymmetricGenSet (x : Multiplicative ℤ) :
    wordLength intSymmetricGenSet x = (Multiplicative.toAdd x).natAbs := by
  apply le_antisymm
  · set z := Multiplicative.toAdd x
    rcases le_or_gt 0 z with hz | hz
    · have hx_eq : x = (Multiplicative.ofAdd (1 : ℤ)) ^ z.natAbs := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, Int.natAbs_of_nonneg hz, ofAdd_toAdd]
      rw [hx_eq]
      exact wordLength_le_of_mem_symmUnit_pow (Set.pow_mem_pow (subset_symmUnit _ (by simp)))
    · have hx_eq : x = (Multiplicative.ofAdd (-1 : ℤ)) ^ z.natAbs := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, Int.ofNat_natAbs_of_nonpos hz.le, neg_mul_neg, mul_one,
          ofAdd_toAdd]
      rw [hx_eq]
      exact wordLength_le_of_mem_symmUnit_pow (Set.pow_mem_pow (subset_symmUnit _ (by simp)))
  · have hcl : x ∈ Submonoid.closure (symmUnit intSymmetricGenSet) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
        instFactClosureIntSymmetricGenSet.out]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    have hle := natAbs_toAdd_prod_le_length hw.1
    rwa [hw.2, hlen, ← wordLength_def] at hle

private lemma cast_natAbs_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rcases le_total 0 z with hz | hz
  · have hcast : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := by rw [Int.ofNat_natAbs_of_nonneg hz]
    have hnn : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [← Int.cast_natCast, hcast, abs_of_nonneg hnn]
  · have hcast : ((z.natAbs : ℤ) : ℝ) = -(z : ℝ) := by
      rw [Int.ofNat_natAbs_of_nonpos hz, Int.cast_neg]
    have hnp : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [← Int.cast_natCast, hcast, abs_of_nonpos hnp]

/-- Isometric equivalence between `Group.WithWordDist Group.intSymmetricGenSet` and `(ℤ, |· - ·|)`
given by `x ↦ Multiplicative.toAdd x.toGroup`. -/
noncomputable def withWordDistIntIsometryEquiv : WithWordDist intSymmetricGenSet ≃ᵢ ℤ where
  toFun x := Multiplicative.toAdd x.toGroup
  invFun z := .ofGroup (Multiplicative.ofAdd z)
  left_inv x := WithWordDist.ext (ofAdd_toAdd x.toGroup)
  right_inv z := toAdd_ofAdd z
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Int.dist_eq, dist_withWordDist, wordDist_def, wordLength_intSymmetricGenSet]
    simp only [toAdd_mul, toAdd_inv]
    rw [show -Multiplicative.toAdd x.toGroup + Multiplicative.toAdd y.toGroup =
      -(Multiplicative.toAdd x.toGroup - Multiplicative.toAdd y.toGroup) by ring,
      Int.natAbs_neg, cast_natAbs_eq_abs, Int.cast_sub]

/-- Definitional unfolding of `withWordDistIntIsometryEquiv`. -/
lemma withWordDistIntIsometryEquiv_def :
    (withWordDistIntIsometryEquiv : WithWordDist intSymmetricGenSet → ℤ) =
      fun x ↦ Multiplicative.toAdd x.toGroup := rfl

@[simp, grind =] lemma withWordDistIntIsometryEquiv_apply
    (x : WithWordDist intSymmetricGenSet) :
    withWordDistIntIsometryEquiv x = Multiplicative.toAdd x.toGroup := rfl

@[simp, grind =] lemma withWordDistIntIsometryEquiv_symm_apply (z : ℤ) :
    withWordDistIntIsometryEquiv.symm z = .ofGroup (Multiplicative.ofAdd z) := rfl

end IntWordMetric

/-! ### 2c. Free-Group Word Metric and Forward-Orbit Bi-Lipschitz Geometry -/

/-- The canonical free basis `Set.range FreeGroup.of` generates `FreeGroup S`. -/
scoped instance instFactClosureRangeOf (S : Type*) :
    Fact (Subgroup.closure (Set.range (FreeGroup.of : S → FreeGroup S)) = ⊤) :=
  ⟨FreeGroup.closure_range_of S⟩

private lemma isWordOver_mk {S : Type*} :
    ∀ L : List (S × Bool),
      Monoid.IsWordOver (symmUnit (Set.range (FreeGroup.of : S → FreeGroup S)))
        (L.map fun p ↦ cond p.2 (FreeGroup.of p.1) (FreeGroup.of p.1)⁻¹) (FreeGroup.mk L)
  | [] => ⟨fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
  | (s, b) :: t => by
    rw [List.map_cons, show FreeGroup.mk ((s, b) :: t) =
      FreeGroup.mk [(s, b)] * FreeGroup.mk t by
      rw [FreeGroup.mul_mk, List.singleton_append]]
    cases b
    · exact (isWordOver_mk t).cons
        (inv_mem_symmUnit_of_mem
          (subset_symmUnit (Set.range (FreeGroup.of : S → FreeGroup S)) ⟨s, rfl⟩))
    · exact (isWordOver_mk t).cons
        (subset_symmUnit (Set.range (FreeGroup.of : S → FreeGroup S)) ⟨s, rfl⟩)

private lemma norm_prod_le_length {S : Type*} [DecidableEq S] :
    ∀ {w : List (FreeGroup S)},
      (∀ a ∈ w, a ∈ symmUnit (Set.range (FreeGroup.of : S → FreeGroup S))) →
        FreeGroup.norm w.prod ≤ w.length
  | [], _ => by simp
  | a :: t, hw => by
    rw [List.prod_cons, List.length_cons]
    have ha_le : FreeGroup.norm a ≤ 1 := by
      rcases mem_symmUnit_iff.mp (hw a List.mem_cons_self) with ⟨s, rfl⟩ | ⟨s, hs⟩ | rfl
      · simp
      · rw [show a = (FreeGroup.of s)⁻¹ by rw [← inv_inv a, ← hs],
          FreeGroup.norm_inv_eq, FreeGroup.norm_of]
      · simp
    have ht_le := norm_prod_le_length fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    exact (FreeGroup.norm_mul_le a t.prod).trans (by omega)

/-- With respect to the canonical free generating set `Set.range FreeGroup.of`, the group word
length of any `g : FreeGroup S` coincides with the length `(FreeGroup.toWord g).length` of its
unique reduced word. -/
theorem wordLength_range_of {S : Type*} [DecidableEq S] (g : FreeGroup S) :
    wordLength (Set.range (FreeGroup.of : S → FreeGroup S)) g = (FreeGroup.toWord g).length := by
  set S_F : Set (FreeGroup S) := Set.range (FreeGroup.of : S → FreeGroup S)
  apply le_antisymm
  · have hw := isWordOver_mk g.toWord
    rw [FreeGroup.mk_toWord] at hw
    exact (Monoid.setWordLength_le_length hw).trans_eq (List.length_map _)
  · have hcl : g ∈ Submonoid.closure (symmUnit S_F) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
        (instFactClosureRangeOf S).out]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    have hle := norm_prod_le_length hw.1
    rwa [hw.2, hlen] at hle

/-- In `FreeGroup S` equipped with the standard word metric over `Set.range FreeGroup.of`, every
nontrivial forward cyclic semigroup orbit `{g ^ n * p | n : ℕ}` (`g ≠ 1`) is bi-Lipschitz
equivalent to `ℕ`. -/
theorem areBiLipschitzEquiv_range_pow_mul_nat {S : Type*} {g : FreeGroup S} (hg : g ≠ 1)
    (p : FreeGroup S) :
    AreBiLipschitzEquiv
      (Set.range fun n : ℕ ↦
        (WithWordDist.ofGroup (A := Set.range (FreeGroup.of : S → FreeGroup S)) g) ^ n *
          .ofGroup p)
      ℕ := by
  classical
  set S_F : Set (FreeGroup S) := Set.range (FreeGroup.of : S → FreeGroup S)
  let h : FreeGroup S := p⁻¹ * g * p
  have hh_ne : h ≠ 1 := fun hh1 ↦ hg <| by
    calc g = p * h * p⁻¹ := by dsimp [h]; group
      _ = p * 1 * p⁻¹ := by rw [hh1]
      _ = 1 := by group
  let c : ℕ := (FreeGroup.reduceCyclically.conjugator h.toWord).length
  let ℓ : ℕ := (FreeGroup.reduceCyclically h.toWord).length
  have hℓ_pos : 1 ≤ ℓ :=
    Nat.succ_le_of_lt (FreeGroup.length_reduceCyclically_toWord_pos_iff.mpr hh_ne)
  let φ : ℕ → WithWordDist S_F := fun n ↦ (.ofGroup g) ^ n * .ofGroup p
  have hpow_conj : ∀ k : ℕ, h ^ k = p⁻¹ * g ^ k * p := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ]; dsimp [h]; group
  have hstep : ∀ {m n : ℕ}, m ≤ n →
      dist m n ≤ (1 : ℝ≥0) * dist (φ m) (φ n) ∧
        dist (φ m) (φ n) ≤ ((2 * c + ℓ : ℕ) : ℝ≥0) * dist m n := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · set k : ℕ := n - m
      have hk_pos : 0 < k := Nat.sub_pos_of_lt hlt
      have hn_eq : n = m + k := (Nat.add_sub_of_le hmn).symm
      have hdist_mn : dist m n = (k : ℝ) := by
        rw [dist_comm, Nat.dist_eq, hn_eq, Nat.cast_add, add_sub_cancel_left,
          abs_of_nonneg (Nat.cast_nonneg k)]
      have hprod_eq : (φ m).toGroup⁻¹ * (φ n).toGroup = h ^ k := by
        simp only [φ, withWordDist_toGroup_mul, withWordDist_toGroup_pow, hn_eq, pow_add, hpow_conj]
        group
      have hdist_φ : dist (φ m) (φ n) = ((2 * c + k * ℓ : ℕ) : ℝ) := by
        rw [dist_withWordDist, wordDist_def, hprod_eq, wordLength_range_of]
        exact_mod_cast FreeGroup.norm_pow_eq h hk_pos
      rw [hdist_mn, hdist_φ, NNReal.coe_one, one_mul, NNReal.coe_natCast]
      have hlo_nat : k ≤ 2 * c + k * ℓ := by
        have := Nat.mul_le_mul_left k hℓ_pos; omega
      have hhi_nat : 2 * c + k * ℓ ≤ (2 * c + ℓ) * k := by
        have := Nat.mul_le_mul_left (2 * c) hk_pos
        have : (2 * c + ℓ) * k = 2 * c * k + k * ℓ := by ring
        omega
      exact ⟨by exact_mod_cast hlo_nat, by exact_mod_cast hhi_nat⟩
  have hbi : BiLipschitzWith 1 ((2 * c + ℓ : ℕ) : ℝ≥0) φ := by
    refine biLipschitzWith_iff_dist.mpr fun m n ↦ ?_
    rcases le_total m n with hmn | hnm
    · exact hstep hmn
    · obtain ⟨h1, h2⟩ := hstep hnm
      rw [dist_comm n m, dist_comm (φ n) (φ m)] at h1 h2
      exact ⟨h1, h2⟩
  exact (AreBiLipschitzEquiv.range_of_biLipschitzWith hbi).symm

/-- In `FreeGroup S` equipped with the standard word metric over `Set.range FreeGroup.of`, every
nontrivial positive-exponent orbit `{g ^ n * p | 1 ≤ n}` (`g ≠ 1`) is bi-Lipschitz equivalent to
`ℕ`. -/
theorem areBiLipschitzEquiv_pnatOrbit_nat {S : Type*} {g : FreeGroup S} (hg : g ≠ 1)
    (p : FreeGroup S) :
    AreBiLipschitzEquiv
      {y : WithWordDist (Set.range (FreeGroup.of : S → FreeGroup S)) |
        ∃ n : ℕ, 1 ≤ n ∧ (.ofGroup g) ^ n * .ofGroup p = y}
      ℕ := by
  set S_F : Set (FreeGroup S) := Set.range (FreeGroup.of : S → FreeGroup S)
  have hset : {y : WithWordDist S_F | ∃ n : ℕ, 1 ≤ n ∧ (.ofGroup g) ^ n * .ofGroup p = y} =
      Set.range (fun m : ℕ ↦ (WithWordDist.ofGroup (A := S_F) g) ^ m * .ofGroup (g * p)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n - 1, by
        rw [withWordDist_ofGroup_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, Nat.le_add_left 1 m, by
        rw [pow_succ, mul_assoc, withWordDist_ofGroup_mul]⟩
  rw [hset]
  exact areBiLipschitzEquiv_range_pow_mul_nat hg (g * p)

/-- For any finitely generated free group `FreeGroup S` (`[Finite S]`) and any finite generating set
`A ⊆ FreeGroup S`, no forward semigroup orbit `{g ^ n * x | n : ℕ}` in `Group.WithWordDist A` is
bi-Lipschitz equivalent to `ℤ`. -/
theorem not_areBiLipschitzEquiv_range_pow_mul_int {S : Type*} [Finite S]
    (A : Set (FreeGroup S)) [Fact (Subgroup.closure A = ⊤)] (hA_fin : A.Finite)
    (g x : WithWordDist A) :
    ¬ AreBiLipschitzEquiv (Set.range fun n : ℕ ↦ g ^ n * x) ℤ := by
  intro hZ
  by_cases hg1 : g.toGroup = 1
  · have hg_eq : g = 1 := WithWordDist.ext hg1
    have hsub : (Set.range fun n : ℕ ↦ g ^ n * x).Subsingleton := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; simp [hg_eq]
    have hfin : Finite (Set.range fun n : ℕ ↦ g ^ n * x) := hsub.finite
    have hinf : Infinite (Set.range fun n : ℕ ↦ g ^ n * x) := hZ.infinite_iff.mpr inferInstance
    exact not_finite (Set.range fun n : ℕ ↦ g ^ n * x)
  · set S_F : Set (FreeGroup S) := Set.range (FreeGroup.of : S → FreeGroup S)
    obtain ⟨K₁, K₂, hbi⟩ :=
      exists_biLipschitzWith_changeGenEquiv A S_F hA_fin (Set.finite_range FreeGroup.of)
    let U : Set (WithWordDist A) := Set.range fun n : ℕ ↦ g ^ n * x
    have himg_eq : withWordDistChangeGenEquiv A S_F '' U =
        Set.range (fun n : ℕ ↦
          (WithWordDist.ofGroup (A := S_F) g.toGroup) ^ n * .ofGroup x.toGroup) := by
      ext y
      simp only [U, Set.mem_image, Set.mem_range, exists_exists_eq_and,
        withWordDistChangeGenEquiv_apply, withWordDist_toGroup_mul, withWordDist_toGroup_pow,
        withWordDist_ofGroup_mul, withWordDist_ofGroup_pow]
    have hU_img : AreBiLipschitzEquiv U (withWordDistChangeGenEquiv A S_F '' U) :=
      AreBiLipschitzEquiv.image_of_biLipschitzWith hbi U
    rw [himg_eq] at hU_img
    exact not_areBiLipschitzEquiv_nat_int
      ((hU_img.trans (areBiLipschitzEquiv_range_pow_mul_nat hg1 x.toGroup)).symm.trans hZ)

/-- For any finitely generated free group `FreeGroup S` (`[Finite S]`) and any finite generating set
`A ⊆ FreeGroup S`, no positive-exponent forward orbit `{g ^ n * x | 1 ≤ n}` in
`Group.WithWordDist A` is bi-Lipschitz equivalent to `ℤ`. -/
theorem not_areBiLipschitzEquiv_pnatOrbit_int {S : Type*} [Finite S]
    (A : Set (FreeGroup S)) [Fact (Subgroup.closure A = ⊤)] (hA_fin : A.Finite)
    (g x : WithWordDist A) :
    ¬ AreBiLipschitzEquiv {y : WithWordDist A | ∃ n : ℕ, 1 ≤ n ∧ g ^ n * x = y} ℤ := by
  have hset : {y : WithWordDist A | ∃ n : ℕ, 1 ≤ n ∧ g ^ n * x = y} =
      Set.range (fun m : ℕ ↦ g ^ m * (g * x)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun ⟨n, hn, hy⟩ ↦ ⟨n - 1, by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn, hy]⟩,
      fun ⟨m, hy⟩ ↦ ⟨m + 1, Nat.le_add_left 1 m, by rw [pow_succ, mul_assoc, hy]⟩⟩
  rw [hset]
  exact not_areBiLipschitzEquiv_range_pow_mul_int A hA_fin g (g * x)

/-- For any normal subgroup `N` of `FreeGroup S`, the quotient image
`Set.range (QuotientGroup.mk' N ∘ FreeGroup.of)` generates `FreeGroup S ⧸ N`. -/
scoped instance instFactClosureRangeQuotientMk (S : Type*) (N : Subgroup (FreeGroup S)) [N.Normal] :
    Fact (Subgroup.closure
      (Set.range (QuotientGroup.mk' N ∘ (FreeGroup.of : S → FreeGroup S))) = ⊤) := by
  refine ⟨?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of]
  exact eq_top_iff.mpr fun y _ ↦
    let ⟨x, hx⟩ := QuotientGroup.mk'_surjective N y; ⟨x, Subgroup.mem_top x, hx⟩

/-! ### 2d. Quotient Word-Metric Contraction and Geodesic Lifts -/

section QuotientWordMetric

variable {S : Type*}

private lemma map_quotient_mem_symmUnit (N : Subgroup (FreeGroup S)) [N.Normal] {a : FreeGroup S}
    (ha : a ∈ symmUnit (Set.range (FreeGroup.of : S → FreeGroup S))) :
    QuotientGroup.mk' N a ∈
      symmUnit (Set.range (QuotientGroup.mk' N ∘ (FreeGroup.of : S → FreeGroup S))) := by
  rcases mem_symmUnit_iff.mp ha with ⟨s, rfl⟩ | ⟨s, hs⟩ | rfl
  · exact subset_symmUnit _ ⟨s, rfl⟩
  · refine mem_symmUnit_iff.mpr (Or.inr (Or.inl ?_))
    rw [← map_inv, ← hs]; exact ⟨s, rfl⟩
  · rw [map_one]; exact one_mem_symmUnit _

private lemma exists_lift_word_symmUnit (N : Subgroup (FreeGroup S)) [N.Normal] :
    ∀ {u : List (FreeGroup S ⧸ N)},
      (∀ b ∈ u, b ∈ symmUnit
        (Set.range (QuotientGroup.mk' N ∘ (FreeGroup.of : S → FreeGroup S)))) →
      ∃ w : List (FreeGroup S),
        (∀ a ∈ w, a ∈ symmUnit (Set.range (FreeGroup.of : S → FreeGroup S))) ∧
        w.length = u.length ∧ QuotientGroup.mk' N w.prod = u.prod
  | [], _ => ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, rfl, map_one _⟩
  | b :: t, hu => by
    obtain ⟨w', hw', hlen', hprod'⟩ :=
      exists_lift_word_symmUnit N fun x hx ↦ hu x (List.mem_cons_of_mem b hx)
    have hlift_b : ∃ a ∈ symmUnit (Set.range (FreeGroup.of : S → FreeGroup S)),
        QuotientGroup.mk' N a = b := by
      rcases mem_symmUnit_iff.mp (hu b List.mem_cons_self) with ⟨s, rfl⟩ | ⟨s, hs⟩ | rfl
      · exact ⟨FreeGroup.of s,
          subset_symmUnit (Set.range (FreeGroup.of : S → FreeGroup S)) ⟨s, rfl⟩, rfl⟩
      · refine ⟨(FreeGroup.of s)⁻¹,
          inv_mem_symmUnit_of_mem
            (subset_symmUnit (Set.range (FreeGroup.of : S → FreeGroup S)) ⟨s, rfl⟩), ?_⟩
        dsimp only [Function.comp_apply] at hs; rw [map_inv, hs, inv_inv]
      · exact ⟨1, one_mem_symmUnit _, map_one _⟩
    obtain ⟨a, ha, hab⟩ := hlift_b
    exact ⟨a :: w', fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hw' x), by simp [hlen'],
      by rw [List.prod_cons, List.prod_cons, map_mul, hab, hprod']⟩

/-- The quotient projection `QuotientGroup.mk' N : FreeGroup S →* FreeGroup S ⧸ N` does not
increase word length with respect to `Set.range FreeGroup.of` and its image. -/
theorem wordLength_quotient_le (N : Subgroup (FreeGroup S)) [N.Normal] (x : FreeGroup S) :
    wordLength (Set.range (QuotientGroup.mk' N ∘ (FreeGroup.of : S → FreeGroup S)))
      (QuotientGroup.mk' N x) ≤
      wordLength (Set.range (FreeGroup.of : S → FreeGroup S)) x := by
  set S_F : Set (FreeGroup S) := Set.range (FreeGroup.of : S → FreeGroup S)
  have hcl : x ∈ Submonoid.closure (symmUnit S_F) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
      (instFactClosureRangeOf S).out]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  have hw_q : Monoid.IsWordOver
      (symmUnit (Set.range (QuotientGroup.mk' N ∘ (FreeGroup.of : S → FreeGroup S))))
      (w.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N x) :=
    ⟨fun _ hb ↦
      let ⟨a, ha, hab⟩ := List.mem_map.mp hb; hab ▸ map_quotient_mem_symmUnit N (hw.1 a ha),
      by rw [← map_list_prod, hw.2]⟩
  exact (Monoid.setWordLength_le_length hw_q).trans_eq (by simp [hlen, wordLength_def])

/-- The quotient homomorphism `q = QuotientGroup.mk' N : FreeGroup S →* FreeGroup S ⧸ N` is
`1`-Lipschitz from `wordDist` over `Set.range FreeGroup.of` to `wordDist` over
`Set.range (q ∘ FreeGroup.of)`. -/
theorem wordDist_quotient_le (N : Subgroup (FreeGroup S)) [N.Normal] (g h : FreeGroup S) :
    wordDist (Set.range (QuotientGroup.mk' N ∘ (FreeGroup.of : S → FreeGroup S)))
      (QuotientGroup.mk' N g) (QuotientGroup.mk' N h) ≤
      wordDist (Set.range (FreeGroup.of : S → FreeGroup S)) g h := by
  rw [wordDist_def, wordDist_def, ← map_inv, ← map_mul]
  exact_mod_cast wordLength_quotient_le N (g⁻¹ * h)

/-- **Quotient word-metric geodesic lift**: for every `g : FreeGroup S` and `y : FreeGroup S ⧸ N`,
there exists a lift `h : FreeGroup S` of `y` under `q = QuotientGroup.mk' N` whose free-group word
distance to `g` equals the quotient word distance `wordDist S_G (q g) y`. -/
theorem exists_quotient_eq_and_wordDist_eq {N : Subgroup (FreeGroup S)} [N.Normal]
    (g : FreeGroup S) (y : FreeGroup S ⧸ N) :
    ∃ h : FreeGroup S, QuotientGroup.mk' N h = y ∧
      wordDist (Set.range (FreeGroup.of : S → FreeGroup S)) g h =
        wordDist (Set.range (QuotientGroup.mk' N ∘ (FreeGroup.of : S → FreeGroup S)))
          (QuotientGroup.mk' N g) y := by
  set q := QuotientGroup.mk' N
  set S_F : Set (FreeGroup S) := Set.range (FreeGroup.of : S → FreeGroup S)
  set S_G : Set (FreeGroup S ⧸ N) := Set.range (q ∘ (FreeGroup.of : S → FreeGroup S))
  have hcl : (q g)⁻¹ * y ∈ Submonoid.closure (symmUnit S_G) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
      (instFactClosureRangeQuotientMk S N).out]
    trivial
  obtain ⟨u, hu, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  obtain ⟨w, hw, hw_len, hw_prod⟩ := exists_lift_word_symmUnit N hu.1
  have hq_eq : q (g * w.prod) = y := by rw [map_mul, hw_prod, hu.2, mul_inv_cancel_left]
  refine ⟨g * w.prod, hq_eq, le_antisymm ?_ (hq_eq ▸ wordDist_quotient_le N g (g * w.prod))⟩
  rw [wordDist_def, wordDist_def, inv_mul_cancel_left]
  have hle : wordLength S_F w.prod ≤ wordLength S_G ((q g)⁻¹ * y) :=
    (Monoid.setWordLength_le_length ⟨hw, rfl⟩).trans_eq
      (hw_len.trans (hlen.trans (wordLength_def S_G _).symm))
  exact_mod_cast hle

end QuotientWordMetric

/-! ### 3. Finite-Rank Operator Kernel Approximation -/

/-- **Finite-rank operator kernel approximation**: if `A : X →L[ℝ] Y` is a continuous `ℝ`-linear
operator from a seminormed space `X` into a normed space `Y` with finite-dimensional range, there
exists a constant `C > 0` such that every `x : X` admits `u ∈ LinearMap.ker A` satisfying
`‖x - u‖ ≤ C * ‖A x‖`. -/
theorem exists_mem_ker_norm_sub_le
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range (A : X →ₗ[ℝ] Y))] :
    ∃ C > 0, ∀ x : X, ∃ u ∈ LinearMap.ker (A : X →ₗ[ℝ] Y), ‖x - u‖ ≤ C * ‖A x‖ := by
  classical
  let R := LinearMap.range (A : X →ₗ[ℝ] Y)
  let b := Module.finBasis ℝ R
  let e : Fin (Module.finrank ℝ R) → X := fun i ↦ Classical.choose (b i).2
  have he : ∀ i, A (e i) = (b i).1 := fun i ↦ Classical.choose_spec (b i).2
  let S : R →ₗ[ℝ] X := b.constr ℝ e
  have hAS_comp : A.toLinearMap.comp S = R.subtype := b.ext fun i ↦ by simp [S, he]
  have hAS : ∀ y : R, A (S y) = y.1 := fun y ↦ LinearMap.congr_fun hAS_comp y
  let S_cont : R →L[ℝ] X := S.toContinuousLinearMap
  refine ⟨‖S_cont‖ + 1, by positivity, fun x ↦ ?_⟩
  let y : R := ⟨A x, LinearMap.mem_range_self (A : X →ₗ[ℝ] Y) x⟩
  refine ⟨x - S y, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    change A (x - S y) = 0
    rw [map_sub, hAS y, sub_self]
  · have hsub : x - (x - S y) = S_cont y := by change x - (x - S y) = S y; abel
    rw [hsub]
    calc ‖S_cont y‖ ≤ ‖S_cont‖ * ‖y‖ := S_cont.le_opNorm y
      _ = ‖S_cont‖ * ‖A x‖ := rfl
      _ ≤ (‖S_cont‖ + 1) * ‖A x‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg (A x))

end Papers.arxiv_2506_06770
