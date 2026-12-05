module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Kharitonov, Argam Ohanyan,
   "Topological cones and positively polarizable hyperbolic norms", arXiv:2508.17052,
   https://arxiv.org/abs/2508.17052v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2508_17052.TopologicalCones
public import Papers.arxiv_2508_17052.HyperbolicNorms
public import Papers.arxiv_2508_17052.LorentzianSpaces
/-!
# Lorentzianity of Inner Products Induced by Hyperbolic Norms
This module formalizes the interplay between positively polarizable hyperbolic norms on real linear
cones and Lorentzian symmetric bilinear forms on their Grothendieck spans from Ethan Kharitonov and
Argam Ohanyan, *Topological cones and positively polarizable hyperbolic norms*
(`arXiv:2508.17052v2`, Section 3.2).
Given a finite-valued positively polarizable hyperbolic norm `N` on a real linear cone `F`, we show
that `F` embeds into the causal future of every vector `toSpan ℝ t` (`t : F`) with respect to
`N.inducedBilin` while `-F` embeds into the causal past. Conversely, for any Lorentzian bilinear
form `B` on an arbitrary real vector space `V` and any timelike vector `t` (`0 < B t t`), the causal
future cone `B.causalFutureCone hL ht` is a proper (`IsZeroSumFree`) cone carrying a canonical
finite, positively polarizable, non-trivial, strictly hyperbolic norm
`B.causalFutureHyperbolicNorm hL ht`, and its Grothendieck span is canonically `ℝ`-linearly
isomorphic to `V` via `B.causalFutureSpanLinearEquiv hL ht` in a way that intertwines
`inducedBilin` with `B`.
Whenever `N.inducedBilin` is Lorentzian, `N` is automatically non-trivial and (for cancellative `F`)
strictly hyperbolic. For any topological vector space topology `τ` on
`Algebra.GrothendieckAddGroup F`, `0` lies outside the `τ`-interior of `Set.range (toSpan ℝ)` and
`N` is strictly positive on that interior. We then prove the three sufficient conditions (and the
unified disjunction theorem) guaranteeing that `N.inducedBilin` is Lorentzian:
1. `Set.range (toSpan ℝ)` is a causal future cone in `Algebra.GrothendieckAddGroup F`;
2. `coneCore F` contains a unit vector `t` with `N t = 1`;
3. `Algebra.GrothendieckAddGroup F` carries a topological vector space topology on whose cone
   boundary `N.inducedBilin` vanishes identically (in which case the `τ`-interior of
   `Set.range (toSpan ℝ)` equals `toSpan ℝ '' {v : F | 0 < N v}`).
Finally, when `N.inducedBilin` is Lorentzian, we bundle the causal dual of `Set.range (toSpan ℝ)` as
a proper pointed cone `causalDualCone` containing `Set.range (toSpan ℝ)` and prove that
`Set.range (toSpan ℝ)` is a future cone in `Algebra.GrothendieckAddGroup F` if and only if it is
causally self-dual (both with and without the core condition `∃ t ∈ coneCore F, N t ≠ 0`).

## Main declarations

* Inclusion of cones in causal future and past:
  `LinearCone.toSpan_mem_causalSet`, `LinearCone.causalNorm_inducedBilin_toSpan`,
  `LinearCone.toSpan_mem_causalFuture`, `LinearCone.neg_toSpan_mem_causalPast`,
  `LinearCone.range_toSpan_subset_causalFuture`,
  `LinearCone.neg_range_toSpan_subset_causalPast`.
* Future and past cones in Lorentzian spaces and their Grothendieck spans:
  `BilinForm.isZeroSumFree_causalFutureCone`,
  `BilinForm.causalPastCone`, `BilinForm.isZeroSumFree_causalPastCone`,
  `BilinForm.causalFutureHyperbolicNorm`,
  `BilinForm.isFinite_causalFutureHyperbolicNorm`,
  `BilinForm.realVal_causalFutureHyperbolicNorm`,
  `BilinForm.conePairing_causalFutureHyperbolicNorm`,
  `BilinForm.isPositivelyPolarizable_causalFutureHyperbolicNorm`,
  `BilinForm.isNontrivial_causalFutureHyperbolicNorm`,
  `BilinForm.isStrictlyHyperbolic_causalFutureHyperbolicNorm`,
  `BilinForm.causalFutureSpanLinearEquiv`,
  `BilinForm.causalFutureSpanLinearEquiv_toSpan`,
  `BilinForm.causalFutureSpanLinearEquiv_image_range_toSpan`,
  `BilinForm.inducedBilin_causalFutureHyperbolicNorm`,
  `BilinForm.inducedBilin_causalFutureHyperbolicNorm_apply`.
* Automatic non-triviality and strict hyperbolicity for Lorentzian spans:
  `LinearCone.isNontrivial_of_inducedBilin_isLorentzian`,
  `LinearCone.exists_unit_of_inducedBilin_isLorentzian`,
  `LinearCone.isStrictlyHyperbolic_of_inducedBilin_isLorentzian`.
* Strict positivity on topological interiors:
  `LinearCone.zero_notMem_interior_range_toSpan`,
  `LinearCone.mem_coneCore_of_mem_interior_range_toSpan`,
  `LinearCone.realVal_pos_of_mem_interior_range_toSpan`,
  `LinearCone.pos_of_mem_interior_range_toSpan`,
  `LinearCone.realVal_pos_of_mem_interior_univTopology`.
* Sufficient criteria for Lorentzianity of the induced inner product:
  `LinearCone.IsFutureConeInSpan`,
  `LinearCone.inducedBilin_isLorentzian_of_isFutureConeInSpan`,
  `LinearCone.inducedBilin_isLorentzian_of_mem_coneCore`,
  `LinearCone.inducedBilin_isLorentzian_of_mem_coneCore_of_pos`,
  `LinearCone.interior_range_toSpan_eq_image_pos`,
  `LinearCone.inducedBilin_isLorentzian_of_frontier_eq_zero`,
  `LinearCone.inducedBilin_isLorentzian_of_frontier_univTopology_eq_zero`,
  `LinearCone.inducedBilin_isLorentzian`.
* Causal dual cone and self-duality characterization of future cones:
  `LinearCone.range_toSpan_subset_causalDual`,
  `LinearCone.causalDualCone`, `LinearCone.isZeroSumFree_causalDualCone`,
  `LinearCone.isFutureConeInSpan_iff_selfDual`,
  `LinearCone.isFutureConeInSpan_iff_selfDual_and_core`.
* Intended-domain benchmarks and self-duality sharpness:
  `BilinForm.isFutureConeInSpan_causalFutureHyperbolicNorm`,
  `BilinForm.isLorentzian_inducedBilin_causalFutureHyperbolicNorm`,
  `BilinForm.isFutureConeInSpan_minkowskiProd_l2Nat`,
  `LinearCone.isLorentzian_inducedBilin_minkowskiPHyperbolicNorm_two`,
  `LinearCone.isFutureConeInSpan_minkowskiPHyperbolicNorm_two`,
  `LinearCone.narrowMinkowskiCone`, `LinearCone.narrowMinkowskiHyperbolicNorm`,
  `LinearCone.isLorentzian_inducedBilin_narrowMinkowskiHyperbolicNorm`,
  `LinearCone.not_isCausalSelfDual_narrowMinkowskiHyperbolicNorm`,
  `LinearCone.not_isFutureConeInSpan_narrowMinkowskiHyperbolicNorm`.

## Source correspondence

* `Hypnorm.tex`
  (`\label{Subsection: Lorentzianityofinnerproduct}`, Section 3.2):
  * Remark 3.12 (`Hypnorm.tex:755-757`, `F` in causal future and `-F` in causal past):
    `LinearCone.range_toSpan_subset_causalFuture`,
    `LinearCone.neg_range_toSpan_subset_causalPast`.
  * Proposition 3.16 (`\label{Prop: Future cones in Lorentzian vector spaces and their spans}`,
    `Hypnorm.tex:796-831`) and Definition 3.17 (`Hypnorm.tex:833-835`):
    `BilinForm.isZeroSumFree_causalFutureCone`,
    `BilinForm.causalPastCone`,
    `BilinForm.causalFutureHyperbolicNorm`,
    `BilinForm.isFinite_causalFutureHyperbolicNorm`,
    `BilinForm.realVal_causalFutureHyperbolicNorm`,
    `BilinForm.conePairing_causalFutureHyperbolicNorm`,
    `BilinForm.isPositivelyPolarizable_causalFutureHyperbolicNorm`,
    `BilinForm.isNontrivial_causalFutureHyperbolicNorm`,
    `BilinForm.isStrictlyHyperbolic_causalFutureHyperbolicNorm`,
    `BilinForm.causalFutureSpanLinearEquiv`,
    `BilinForm.inducedBilin_causalFutureHyperbolicNorm`.
  * Remark 3.18 (`Hypnorm.tex:837-839`, automatic non-triviality and strict hyperbolicity):
    `LinearCone.isNontrivial_of_inducedBilin_isLorentzian`,
    `LinearCone.exists_unit_of_inducedBilin_isLorentzian`,
    `LinearCone.isStrictlyHyperbolic_of_inducedBilin_isLorentzian`.
  * Lemma 3.20 (`\label{Lemma: positive on interior}`, `Hypnorm.tex:855-867`):
    `LinearCone.zero_notMem_interior_range_toSpan`,
    `LinearCone.realVal_pos_of_mem_interior_range_toSpan`,
    `LinearCone.pos_of_mem_interior_range_toSpan`.
  * Theorem 3.22 (`\label{Theorem: innerproductLorentzian}`, `Hypnorm.tex:876-897`):
    `LinearCone.IsFutureConeInSpan`,
    `LinearCone.inducedBilin_isLorentzian_of_isFutureConeInSpan`,
    `LinearCone.inducedBilin_isLorentzian_of_mem_coneCore`,
    `LinearCone.interior_range_toSpan_eq_image_pos`,
    `LinearCone.inducedBilin_isLorentzian_of_frontier_eq_zero`,
    `LinearCone.inducedBilin_isLorentzian`.
  * Remark 3.24 (`Hypnorm.tex:907-909`) and Proposition 3.25 (`Hypnorm.tex:911-927`):
    `LinearCone.range_toSpan_subset_causalDual`,
    `LinearCone.causalDualCone`, `LinearCone.isZeroSumFree_causalDualCone`,
    `LinearCone.isFutureConeInSpan_iff_selfDual_and_core`,
    `LinearCone.isFutureConeInSpan_iff_selfDual`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal Pointwise Topology

open LinearMap (BilinForm)

namespace Papers.arxiv_2508_17052
open scoped Papers.arxiv_2508_17052 Papers.arxiv_2508_17052.LinearCone
open BilinForm

/-! ### Inclusion of Cone in Causal Future and Past -/

namespace LinearCone
section CausalInclusion
variable {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]

/-- Every cone vector `toSpan ℝ v` is causal with respect to `N.inducedBilin hFin hPP`. -/
theorem toSpan_mem_causalSet (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v : F) :
    toSpan ℝ v ∈ (causalSet (N.inducedBilin hFin hPP)) := by
  rw [BilinForm.mem_causalSet_iff, N.inducedBilin_toSpan_self hFin hPP v]
  exact sq_nonneg (N.realVal v)

/-- On embedded cone elements `toSpan ℝ v`, the causal norm of `N.inducedBilin hFin hPP` agrees
with `N.realVal v`. -/
@[simp, grind =]
theorem causalNorm_inducedBilin_toSpan (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v : F) :
    (causalNorm (N.inducedBilin hFin hPP)) (toSpan ℝ v) = N.realVal v := by
  rw [BilinForm.causalNorm_def, N.inducedBilin_toSpan_self hFin hPP v,
    Real.sqrt_sq (N.realVal_nonneg v)]

/-- Every cone vector `toSpan ℝ v` lies in the causal future of `toSpan ℝ t` for any `t : F`. -/
theorem toSpan_mem_causalFuture (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v t : F) :
    toSpan ℝ v ∈ (causalFuture (N.inducedBilin hFin hPP)) (toSpan ℝ t) :=
  ⟨toSpan_mem_causalSet N hFin hPP v,
    (mul_nonneg (N.realVal_nonneg v) (N.realVal_nonneg t)).trans
      (N.realVal_mul_le_inducedBilin_toSpan hFin hPP v t)⟩

/-- For every `v, t : F`, `-toSpan ℝ v` lies in the causal past of `toSpan ℝ t`. -/
theorem neg_toSpan_mem_causalPast (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (v t : F) :
    -toSpan ℝ v ∈ (causalPast (N.inducedBilin hFin hPP)) (toSpan ℝ t) :=
  BilinForm.neg_mem_causalPast_iff.mpr (toSpan_mem_causalFuture N hFin hPP v t)

/-- The embedded cone `Set.range (toSpan ℝ)` is contained in the causal future
`(causalFuture (N.inducedBilin hFin hPP)) (toSpan ℝ t)` for any `t : F`. -/
theorem range_toSpan_subset_causalFuture (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) {t : F} :
    Set.range (toSpan ℝ (F := F)) ⊆ (causalFuture (N.inducedBilin hFin hPP)) (toSpan ℝ t) := by
  rintro _ ⟨v, rfl⟩
  exact toSpan_mem_causalFuture N hFin hPP v t

/-- The negated cone `-Set.range (toSpan ℝ)` is contained in the causal past
`(causalPast (N.inducedBilin hFin hPP)) (toSpan ℝ t)` for any `t : F`. -/
theorem neg_range_toSpan_subset_causalPast (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) {t : F} :
    -Set.range (toSpan ℝ (F := F)) ⊆ (causalPast (N.inducedBilin hFin hPP)) (toSpan ℝ t) := by
  rintro z hz
  obtain ⟨v, hv⟩ := Set.mem_neg.mp hz
  have hneg : z = -toSpan ℝ v := by rw [← neg_neg z, ← hv]
  rw [hneg]
  exact neg_toSpan_mem_causalPast N hFin hPP v t
end CausalInclusion
end LinearCone

/-! ### Future Cones in Lorentzian Spaces as Hyperbolically Normed Cones and Their Spans -/

namespace BilinForm
open LinearMap.BilinForm
section FutureConeHyperbolicNorm
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every future cone `(causalFutureCone B) hL ht` in a Lorentzian vector space is a proper
(`IsZeroSumFree`) linear cone. -/
theorem isZeroSumFree_causalFutureCone {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    IsZeroSumFree ((causalFutureCone B) hL ht) := by
  rw [PointedCone.isZeroSumFree_iff]
  intro x hx hnx
  exact (eq_zero_of_mem_causalFuture_of_neg_mem (B := B)) hL ht hx hnx

/-- The causal past `(causalPast B) t` (`0 < B t t`) in a Lorentzian vector space bundled as a
`PointedCone ℝ V`. -/
def causalPastCone (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    PointedCone ℝ V where
  carrier := (causalPast B) t
  zero_mem' := (zero_mem_causalPast B) t
  add_mem' {u v} hu hv := by
    rw [← (causalFuture_neg B)] at hu hv ⊢
    exact (add_mem_causalFuture (B := B)) hL (by simpa using ht) hu hv
  smul_mem' c {v} hv := by
    rw [← (causalFuture_neg B)] at hv ⊢
    rw [← Nonneg.coe_smul]
    exact (smul_mem_causalFuture (B := B)) c.2 hv

theorem causalPastCone_def (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    ((causalPastCone B) hL ht : Set V) = (causalPast B) t :=
  rfl
@[simp]
theorem coe_causalPastCone (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    ((causalPastCone B) hL ht : Set V) = (causalPast B) t :=
  rfl
@[simp, grind =]
theorem mem_causalPastCone {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t)
    {x : V} :
    x ∈ (causalPastCone B) hL ht ↔ x ∈ (causalPast B) t :=
  Iff.rfl

/-- Every past cone `(causalPastCone B) hL ht` in a Lorentzian vector space is a proper
(`IsZeroSumFree`) linear cone. -/
theorem isZeroSumFree_causalPastCone {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    IsZeroSumFree ((causalPastCone B) hL ht) := by
  rw [PointedCone.isZeroSumFree_iff]
  intro x hx hnx
  rw [coe_causalPastCone] at hx hnx
  exact (eq_zero_of_mem_causalFuture_of_neg_mem (B := B)) hL ht
    ((neg_mem_causalPast_iff (B := B)).mp hnx) ((neg_mem_causalFuture_iff (B := B)).mpr hx)

/-- The canonical hyperbolic norm `v ↦ ENNReal.ofReal ((causalNorm B) v)` on a future cone
`(causalFutureCone B) hL ht` in a Lorentzian vector space. -/
noncomputable def causalFutureHyperbolicNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    LinearCone.HyperbolicNorm ((causalFutureCone B) hL ht) where
  toFun v := ENNReal.ofReal ((causalNorm B) (v : V))
  le_add' u v := by
    rw [← ENNReal.ofReal_add ((causalNorm_nonneg B) u.1) ((causalNorm_nonneg B) v.1)]
    exact ENNReal.ofReal_le_ofReal ((causalNorm_add_ge_of_mem_causalFuture (B := B)) hL ht u.2 v.2)
  map_smul' c v := by
    change ENNReal.ofReal ((causalNorm B) ((c : ℝ) • v.1)) = _
    rw [(causalNorm_smul_of_nonneg B) c.2 v.1, ENNReal.ofReal_mul c.2]

theorem causalFutureHyperbolicNorm_def (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) (v : (causalFutureCone B) hL ht) :
    (causalFutureHyperbolicNorm B) hL ht v = ENNReal.ofReal ((causalNorm B) (v : V)) :=
  rfl
@[simp, grind =]
theorem causalFutureHyperbolicNorm_apply (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) (v : (causalFutureCone B) hL ht) :
    (causalFutureHyperbolicNorm B) hL ht v = ENNReal.ofReal ((causalNorm B) (v : V)) :=
  rfl

/-- `(causalFutureHyperbolicNorm B) hL ht` is finite-valued at every vector of the future cone. -/
theorem isFinite_causalFutureHyperbolicNorm {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    ((causalFutureHyperbolicNorm B) hL ht).IsFinite :=
  LinearCone.HyperbolicNorm.isFinite_iff.mpr fun _ ↦ ENNReal.ofReal_ne_top

@[simp]
theorem realVal_causalFutureHyperbolicNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) (v : (causalFutureCone B) hL ht) :
    ((causalFutureHyperbolicNorm B) hL ht).realVal v = (causalNorm B) (v : V) := by
  rw [LinearCone.HyperbolicNorm.realVal_def, causalFutureHyperbolicNorm_apply,
    ENNReal.toReal_ofReal ((causalNorm_nonneg B) (v : V))]

@[simp]
theorem conePairing_causalFutureHyperbolicNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) (u v : (causalFutureCone B) hL ht) :
    ((causalFutureHyperbolicNorm B) hL ht).conePairing u v = B (u : V) (v : V) := by
  rw [LinearCone.HyperbolicNorm.conePairing_def, realVal_causalFutureHyperbolicNorm,
    realVal_causalFutureHyperbolicNorm, realVal_causalFutureHyperbolicNorm,
    (causalNorm_sq (B := B)) (u + v).2.1, (causalNorm_sq (B := B)) u.2.1, (causalNorm_sq (B :=
      B)) v.2.1]
  change (B (u.1 + v.1) (u.1 + v.1) - B u.1 u.1 - B v.1 v.1) / 2 = B u.1 v.1
  simp only [add_left, add_right, hL.isSymm.eq v.1 u.1]
  ring

/-- `(causalFutureHyperbolicNorm B) hL ht` is positively polarizable. -/
theorem isPositivelyPolarizable_causalFutureHyperbolicNorm {B : BilinForm ℝ V}
    (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    ((causalFutureHyperbolicNorm B) hL ht).IsPositivelyPolarizable := by
  rw [((causalFutureHyperbolicNorm B) hL ht).isPositivelyPolarizable_iff_conePairing_bilin
    ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)]
  refine ⟨((causalFutureHyperbolicNorm B) hL ht).conePairing_comm, fun a b v w u ↦ ?_⟩
  simp only [conePairing_causalFutureHyperbolicNorm]
  change B ((a : ℝ) • v.1 + (b : ℝ) • w.1) u.1 = (a : ℝ) * B v.1 u.1 + (b : ℝ) * B w.1 u.1
  rw [add_left, smul_left, smul_left]

/-- `(causalFutureHyperbolicNorm B) hL ht` is non-trivial, witnessed by `t` itself. -/
theorem isNontrivial_causalFutureHyperbolicNorm {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    ((causalFutureHyperbolicNorm B) hL ht).IsNontrivial := by
  let tC : (causalFutureCone B) hL ht := ⟨t, (self_mem_causalFuture (B := B)) ht.le⟩
  refine LinearCone.HyperbolicNorm.isNontrivial_iff.mpr
    ⟨tC, (((causalFutureHyperbolicNorm B) hL ht).realVal_pos_iff
      ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)).mp ?_⟩
  rw [realVal_causalFutureHyperbolicNorm, causalNorm_def]
  exact Real.sqrt_pos.mpr ht

/-- `(causalFutureHyperbolicNorm B) hL ht` is strictly hyperbolic. -/
theorem isStrictlyHyperbolic_causalFutureHyperbolicNorm {B : BilinForm ℝ V} (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) :
    ((causalFutureHyperbolicNorm B) hL ht).IsStrictlyHyperbolic := by
  rw [LinearCone.HyperbolicNorm.isStrictlyHyperbolic_iff]
  intro u v huv
  have hpair := (((causalFutureHyperbolicNorm B) hL ht).conePairing_eq_mul_iff
    ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht) u v).mpr huv
  rw [conePairing_causalFutureHyperbolicNorm, realVal_causalFutureHyperbolicNorm,
    realVal_causalFutureHyperbolicNorm] at hpair
  rcases ((apply_eq_causalNorm_mul_iff_of_mem_causalFuture (B := B)) hL ht u.2 v.2).mp hpair with
    ⟨c, hc, hcol⟩ | ⟨c, hc, hcol⟩
  · exact Or.inl ⟨⟨c, hc⟩, Subtype.ext hcol⟩
  · exact Or.inr ⟨⟨c, hc⟩, Subtype.ext hcol⟩

/-- Canonical `ℝ`-linear equivalence identifying the Grothendieck span of
`(causalFutureCone B) hL ht` with the ambient Lorentzian vector space `V`. -/
noncomputable def causalFutureSpanLinearEquiv (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    Algebra.GrothendieckAddGroup ((causalFutureCone B) hL ht) ≃ₗ[ℝ] V :=
  LinearCone.subconeSpanLinearEquiv ((causalFutureCone B) hL ht)
    ((causalFuture_sub_causalFuture (B := B)) hL.isSymm ht)

theorem causalFutureSpanLinearEquiv_def (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    (causalFutureSpanLinearEquiv B) hL ht =
      LinearCone.subconeSpanLinearEquiv ((causalFutureCone B) hL ht)
        ((causalFuture_sub_causalFuture (B := B)) hL.isSymm ht) :=
  rfl
@[simp, grind =]
theorem causalFutureSpanLinearEquiv_toSpan (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) (v : (causalFutureCone B) hL ht) :
    (causalFutureSpanLinearEquiv B) hL ht (LinearCone.toSpan ℝ v) = (v : V) :=
  LinearCone.subconeSpanLinearEquiv_toSpan _ _ v
@[simp, grind =]
theorem causalFutureSpanLinearEquiv_symm_coe (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) (v : (causalFutureCone B) hL ht) :
    ((causalFutureSpanLinearEquiv B) hL ht).symm (v : V) = LinearCone.toSpan ℝ v :=
  LinearCone.subconeSpanLinearEquiv_symm_coe _ _ v
@[simp]
theorem causalFutureSpanLinearEquiv_image_range_toSpan (B : BilinForm ℝ V) (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) :
    (causalFutureSpanLinearEquiv B) hL ht ''
      Set.range (LinearCone.toSpan ℝ (F := (causalFutureCone B) hL ht)) = (causalFuture B) t :=
  LinearCone.subconeSpanLinearEquiv_image_range_toSpan _ _

/-- The bilinear form on `Algebra.GrothendieckAddGroup ((causalFutureCone B) hL ht)` induced by
`(causalFutureHyperbolicNorm B) hL ht` coincides with the pullback of `B` along
`(causalFutureSpanLinearEquiv B) hL ht`. -/
theorem inducedBilin_causalFutureHyperbolicNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    ((causalFutureHyperbolicNorm B) hL ht).inducedBilin
        ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
        ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht) =
      B.comp ((causalFutureSpanLinearEquiv B) hL ht).toLinearMap
        ((causalFutureSpanLinearEquiv B) hL ht).toLinearMap := by
  symm
  refine ((causalFutureHyperbolicNorm B) hL ht).eq_inducedBilin_of_toSpan
    ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
    ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht) fun u v ↦ ?_
  simp

/-- Pointwise evaluation of `((causalFutureHyperbolicNorm B) hL ht).inducedBilin` via
`(causalFutureSpanLinearEquiv B) hL ht`. -/
theorem inducedBilin_causalFutureHyperbolicNorm_apply (B : BilinForm ℝ V) (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) (z₁ z₂ : Algebra.GrothendieckAddGroup ((causalFutureCone B) hL ht)) :
    ((causalFutureHyperbolicNorm B) hL ht).inducedBilin
        ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
        ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht) z₁ z₂ =
      B ((causalFutureSpanLinearEquiv B) hL ht z₁) ((causalFutureSpanLinearEquiv B) hL ht z₂) := by
  rw [(inducedBilin_causalFutureHyperbolicNorm B) hL ht]
  rfl

/-- Non-degeneracy of the induced bilinear form of `(causalFutureHyperbolicNorm B) hL ht`. -/
theorem nondegenerate_inducedBilin_causalFutureHyperbolicNorm {B : BilinForm ℝ V}
    (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    (((causalFutureHyperbolicNorm B) hL ht).inducedBilin
      ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
      ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht)).Nondegenerate :=
  ((causalFutureHyperbolicNorm B) hL ht).inducedBilin_nondegenerate
    ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
    ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht)
    ((isNontrivial_causalFutureHyperbolicNorm (B := B)) hL ht)
    ((isStrictlyHyperbolic_causalFutureHyperbolicNorm (B := B)) hL ht)
end FutureConeHyperbolicNorm
end BilinForm

/-! ### Automatic Non-Triviality and Strict Hyperbolicity When `span(N)` Is Lorentzian -/

namespace LinearCone
section AutomaticRegularity

/-- If `N.inducedBilin hFin hPP` is Lorentzian on `Algebra.GrothendieckAddGroup F`, then `N` is
automatically non-trivial (`∃ t : F, 0 < N t`). -/
theorem isNontrivial_of_inducedBilin_isLorentzian {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    N.IsNontrivial := by
  by_contra hTriv
  rw [HyperbolicNorm.isNontrivial_iff] at hTriv
  push Not at hTriv
  have hreal0 : ∀ x : F, N.realVal x = 0 := fun x ↦
    (N.realVal_eq_zero_iff hFin).mpr (nonpos_iff_eq_zero.mp (hTriv x))
  have hB0 : (0 : LinearMap.BilinForm ℝ (Algebra.GrothendieckAddGroup F)) =
      N.inducedBilin hFin hPP :=
    N.eq_inducedBilin_of_toSpan hFin hPP fun u v ↦ by
      rw [HyperbolicNorm.conePairing_def, hreal0 (u + v), hreal0 u, hreal0 v]
      norm_num
  obtain ⟨z, hz⟩ := hL.exists_unit_timelike
  rw [← hB0] at hz
  exact zero_ne_one hz

/-- If `N.inducedBilin hFin hPP` is Lorentzian, `F` contains a unit vector `t` satisfying both
`N t = 1` and `N.realVal t = 1`. -/
theorem exists_unit_of_inducedBilin_isLorentzian {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    ∃ t : F, N t = 1 ∧ N.realVal t = 1 :=
  N.exists_unit hFin (isNontrivial_of_inducedBilin_isLorentzian N hFin hPP hL)

/-- Every cone whose induced bilinear form is Lorentzian embeds into a causal future cone
`(causalFuture (N.inducedBilin hFin hPP)) (toSpan ℝ t)` oriented by a unit cone vector `N t = 1`. -/
theorem exists_unit_and_range_toSpan_subset_causalFuture {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    ∃ t : F, N t = 1 ∧
      0 < N.inducedBilin hFin hPP (toSpan ℝ t) (toSpan ℝ t) ∧
      Set.range (toSpan ℝ (F := F)) ⊆ (causalFuture (N.inducedBilin hFin hPP)) (toSpan ℝ t) := by
  obtain ⟨t, ht1, htreal⟩ := exists_unit_of_inducedBilin_isLorentzian N hFin hPP hL
  refine ⟨t, ht1, ?_, range_toSpan_subset_causalFuture N hFin hPP⟩
  rw [N.inducedBilin_toSpan_self hFin hPP t, htreal]
  norm_num

/-- For an additively cancellative cone `F`, if `N.inducedBilin hFin hPP` is Lorentzian, then `N`
is automatically strictly hyperbolic. -/
theorem isStrictlyHyperbolic_of_inducedBilin_isLorentzian {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    N.IsStrictlyHyperbolic := by
  obtain ⟨t, _, htreal⟩ := exists_unit_of_inducedBilin_isLorentzian N hFin hPP hL
  let B := N.inducedBilin hFin hPP
  have ht_pos : 0 < B (toSpan ℝ t) (toSpan ℝ t) := by
    rw [N.inducedBilin_toSpan_self hFin hPP t, htreal]
    norm_num
  rw [HyperbolicNorm.isStrictlyHyperbolic_iff]
  intro u v huv
  have hu_fut : toSpan ℝ u ∈ (causalFuture B) (toSpan ℝ t) :=
    toSpan_mem_causalFuture N hFin hPP u t
  have hv_fut : toSpan ℝ v ∈ (causalFuture B) (toSpan ℝ t) :=
    toSpan_mem_causalFuture N hFin hPP v t
  have hcs_eq : B (toSpan ℝ u) (toSpan ℝ v) =
      (causalNorm B) (toSpan ℝ u) * (causalNorm B) (toSpan ℝ v) := by
    rw [causalNorm_inducedBilin_toSpan, causalNorm_inducedBilin_toSpan]
    exact (N.inducedBilin_toSpan_eq_mul_iff hFin hPP u v).mpr huv
  rcases ((apply_eq_causalNorm_mul_iff_of_mem_causalFuture (B :=
    B)) hL ht_pos hu_fut hv_fut).mp hcs_eq with
    ⟨c, hc, hcol⟩ | ⟨c, hc, hcol⟩
  · rw [smul_toSpan_of_nonneg hc] at hcol
    exact Or.inl ⟨⟨c, hc⟩, toSpan_injective ℝ hcol⟩
  · rw [smul_toSpan_of_nonneg hc] at hcol
    exact Or.inr ⟨⟨c, hc⟩, toSpan_injective ℝ hcol⟩

end AutomaticRegularity

/-! ### Strict Positivity on the Interior in Any TVS Topology -/

section PositiveOnInterior

/-- In a non-trivial proper cancellative real linear cone `F`, `0` never belongs to the interior of
`Set.range (toSpan ℝ)` with respect to any topology `τ` on `Algebra.GrothendieckAddGroup F` having
continuous `ℝ`-scalar multiplication. -/
theorem zero_notMem_interior_range_toSpan {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] [Nontrivial F]
    {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hSMul : @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ) :
    (0 : Algebra.GrothendieckAddGroup F) ∉ @interior _ τ (Set.range (toSpan ℝ (F := F))) := by
  let : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  have : ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) := hSMul
  intro h0
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_smul_mem_of_mem_nhds_zero (K := ℝ)
    (mem_interior_iff_mem_nhds.mp h0) (-toSpan ℝ u)
  rw [smul_neg, smul_toSpan_of_nonneg hδ.le] at hmem
  let c : Nonneg ℝ := ⟨δ, hδ.le⟩
  have hzero : toSpan ℝ (c • u) = 0 :=
    eq_zero_of_mem_range_toSpan_of_neg_mem ⟨c • u, rfl⟩ hmem
  have hcu : c • u = 0 := toSpan_eq_zero_iff.mp hzero
  have hc_ne : c ≠ 0 := fun h ↦ hδ.ne' (congrArg Subtype.val h)
  exact hu (by rw [← inv_smul_smul₀ hc_ne u, hcu, smul_zero])

/-- Every cone point `v : F` whose image `toSpan ℝ v` lies in the `τ`-interior of
`Set.range (toSpan ℝ)` for a topological vector space topology `τ` belongs to the algebraic core
`coneCore F`. -/
theorem mem_coneCore_of_mem_interior_range_toSpan {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAdd : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ)
    {v : F} (hv : toSpan ℝ v ∈ @interior _ τ (Set.range (toSpan ℝ (F := F)))) :
    v ∈ coneCore F := by
  let : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  have : IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) := hAdd
  have : ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) := hSMul
  rw [mem_coneCore]
  intro w
  have hAddCont : Continuous (fun z : Algebra.GrothendieckAddGroup F ↦ toSpan ℝ v + z) :=
    (continuous_const (y := toSpan ℝ v)).add continuous_id
  have hNhds0 : (fun z ↦ toSpan ℝ v + z) ⁻¹' Set.range (toSpan ℝ (F := F)) ∈
      𝓝 (0 : Algebra.GrothendieckAddGroup F) := by
    apply hAddCont.continuousAt.preimage_mem_nhds
    simpa only [add_zero] using mem_interior_iff_mem_nhds.mp hv
  obtain ⟨ε, hε, hmem⟩ := exists_pos_smul_mem_of_mem_nhds_zero (K := ℝ) hNhds0 w
  exact ⟨ε, hε, hmem⟩

/-- Strict positivity on the topological interior: if `(F, N)` is a finite, positively polarizable,
non-trivial, strictly hyperbolic proper cone and `τ` makes `Algebra.GrothendieckAddGroup F` a
topological vector space over `ℝ`, then `0 < N.realVal v` for every `v : F` with
`toSpan ℝ v ∈ @interior _ τ (Set.range (toSpan ℝ))`. -/
theorem realVal_pos_of_mem_interior_range_toSpan {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hNontriv : N.IsNontrivial)
    (hStrict : N.IsStrictlyHyperbolic)
    {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAdd : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ)
    {v : F} (hv : toSpan ℝ v ∈ @interior _ τ (Set.range (toSpan ℝ (F := F)))) :
    0 < N.realVal v := by
  let : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  have : IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) := hAdd
  have : ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) := hSMul
  refine lt_of_le_of_ne (N.realVal_nonneg v) fun hv0_symm ↦ ?_
  have hv_real0 : N.realVal v = 0 := hv0_symm.symm
  have hv0 : N v = 0 := (N.realVal_eq_zero_iff hFin).mp hv_real0
  obtain ⟨t₀, ht₀_norm, ht₀_real⟩ := N.exists_unit hFin hNontriv
  have ht₀_ne : t₀ ≠ 0 := fun h ↦ by simp [h] at ht₀_norm
  have : Nontrivial F := ⟨⟨t₀, 0, ht₀_ne⟩⟩
  have hnot_add : N (v + t₀) ≠ N v + N t₀ := by
    intro hadd_eq
    rcases (HyperbolicNorm.isStrictlyHyperbolic_iff.mp hStrict) v t₀ hadd_eq with
      ⟨c, rfl⟩ | ⟨c, hc⟩
    · have hc0 : (c : ℝ) = 0 := by simpa [ht₀_real] using hv_real0
      have hc_eq : c = 0 := Subtype.ext hc0
      rw [hc_eq, zero_smul (Nonneg ℝ), map_zero] at hv
      exact zero_notMem_interior_range_toSpan hSMul hv
    · have h10 : (1 : ℝ) = 0 := by
        calc
          (1 : ℝ) = N.realVal t₀ := ht₀_real.symm
          _ = (c : ℝ) * N.realVal v := by rw [hc, HyperbolicNorm.realVal_smul]
          _ = 0 := by rw [hv_real0, mul_zero]
      exact one_ne_zero h10
  have hsum_gt : 1 < N.realVal (v + t₀) := by
    have hne_real : N.realVal (v + t₀) ≠ N.realVal v + N.realVal t₀ :=
      mt (N.realVal_add_eq_iff hFin).mp hnot_add
    have hge_real : N.realVal v + N.realVal t₀ ≤ N.realVal (v + t₀) := N.add_realVal_le hFin v t₀
    have hlt_real : N.realVal v + N.realVal t₀ < N.realVal (v + t₀) :=
      lt_of_le_of_ne hge_real hne_real.symm
    linarith
  let B := N.inducedBilin hFin hPP
  have hBvt₀_pos : 0 < B (toSpan ℝ v) (toSpan ℝ t₀) := by
    rw [N.inducedBilin_toSpan hFin hPP v t₀, HyperbolicNorm.conePairing_def, hv_real0, ht₀_real]
    nlinarith
  obtain ⟨ε₀, hε₀, u₀, hu₀⟩ := mem_coneCore.mp
    (mem_coneCore_of_mem_interior_range_toSpan hAdd hSMul hv) (-toSpan ℝ t₀)
  let δ : ℝ := min (ε₀ / 2) (B (toSpan ℝ v) (toSpan ℝ t₀))
  have hδ_pos : 0 < δ := lt_min (half_pos hε₀) hBvt₀_pos
  have hδ_lt_ε₀ : δ < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hδ_le_B : δ ≤ B (toSpan ℝ v) (toSpan ℝ t₀) := min_le_right _ _
  let θ : ℝ := δ / ε₀
  have hθ_nn : 0 ≤ θ := div_nonneg hδ_pos.le hε₀.le
  have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hε₀).mpr hδ_lt_ε₀.le)
  have hconv_mem : (1 - θ) • toSpan ℝ v + θ • toSpan ℝ u₀ ∈ Set.range (toSpan ℝ (F := F)) :=
    convex_range_toSpan ℝ ⟨v, rfl⟩ ⟨u₀, rfl⟩ h1θ_nn hθ_nn (sub_add_cancel 1 θ)
  have hconv_eq : (1 - θ) • toSpan ℝ v + θ • toSpan ℝ u₀ = toSpan ℝ v - δ • toSpan ℝ t₀ := by
    have hθ_mul : θ * ε₀ = δ := div_mul_cancel₀ δ hε₀.ne'
    rw [hu₀, smul_neg, smul_add, smul_neg, smul_smul, hθ_mul, sub_smul, one_smul]
    abel
  rw [hconv_eq] at hconv_mem
  obtain ⟨u, hu⟩ := hconv_mem
  have hu_sq_nn : 0 ≤ B (toSpan ℝ u) (toSpan ℝ u) := by
    rw [N.inducedBilin_toSpan_self hFin hPP u]
    exact sq_nonneg (N.realVal u)
  have hu_sq_neg : B (toSpan ℝ u) (toSpan ℝ u) < 0 := by
    have hvv : B (toSpan ℝ v) (toSpan ℝ v) = 0 := by
      rw [N.inducedBilin_toSpan_self hFin hPP v, hv_real0, sq]; ring
    have htt : B (toSpan ℝ t₀) (toSpan ℝ t₀) = 1 := by
      rw [N.inducedBilin_toSpan_self hFin hPP t₀, ht₀_real, one_pow]
    have htv : B (toSpan ℝ t₀) (toSpan ℝ v) = B (toSpan ℝ v) (toSpan ℝ t₀) :=
      N.inducedBilin_symm_apply hFin hPP _ _
    rw [hu]
    simp only [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hvv, htt, htv]
    nlinarith
  linarith

/-- `ℝ≥0∞`-valued form of strict positivity on the topological interior: under the assumptions of
`realVal_pos_of_mem_interior_range_toSpan`, `0 < N v` whenever
`toSpan ℝ v ∈ @interior _ τ (Set.range (toSpan ℝ))`. -/
theorem pos_of_mem_interior_range_toSpan {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hNontriv : N.IsNontrivial)
    (hStrict : N.IsStrictlyHyperbolic)
    {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAdd : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ)
    {v : F} (hv : toSpan ℝ v ∈ @interior _ τ (Set.range (toSpan ℝ (F := F)))) :
    0 < N v :=
  (N.realVal_pos_iff hFin).mp
    (realVal_pos_of_mem_interior_range_toSpan N hFin hPP hNontriv hStrict hAdd hSMul hv)

/-- Specialization of `realVal_pos_of_mem_interior_range_toSpan` to the universal topology
`univTopology ℝ F` of a topological cone `F`. -/
theorem realVal_pos_of_mem_interior_univTopology {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] [TopologicalSpace F] (N : HyperbolicNorm F)
    (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable) (hNontriv : N.IsNontrivial)
    (hStrict : N.IsStrictlyHyperbolic) {v : F}
    (hv : toSpan ℝ v ∈ @interior _ (univTopology ℝ F) (Set.range (toSpan ℝ (F := F)))) :
    0 < N.realVal v :=
  realVal_pos_of_mem_interior_range_toSpan N hFin hPP hNontriv hStrict
    (isTopologicalAddGroup_univTopology ℝ F) (continuousSMul_univTopology ℝ F) hv

end PositiveOnInterior

/-! ### Sufficient Criteria for Lorentzianity of the Induced Inner Product -/

section InducedLorentzian

/-- `Set.range (toSpan ℝ)` is a *future cone* in `Algebra.GrothendieckAddGroup F` with respect to a
bilinear form `B` if `Set.range (toSpan ℝ) = (causalFuture B) t` for some timelike vector `t`
(`0 < B t t`). -/
def IsFutureConeInSpan {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (B : LinearMap.BilinForm ℝ (Algebra.GrothendieckAddGroup F)) : Prop :=
  ∃ t : Algebra.GrothendieckAddGroup F,
    0 < B t t ∧ Set.range (toSpan ℝ (F := F)) = (causalFuture B) t

theorem isFutureConeInSpan_def {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (B : LinearMap.BilinForm ℝ (Algebra.GrothendieckAddGroup F)) :
    IsFutureConeInSpan B =
      ∃ t : Algebra.GrothendieckAddGroup F,
        0 < B t t ∧ Set.range (toSpan ℝ (F := F)) = (causalFuture B) t :=
  rfl

@[simp, grind =]
theorem isFutureConeInSpan_iff {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    {B : LinearMap.BilinForm ℝ (Algebra.GrothendieckAddGroup F)} :
    IsFutureConeInSpan B ↔
      ∃ t : Algebra.GrothendieckAddGroup F,
        0 < B t t ∧ Set.range (toSpan ℝ (F := F)) = (causalFuture B) t :=
  Iff.rfl

/-- For any symmetric bilinear form `B` on the Grothendieck span of a proper cancellative cone `F`,
if `IsFutureConeInSpan B` holds, then `B` is Lorentzian. -/
theorem IsFutureConeInSpan.isLorentzian {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    {B : LinearMap.BilinForm ℝ (Algebra.GrothendieckAddGroup F)} (hSymm : B.IsSymm)
    (hFut : IsFutureConeInSpan B) :
    (IsLorentzian B) := by
  obtain ⟨t, ht, hRange⟩ := hFut
  rw [(isLorentzian_iff_exists_proper_causalFuture (B := B)) hSymm]
  refine ⟨t, ht, fun z hz hnz ↦ ?_⟩
  rw [← hRange] at hz hnz
  exact eq_zero_of_mem_range_toSpan_of_neg_mem hz hnz

/-- First sufficient condition for Lorentzianity: if `F` is a proper cancellative cone and
`Set.range (toSpan ℝ)` is a future cone in `Algebra.GrothendieckAddGroup F` with respect to
`N.inducedBilin hFin hPP`, then `N.inducedBilin hFin hPP` is Lorentzian. -/
theorem inducedBilin_isLorentzian_of_isFutureConeInSpan {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F)
    (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hFut : IsFutureConeInSpan (N.inducedBilin hFin hPP)) :
    (IsLorentzian (N.inducedBilin hFin hPP)) :=
  hFut.isLorentzian (N.isSymm_inducedBilin hFin hPP)

/-- Second sufficient condition for Lorentzianity: if `N` is finite, positively polarizable, and
strictly hyperbolic, and `coneCore F` contains a unit vector `t` (`N t = 1`), then
`N.inducedBilin hFin hPP` is Lorentzian. -/
theorem inducedBilin_isLorentzian_of_mem_coneCore {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hStrict : N.IsStrictlyHyperbolic)
    {t : F} (ht_core : t ∈ coneCore F) (ht_norm : N t = 1) :
    (IsLorentzian (N.inducedBilin hFin hPP)) := by
  let B := N.inducedBilin hFin hPP
  have hSymm : B.IsSymm := N.isSymm_inducedBilin hFin hPP
  have ht_real : N.realVal t = 1 := by
    rw [HyperbolicNorm.realVal_def, ht_norm, ENNReal.toReal_one]
  have htB : B (toSpan ℝ t) (toSpan ℝ t) = 1 := by
    rw [N.inducedBilin_toSpan_self hFin hPP t, ht_real, one_pow]
  have ht_span_ne : toSpan ℝ t ≠ 0 := fun h0 ↦ by simp [h0] at htB
  refine ⟨hSymm, ℝ ∙ toSpan ℝ t, B.orthogonal (ℝ ∙ toSpan ℝ t),
    B.isCompl_span_singleton_orthogonal (by linarith), ⟨toSpan ℝ t, ht_span_ne, rfl⟩, ?_, ?_⟩
  · intro z hz hz_ne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hc : c ≠ 0 := fun hc0 ↦ hz_ne (by simp [hc0])
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, htB, mul_one]
    exact mul_self_pos.mpr hc
  · intro w hw hw_ne
    have hwt : B w (toSpan ℝ t) = 0 := ((mem_orthogonal_span_singleton_iff (B := B)) hSymm).mp hw
    have htw : B (toSpan ℝ t) w = 0 := hSymm.eq w (toSpan ℝ t) ▸ hwt
    by_contra h_not_neg
    push Not at h_not_neg
    obtain ⟨ε, hε, x, hx⟩ := mem_coneCore.mp ht_core w
    have hxt : B (toSpan ℝ x) (toSpan ℝ t) = 1 := by
      rw [hx, LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, htB, hwt]
      ring
    have hx_le : N.realVal x ≤ 1 := by
      have hcs := N.realVal_mul_le_inducedBilin_toSpan hFin hPP x t
      rw [ht_real, mul_one] at hcs
      change N.realVal x ≤ B (toSpan ℝ x) (toSpan ℝ t) at hcs
      linarith
    have hxx : N.realVal x ^ 2 = 1 + ε ^ 2 * B w w := by
      calc
        N.realVal x ^ 2 = B (toSpan ℝ x) (toSpan ℝ x) :=
          (N.inducedBilin_toSpan_self hFin hPP x).symm
        _ = B (toSpan ℝ t + ε • w) (toSpan ℝ t + ε • w) := by rw [hx]
        _ = 1 + ε ^ 2 * B w w := by
          simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
            LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, htB, hwt, htw]
          ring
    have hx_ge_sq : 1 ≤ N.realVal x ^ 2 := by
      rw [hxx]
      nlinarith [sq_nonneg ε]
    have hx_le_sq : N.realVal x ^ 2 ≤ 1 := by
      nlinarith [N.realVal_nonneg x]
    have hx_real1 : N.realVal x = 1 := by
      nlinarith [N.realVal_nonneg x]
    have hadd_eq : N (x + t) = N x + N t := by
      refine (N.inducedBilin_toSpan_eq_mul_iff hFin hPP x t).mp ?_
      change B (toSpan ℝ x) (toSpan ℝ t) = N.realVal x * N.realVal t
      rw [hxt, hx_real1, ht_real, mul_one]
    have hxt_eq : x = t := by
      rcases (HyperbolicNorm.isStrictlyHyperbolic_iff.mp hStrict) x t hadd_eq with
        ⟨c, hcx⟩ | ⟨c, hct⟩
      · have hc1 : (c : ℝ) = 1 := by
          have hval : N.realVal x = (c : ℝ) * N.realVal t := by
            rw [hcx, HyperbolicNorm.realVal_smul]
          rw [hx_real1, ht_real, mul_one] at hval
          exact hval.symm
        have hc_eq : c = 1 := Subtype.ext hc1
        rw [hcx, hc_eq, one_smul]
      · have hc1 : (c : ℝ) = 1 := by
          have hval : N.realVal t = (c : ℝ) * N.realVal x := by
            rw [hct, HyperbolicNorm.realVal_smul]
          rw [ht_real, hx_real1, mul_one] at hval
          exact hval.symm
        have hc_eq : c = 1 := Subtype.ext hc1
        rw [hct, hc_eq, one_smul]
    have hεw : ε • w = 0 := by
      rw [hxt_eq] at hx
      exact add_left_cancel (hx.symm.trans (add_zero (toSpan ℝ t)).symm)
    exact hw_ne ((smul_eq_zero.mp hεw).resolve_left hε.ne')

/-- Variant of `inducedBilin_isLorentzian_of_mem_coneCore` requiring only `0 < N t` on a core
element `t ∈ coneCore F` (rescaling `t` inside `coneCore F` to unit norm). -/
theorem inducedBilin_isLorentzian_of_mem_coneCore_of_pos {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hStrict : N.IsStrictlyHyperbolic)
    {t : F} (ht_core : t ∈ coneCore F) (ht_pos : 0 < N t) :
    (IsLorentzian (N.inducedBilin hFin hPP)) := by
  have ht_real_pos : 0 < N.realVal t := (N.realVal_pos_iff hFin).mpr ht_pos
  let c : Nonneg ℝ := ⟨(N.realVal t)⁻¹, inv_nonneg.mpr ht_real_pos.le⟩
  have hc_pos : 0 < (c : ℝ) := inv_pos.mpr ht_real_pos
  have hct_core : c • t ∈ coneCore F := smul_mem_coneCore ht_core hc_pos
  have hct_real : N.realVal (c • t) = 1 := by
    rw [HyperbolicNorm.realVal_smul]
    exact inv_mul_cancel₀ ht_real_pos.ne'
  have hct_norm : N (c • t) = 1 := by
    rw [← N.ofReal_realVal (HyperbolicNorm.isFinite_iff.mp hFin (c • t)), hct_real,
      ENNReal.ofReal_one]
  exact inducedBilin_isLorentzian_of_mem_coneCore N hFin hPP hStrict hct_core hct_norm

/-- Interior characterization under vanishing quadratic form on the cone boundary: if `τ` makes
`Algebra.GrothendieckAddGroup F` a topological vector space over `ℝ` and
`N.inducedBilin hFin hPP z z = 0` for every `z` in the `τ`-frontier of `Set.range (toSpan ℝ)`, then
`@interior _ τ (Set.range (toSpan ℝ)) = toSpan ℝ '' {v : F | 0 < N v}`. -/
theorem interior_range_toSpan_eq_image_pos {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hNontriv : N.IsNontrivial)
    (hStrict : N.IsStrictlyHyperbolic)
    {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAdd : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hFront : ∀ z ∈ @frontier _ τ (Set.range (toSpan ℝ (F := F))),
      N.inducedBilin hFin hPP z z = 0) :
    @interior _ τ (Set.range (toSpan ℝ (F := F))) = toSpan ℝ '' {v : F | 0 < N v} := by
  let : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  ext z
  constructor
  · intro hz
    obtain ⟨v, rfl⟩ := interior_subset hz
    exact ⟨v, pos_of_mem_interior_range_toSpan N hFin hPP hNontriv hStrict hAdd hSMul hz, rfl⟩
  · rintro ⟨v, hv_pos, rfl⟩
    by_contra hnot_int
    have hmem_front : toSpan ℝ v ∈ frontier (Set.range (toSpan ℝ (F := F))) :=
      ⟨subset_closure ⟨v, rfl⟩, hnot_int⟩
    have hB0 : N.inducedBilin hFin hPP (toSpan ℝ v) (toSpan ℝ v) = 0 :=
      hFront (toSpan ℝ v) hmem_front
    rw [N.inducedBilin_toSpan_self hFin hPP v, sq_eq_zero_iff] at hB0
    have hv0 : N v = 0 := (N.realVal_eq_zero_iff hFin).mp hB0
    exact hv_pos.ne' hv0

/-- Third sufficient condition for Lorentzianity: if `(F, N)` is a finite, positively polarizable,
non-trivial, strictly hyperbolic proper cone and `Algebra.GrothendieckAddGroup F` carries a
topological vector space topology `τ` such that `N.inducedBilin hFin hPP z z = 0` for all
`z ∈ @frontier _ τ (Set.range (toSpan ℝ))`, then `N.inducedBilin hFin hPP` is Lorentzian. -/
theorem inducedBilin_isLorentzian_of_frontier_eq_zero {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F)
    (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable) (hNontriv : N.IsNontrivial)
    (hStrict : N.IsStrictlyHyperbolic)
    {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAdd : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _)
    (hSMul : @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ)
    (hFront : ∀ z ∈ @frontier _ τ (Set.range (toSpan ℝ (F := F))),
      N.inducedBilin hFin hPP z z = 0) :
    (IsLorentzian (N.inducedBilin hFin hPP)) := by
  obtain ⟨t, ht_norm, _⟩ := N.exists_unit hFin hNontriv
  have ht_pos : 0 < N t := by rw [ht_norm]; exact zero_lt_one
  have ht_int : toSpan ℝ t ∈ @interior _ τ (Set.range (toSpan ℝ (F := F))) := by
    rw [interior_range_toSpan_eq_image_pos N hFin hPP hNontriv hStrict hAdd hSMul hFront]
    exact ⟨t, ht_pos, rfl⟩
  have ht_core : t ∈ coneCore F :=
    mem_coneCore_of_mem_interior_range_toSpan hAdd hSMul ht_int
  exact inducedBilin_isLorentzian_of_mem_coneCore N hFin hPP hStrict ht_core ht_norm

/-- Specialization of `inducedBilin_isLorentzian_of_frontier_eq_zero` to the universal topology
`univTopology ℝ F` of a topological cone `F`. -/
theorem inducedBilin_isLorentzian_of_frontier_univTopology_eq_zero {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F] [TopologicalSpace F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hNontriv : N.IsNontrivial) (hStrict : N.IsStrictlyHyperbolic)
    (hFront : ∀ z ∈ @frontier _ (univTopology ℝ F) (Set.range (toSpan ℝ (F := F))),
      N.inducedBilin hFin hPP z z = 0) :
    (IsLorentzian (N.inducedBilin hFin hPP)) :=
  inducedBilin_isLorentzian_of_frontier_eq_zero N hFin hPP hNontriv hStrict
    (isTopologicalAddGroup_univTopology ℝ F) (continuousSMul_univTopology ℝ F) hFront

/-- Unified Lorentzianity theorem for induced inner products: let `(F, N)` be a finite, positively
polarizable, strictly hyperbolic proper cone admitting `t₀ : F` with `N t₀ = 1`. If either
1. `Set.range (toSpan ℝ)` is a future cone in `Algebra.GrothendieckAddGroup F`,
2. there exists `t ∈ coneCore F` with `N t = 1`, or
3. `Algebra.GrothendieckAddGroup F` admits a topological vector space topology `τ` such that
   `N.inducedBilin hFin hPP z z = 0` for all `z ∈ @frontier _ τ (Set.range (toSpan ℝ))`,
then `N.inducedBilin hFin hPP` is Lorentzian. -/
theorem inducedBilin_isLorentzian {F : Type*} [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (ht₀ : ∃ t₀ : F, N t₀ = 1)
    (hStrict : N.IsStrictlyHyperbolic)
    (hCond : IsFutureConeInSpan (N.inducedBilin hFin hPP) ∨
      (∃ t ∈ coneCore F, N t = 1) ∨
      (∃ τ : TopologicalSpace (Algebra.GrothendieckAddGroup F),
        @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _ ∧
        @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ ∧
        ∀ z ∈ @frontier _ τ (Set.range (toSpan ℝ (F := F))),
          N.inducedBilin hFin hPP z z = 0)) :
    (IsLorentzian (N.inducedBilin hFin hPP)) := by
  rcases hCond with hFut | ⟨t, ht_core, ht_norm⟩ | ⟨τ, hAdd, hSMul, hFront⟩
  · exact inducedBilin_isLorentzian_of_isFutureConeInSpan N hFin hPP hFut
  · exact inducedBilin_isLorentzian_of_mem_coneCore N hFin hPP hStrict ht_core ht_norm
  · obtain ⟨t₀, ht₀1⟩ := ht₀
    have hNontriv : N.IsNontrivial :=
      HyperbolicNorm.isNontrivial_iff.mpr ⟨t₀, ht₀1 ▸ zero_lt_one⟩
    exact inducedBilin_isLorentzian_of_frontier_eq_zero N hFin hPP hNontriv hStrict
      hAdd hSMul hFront

end InducedLorentzian

/-! ### Future Cones and Causal Self-Duality -/

section SelfDuality

/-- Every hyperbolically normed cone `Set.range (toSpan ℝ)` is contained in its causal dual
`(causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ))`, by the reverse Cauchy–Schwarz
inequality on `F`. -/
theorem range_toSpan_subset_causalDual {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable) :
    Set.range (toSpan ℝ (F := F)) ⊆
      (causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F))) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨toSpan_mem_causalSet N hFin hPP v, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact (mul_nonneg (N.realVal_nonneg v) (N.realVal_nonneg w)).trans
    (N.realVal_mul_le_inducedBilin_toSpan hFin hPP v w)

/-- For any `t : F`, the causal dual of `Set.range (toSpan ℝ)` is contained in the causal future of
`toSpan ℝ t`. -/
theorem causalDual_range_toSpan_subset_causalFuture {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (t : F) :
    (causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F))) ⊆
      (causalFuture (N.inducedBilin hFin hPP)) (toSpan ℝ t) :=
  fun _ hz ↦ ⟨hz.1, hz.2 (toSpan ℝ t) ⟨t, rfl⟩⟩

/-- When `N.inducedBilin hFin hPP` is Lorentzian, the causal dual
`(causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ))` forms a `PointedCone ℝ` in
`Algebra.GrothendieckAddGroup F`. -/
noncomputable def causalDualCone {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    PointedCone ℝ (Algebra.GrothendieckAddGroup F) where
  carrier := (causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F)))
  zero_mem' := ⟨(zero_mem_causalSet (N.inducedBilin hFin hPP)), fun _ _ ↦ by simp⟩
  add_mem' {u v} hu hv := by
    let B := N.inducedBilin hFin hPP
    obtain ⟨t, _, htreal⟩ := exists_unit_of_inducedBilin_isLorentzian N hFin hPP hL
    have ht_pos : 0 < B (toSpan ℝ t) (toSpan ℝ t) := by
      rw [N.inducedBilin_toSpan_self hFin hPP t, htreal]; norm_num
    have hu_fut := causalDual_range_toSpan_subset_causalFuture N hFin hPP t hu
    have hv_fut := causalDual_range_toSpan_subset_causalFuture N hFin hPP t hv
    refine ⟨((add_mem_causalFuture (B := B)) hL ht_pos hu_fut hv_fut).1, fun x hx ↦ ?_⟩
    rw [LinearMap.BilinForm.add_left]
    exact add_nonneg (hu.2 x hx) (hv.2 x hx)
  smul_mem' c {v} hv := by
    refine ⟨(smul_mem_causalSet (B := (N.inducedBilin hFin hPP))) (c : ℝ) hv.1, fun x hx ↦ ?_⟩
    rw [← Nonneg.coe_smul, LinearMap.BilinForm.smul_left]
    exact mul_nonneg c.2 (hv.2 x hx)

theorem causalDualCone_def {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    (causalDualCone N hFin hPP hL : Set (Algebra.GrothendieckAddGroup F)) =
      (causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F))) :=
  rfl

@[simp]
theorem coe_causalDualCone {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    (causalDualCone N hFin hPP hL : Set (Algebra.GrothendieckAddGroup F)) =
      (causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F))) :=
  rfl

@[simp, grind =]
theorem mem_causalDualCone {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : (IsLorentzian (N.inducedBilin hFin hPP))) {z : Algebra.GrothendieckAddGroup F} :
    z ∈ causalDualCone N hFin hPP hL ↔
      z ∈ (causalDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F))) :=
  Iff.rfl

/-- The causal dual cone `causalDualCone N hFin hPP hL` is proper (`IsZeroSumFree`). -/
theorem isZeroSumFree_causalDualCone {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    IsZeroSumFree (causalDualCone N hFin hPP hL) := by
  rw [PointedCone.isZeroSumFree_iff]
  intro z hz hnz
  obtain ⟨t, _, htreal⟩ := exists_unit_of_inducedBilin_isLorentzian N hFin hPP hL
  have ht_pos : 0 < N.inducedBilin hFin hPP (toSpan ℝ t) (toSpan ℝ t) := by
    rw [N.inducedBilin_toSpan_self hFin hPP t, htreal]; norm_num
  exact (eq_zero_of_mem_causalFuture_of_neg_mem (B := (N.inducedBilin hFin hPP))) hL ht_pos
    (causalDual_range_toSpan_subset_causalFuture N hFin hPP t hz)
    (causalDual_range_toSpan_subset_causalFuture N hFin hPP t hnz)

/-- Whenever `Set.range (toSpan ℝ)` is a future cone with respect to `N.inducedBilin hFin hPP`,
`coneCore F` contains an element `t` with `N t ≠ 0`. -/
theorem exists_mem_coneCore_ne_zero_of_isFutureConeInSpan {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hFut : IsFutureConeInSpan (N.inducedBilin hFin hPP)) :
    ∃ t ∈ coneCore F, N t ≠ 0 := by
  let B := N.inducedBilin hFin hPP
  obtain ⟨z, hz_pos, hRange⟩ := hFut
  have hz_mem : z ∈ Set.range (toSpan ℝ (F := F)) := by
    rw [hRange]
    exact (self_mem_causalFuture (B := B)) hz_pos.le
  obtain ⟨t, ht_eq⟩ := hz_mem
  have ht_ne : N t ≠ 0 := by
    intro ht0
    have hreal0 : N.realVal t = 0 := (N.realVal_eq_zero_iff hFin).mpr ht0
    have hzz0 : B z z = 0 := by
      rw [← ht_eq, N.inducedBilin_toSpan_self hFin hPP t, hreal0, sq, mul_zero]
    linarith
  refine ⟨t, ?_, ht_ne⟩
  rw [mem_coneCore]
  intro v
  let M : ℝ := 1 + 2 * |B z v| + |B v v|
  have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg (B z v), abs_nonneg (B v v)]
  let ε : ℝ := min 1 (B z z / (2 * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hz_pos (by linarith))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hεM : ε * M ≤ B z z / 2 := by
    have hle : ε ≤ B z z / (2 * M) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hM_pos.le
    have hsimp : B z z / (2 * M) * M = B z z / 2 := by field_simp [hM_pos.ne']
    linarith
  refine ⟨ε, hε_pos, ?_⟩
  rw [ht_eq, hRange, BilinForm.mem_causalFuture_iff,
    BilinForm.mem_causalSet_iff]
  have hzv_symm : B v z = B z v := N.inducedBilin_symm_apply hFin hPP v z
  have hsq_le : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨?_, ?_⟩
  · have hexp : B (z + ε • v) (z + ε • v) = B z z + 2 * ε * B z v + ε ^ 2 * B v v := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hzv_symm]
      ring
    have h1 : -|B z v| ≤ B z v := neg_abs_le (B z v)
    have h2 : -|B v v| ≤ B v v := neg_abs_le (B v v)
    have h3 : ε ^ 2 * |B v v| ≤ ε * |B v v| :=
      mul_le_mul_of_nonneg_right hsq_le (abs_nonneg (B v v))
    have h4 : 2 * ε * |B z v| + ε * |B v v| ≤ ε * M := by
      dsimp [M]; nlinarith
    rw [hexp]
    nlinarith
  · have hexp : B (z + ε • v) z = B z z + ε * B z v := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, hzv_symm]
    have h1 : -|B z v| ≤ B z v := neg_abs_le (B z v)
    have h2 : ε * |B z v| ≤ ε * M := by
      dsimp [M]; nlinarith [abs_nonneg (B z v), abs_nonneg (B v v)]
    rw [hexp]
    nlinarith

/-- Strengthened self-duality characterization of future cones: when `N.inducedBilin hFin hPP` is
Lorentzian, `Set.range (toSpan ℝ)` is a future cone in `Algebra.GrothendieckAddGroup F` if and only
if `Set.range (toSpan ℝ)` is causally self-dual. -/
theorem isFutureConeInSpan_iff_selfDual {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    IsFutureConeInSpan (N.inducedBilin hFin hPP) ↔
      (IsCausalSelfDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F))) := by
  let B := N.inducedBilin hFin hPP
  constructor
  · rintro ⟨z, hz_pos, hRange⟩
    rw [hRange]
    exact (isCausalSelfDual_causalFuture (B := B)) hL hz_pos
  · intro hSD
    rw [BilinForm.isCausalSelfDual_iff] at hSD
    obtain ⟨t₀, _, ht₀_real⟩ := exists_unit_of_inducedBilin_isLorentzian N hFin hPP hL
    have ht₀_pos : 0 < B (toSpan ℝ t₀) (toSpan ℝ t₀) := by
      rw [N.inducedBilin_toSpan_self hFin hPP t₀, ht₀_real]; norm_num
    refine ⟨toSpan ℝ t₀, ht₀_pos, Set.Subset.antisymm
      (range_toSpan_subset_causalFuture N hFin hPP) fun v hv ↦ ?_⟩
    rw [hSD]
    refine ⟨hv.1, fun x hx ↦ ?_⟩
    exact (apply_nonneg_of_mem_causalFuture (B := B)) hL ht₀_pos hv
      (range_toSpan_subset_causalFuture N hFin hPP hx)

/-- Future cones and self-duality: when `N.inducedBilin hFin hPP` is Lorentzian,
`Set.range (toSpan ℝ)` is a future cone in `Algebra.GrothendieckAddGroup F` if and only if
`Set.range (toSpan ℝ)` is causally self-dual and `coneCore F` contains an element `t` with
`N t ≠ 0`. -/
theorem isFutureConeInSpan_iff_selfDual_and_core {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : (IsLorentzian (N.inducedBilin hFin hPP))) :
    IsFutureConeInSpan (N.inducedBilin hFin hPP) ↔
      (IsCausalSelfDual (N.inducedBilin hFin hPP)) (Set.range (toSpan ℝ (F := F))) ∧
        ∃ t ∈ coneCore F, N t ≠ 0 :=
  ⟨fun hFut ↦ ⟨(isFutureConeInSpan_iff_selfDual N hFin hPP hL).mp hFut,
      exists_mem_coneCore_ne_zero_of_isFutureConeInSpan N hFin hPP hFut⟩,
    fun ⟨hSD, _⟩ ↦ (isFutureConeInSpan_iff_selfDual N hFin hPP hL).mpr hSD⟩
end SelfDuality
end LinearCone

/-! ### Intended-Domain Benchmarks: Future Cones and Minkowski Spacetime -/

namespace BilinForm
open LinearMap.BilinForm
section FutureConeBenchmark
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For every Lorentzian vector space `(V, B)` and timelike vector `t` (`0 < B t t`), the future
cone `(causalFutureCone B) hL ht` is a future cone in its own Grothendieck span with respect to the
bilinear form induced by `(causalFutureHyperbolicNorm B) hL ht`. -/
theorem isFutureConeInSpan_causalFutureHyperbolicNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) :
    LinearCone.IsFutureConeInSpan (((causalFutureHyperbolicNorm B) hL ht).inducedBilin
      ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
      ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht)) := by
  let e := (causalFutureSpanLinearEquiv B) hL ht
  let tC : (causalFutureCone B) hL ht := ⟨t, (self_mem_causalFuture (B := B)) ht.le⟩
  refine ⟨LinearCone.toSpan ℝ tC, ?_, ?_⟩
  · rw [(inducedBilin_causalFutureHyperbolicNorm_apply B) hL ht,
      (causalFutureSpanLinearEquiv_toSpan B) hL ht tC]
    exact ht
  · ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact LinearCone.toSpan_mem_causalFuture ((causalFutureHyperbolicNorm B) hL ht)
        ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
        ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht) v tC
    · intro hz
      have hez : e z ∈ (causalFuture B) t := by
        rw [mem_causalFuture_iff, mem_causalSet_iff] at hz ⊢
        rw [(inducedBilin_causalFutureHyperbolicNorm_apply B) hL ht,
          (inducedBilin_causalFutureHyperbolicNorm_apply B) hL ht,
          (causalFutureSpanLinearEquiv_toSpan B) hL ht tC] at hz
        exact hz
      refine ⟨⟨e z, hez⟩, e.injective ?_⟩
      exact (causalFutureSpanLinearEquiv_toSpan B) hL ht ⟨e z, hez⟩

/-- For every Lorentzian vector space `(V, B)` and timelike vector `t` (`0 < B t t`), the bilinear
form induced by `(causalFutureHyperbolicNorm B) hL ht` on
`Algebra.GrothendieckAddGroup ((causalFutureCone B) hL ht)` is Lorentzian. -/
theorem isLorentzian_inducedBilin_causalFutureHyperbolicNorm (B : BilinForm ℝ V)
    (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    (IsLorentzian (((causalFutureHyperbolicNorm B) hL ht).inducedBilin
      ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
      ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht))) := by
  have : IsZeroSumFree ((causalFutureCone B) hL ht) :=
    (isZeroSumFree_causalFutureCone (B := B)) hL ht
  exact LinearCone.inducedBilin_isLorentzian_of_isFutureConeInSpan
    ((causalFutureHyperbolicNorm B) hL ht)
    ((isFinite_causalFutureHyperbolicNorm (B := B)) hL ht)
    ((isPositivelyPolarizable_causalFutureHyperbolicNorm (B := B)) hL ht)
    ((isFutureConeInSpan_causalFutureHyperbolicNorm B) hL ht)
end FutureConeBenchmark
end BilinForm

namespace LinearCone
section MinkowskiSpacetimeBenchmark

/-- For `p = 2` and every spatial dimension `n : ℕ`, the induced bilinear form of the Minkowski
hyperbolic norm `minkowskiPHyperbolicNorm 2 one_le_two n` on
`Algebra.GrothendieckAddGroup (minkowskiPCone 2 one_le_two n)` is Lorentzian. -/
theorem isLorentzian_inducedBilin_minkowskiPHyperbolicNorm_two (n : ℕ) :
    (IsLorentzian ((minkowskiPHyperbolicNorm 2 one_le_two n).inducedBilin
      (isFinite_minkowskiPHyperbolicNorm 2 one_le_two n)
      (isPositivelyPolarizable_minkowskiPHyperbolicNorm_two n))) := by
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr one_le_two⟩
  obtain ⟨t, ht_core⟩ := nonempty_coneCore_minkowskiPCone 2 one_le_two n
  let e₀ : minkowskiPCone 2 one_le_two n := ⟨(1, 0), by simp⟩
  have he₀_norm : minkowskiPHyperbolicNorm 2 one_le_two n e₀ = 1 := by simp [e₀]
  have ht_e₀_core : t + e₀ ∈ coneCore (minkowskiPCone 2 one_le_two n) :=
    add_mem_coneCore_left ht_core e₀
  have ht_e₀_pos : 0 < minkowskiPHyperbolicNorm 2 one_le_two n (t + e₀) := by
    calc
      (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = minkowskiPHyperbolicNorm 2 one_le_two n e₀ := he₀_norm.symm
      _ ≤ minkowskiPHyperbolicNorm 2 one_le_two n (t + e₀) :=
        (minkowskiPHyperbolicNorm 2 one_le_two n).le_map_add_left t e₀
  exact inducedBilin_isLorentzian_of_mem_coneCore_of_pos
    (minkowskiPHyperbolicNorm 2 one_le_two n)
    (isFinite_minkowskiPHyperbolicNorm 2 one_le_two n)
    (isPositivelyPolarizable_minkowskiPHyperbolicNorm_two n)
    (isStrictlyHyperbolic_minkowskiPHyperbolicNorm_two n) ht_e₀_core ht_e₀_pos

/-- For `p = 2` and every spatial dimension `n : ℕ`, `minkowskiPCone 2 one_le_two n` is a future
cone (and hence causally self-dual) in its Grothendieck span with respect to the induced Minkowski
bilinear form. -/
theorem isFutureConeInSpan_minkowskiPHyperbolicNorm_two (n : ℕ) :
    IsFutureConeInSpan ((minkowskiPHyperbolicNorm 2 one_le_two n).inducedBilin
      (isFinite_minkowskiPHyperbolicNorm 2 one_le_two n)
      (isPositivelyPolarizable_minkowskiPHyperbolicNorm_two n)) := by
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr one_le_two⟩
  let N := minkowskiPHyperbolicNorm 2 one_le_two n
  let hFin := isFinite_minkowskiPHyperbolicNorm 2 one_le_two n
  let hPP := isPositivelyPolarizable_minkowskiPHyperbolicNorm_two n
  let B := N.inducedBilin hFin hPP
  let e := minkowskiPConeSpanLinearEquiv 2 one_le_two n
  let e₀ : minkowskiPCone 2 one_le_two n := ⟨(1, 0), by simp⟩
  have he₀_real : N.realVal e₀ = 1 := by simp [N, e₀]
  have he₀_pos : 0 < B (toSpan ℝ e₀) (toSpan ℝ e₀) := by
    rw [N.inducedBilin_toSpan_self hFin hPP e₀, he₀_real]; norm_num
  have hnorm_sq_pi : ∀ v : PiLp (ENNReal.ofReal 2) (fun _ : Fin n ↦ ℝ),
      ‖v‖ ^ 2 = ∑ j : Fin n, (v j) ^ 2 := fun v ↦ by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (ENNReal.ofReal (2 : ℝ)).toReal)]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)]
    norm_num
  have hB_eval : ∀ z₁ z₂,
      B z₁ z₂ = (e z₁).1 * (e z₂).1 - ∑ j : Fin n, (e z₁).2 j * (e z₂).2 j := by
    intro z₁ z₂
    obtain ⟨u₁, v₁, rfl⟩ := exists_toSpan_sub ℝ z₁
    obtain ⟨u₂, v₂, rfl⟩ := exists_toSpan_sub ℝ z₂
    have hpair : ∀ u v : minkowskiPCone 2 one_le_two n,
        B (toSpan ℝ u) (toSpan ℝ v) = u.1.1 * v.1.1 - ∑ j : Fin n, u.1.2 j * v.1.2 j := by
      intro u v
      rw [N.inducedBilin_toSpan hFin hPP u v, HyperbolicNorm.conePairing_def]
      have hsq : ∀ w : minkowskiPCone 2 one_le_two n,
          N.realVal w ^ 2 = w.1.1 ^ 2 - ∑ j : Fin n, (w.1.2 j) ^ 2 := fun w ↦ by
        rw [realVal_minkowskiPHyperbolicNorm]
        have hw_p : ‖w.1.2‖ ^ 2 ≤ w.1.1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w.1.2) (mem_minkowskiPCone.mp w.2) 2
        have hsum_rpow : ∑ j : Fin n, |w.1.2 j| ^ (2 : ℝ) = ∑ j : Fin n, (w.1.2 j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_two, sq_abs]
        have h1 : |w.1.1| ^ (2 : ℝ) = w.1.1 ^ 2 := by rw [Real.rpow_two, sq_abs]
        have hnn : 0 ≤ |w.1.1| ^ (2 : ℝ) - ∑ j : Fin n, |w.1.2 j| ^ (2 : ℝ) := by
          linarith [hnorm_sq_pi w.1.2]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; norm_num
      rw [hsq (u + v), hsq u, hsq v]
      have h1 : (u + v).1.1 = u.1.1 + v.1.1 := rfl
      have h2 : ∑ j : Fin n, ((u + v).1.2 j) ^ 2 =
          ∑ j : Fin n, (u.1.2 j) ^ 2 + ∑ j : Fin n, (v.1.2 j) ^ 2 +
            2 * ∑ j : Fin n, u.1.2 j * v.1.2 j := by
        calc
          ∑ j : Fin n, (u.1.2 j + v.1.2 j) ^ 2
            = ∑ j : Fin n, ((u.1.2 j) ^ 2 + (v.1.2 j) ^ 2 + 2 * (u.1.2 j * v.1.2 j)) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h2]; ring
    rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right, LinearMap.BilinForm.sub_right,
      hpair, hpair, hpair, hpair]
    dsimp only [e]
    simp only [map_sub, minkowskiPConeSpanLinearEquiv_toSpan, Prod.fst_sub, Prod.snd_sub,
      PiLp.sub_apply]
    have hdist : ∑ j : Fin n, (u₁.1.2 j - v₁.1.2 j) * (u₂.1.2 j - v₂.1.2 j) =
        ∑ j : Fin n, u₁.1.2 j * u₂.1.2 j - ∑ j : Fin n, u₁.1.2 j * v₂.1.2 j -
          (∑ j : Fin n, v₁.1.2 j * u₂.1.2 j - ∑ j : Fin n, v₁.1.2 j * v₂.1.2 j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdist]; ring
  refine ⟨toSpan ℝ e₀, he₀_pos, Set.Subset.antisymm (range_toSpan_subset_causalFuture N hFin hPP)
    fun z hz ↦ ?_⟩
  rw [BilinForm.mem_causalFuture_iff, BilinForm.mem_causalSet_iff,
    hB_eval z z, hB_eval z (toSpan ℝ e₀)] at hz
  have he₀_e : e (toSpan ℝ e₀) = (1, 0) := minkowskiPConeSpanLinearEquiv_toSpan e₀
  rw [he₀_e] at hz
  simp only [mul_one, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at hz
  have hsum_eq : ∑ j : Fin n, (e z).2 j * (e z).2 j = ∑ j : Fin n, ((e z).2 j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq ((e z).2 j)).symm
  have hez_mem : e z ∈ minkowskiPCone 2 one_le_two n := by
    rw [mem_minkowskiPCone]
    have hsq_le : ‖(e z).2‖ ^ 2 ≤ (e z).1 ^ 2 := by linarith [hz.1, hnorm_sq_pi (e z).2]
    nlinarith [norm_nonneg (e z).2, hz.2]
  exact ⟨⟨e z, hez_mem⟩, e.injective (minkowskiPConeSpanLinearEquiv_toSpan ⟨e z, hez_mem⟩)⟩

end MinkowskiSpacetimeBenchmark

section SubconeSharpnessBenchmark

/-- Narrow generating subcone `{(x₀, x₁) ∈ ℝ × ℝ | 2 * |x₁| ≤ x₀}` strictly inside the forward
lightcone of two-dimensional Minkowski space. -/
def narrowMinkowskiCone : PointedCone ℝ (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | 2 * |p.2| ≤ p.1}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp hq ⊢
    linarith [abs_add_le p.2 q.2]
  smul_mem' c {p} hp := by
    change 2 * |(c : ℝ) * p.2| ≤ (c : ℝ) * p.1
    rw [abs_mul, abs_of_nonneg c.2, ← mul_assoc, mul_comm 2 (c : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hp c.2

theorem narrowMinkowskiCone_def :
    (narrowMinkowskiCone : Set (ℝ × ℝ)) = {p : ℝ × ℝ | 2 * |p.2| ≤ p.1} :=
  rfl

@[simp, grind =]
theorem mem_narrowMinkowskiCone {p : ℝ × ℝ} :
    p ∈ narrowMinkowskiCone ↔ 2 * |p.2| ≤ p.1 :=
  Iff.rfl

/-- `narrowMinkowskiCone` is proper (`IsZeroSumFree`). -/
theorem isZeroSumFree_narrowMinkowskiCone : IsZeroSumFree narrowMinkowskiCone := by
  rw [PointedCone.isZeroSumFree_iff]
  intro p hp hnp
  rw [SetLike.mem_coe, mem_narrowMinkowskiCone] at hp hnp
  change 2 * |-p.2| ≤ -p.1 at hnp
  rw [abs_neg] at hnp
  have hp2 : p.2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg p.2])
  have hp1 : p.1 = 0 := by linarith [abs_nonneg p.2]
  exact Prod.ext hp1 hp2

/-- `narrowMinkowskiCone` spans `ℝ × ℝ` (`narrowMinkowskiCone - narrowMinkowskiCone = Set.univ`). -/
theorem narrowMinkowskiCone_sub_eq_univ :
    (narrowMinkowskiCone : Set (ℝ × ℝ)) - (narrowMinkowskiCone : Set (ℝ × ℝ)) = Set.univ := by
  ext p
  simp only [Set.mem_sub, SetLike.mem_coe, mem_narrowMinkowskiCone, Set.mem_univ, iff_true]
  let r : ℝ := 2 * |p.2| + |p.1| + 1
  refine ⟨(r + p.1 / 2, p.2 / 2), ?_, (r - p.1 / 2, -p.2 / 2), ?_, ?_⟩
  · dsimp [r]
    rw [abs_div, abs_two]
    linarith [neg_abs_le p.1, abs_nonneg p.1, abs_nonneg p.2]
  · dsimp [r]
    rw [neg_div, abs_neg, abs_div, abs_two]
    linarith [le_abs_self p.1, abs_nonneg p.1, abs_nonneg p.2]
  · exact Prod.ext (by dsimp; ring) (by dsimp; ring)

private lemma mem_minkowskiFuture_of_mem_narrow {p : ℝ × ℝ} (hp : p ∈ narrowMinkowskiCone) :
    p ∈ (causalFuture (BilinForm.minkowskiProd ℝ)) (1, 0) := by
  rw [mem_narrowMinkowskiCone] at hp
  have hp1_nn : 0 ≤ p.1 := by linarith [abs_nonneg p.2]
  have habs_le : |p.2| ≤ p.1 := by linarith [abs_nonneg p.2]
  have hsq_le : p.2 ^ 2 ≤ p.1 ^ 2 := by
    rw [← sq_abs p.2]
    exact pow_le_pow_left₀ (abs_nonneg p.2) habs_le 2
  rw [BilinForm.mem_causalFuture_iff, BilinForm.mem_causalSet_iff, BilinForm.minkowskiProd_apply,
    BilinForm.minkowskiProd_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_one, zero_mul, sub_zero]
  exact ⟨by linarith, hp1_nn⟩

/-- Restricted Minkowski hyperbolic norm `(x₀, x₁) ↦ ENNReal.ofReal √(x₀² - x₁²)` on
`narrowMinkowskiCone`. -/
noncomputable def narrowMinkowskiHyperbolicNorm : HyperbolicNorm narrowMinkowskiCone where
  toFun p := ENNReal.ofReal ((causalNorm (BilinForm.minkowskiProd ℝ)) p.1)
  le_add' u v := by
    have hL := BilinForm.isLorentzian_minkowskiProd ℝ
    have ht : 0 < BilinForm.minkowskiProd ℝ (1, 0) (1, 0) := by simp
    rw [← ENNReal.ofReal_add ((causalNorm_nonneg (BilinForm.minkowskiProd ℝ)) u.1)
      ((causalNorm_nonneg (BilinForm.minkowskiProd ℝ)) v.1)]
    exact ENNReal.ofReal_le_ofReal
      ((causalNorm_add_ge_of_mem_causalFuture (B := (BilinForm.minkowskiProd ℝ))) hL ht
        (mem_minkowskiFuture_of_mem_narrow u.2) (mem_minkowskiFuture_of_mem_narrow v.2))
  map_smul' c v := by
    change ENNReal.ofReal ((causalNorm (BilinForm.minkowskiProd ℝ)) ((c : ℝ) • v.1)) = _
    rw [(causalNorm_smul_of_nonneg (BilinForm.minkowskiProd ℝ)) c.2 v.1, ENNReal.ofReal_mul c.2]

@[simp, grind =]
theorem narrowMinkowskiHyperbolicNorm_apply (p : narrowMinkowskiCone) :
    narrowMinkowskiHyperbolicNorm p =
      ENNReal.ofReal ((causalNorm (BilinForm.minkowskiProd ℝ)) p.1) :=
  rfl

/-- `narrowMinkowskiHyperbolicNorm` is finite-valued. -/
theorem isFinite_narrowMinkowskiHyperbolicNorm : narrowMinkowskiHyperbolicNorm.IsFinite :=
  HyperbolicNorm.isFinite_iff.mpr fun _ ↦ ENNReal.ofReal_ne_top

@[simp]
theorem realVal_narrowMinkowskiHyperbolicNorm (p : narrowMinkowskiCone) :
    narrowMinkowskiHyperbolicNorm.realVal p = (causalNorm (BilinForm.minkowskiProd ℝ)) p.1 := by
  rw [HyperbolicNorm.realVal_def, narrowMinkowskiHyperbolicNorm_apply,
    ENNReal.toReal_ofReal ((causalNorm_nonneg (BilinForm.minkowskiProd ℝ)) p.1)]

@[simp]
theorem conePairing_narrowMinkowskiHyperbolicNorm (u v : narrowMinkowskiCone) :
    narrowMinkowskiHyperbolicNorm.conePairing u v = BilinForm.minkowskiProd ℝ u.1 v.1 := by
  have hB := BilinForm.isLorentzian_minkowskiProd ℝ
  rw [HyperbolicNorm.conePairing_def, realVal_narrowMinkowskiHyperbolicNorm,
    realVal_narrowMinkowskiHyperbolicNorm, realVal_narrowMinkowskiHyperbolicNorm,
    (causalNorm_sq (B :=
      (BilinForm.minkowskiProd ℝ))) (mem_minkowskiFuture_of_mem_narrow (u + v).2).1,
    (causalNorm_sq (B := (BilinForm.minkowskiProd ℝ))) (mem_minkowskiFuture_of_mem_narrow u.2).1,
    (causalNorm_sq (B := (BilinForm.minkowskiProd ℝ))) (mem_minkowskiFuture_of_mem_narrow v.2).1]
  change (BilinForm.minkowskiProd ℝ (u.1 + v.1) (u.1 + v.1) -
      BilinForm.minkowskiProd ℝ u.1 u.1 - BilinForm.minkowskiProd ℝ v.1 v.1) / 2 =
    BilinForm.minkowskiProd ℝ u.1 v.1
  simp only [BilinForm.add_left, BilinForm.add_right, hB.isSymm.eq v.1 u.1]
  ring

/-- `narrowMinkowskiHyperbolicNorm` is positively polarizable. -/
theorem isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm :
    narrowMinkowskiHyperbolicNorm.IsPositivelyPolarizable := by
  rw [narrowMinkowskiHyperbolicNorm.isPositivelyPolarizable_iff_conePairing_bilin
    isFinite_narrowMinkowskiHyperbolicNorm]
  refine ⟨narrowMinkowskiHyperbolicNorm.conePairing_comm, fun a b v w u ↦ ?_⟩
  simp only [conePairing_narrowMinkowskiHyperbolicNorm]
  change BilinForm.minkowskiProd ℝ ((a : ℝ) • v.1 + (b : ℝ) • w.1) u.1 = _
  rw [BilinForm.add_left, BilinForm.smul_left, BilinForm.smul_left]

/-- `narrowMinkowskiHyperbolicNorm` is strictly hyperbolic. -/
theorem isStrictlyHyperbolic_narrowMinkowskiHyperbolicNorm :
    narrowMinkowskiHyperbolicNorm.IsStrictlyHyperbolic := by
  have hL := BilinForm.isLorentzian_minkowskiProd ℝ
  have ht : 0 < BilinForm.minkowskiProd ℝ (1, 0) (1, 0) := by simp
  rw [HyperbolicNorm.isStrictlyHyperbolic_iff]
  intro u v huv
  have hpair := (narrowMinkowskiHyperbolicNorm.conePairing_eq_mul_iff
    isFinite_narrowMinkowskiHyperbolicNorm u v).mpr huv
  rw [conePairing_narrowMinkowskiHyperbolicNorm, realVal_narrowMinkowskiHyperbolicNorm,
    realVal_narrowMinkowskiHyperbolicNorm] at hpair
  rcases ((apply_eq_causalNorm_mul_iff_of_mem_causalFuture (B := (BilinForm.minkowskiProd ℝ))) hL ht
    (mem_minkowskiFuture_of_mem_narrow u.2) (mem_minkowskiFuture_of_mem_narrow v.2)).mp hpair with
    ⟨c, hc, hcol⟩ | ⟨c, hc, hcol⟩
  · exact Or.inl ⟨⟨c, hc⟩, Subtype.ext hcol⟩
  · exact Or.inr ⟨⟨c, hc⟩, Subtype.ext hcol⟩

/-- The induced bilinear form of `narrowMinkowskiHyperbolicNorm` is Lorentzian (via `(1, 0)` in
`coneCore narrowMinkowskiCone`). -/
theorem isLorentzian_inducedBilin_narrowMinkowskiHyperbolicNorm :
    (IsLorentzian (narrowMinkowskiHyperbolicNorm.inducedBilin isFinite_narrowMinkowskiHyperbolicNorm
      isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm)) := by
  let t : narrowMinkowskiCone := ⟨(1, 0), by simp⟩
  have ht_core : t ∈ coneCore narrowMinkowskiCone := by
    rw [mem_coneCore_pointedCone_iff narrowMinkowskiCone narrowMinkowskiCone_sub_eq_univ t]
    intro w
    let D : ℝ := 1 + |w.1| + 2 * |w.2|
    have hD_pos : 0 < D := by dsimp [D]; linarith [abs_nonneg w.1, abs_nonneg w.2]
    refine ⟨D⁻¹, inv_pos.mpr hD_pos, ?_⟩
    rw [mem_narrowMinkowskiCone]
    change 2 * |0 + D⁻¹ * w.2| ≤ 1 + D⁻¹ * w.1
    rw [zero_add, abs_mul, abs_of_pos (inv_pos.mpr hD_pos)]
    have hle : 2 * |w.2| - w.1 ≤ D := by dsimp [D]; linarith [neg_abs_le w.1]
    have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hD_pos).le
    rw [inv_mul_cancel₀ hD_pos.ne'] at hmul
    linarith
  have ht_norm : narrowMinkowskiHyperbolicNorm t = 1 := by
    simp [t, BilinForm.causalNorm_def]
  exact inducedBilin_isLorentzian_of_mem_coneCore narrowMinkowskiHyperbolicNorm
    isFinite_narrowMinkowskiHyperbolicNorm isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm
    isStrictlyHyperbolic_narrowMinkowskiHyperbolicNorm ht_core ht_norm

/-- Sharpness of causal self-duality: `narrowMinkowskiCone` has a Lorentzian Grothendieck span and
nonempty core, yet is **not** causally self-dual because `(1, 1)` belongs to its causal dual but
not to `narrowMinkowskiCone`. -/
theorem not_isCausalSelfDual_narrowMinkowskiHyperbolicNorm :
    ¬ (IsCausalSelfDual (narrowMinkowskiHyperbolicNorm.inducedBilin
      isFinite_narrowMinkowskiHyperbolicNorm
      isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm))
      (Set.range (toSpan ℝ (F := narrowMinkowskiCone))) := by
  let B := narrowMinkowskiHyperbolicNorm.inducedBilin isFinite_narrowMinkowskiHyperbolicNorm
    isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm
  let e := subconeSpanLinearEquiv narrowMinkowskiCone narrowMinkowskiCone_sub_eq_univ
  have hB : B = (BilinForm.minkowskiProd ℝ).comp e.toLinearMap e.toLinearMap := by
    symm
    refine narrowMinkowskiHyperbolicNorm.eq_inducedBilin_of_toSpan
      isFinite_narrowMinkowskiHyperbolicNorm isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm
      fun u v ↦ ?_
    simp [e]
  intro hSD
  rw [BilinForm.isCausalSelfDual_iff] at hSD
  let z := e.symm (1, 1)
  have hz_dual : z ∈ (causalDual B) (Set.range (toSpan ℝ (F := narrowMinkowskiCone))) := by
    refine ⟨?_, ?_⟩
    · rw [BilinForm.mem_causalSet_iff, hB, BilinForm.comp_apply, LinearEquiv.coe_coe,
        e.apply_symm_apply]
      simp
    · rintro _ ⟨p, rfl⟩
      rw [hB, BilinForm.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
        subconeSpanLinearEquiv_toSpan, BilinForm.minkowskiProd_apply]
      simp only [RCLike.inner_apply, conj_trivial, one_mul]
      have hp := mem_narrowMinkowskiCone.mp p.2
      linarith [le_abs_self p.1.2, abs_nonneg p.1.2]
  rw [← hSD] at hz_dual
  obtain ⟨p, hp_eq⟩ := hz_dual
  have hp_val : (p : ℝ × ℝ) = (1, 1) := by
    calc
      (p : ℝ × ℝ) = e (toSpan ℝ p) := (subconeSpanLinearEquiv_toSpan _ _ p).symm
      _ = e z := congrArg e hp_eq
      _ = (1, 1) := e.apply_symm_apply (1, 1)
  have hp_mem : (1, 1) ∈ narrowMinkowskiCone := hp_val ▸ p.2
  rw [mem_narrowMinkowskiCone] at hp_mem
  norm_num at hp_mem

/-- Sharpness of `IsFutureConeInSpan`: `narrowMinkowskiCone` is not a future cone in its
Lorentzian Grothendieck span. -/
theorem not_isFutureConeInSpan_narrowMinkowskiHyperbolicNorm :
    ¬ IsFutureConeInSpan (narrowMinkowskiHyperbolicNorm.inducedBilin
      isFinite_narrowMinkowskiHyperbolicNorm
      isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm) :=
  mt (isFutureConeInSpan_iff_selfDual narrowMinkowskiHyperbolicNorm
    isFinite_narrowMinkowskiHyperbolicNorm isPositivelyPolarizable_narrowMinkowskiHyperbolicNorm
    isLorentzian_inducedBilin_narrowMinkowskiHyperbolicNorm).mp
    not_isCausalSelfDual_narrowMinkowskiHyperbolicNorm
end SubconeSharpnessBenchmark
end LinearCone

namespace BilinForm
/-- Infinite-dimensional intended-domain verification on `ℝ × ℓ²(ℕ, ℝ)`: the forward cone of
`minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)` oriented by `(1, 0)` is a future cone in its Grothendieck
span under `causalFutureHyperbolicNorm`. -/
theorem isFutureConeInSpan_minkowskiProd_l2Nat :
    LinearCone.IsFutureConeInSpan
      (((causalFutureHyperbolicNorm (minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)))
        (isLorentzian_minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2))
        (t := (1, 0)) (by simp)).inducedBilin
        ((isFinite_causalFutureHyperbolicNorm (B := minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)))
          (isLorentzian_minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)) (t := (1, 0)) (by simp))
        ((isPositivelyPolarizable_causalFutureHyperbolicNorm
          (B := minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)))
          (isLorentzian_minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)) (t := (1, 0)) (by simp))) :=
  (isFutureConeInSpan_causalFutureHyperbolicNorm (minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)))
    (isLorentzian_minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)) (by simp)
end BilinForm
end Papers.arxiv_2508_17052
