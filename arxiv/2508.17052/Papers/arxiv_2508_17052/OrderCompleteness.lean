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

public import Papers.arxiv_2508_17052.ConeNormExtension
public import Papers.arxiv_2508_17052.HyperbolicNorms
public import Papers.arxiv_2508_17052.LorentzianSpaces
public import Papers.arxiv_2508_17052.TopologicalCones

/-!
# Order Completeness and Lorentz–Hilbertianity of Spanned Cones

This module formalizes the cone partial order on the Grothendieck span of a proper real linear
cone, the positivity and monotonicity of the Wick-rotation inner product and norm on the cone,
their norm-extension and universal-topology equivalences under nonempty interior, the equivalence
between sequential order completeness and Lorentz–Hilbertianity, and an infinite-dimensional joint
non-vacuity model on `ℝ × ℓ²(ℕ, ℝ)` from Ethan Kharitonov and Argam Ohanyan, *Topological cones
and positively polarizable hyperbolic norms* (`arXiv:2508.17052v2`, Section 3.3).

For any proper additively cancellative real linear cone `F` (`[AddCommMonoid F] [IsCancelAdd F]
[IsZeroSumFree F] [Module (Nonneg ℝ) F]`), the relation `v ≤ w ↔ w - v ∈ Set.range (toSpan ℝ)`
defines a translation-invariant ordered-module partial order `LinearCone.conePartialOrder F` on
`Algebra.GrothendieckAddGroup F`. Whenever `(F, N)` is a finite positively polarizable
hyperbolically normed cone whose induced symmetric bilinear form `N.inducedBilin hFin hPP` is
Lorentzian, every unit timelike vector `t` induces a Wick-rotation inner product that is
nonnegative on `F × F`, making `wickNorm` monotone on `F` with respect to `conePartialOrder F`.
When `Set.range (toSpan ℝ)` has nonempty `wickTopology`-interior, `coneNormExt` of `wickNorm` is
linearly equivalent to `wickNorm`, and `wickTopology` coincides with the universal cone topology
`univTopology ℝ F` induced by the subspace topology on `F`. Under nonempty interior, sequential
forward (and backward) completeness of `(Algebra.GrothendieckAddGroup F, wickTopology,
conePartialOrder F)` is equivalent to `(N.inducedBilin hFin hPP).IsLorentzHilbert`, while the
converse implication from `IsLorentzHilbert` to sequential forward and backward completeness holds
unconditionally without any interior assumption.

## Main declarations

* Cone partial order on `Algebra.GrothendieckAddGroup F`:
  `LinearCone.conePartialOrder`, `LinearCone.conePartialOrder_le_iff`,
  `LinearCone.zero_le_toSpan`, `LinearCone.conePartialOrder_zero_le_iff`,
  `LinearCone.conePartialOrder_neg_le_neg_iff`,
  `LinearCone.isOrderedAddMonoid_conePartialOrder`,
  `LinearCone.isOrderedModule_conePartialOrder`.
* Wick-rotation positivity, cone monotonicity, and norm-extension / universal-topology bridges:
  `LinearCone.HyperbolicNorm.isNontrivial_of_isLorentzian`,
  `LinearCone.wickBilin_toSpan_nonneg`, `LinearCone.wickNorm_toSpan_le_add`,
  `LinearCone.wickNorm_toSpan_mono`, `LinearCone.wickUniformSpace_eq_normUniformSpace`,
  `LinearCone.wickTopology_eq_normTopology`, `LinearCone.coneNormExt_wickNorm_toSpan`,
  `LinearCone.exists_coneNormExt_wickNorm_le_mul_of_nonempty_interior`,
  `LinearCone.normUniformSpace_coneNormExt_wickNorm_eq_of_nonempty_interior`,
  `LinearCone.normTopology_coneNormExt_wickNorm_eq_of_nonempty_interior`,
  `LinearCone.wickTopology_eq_univTopology_of_nonempty_interior`.
* Order completeness and Lorentz–Hilbertianity:
  `LinearCone.completeSpace_wickUniformSpace_of_isSeqForwardComplete`,
  `LinearCone.isLorentzHilbert_of_isSeqForwardComplete`,
  `LinearCone.isSeqForwardComplete_of_isLorentzHilbert`,
  `LinearCone.isLorentzHilbert_iff_isSeqForwardComplete`,
  `LinearCone.isSeqBackwardComplete_conePartialOrder_iff_forward`,
  `LinearCone.isSeqBackwardComplete_of_isLorentzHilbert`,
  `LinearCone.isLorentzHilbert_of_isSeqBackwardComplete`,
  `LinearCone.isLorentzHilbert_iff_isSeqBackwardComplete`.
* Infinite-dimensional Minkowski–Hilbert cone witness on `ℝ × ℓ²(ℕ, ℝ)`:
  `LinearCone.l2MinkowskiBilin`, `LinearCone.isLorentzian_l2MinkowskiBilin`,
  `LinearCone.l2FutureCone`, `LinearCone.coe_l2FutureCone_eq_causalFuture`,
  `LinearCone.isZeroSumFree_l2FutureCone`, `LinearCone.instIsZeroSumFreeL2FutureCone`,
  `LinearCone.l2FutureCone_sub_eq_univ`, `LinearCone.l2FutureConeSpanEquiv`,
  `LinearCone.not_finiteDimensional_l2FutureConeSpan`,
  `LinearCone.nonempty_coneCore_l2FutureCone`, `LinearCone.l2HyperbolicNorm`,
  `LinearCone.isFinite_l2HyperbolicNorm`, `LinearCone.isPositivelyPolarizable_l2HyperbolicNorm`,
  `LinearCone.isNontrivial_l2HyperbolicNorm`,
  `LinearCone.isStrictlyHyperbolic_l2HyperbolicNorm`,
  `LinearCone.inducedBilin_l2HyperbolicNorm_apply`,
  `LinearCone.l2UnitConeElem`, `LinearCone.inducedBilin_l2UnitConeElem_self`,
  `LinearCone.isLorentzian_inducedBilin_l2HyperbolicNorm`,
  `LinearCone.isLorentzHilbert_inducedBilin_l2HyperbolicNorm`,
  `LinearCone.nonempty_interior_l2FutureCone`,
  `LinearCone.isSeqForwardComplete_l2FutureConeSpan`,
  `LinearCone.isSeqBackwardComplete_l2FutureConeSpan`.

## Source correspondence

* `Hypnorm.tex` (Section 3.3, Order completeness and
  Lorentz–Hilbertianity, `Hypnorm.tex:929-1031`):
  * `Hypnorm.tex:946` (partial order on $\mathrm{span}(F)$ induced by a proper linear cone $F$):
    `LinearCone.conePartialOrder`, `LinearCone.conePartialOrder_le_iff`,
    `LinearCone.zero_le_toSpan`, `LinearCone.conePartialOrder_zero_le_iff`,
    `LinearCone.conePartialOrder_neg_le_neg_iff`,
    `LinearCone.isOrderedAddMonoid_conePartialOrder`,
    `LinearCone.isOrderedModule_conePartialOrder`.
  * Lemma 3.29 (`Hypnorm.tex:954-962`, nonnegativity of Wick rotation on $F \times F$):
    `LinearCone.wickBilin_toSpan_nonneg`.
  * Corollary 3.30 (`\label{Cor: Wick norm is monotone}`, `Hypnorm.tex:964-971`):
    `LinearCone.wickNorm_toSpan_le_add`, `LinearCone.wickNorm_toSpan_mono`.
  * Remark 3.31 (`Hypnorm.tex:973-975`) and Lemma 3.32
    (`\label{Lemma: equivilence of norm with extension norm}`, `Hypnorm.tex:978-993`):
    `LinearCone.coneNormExt_wickNorm_toSpan`,
    `LinearCone.exists_coneNormExt_wickNorm_le_mul_of_nonempty_interior`,
    `LinearCone.normUniformSpace_coneNormExt_wickNorm_eq_of_nonempty_interior`,
    `LinearCone.normTopology_coneNormExt_wickNorm_eq_of_nonempty_interior`.
  * Lemma 3.33 (`Hypnorm.tex:995-1000`, equality of Wick norm topology and universal cone
    topology):
    `LinearCone.wickTopology_eq_univTopology_of_nonempty_interior`.
  * Theorem 3.34 (`\label{Theorem: Sequential foward completeness and Lorentz Hilbert}`,
    `Hypnorm.tex:1004-1024`) and backward-completeness remark (`Hypnorm.tex:1026`):
    `LinearCone.completeSpace_wickUniformSpace_of_isSeqForwardComplete`,
    `LinearCone.isLorentzHilbert_of_isSeqForwardComplete`,
    `LinearCone.isSeqForwardComplete_of_isLorentzHilbert`,
    `LinearCone.isLorentzHilbert_iff_isSeqForwardComplete`,
    `LinearCone.isSeqBackwardComplete_conePartialOrder_iff_forward`,
    `LinearCone.isSeqBackwardComplete_of_isLorentzHilbert`,
    `LinearCone.isLorentzHilbert_of_isSeqBackwardComplete`,
    `LinearCone.isLorentzHilbert_iff_isSeqBackwardComplete`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Pointwise Topology Uniformity

open LinearMap (BilinForm)

namespace Papers.arxiv_2508_17052

open scoped Papers.arxiv_2508_17052
open Papers.arxiv_2508_17052.BilinForm

namespace LinearCone

/-! ### Cone Partial Order on `Algebra.GrothendieckAddGroup F` -/

section ConePartialOrder

/-- The partial order on `Algebra.GrothendieckAddGroup F` induced by a proper cancellative real
linear cone `F`, defined by `v ≤ w ↔ w - v ∈ Set.range (toSpan ℝ)`. -/
@[instance_reducible]
def conePartialOrder (F : Type*) [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg ℝ) F] : PartialOrder (Algebra.GrothendieckAddGroup F) where
  le v w := w - v ∈ Set.range (toSpan ℝ (F := F))
  le_refl v := ⟨0, (toSpan_zero ℝ (F := F)).trans (sub_self v).symm⟩
  le_trans u v w huv hvw := by
    obtain ⟨x, hx⟩ := huv
    obtain ⟨y, hy⟩ := hvw
    exact ⟨y + x, (toSpan_add ℝ y x).trans (by rw [hy, hx, sub_add_sub_cancel])⟩
  le_antisymm u v huv hvu := by
    have hneg : -(v - u) ∈ Set.range (toSpan ℝ (F := F)) := by simpa only [neg_sub] using hvu
    exact (sub_eq_zero.mp (eq_zero_of_mem_range_toSpan_of_neg_mem huv hneg)).symm

@[simp, grind =]
theorem conePartialOrder_le_iff {F : Type*} [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg ℝ) F] {v w : Algebra.GrothendieckAddGroup F} :
    @LE.le _ (conePartialOrder F).toLE v w ↔ w - v ∈ Set.range (toSpan ℝ (F := F)) :=
  Iff.rfl

/-- Every cone element `toSpan ℝ x` is nonnegative in `conePartialOrder F`. -/
theorem zero_le_toSpan {F : Type*} [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg ℝ) F] (x : F) :
    @LE.le _ (conePartialOrder F).toLE 0 (toSpan ℝ x) :=
  ⟨x, (sub_zero (toSpan ℝ x)).symm⟩

/-- An element `v` of `Algebra.GrothendieckAddGroup F` satisfies `0 ≤ v` in `conePartialOrder F` if
and only if `v ∈ Set.range (toSpan ℝ)`. -/
theorem conePartialOrder_zero_le_iff {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] {v : Algebra.GrothendieckAddGroup F} :
    @LE.le _ (conePartialOrder F).toLE 0 v ↔ v ∈ Set.range (toSpan ℝ (F := F)) := by
  rw [conePartialOrder_le_iff, sub_zero]

/-- Negation reverses `conePartialOrder F`: `-w ≤ -v ↔ v ≤ w`. -/
theorem conePartialOrder_neg_le_neg_iff {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] {v w : Algebra.GrothendieckAddGroup F} :
    @LE.le _ (conePartialOrder F).toLE (-w) (-v) ↔ @LE.le _ (conePartialOrder F).toLE v w := by
  rw [conePartialOrder_le_iff, conePartialOrder_le_iff, neg_sub_neg]

/-- `Algebra.GrothendieckAddGroup F` is an ordered additive commutative monoid with respect to
`conePartialOrder F`. -/
theorem isOrderedAddMonoid_conePartialOrder (F : Type*) [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] :
    @IsOrderedAddMonoid (Algebra.GrothendieckAddGroup F) _ (conePartialOrder F).toPreorder := by
  let _ : PartialOrder (Algebra.GrothendieckAddGroup F) := conePartialOrder F
  exact
    { add_le_add_left := fun a b hab c ↦ by
        rw [conePartialOrder_le_iff] at hab ⊢
        rwa [add_sub_add_right_eq_sub] }

/-- `Algebra.GrothendieckAddGroup F` is an ordered real module with respect to
`conePartialOrder F`. -/
theorem isOrderedModule_conePartialOrder (F : Type*) [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] :
    @IsOrderedModule ℝ (Algebra.GrothendieckAddGroup F) _ _
      (conePartialOrder F).toPreorder _ _ := by
  let _ : PartialOrder (Algebra.GrothendieckAddGroup F) := conePartialOrder F
  exact
    { smul_le_smul_of_nonneg_left := fun {a} ha {b₁ b₂} hb ↦ by
        obtain ⟨x, hx⟩ := hb
        change a • b₂ - a • b₁ ∈ Set.range (toSpan ℝ (F := F))
        refine ⟨(⟨a, ha⟩ : Nonneg ℝ) • x, ?_⟩
        rw [← smul_toSpan_of_nonneg ha x, hx, smul_sub]
      smul_le_smul_of_nonneg_right := fun {b} hb {a₁ a₂} ha ↦ by
        obtain ⟨x, hx⟩ := hb
        rw [sub_zero] at hx
        change a₂ • b - a₁ • b ∈ Set.range (toSpan ℝ (F := F))
        have hsub : 0 ≤ a₂ - a₁ := sub_nonneg.mpr ha
        refine ⟨(⟨a₂ - a₁, hsub⟩ : Nonneg ℝ) • x, ?_⟩
        rw [← smul_toSpan_of_nonneg hsub x, hx, sub_smul] }

end ConePartialOrder

/-! ### Wick-Rotation Positivity, Monotonicity, and Norm-Extension Bridges -/

/-- If the symmetric bilinear form induced by a finite positively polarizable hyperbolic norm `N`
is Lorentzian, then `N` is automatically non-trivial (`∃ t₀ : F, 0 < N t₀`). -/
theorem HyperbolicNorm.isNontrivial_of_isLorentzian {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] {N : HyperbolicNorm F} (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : IsLorentzian (N.inducedBilin hFin hPP)) :
    N.IsNontrivial := by
  by_contra hTriv
  rw [HyperbolicNorm.isNontrivial_iff] at hTriv
  push Not at hTriv
  have hZeroVal : ∀ z : F, N.realVal z = 0 := fun z ↦
    (N.realVal_eq_zero_iff hFin).mpr (nonpos_iff_eq_zero.mp (hTriv z))
  have hZeroBilin : (0 : BilinForm ℝ (Algebra.GrothendieckAddGroup F)) =
      N.inducedBilin hFin hPP := by
    refine N.eq_inducedBilin_of_toSpan hFin hPP fun v w ↦ ?_
    simp [HyperbolicNorm.conePairing_def, hZeroVal]
  obtain ⟨t, ht⟩ := hL.exists_unit_timelike
  rw [← hZeroBilin] at ht
  exact zero_ne_one ht

section WickConeBridges

private lemma exists_unit_orientation_subset_causalFuture {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1) :
    ∃ t' : Algebra.GrothendieckAddGroup F,
      N.inducedBilin hFin hPP t' t' = 1 ∧
      (t' = t ∨ t' = -t) ∧
      Set.range (toSpan ℝ (F := F)) ⊆ causalFuture (N.inducedBilin hFin hPP) t' := by
  let B := N.inducedBilin hFin hPP
  obtain ⟨t₀, _, ht₀_val⟩ := N.exists_unit hFin (N.isNontrivial_of_isLorentzian hFin hPP hL)
  let u₀ : Algebra.GrothendieckAddGroup F := toSpan ℝ t₀
  have hu₀_unit : B u₀ u₀ = 1 := by
    dsimp only [B, u₀]
    rw [N.inducedBilin_toSpan_self hFin hPP t₀, ht₀_val, one_pow]
  have hu₀_pos : 0 < B u₀ u₀ := by linarith
  have hsub_u₀ : Set.range (toSpan ℝ (F := F)) ⊆ causalFuture B u₀ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mem_causalSet_iff]
      dsimp only [B]
      rw [N.inducedBilin_toSpan_self hFin hPP x]
      exact sq_nonneg (N.realVal x)
    · dsimp only [B, u₀]
      exact (mul_nonneg (N.realVal_nonneg x) (N.realVal_nonneg t₀)).trans
        (N.realVal_mul_le_inducedBilin_toSpan hFin hPP x t₀)
  rcases le_total 0 (B u₀ t) with hpos | hneg
  · have ht_pos : 0 < B t t := by linarith
    have hu₀_mem : u₀ ∈ causalFuture B t := ⟨hu₀_pos.le, hpos⟩
    have hEq := causalFuture_eq_of_mem_causalFuture hL ht_pos hu₀_mem hu₀_pos
    exact ⟨t, ht, Or.inl rfl, hEq ▸ hsub_u₀⟩
  · have hnt : B (-t) (-t) = 1 := by simpa using ht
    have hnt_pos : 0 < B (-t) (-t) := by linarith
    have hu₀_mem : u₀ ∈ causalFuture B (-t) := ⟨hu₀_pos.le, by simpa using hneg⟩
    have hEq := causalFuture_eq_of_mem_causalFuture hL hnt_pos hu₀_mem hu₀_pos
    exact ⟨-t, hnt, Or.inr rfl, hEq ▸ hsub_u₀⟩

/-- Whenever the induced symmetric bilinear form `N.inducedBilin hFin hPP` is Lorentzian on
`Algebra.GrothendieckAddGroup F`, the Wick-rotation inner product associated to any unit timelike
vector `t` is nonnegative on all pairs of cone elements `toSpan ℝ x` and `toSpan ℝ y`. -/
theorem wickBilin_toSpan_nonneg {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1) (x y : F) :
    0 ≤ wickBilin (N.inducedBilin hFin hPP) t (toSpan ℝ x) (toSpan ℝ y) := by
  let B := N.inducedBilin hFin hPP
  obtain ⟨t', ht', hsign, hsub⟩ := exists_unit_orientation_subset_causalFuture N hFin hPP hL ht
  have hwick_eq : wickBilin B t' = wickBilin B t := by
    rcases hsign with rfl | rfl
    · rfl
    · exact wickBilin_neg_left B t
  rw [← hwick_eq]
  let ux := toSpan ℝ x
  let uy := toSpan ℝ y
  have hux : ux ∈ causalFuture B t' := hsub ⟨x, rfl⟩
  have huy : uy ∈ causalFuture B t' := hsub ⟨y, rfl⟩
  have hw_ux : wickNorm B hL ht' (spaceProj B t' ux) ≤ timeCoord B t' ux :=
    wickNorm_spaceProj_le_timeCoord hL ht' hux
  have hw_uy : wickNorm B hL ht' (spaceProj B t' uy) ≤ timeCoord B t' uy :=
    wickNorm_spaceProj_le_timeCoord hL ht' huy
  have hcs := abs_wickBilin_le_wickNorm_mul B hL ht' (spaceProj B t' ux) (spaceProj B t' uy)
  rw [wickBilin_spaceProj_left B ht', spaceProj_idem ht'] at hcs
  have hprod :
      wickNorm B hL ht' (spaceProj B t' ux) * wickNorm B hL ht' (spaceProj B t' uy) ≤
        timeCoord B t' ux * timeCoord B t' uy :=
    mul_le_mul hw_ux hw_uy (wickNorm_nonneg B hL ht' _) hux.2
  have hB_le : B (spaceProj B t' ux) (spaceProj B t' uy) ≤
      |-(B (spaceProj B t' ux) (spaceProj B t' uy))| := by
    rw [abs_neg]
    exact le_abs_self _
  rw [wickBilin_apply]
  linarith

/-- Adding any cone element `z : F` increases or preserves the Wick-rotation norm on `F`. -/
theorem wickNorm_toSpan_le_add {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1) (x z : F) :
    wickNorm (N.inducedBilin hFin hPP) hL ht (toSpan ℝ x) ≤
      wickNorm (N.inducedBilin hFin hPP) hL ht (toSpan ℝ (x + z)) := by
  let B := N.inducedBilin hFin hPP
  have hxz : 0 ≤ wickBilin B t (toSpan ℝ x) (toSpan ℝ z) :=
    wickBilin_toSpan_nonneg N hFin hPP hL ht x z
  have hzx : 0 ≤ wickBilin B t (toSpan ℝ z) (toSpan ℝ x) :=
    wickBilin_toSpan_nonneg N hFin hPP hL ht z x
  have hzz : 0 ≤ wickBilin B t (toSpan ℝ z) (toSpan ℝ z) :=
    wickBilin_self_nonneg hL ht (toSpan ℝ z)
  have hsq :
      wickNorm B hL ht (toSpan ℝ x) ^ 2 ≤ wickNorm B hL ht (toSpan ℝ (x + z)) ^ 2 := by
    rw [wickNorm_sq B hL ht, wickNorm_sq B hL ht, toSpan_add,
      BilinForm.add_left, BilinForm.add_right, BilinForm.add_right]
    linarith
  nlinarith [wickNorm_nonneg B hL ht (toSpan ℝ x), wickNorm_nonneg B hL ht (toSpan ℝ (x + z))]

/-- Monotonicity of the Wick-rotation norm on a proper cancellative linear cone `F` with respect to
`conePartialOrder F`: if `toSpan ℝ x ≤ toSpan ℝ y`, then `wickNorm (toSpan ℝ x) ≤
wickNorm (toSpan ℝ y)`. -/
theorem wickNorm_toSpan_mono {F : Type*} [AddCommMonoid F] [IsCancelAdd F] [IsZeroSumFree F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1) {x y : F}
    (hxy : @LE.le _ (conePartialOrder F).toLE (toSpan ℝ x) (toSpan ℝ y)) :
    wickNorm (N.inducedBilin hFin hPP) hL ht (toSpan ℝ x) ≤
      wickNorm (N.inducedBilin hFin hPP) hL ht (toSpan ℝ y) := by
  obtain ⟨z, hz⟩ := conePartialOrder_le_iff.mp hxy
  have hy : toSpan ℝ y = toSpan ℝ (x + z) := by
    rw [toSpan_add]
    exact eq_add_of_sub_eq' hz.symm
  rw [hy]
  exact wickNorm_toSpan_le_add N hFin hPP hL ht x z

/-- The `UniformSpace` `wickUniformSpace B hL ht` coincides with
`normUniformSpace (wickNorm B hL ht)`. -/
theorem wickUniformSpace_eq_normUniformSpace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (hL : IsLorentzian B) {t : V} (ht : B t t = 1) :
    wickUniformSpace B hL ht = normUniformSpace (wickNorm B hL ht) :=
  rfl

/-- The `TopologicalSpace` `wickTopology B hL ht` coincides with
`normTopology (wickNorm B hL ht)`. -/
theorem wickTopology_eq_normTopology {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : BilinForm ℝ V) (hL : IsLorentzian B) {t : V} (ht : B t t = 1) :
    wickTopology B hL ht = normTopology (wickNorm B hL ht) :=
  rfl

/-- The cone norm extension `coneNormExt` of a Wick-rotation norm agrees identically with the
Wick-rotation norm on `Set.range (toSpan ℝ)`. -/
theorem coneNormExt_wickNorm_toSpan {F : Type*} [AddCommMonoid F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1) (u : F) :
    coneNormExt (wickNorm (N.inducedBilin hFin hPP) hL ht) (toSpan ℝ u) =
      wickNorm (N.inducedBilin hFin hPP) hL ht (toSpan ℝ u) :=
  coneNormExt_toSpan (wickNorm (N.inducedBilin hFin hPP) hL ht) u

/-- If `Set.range (toSpan ℝ)` has nonempty interior in `wickTopology`, then the cone norm extension
`coneNormExt` of `wickNorm` is bounded above by a positive multiple of `wickNorm` (and is therefore
equivalent to `wickNorm` on `Algebra.GrothendieckAddGroup F`). -/
theorem exists_coneNormExt_wickNorm_le_mul_of_nonempty_interior {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Algebra.GrothendieckAddGroup F,
      coneNormExt (wickNorm (N.inducedBilin hFin hPP) hL ht) x ≤
        K * wickNorm (N.inducedBilin hFin hPP) hL ht x := by
  rw [wickTopology_eq_normTopology] at hint
  exact exists_coneNormExt_le_mul_of_nonempty_interior
    (fun x hx ↦ (wickNorm_eq_zero_iff (N.inducedBilin hFin hPP) hL ht x).mp hx) hint

/-- Under nonempty `wickTopology`-interior of `Set.range (toSpan ℝ)`, the cone norm extension of
`wickNorm` induces the exact same `UniformSpace` as `wickUniformSpace`. -/
theorem normUniformSpace_coneNormExt_wickNorm_eq_of_nonempty_interior {F : Type*}
    [AddCommMonoid F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    normUniformSpace (coneNormExt (wickNorm (N.inducedBilin hFin hPP) hL ht)) =
      wickUniformSpace (N.inducedBilin hFin hPP) hL ht := by
  rw [wickTopology_eq_normTopology] at hint
  rw [wickUniformSpace_eq_normUniformSpace]
  exact normUniformSpace_coneNormExt_eq_of_nonempty_interior
    (fun x hx ↦ (wickNorm_eq_zero_iff (N.inducedBilin hFin hPP) hL ht x).mp hx) hint

/-- Under nonempty `wickTopology`-interior of `Set.range (toSpan ℝ)`, the cone norm extension of
`wickNorm` induces the exact same `TopologicalSpace` as `wickTopology`. -/
theorem normTopology_coneNormExt_wickNorm_eq_of_nonempty_interior {F : Type*}
    [AddCommMonoid F] [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    normTopology (coneNormExt (wickNorm (N.inducedBilin hFin hPP) hL ht)) =
      wickTopology (N.inducedBilin hFin hPP) hL ht :=
  congrArg (@UniformSpace.toTopologicalSpace (Algebra.GrothendieckAddGroup F))
    (normUniformSpace_coneNormExt_wickNorm_eq_of_nonempty_interior N hFin hPP hL ht hint)

/-- If `Set.range (toSpan ℝ)` has nonempty interior in `wickTopology` and `F` is endowed with the
subspace topology induced by `wickTopology` along `toSpan ℝ`, then `wickTopology` coincides with
the universal cone topology `univTopology ℝ F`. -/
theorem wickTopology_eq_univTopology_of_nonempty_interior {F : Type*} [AddCommMonoid F]
    [Module (Nonneg ℝ) F] (N : HyperbolicNorm F) (hFin : N.IsFinite)
    (hPP : N.IsPositivelyPolarizable) (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    wickTopology (N.inducedBilin hFin hPP) hL ht =
      @univTopology ℝ F _ _ _ _ _ _
        (TopologicalSpace.induced (toSpan ℝ) (wickTopology (N.inducedBilin hFin hPP) hL ht)) := by
  let B := N.inducedBilin hFin hPP
  let τ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := wickTopology B hL ht
  let τF : TopologicalSpace F := TopologicalSpace.induced (toSpan ℝ) τ
  have hτ_eq : τ = normTopology (wickNorm B hL ht) := wickTopology_eq_normTopology B hL ht
  have hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _ := by
    rw [hτ_eq]; exact isTopologicalAddGroup_normTopology (wickNorm B hL ht)
  have hSMul : @ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) _ _ τ := by
    rw [hτ_eq]; exact continuousSMul_normTopology (wickNorm B hL ht)
  let _ : TopologicalSpace F := τF
  have hContToSpan : @Continuous F (Algebra.GrothendieckAddGroup F) τF τ (toSpan ℝ) :=
    continuous_induced_dom
  refine le_antisymm ?_ (univTopology_le hAddGrp hSMul hContToSpan)
  rw [univTopology_def]
  refine le_iInf fun i ↦ ?_
  rw [← continuous_iff_le_induced]
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  have _ : IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) := hAddGrp
  have _ : ContinuousSMul ℝ (Algebra.GrothendieckAddGroup F) := hSMul
  let f := solutionMap i
  have hf : Continuous f := continuous_solutionMap i
  refine continuous_of_continuousAt_zero (spanLift f).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  intro UW hUW
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0_U₀⟩ := mem_nhds_iff.mp hUW
  obtain ⟨BW, hBW_open, h0_BW, hBW_sub⟩ := exists_isOpen_zero_mem_sub_subset hU₀_open h0_U₀
  let NF : Set F := f ⁻¹' BW
  have hNF_open : IsOpen NF := hBW_open.preimage hf
  have h0_NF : (0 : F) ∈ NF := by change f 0 ∈ BW; simpa only [map_zero] using h0_BW
  obtain ⟨M, hM_open, hM_pre⟩ := isOpen_induced_iff.mp hNF_open
  have hM_inter : M ∩ Set.range (toSpan ℝ) = toSpan ℝ '' NF := by
    ext z
    constructor
    · rintro ⟨hzM, x, rfl⟩
      have hxNF : x ∈ NF := by rw [← hM_pre]; exact hzM
      exact ⟨x, hxNF, rfl⟩
    · rintro ⟨x, hxNF, rfl⟩
      have hxM : toSpan ℝ x ∈ M := by change x ∈ toSpan ℝ ⁻¹' M; rwa [hM_pre]
      exact ⟨hxM, x, rfl⟩
  have h0M : (0 : Algebra.GrothendieckAddGroup F) ∈ M := by
    have h0_img : (0 : Algebra.GrothendieckAddGroup F) ∈ toSpan ℝ '' NF :=
      ⟨0, h0_NF, map_zero (toSpan ℝ)⟩
    rw [← hM_inter] at h0_img
    exact h0_img.1
  obtain ⟨s, hs⟩ := hint
  obtain ⟨δ, hδ_pos, hδs_M⟩ :=
    exists_pos_smul_mem_of_mem_nhds_zero (K := ℝ) (hM_open.mem_nhds h0M) s
  let U : Set (Algebra.GrothendieckAddGroup F) := interior (Set.range (toSpan ℝ))
  let Wset : Set (Algebra.GrothendieckAddGroup F) := M ∩ (fun z ↦ δ⁻¹ • z) ⁻¹' U
  have hW_open : IsOpen Wset := hM_open.inter (isOpen_interior.preimage (continuous_const_smul δ⁻¹))
  have hδs_W : δ • s ∈ Wset :=
    ⟨hδs_M, by change δ⁻¹ • (δ • s) ∈ U; rw [inv_smul_smul₀ hδ_pos.ne']; exact hs⟩
  have hW_sub : Wset ⊆ toSpan ℝ '' NF := by
    rw [← hM_inter]
    rintro z ⟨hzM, hzU⟩
    obtain ⟨x, hx⟩ := interior_subset hzU
    refine ⟨hzM, (⟨δ, hδ_pos.le⟩ : Nonneg ℝ) • x, ?_⟩
    rw [← smul_toSpan_of_nonneg hδ_pos.le, hx, smul_inv_smul₀ hδ_pos.ne']
  have hIntImg : (interior (toSpan ℝ '' NF)).Nonempty :=
    ⟨δ • s, mem_interior.mpr ⟨Wset, hW_sub, hW_open, hδs_W⟩⟩
  have hS_nhds : toSpan ℝ '' NF - toSpan ℝ '' NF ∈ 𝓝 (0 : Algebra.GrothendieckAddGroup F) :=
    sub_self_mem_nhds_zero_of_nonempty_interior hIntImg
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hS_nhds ?_
  rintro y ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
  change spanLift f (toSpan ℝ x₁ - toSpan ℝ x₂) ∈ UW
  rw [spanLift_sub_toSpan]
  exact hU₀_sub (hBW_sub ⟨f x₁, hx₁, f x₂, hx₂, rfl⟩)

end WickConeBridges

/-! ### Order Completeness and Lorentz–Hilbertianity -/

section OrderCompleteness

private lemma sum_half_pow_lt_two (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j < 2 := by
  have hsum : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hpos : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ k := by positivity
  linarith

private lemma partialSum_cone_monotone {F : Type*} [AddCommMonoid F] [IsCancelAdd F]
    [IsZeroSumFree F] [Module (Nonneg ℝ) F] (f : ℕ → F) :
    @Monotone ℕ (Algebra.GrothendieckAddGroup F) _ (conePartialOrder F).toPreorder
      (fun k ↦ ∑ j ∈ Finset.range k, toSpan ℝ (f j)) := by
  let _ : PartialOrder (Algebra.GrothendieckAddGroup F) := conePartialOrder F
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [conePartialOrder_le_iff, Finset.sum_range_succ, add_sub_cancel_left]
  exact ⟨f k, rfl⟩

/-- Forward direction of the order-completeness theorem (uniform-space completeness form): if
`Set.range (toSpan ℝ)` has nonempty `wickTopology`-interior and `Algebra.GrothendieckAddGroup F` is
sequentially forward complete under `(wickTopology, conePartialOrder F)`, then `wickUniformSpace`
is complete. -/
theorem completeSpace_wickUniformSpace_of_isSeqForwardComplete {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty)
    (hfwd : @IsSeqForwardComplete (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht) (conePartialOrder F).toPreorder) :
    @CompleteSpace (Algebra.GrothendieckAddGroup F)
      (wickUniformSpace (N.inducedBilin hFin hPP) hL ht) := by
  let B := N.inducedBilin hFin hPP
  let n := wickNorm B hL ht
  let _ : NormedAddCommGroup (Algebra.GrothendieckAddGroup F) := wickNormedAddCommGroup B hL ht
  let _ : PartialOrder (Algebra.GrothendieckAddGroup F) := conePartialOrder F
  rw [← wickNormedAddCommGroup_toUniformSpace B hL ht]
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  obtain ⟨K, hK_pos, hK_le⟩ :=
    exists_coneNormExt_wickNorm_le_mul_of_nonempty_interior N hFin hPP hL ht hint
  have hCauchy : ∀ k : ℕ, ∃ M : ℕ, ∀ i ≥ M, ∀ j ≥ M,
      coneNormExt n (x i - x j) < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have hε : 0 < (1 / 2 : ℝ) ^ (k + 1) / K := div_pos (by positivity) hK_pos
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hx _ hε
    refine ⟨M, fun i hi j hj ↦ ?_⟩
    have hdist : n (x i - x j) < (1 / 2 : ℝ) ^ (k + 1) / K := by
      simpa only [dist_eq_norm, wickNormedAddCommGroup_norm B hL ht] using hM i hi j hj
    exact (hK_le (x i - x j)).trans_lt ((lt_div_iff₀' hK_pos).mp hdist)
  choose M hM using hCauchy
  let φ : ℕ → ℕ := Nat.rec (M 0) fun k prev ↦ max (prev + 1) (M (k + 1))
  have hφ_strictMono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφ_ge_M : ∀ k : ℕ, M k ≤ φ k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hstep_ext : ∀ k : ℕ, coneNormExt n (x (φ (k + 1)) - x (φ k)) < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have h1 : coneNormExt n (x (φ (k + 1)) - x (φ k)) < (1 / 2 : ℝ) ^ (k + 1) :=
      hM k (φ (k + 1)) ((hφ_ge_M k).trans (hφ_strictMono (Nat.lt_succ_self k)).le) (φ k) (hφ_ge_M k)
    have hpow : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
    exact h1.trans hpow
  have hdecomp : ∀ k : ℕ, ∃ u v : F,
      x (φ (k + 1)) - x (φ k) = toSpan ℝ u - toSpan ℝ v ∧
      n (toSpan ℝ u) + n (toSpan ℝ v) < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hgap : 0 < (1 / 2 : ℝ) ^ k - coneNormExt n (x (φ (k + 1)) - x (φ k)) :=
      sub_pos.mpr (hstep_ext k)
    obtain ⟨u, v, huv_eq, huv_lt⟩ := exists_decomp_lt_add n (x (φ (k + 1)) - x (φ k)) hgap
    exact ⟨u, v, huv_eq, by simpa only [add_sub_cancel] using huv_lt⟩
  choose u v huv_eq huv_lt using hdecomp
  let U : ℕ → Algebra.GrothendieckAddGroup F := fun k ↦ ∑ j ∈ Finset.range k, toSpan ℝ (u j)
  let Vsum : ℕ → Algebra.GrothendieckAddGroup F := fun k ↦ ∑ j ∈ Finset.range k, toSpan ℝ (v j)
  have hsum_le : ∀ (g : ℕ → Algebra.GrothendieckAddGroup F) (k : ℕ),
      n (∑ j ∈ Finset.range k, g j) ≤ ∑ j ∈ Finset.range k, n (g j) := fun g k ↦ by
    simpa only [wickNormedAddCommGroup_norm B hL ht] using norm_sum_le (Finset.range k) g
  have hU_norm : ∀ k : ℕ, n (U k) < 2 := fun k ↦ by
    have hle₁ : n (U k) ≤ ∑ j ∈ Finset.range k, n (toSpan ℝ (u j)) := hsum_le _ k
    have hle₂ : ∑ j ∈ Finset.range k, n (toSpan ℝ (u j)) ≤
        ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ ↦
        (le_add_of_nonneg_right (wickNorm_nonneg B hL ht _)).trans (huv_lt j).le
    exact (hle₁.trans hle₂).trans_lt (sum_half_pow_lt_two k)
  have hV_norm : ∀ k : ℕ, n (Vsum k) < 2 := fun k ↦ by
    have hle₁ : n (Vsum k) ≤ ∑ j ∈ Finset.range k, n (toSpan ℝ (v j)) := hsum_le _ k
    have hle₂ : ∑ j ∈ Finset.range k, n (toSpan ℝ (v j)) ≤
        ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum fun j _ ↦
        (le_add_of_nonneg_left (wickNorm_nonneg B hL ht _)).trans (huv_lt j).le
    exact (hle₁.trans hle₂).trans_lt (sum_half_pow_lt_two k)
  obtain ⟨s, hs⟩ := hint
  have hs_nhds : Set.range (toSpan ℝ (F := F)) ∈ 𝓝 s := mem_interior_iff_mem_nhds.mp hs
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hbound_of_lt_two : ∀ z : Algebra.GrothendieckAddGroup F, n z < 2 →
      z ≤ (2 / δ) • s := fun z hz ↦ by
    have hball_mem : s - (δ / 2) • z ∈ Metric.ball s δ := by
      rw [Metric.mem_ball, dist_eq_norm, wickNormedAddCommGroup_norm B hL ht]
      have hsub : s - (δ / 2) • z - s = -((δ / 2) • z) := by abel
      rw [hsub, map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg (half_pos hδ_pos).le]
      calc
        δ / 2 * wickNorm B hL ht z < δ / 2 * 2 := mul_lt_mul_of_pos_left hz (half_pos hδ_pos)
        _ = δ := div_mul_cancel₀ δ two_ne_zero
    obtain ⟨w, hw⟩ := hball hball_mem
    let c : Nonneg ℝ := ⟨2 / δ, div_nonneg zero_le_two hδ_pos.le⟩
    rw [conePartialOrder_le_iff]
    refine ⟨c • w, ?_⟩
    rw [← coe_smul_toSpan c w, hw, smul_sub, smul_smul]
    have hcancel : (c : ℝ) * (δ / 2) = 1 := by
      change 2 / δ * (δ / 2) = 1
      field_simp [hδ_pos.ne']
    rw [hcancel, one_smul]
  have hU_bdd : BddAbove (Set.range U) :=
    ⟨(2 / δ) • s, by rintro _ ⟨k, rfl⟩; exact hbound_of_lt_two (U k) (hU_norm k)⟩
  have hV_bdd : BddAbove (Set.range Vsum) :=
    ⟨(2 / δ) • s, by rintro _ ⟨k, rfl⟩; exact hbound_of_lt_two (Vsum k) (hV_norm k)⟩
  obtain ⟨uLim, huLim⟩ := hfwd U (partialSum_cone_monotone u) hU_bdd
  obtain ⟨vLim, hvLim⟩ := hfwd Vsum (partialSum_cone_monotone v) hV_bdd
  have huLim' : Filter.Tendsto U Filter.atTop (𝓝 uLim) := huLim
  have hvLim' : Filter.Tendsto Vsum Filter.atTop (𝓝 vLim) := hvLim
  have htele : ∀ k : ℕ, x (φ k) = x (φ 0) + U k - Vsum k := fun k ↦ by
    induction k with
    | zero => simp [U, Vsum]
    | succ k ih =>
      have hstep := eq_add_of_sub_eq (huv_eq k)
      rw [hstep, ih]
      simp only [U, Vsum, Finset.sum_range_succ]
      abel
  have hsub_tendsto :
      Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 (x (φ 0) + uLim - vLim)) := by
    have hEq : (x ∘ φ) = fun k ↦ x (φ 0) + U k - Vsum k := funext htele
    rw [hEq]
    exact (tendsto_const_nhds.add huLim').sub hvLim'
  exact ⟨x (φ 0) + uLim - vLim,
    tendsto_nhds_of_cauchySeq_of_subseq hx hφ_strictMono.tendsto_atTop hsub_tendsto⟩

/-- If `Set.range (toSpan ℝ)` has nonempty `wickTopology`-interior and
`Algebra.GrothendieckAddGroup F` is sequentially forward complete with respect to
`(wickTopology, conePartialOrder F)`, then `N.inducedBilin hFin hPP` makes
`Algebra.GrothendieckAddGroup F` a Lorentz–Hilbert space. -/
theorem isLorentzHilbert_of_isSeqForwardComplete {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty)
    (hfwd : @IsSeqForwardComplete (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht) (conePartialOrder F).toPreorder) :
    IsLorentzHilbert (N.inducedBilin hFin hPP) :=
  ⟨hL, t, ht, completeSpace_wickUniformSpace_of_isSeqForwardComplete N hFin hPP hL ht hint hfwd⟩

/-- If `N.inducedBilin hFin hPP` makes `Algebra.GrothendieckAddGroup F` a Lorentz–Hilbert space,
then `Algebra.GrothendieckAddGroup F` is sequentially forward complete with respect to
`wickTopology` and `conePartialOrder F` (requiring no interior assumption). -/
theorem isSeqForwardComplete_of_isLorentzHilbert {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hLH : IsLorentzHilbert (N.inducedBilin hFin hPP)) :
    @IsSeqForwardComplete (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht) (conePartialOrder F).toPreorder := by
  let B := N.inducedBilin hFin hPP
  obtain ⟨t', ht', _, hsub⟩ := exists_unit_orientation_subset_causalFuture N hFin hPP hL ht
  rw [wickTopology_eq B hL ht ht']
  have hComp : @CompleteSpace (Algebra.GrothendieckAddGroup F) (wickUniformSpace B hL ht') :=
    (isLorentzHilbert_iff_forall.mp hLH).2 hL t' ht'
  let _ : NormedAddCommGroup (Algebra.GrothendieckAddGroup F) := wickNormedAddCommGroup B hL ht'
  have _ : CompleteSpace (Algebra.GrothendieckAddGroup F) := hComp
  let _ : PartialOrder (Algebra.GrothendieckAddGroup F) := conePartialOrder F
  intro v hv_mono hv_bdd
  obtain ⟨y, hy⟩ := hv_bdd
  let α : ℕ → ℝ := fun k ↦ timeCoord B t' (v k)
  let w : ℕ → Algebra.GrothendieckAddGroup F := fun k ↦ spaceProj B t' (v k)
  have hstep_le : ∀ k : ℕ, ‖w (k + 1) - w k‖ ≤ α (k + 1) - α k := fun k ↦ by
    have hmem : v (k + 1) - v k ∈ causalFuture B t' :=
      hsub (conePartialOrder_le_iff.mp (hv_mono (Nat.le_succ k)))
    have hproj := wickNorm_spaceProj_le_timeCoord hL ht' hmem
    rw [spaceProj_sub B, timeCoord_sub B] at hproj
    simpa only [wickNormedAddCommGroup_norm B hL ht', α, w] using hproj
  have hα_mono : Monotone α :=
    monotone_nat_of_le_succ fun k ↦ by linarith [hstep_le k, norm_nonneg (w (k + 1) - w k)]
  have hα_bdd : BddAbove (Set.range α) := by
    refine ⟨timeCoord B t' y, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hvk_y : v k ≤ y := hy ⟨k, rfl⟩
    have hmem : y - v k ∈ causalFuture B t' := hsub (conePartialOrder_le_iff.mp hvk_y)
    have ht_nn : 0 ≤ timeCoord B t' (y - v k) := hmem.2
    rw [timeCoord_sub B] at ht_nn
    dsimp only [α]
    linarith
  have hα_lim : Filter.Tendsto α Filter.atTop (𝓝 (⨆ k, α k)) :=
    tendsto_atTop_ciSup hα_mono hα_bdd
  have hw_add_le : ∀ k d : ℕ, ‖w (k + d) - w k‖ ≤ α (k + d) - α k := fun k d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc k d 1]
      have hsplit : w (k + d + 1) - w k = (w (k + d + 1) - w (k + d)) + (w (k + d) - w k) :=
        (sub_add_sub_cancel _ _ _).symm
      calc
        ‖w (k + d + 1) - w k‖
          ≤ ‖w (k + d + 1) - w (k + d)‖ + ‖w (k + d) - w k‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ (α (k + d + 1) - α (k + d)) + (α (k + d) - α k) := add_le_add (hstep_le (k + d)) ih
        _ = α (k + d + 1) - α k := by ring
  have hw_abs_le : ∀ j k : ℕ, ‖w j - w k‖ ≤ |α j - α k| := fun j k ↦ by
    rcases le_total k j with hkj | hjk
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
      exact (hw_add_le k d).trans (le_abs_self _)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
      rw [norm_sub_rev, abs_sub_comm]
      exact (hw_add_le j d).trans (le_abs_self _)
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hα_lim.cauchySeq ε hε
    refine ⟨N₀, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hw_abs_le j k).trans_lt (by simpa only [Real.dist_eq] using hN₀ j hj k hk)
  obtain ⟨wLim, hw_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  let aLim : ℝ := ⨆ k, α k
  have hα_smul_lim : Filter.Tendsto (fun k ↦ α k • t') Filter.atTop (𝓝 (aLim • t')) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hα_lim ε hε
    refine ⟨N₀, fun k hk ↦ ?_⟩
    rw [dist_eq_norm, wickNormedAddCommGroup_norm B hL ht', ← sub_smul, map_smul_eq_mul,
      Real.norm_eq_abs, wickNorm_self B hL ht', mul_one]
    simpa only [Real.dist_eq] using hN₀ k hk
  refine ⟨aLim • t' + wLim, ?_⟩
  have hv_eq : v = fun k ↦ α k • t' + w k :=
    funext fun k ↦ (timeCoord_add_spaceProj B t' (v k)).symm
  rw [hv_eq]
  exact hα_smul_lim.add hw_lim

/-- Under nonempty `wickTopology`-interior of `Set.range (toSpan ℝ)`,
`IsLorentzHilbert (N.inducedBilin hFin hPP)` holds if and only if
`Algebra.GrothendieckAddGroup F` is sequentially forward complete with respect to `wickTopology`
and `conePartialOrder F`. -/
theorem isLorentzHilbert_iff_isSeqForwardComplete {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    IsLorentzHilbert (N.inducedBilin hFin hPP) ↔
      @IsSeqForwardComplete (Algebra.GrothendieckAddGroup F)
        (wickTopology (N.inducedBilin hFin hPP) hL ht) (conePartialOrder F).toPreorder :=
  ⟨isSeqForwardComplete_of_isLorentzHilbert N hFin hPP hL ht,
    isLorentzHilbert_of_isSeqForwardComplete N hFin hPP hL ht hint⟩

/-- For any topological additive group topology `τ` on `Algebra.GrothendieckAddGroup F`, sequential
backward completeness with respect to `conePartialOrder F` is equivalent to sequential forward
completeness with respect to `conePartialOrder F` via negation `u ↦ -u`. -/
theorem isSeqBackwardComplete_conePartialOrder_iff_forward {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    {τ : TopologicalSpace (Algebra.GrothendieckAddGroup F)}
    (hAddGrp : @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) τ _) :
    @IsSeqBackwardComplete (Algebra.GrothendieckAddGroup F) τ (conePartialOrder F).toPreorder ↔
      @IsSeqForwardComplete (Algebra.GrothendieckAddGroup F) τ (conePartialOrder F).toPreorder := by
  let _ : TopologicalSpace (Algebra.GrothendieckAddGroup F) := τ
  have _ : IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F) := hAddGrp
  let _ : PartialOrder (Algebra.GrothendieckAddGroup F) := conePartialOrder F
  constructor
  · intro hbwd u hu_mono hu_bdd
    obtain ⟨b, hb⟩ := hu_bdd
    have hnu_anti : Antitone (fun k ↦ -u k) := fun i j hij ↦
      (conePartialOrder_neg_le_neg_iff (F := F)).mpr (hu_mono hij)
    have hnu_bdd : BddBelow (Set.range fun k ↦ -u k) := by
      refine ⟨-b, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (conePartialOrder_neg_le_neg_iff (F := F)).mpr (hb ⟨k, rfl⟩)
    obtain ⟨y, hy⟩ := hbwd (fun k ↦ -u k) hnu_anti hnu_bdd
    refine ⟨-y, ?_⟩
    simpa only [neg_neg] using hy.neg
  · intro hfwd u hu_anti hu_bdd
    obtain ⟨b, hb⟩ := hu_bdd
    have hnu_mono : Monotone (fun k ↦ -u k) := fun i j hij ↦
      (conePartialOrder_neg_le_neg_iff (F := F)).mpr (hu_anti hij)
    have hnu_bdd : BddAbove (Set.range fun k ↦ -u k) := by
      refine ⟨-b, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (conePartialOrder_neg_le_neg_iff (F := F)).mpr (hb ⟨k, rfl⟩)
    obtain ⟨y, hy⟩ := hfwd (fun k ↦ -u k) hnu_mono hnu_bdd
    refine ⟨-y, ?_⟩
    simpa only [neg_neg] using hy.neg

/-- If `N.inducedBilin hFin hPP` makes `Algebra.GrothendieckAddGroup F` a Lorentz–Hilbert space,
then `Algebra.GrothendieckAddGroup F` is sequentially backward complete with respect to
`wickTopology` and `conePartialOrder F` (requiring no interior assumption). -/
theorem isSeqBackwardComplete_of_isLorentzHilbert {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hLH : IsLorentzHilbert (N.inducedBilin hFin hPP)) :
    @IsSeqBackwardComplete (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht) (conePartialOrder F).toPreorder := by
  have hAddGrp :
      @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F)
        (wickTopology (N.inducedBilin hFin hPP) hL ht) _ := by
    rw [wickTopology_eq_normTopology]
    exact isTopologicalAddGroup_normTopology _
  exact (isSeqBackwardComplete_conePartialOrder_iff_forward hAddGrp).mpr
    (isSeqForwardComplete_of_isLorentzHilbert N hFin hPP hL ht hLH)

/-- If `Set.range (toSpan ℝ)` has nonempty `wickTopology`-interior and
`Algebra.GrothendieckAddGroup F` is sequentially backward complete with respect to `wickTopology`
and `conePartialOrder F`, then `N.inducedBilin hFin hPP` is Lorentz–Hilbert. -/
theorem isLorentzHilbert_of_isSeqBackwardComplete {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty)
    (hbwd : @IsSeqBackwardComplete (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht) (conePartialOrder F).toPreorder) :
    IsLorentzHilbert (N.inducedBilin hFin hPP) := by
  have hAddGrp :
      @IsTopologicalAddGroup (Algebra.GrothendieckAddGroup F)
        (wickTopology (N.inducedBilin hFin hPP) hL ht) _ := by
    rw [wickTopology_eq_normTopology]
    exact isTopologicalAddGroup_normTopology _
  exact isLorentzHilbert_of_isSeqForwardComplete N hFin hPP hL ht hint
    ((isSeqBackwardComplete_conePartialOrder_iff_forward hAddGrp).mp hbwd)

/-- Under nonempty `wickTopology`-interior of `Set.range (toSpan ℝ)`,
`IsLorentzHilbert (N.inducedBilin hFin hPP)` holds if and only if
`Algebra.GrothendieckAddGroup F` is sequentially backward complete with respect to `wickTopology`
and `conePartialOrder F`. -/
theorem isLorentzHilbert_iff_isSeqBackwardComplete {F : Type*} [AddCommMonoid F]
    [IsCancelAdd F] [IsZeroSumFree F] [Module (Nonneg ℝ) F]
    (N : HyperbolicNorm F) (hFin : N.IsFinite) (hPP : N.IsPositivelyPolarizable)
    (hL : IsLorentzian (N.inducedBilin hFin hPP))
    {t : Algebra.GrothendieckAddGroup F} (ht : N.inducedBilin hFin hPP t t = 1)
    (hint : (@interior (Algebra.GrothendieckAddGroup F)
      (wickTopology (N.inducedBilin hFin hPP) hL ht)
      (Set.range (toSpan ℝ (F := F)))).Nonempty) :
    IsLorentzHilbert (N.inducedBilin hFin hPP) ↔
      @IsSeqBackwardComplete (Algebra.GrothendieckAddGroup F)
        (wickTopology (N.inducedBilin hFin hPP) hL ht) (conePartialOrder F).toPreorder :=
  ⟨isSeqBackwardComplete_of_isLorentzHilbert N hFin hPP hL ht,
    isLorentzHilbert_of_isSeqBackwardComplete N hFin hPP hL ht hint⟩

end OrderCompleteness

/-! ### Infinite-Dimensional Intended-Domain Joint Non-Vacuity Witness (`ℝ × ℓ²(ℕ)`) -/

section InfiniteDimensionalModel

/-- The canonical Minkowski bilinear form `B((a₁, x₁), (a₂, x₂)) = a₁ * a₂ - ⟪x₁, x₂⟫_ℝ` on the
infinite-dimensional product `ℝ × ℓ²(ℕ, ℝ)`. -/
noncomputable def l2MinkowskiBilin : BilinForm ℝ (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) :=
  minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)

theorem l2MinkowskiBilin_def :
    l2MinkowskiBilin = minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2) :=
  rfl

@[simp, grind =]
theorem l2MinkowskiBilin_apply (p q : ℝ × lp (fun _ : ℕ ↦ ℝ) 2) :
    l2MinkowskiBilin p q = p.1 * q.1 - inner ℝ p.2 q.2 :=
  rfl

/-- `l2MinkowskiBilin` is Lorentzian on `ℝ × ℓ²(ℕ, ℝ)`. -/
theorem isLorentzian_l2MinkowskiBilin : IsLorentzian l2MinkowskiBilin :=
  isLorentzian_minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)

/-- The future light cone `{x ∈ ℝ × ℓ²(ℕ, ℝ) | ‖x.2‖ ≤ x.1}` as a `PointedCone ℝ`. -/
noncomputable def l2FutureCone : PointedCone ℝ (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | ‖x.2‖ ≤ x.1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (norm_add_le x.2 y.2).trans (add_le_add hx hy)
  smul_mem' c {x} hx := by
    change ‖(c : ℝ) • x.2‖ ≤ (c : ℝ) * x.1
    rw [norm_smul, Real.norm_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left hx c.2

theorem l2FutureCone_def :
    (l2FutureCone : Set (ℝ × lp (fun _ : ℕ ↦ ℝ) 2)) = {x | ‖x.2‖ ≤ x.1} :=
  rfl

@[simp, grind =]
theorem mem_l2FutureCone {x : ℝ × lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ l2FutureCone ↔ ‖x.2‖ ≤ x.1 :=
  Iff.rfl

/-- `l2FutureCone` coincides with `causalFuture l2MinkowskiBilin (1, 0)`. -/
theorem coe_l2FutureCone_eq_causalFuture :
    (l2FutureCone : Set (ℝ × lp (fun _ : ℕ ↦ ℝ) 2)) =
      causalFuture l2MinkowskiBilin ((1 : ℝ), (0 : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  ext ⟨a, x⟩
  simp only [SetLike.mem_coe, mem_l2FutureCone, mem_causalFuture_iff,
    mem_causalSet_iff, l2MinkowskiBilin_apply, mul_one, inner_zero_right, sub_zero,
    real_inner_self_eq_norm_sq]
  constructor
  · intro h
    have ha : 0 ≤ a := (norm_nonneg x).trans h
    exact ⟨by nlinarith [norm_nonneg x], ha⟩
  · rintro ⟨hsq, ha⟩
    nlinarith [norm_nonneg x]

private lemma l2MinkowskiBilin_unit_self :
    0 < l2MinkowskiBilin ((1 : ℝ), (0 : lp (fun _ : ℕ ↦ ℝ) 2)) (1, 0) := by
  simp

/-- `l2FutureCone` is a proper (`IsZeroSumFree`) cancellative real linear cone. -/
theorem isZeroSumFree_l2FutureCone : IsZeroSumFree l2FutureCone := by
  rw [PointedCone.isZeroSumFree_iff, coe_l2FutureCone_eq_causalFuture]
  exact fun x hx hnx ↦ eq_zero_of_mem_causalFuture_of_neg_mem
    (isLorentzian_minkowskiProd _) l2MinkowskiBilin_unit_self hx hnx

/-- Properness (`IsZeroSumFree`) instance on `l2FutureCone`. -/
instance instIsZeroSumFreeL2FutureCone : IsZeroSumFree l2FutureCone :=
  isZeroSumFree_l2FutureCone

/-- `l2FutureCone` generates `ℝ × ℓ²(ℕ, ℝ)` by differences (`C - C = Set.univ`). -/
theorem l2FutureCone_sub_eq_univ :
    (l2FutureCone : Set (ℝ × lp (fun _ : ℕ ↦ ℝ) 2)) -
      (l2FutureCone : Set (ℝ × lp (fun _ : ℕ ↦ ℝ) 2)) = Set.univ := by
  rw [coe_l2FutureCone_eq_causalFuture]
  exact causalFuture_sub_causalFuture
    (isLorentzian_minkowskiProd _).isSymm l2MinkowskiBilin_unit_self

/-- Canonical `ℝ`-linear isomorphism identifying `Algebra.GrothendieckAddGroup l2FutureCone` with
`ℝ × ℓ²(ℕ, ℝ)`. -/
noncomputable def l2FutureConeSpanEquiv :
    Algebra.GrothendieckAddGroup l2FutureCone ≃ₗ[ℝ] ℝ × lp (fun _ : ℕ ↦ ℝ) 2 :=
  subconeSpanLinearEquiv l2FutureCone l2FutureCone_sub_eq_univ

theorem l2FutureConeSpanEquiv_def :
    l2FutureConeSpanEquiv = subconeSpanLinearEquiv l2FutureCone l2FutureCone_sub_eq_univ :=
  rfl

@[simp, grind =]
theorem l2FutureConeSpanEquiv_toSpan (x : l2FutureCone) :
    l2FutureConeSpanEquiv (toSpan ℝ x) = x.1 :=
  subconeSpanLinearEquiv_toSpan l2FutureCone l2FutureCone_sub_eq_univ x

/-- The Grothendieck span `Algebra.GrothendieckAddGroup l2FutureCone` is genuinely
infinite-dimensional over `ℝ`, witnessed by the linearly independent sequence
`n ↦ l2FutureConeSpanEquiv.symm (0, lp.single 2 n 1)`. -/
theorem not_finiteDimensional_l2FutureConeSpan :
    ¬ FiniteDimensional ℝ (Algebra.GrothendieckAddGroup l2FutureCone) := by
  intro hfd
  let v : ℕ → Algebra.GrothendieckAddGroup l2FutureCone :=
    fun n ↦ l2FutureConeSpanEquiv.symm (0, lp.single 2 n (1 : ℝ))
  have hv_linIndep : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    let evalAt : (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) →+ ℝ :=
      { toFun := fun p ↦ p.2 i
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hsum_lp : l2FutureConeSpanEquiv (∑ j ∈ s, g j • v j) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at hsum_lp
    have heval : evalAt (∑ j ∈ s, l2FutureConeSpanEquiv (g j • v j)) = 0 := by
      rw [hsum_lp, map_zero]
    rw [map_sum] at heval
    have hterm : ∀ j ∈ s, evalAt (l2FutureConeSpanEquiv (g j • v j)) =
        if j = i then g j else 0 := fun j _ ↦ by
      simp only [v, map_smul, LinearEquiv.apply_symm_apply]
      change (g j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) i = if j = i then g j else 0
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne j i with rfl | hji
      · rw [lp.single_apply_self (E := fun _ : ℕ ↦ ℝ), mul_one]
        simp
      · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) hji.symm, mul_zero]
        simp [hji]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i g] at heval
    simpa [hi] using heval
  exact Module.Finite.not_linearIndependent_of_infinite v hv_linIndep

/-- The algebraic core `coneCore l2FutureCone` is nonempty, witnessed by `(1, 0)`. -/
theorem nonempty_coneCore_l2FutureCone : (coneCore l2FutureCone).Nonempty := by
  let e₀ : l2FutureCone := ⟨(1, 0), by simp⟩
  refine ⟨e₀,
    (mem_coneCore_pointedCone_iff l2FutureCone l2FutureCone_sub_eq_univ e₀).mpr fun w ↦ ?_⟩
  let D : ℝ := 1 + |w.1| + ‖w.2‖
  have hD_pos : 0 < D := by dsimp only [D]; linarith [abs_nonneg w.1, norm_nonneg w.2]
  refine ⟨D⁻¹, inv_pos.mpr hD_pos, ?_⟩
  rw [mem_l2FutureCone]
  change ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2) + D⁻¹ • w.2‖ ≤ 1 + D⁻¹ * w.1
  rw [zero_add, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hD_pos).le]
  have hle : ‖w.2‖ - w.1 ≤ D := by dsimp only [D]; linarith [neg_abs_le w.1]
  have hmul : D⁻¹ * (‖w.2‖ - w.1) ≤ D⁻¹ * D :=
    mul_le_mul_of_nonneg_left hle (inv_pos.mpr hD_pos).le
  rw [inv_mul_cancel₀ hD_pos.ne'] at hmul
  linarith

private lemma l2CausalNorm_eq (x : ℝ × lp (fun _ : ℕ ↦ ℝ) 2) :
    causalNorm l2MinkowskiBilin x = √(x.1 ^ 2 - ‖x.2‖ ^ 2) := by
  rw [causalNorm_def, l2MinkowskiBilin_apply, sq, real_inner_self_eq_norm_sq]

private lemma mem_causalFuture_of_l2FutureCone (u : l2FutureCone) :
    u.1 ∈ causalFuture l2MinkowskiBilin (1, 0) := by
  rw [← coe_l2FutureCone_eq_causalFuture]
  exact u.2

/-- The Minkowski hyperbolic norm `x ↦ ENNReal.ofReal √(x.1 ^ 2 - ‖x.2‖ ^ 2)` on `l2FutureCone`. -/
noncomputable def l2HyperbolicNorm : HyperbolicNorm l2FutureCone where
  toFun x := ENNReal.ofReal √(x.1.1 ^ 2 - ‖x.1.2‖ ^ 2)
  le_add' x y := by
    have hx_mem := mem_causalFuture_of_l2FutureCone x
    have hy_mem := mem_causalFuture_of_l2FutureCone y
    have htri := causalNorm_add_ge_of_mem_causalFuture
      isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_unit_self hx_mem hy_mem
    rw [l2CausalNorm_eq, l2CausalNorm_eq, l2CausalNorm_eq] at htri
    rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal htri
  map_smul' c x := by
    change ENNReal.ofReal √(((c : ℝ) • x.1).1 ^ 2 - ‖((c : ℝ) • x.1).2‖ ^ 2) = _
    rw [← l2CausalNorm_eq ((c : ℝ) • x.1), ← l2CausalNorm_eq x.1,
      causalNorm_smul_of_nonneg l2MinkowskiBilin c.2, ENNReal.ofReal_mul c.2]

@[simp, grind =]
theorem l2HyperbolicNorm_apply (x : l2FutureCone) :
    l2HyperbolicNorm x = ENNReal.ofReal √(x.1.1 ^ 2 - ‖x.1.2‖ ^ 2) :=
  rfl

/-- `l2HyperbolicNorm` is finite-valued on all of `l2FutureCone`. -/
theorem isFinite_l2HyperbolicNorm : l2HyperbolicNorm.IsFinite :=
  HyperbolicNorm.isFinite_iff.mpr fun _ ↦ ENNReal.ofReal_ne_top

@[simp]
theorem realVal_l2HyperbolicNorm (x : l2FutureCone) :
    l2HyperbolicNorm.realVal x = √(x.1.1 ^ 2 - ‖x.1.2‖ ^ 2) := by
  rw [HyperbolicNorm.realVal_def, l2HyperbolicNorm_apply,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

private lemma conePairing_l2HyperbolicNorm (v w : l2FutureCone) :
    l2HyperbolicNorm.conePairing v w = l2MinkowskiBilin v.1 w.1 := by
  have hv_causal : v.1 ∈ causalSet l2MinkowskiBilin := (mem_causalFuture_of_l2FutureCone v).1
  have hw_causal : w.1 ∈ causalSet l2MinkowskiBilin := (mem_causalFuture_of_l2FutureCone w).1
  have hvw_causal : (v + w).1 ∈ causalSet l2MinkowskiBilin :=
    (mem_causalFuture_of_l2FutureCone (v + w)).1
  have hsq : ∀ u : l2FutureCone, u.1 ∈ causalSet l2MinkowskiBilin →
      l2HyperbolicNorm.realVal u ^ 2 = l2MinkowskiBilin u.1 u.1 := fun u hu ↦ by
    rw [realVal_l2HyperbolicNorm, ← l2CausalNorm_eq, causalNorm_sq hu]
  rw [HyperbolicNorm.conePairing_def, hsq (v + w) hvw_causal, hsq v hv_causal, hsq w hw_causal]
  change (l2MinkowskiBilin (v.1 + w.1) (v.1 + w.1) - l2MinkowskiBilin v.1 v.1 -
      l2MinkowskiBilin w.1 w.1) / 2 = l2MinkowskiBilin v.1 w.1
  rw [BilinForm.add_left, BilinForm.add_right, BilinForm.add_right,
    isLorentzian_l2MinkowskiBilin.isSymm.eq w.1 v.1]
  ring

/-- `l2HyperbolicNorm` is positively polarizable on `l2FutureCone`. -/
theorem isPositivelyPolarizable_l2HyperbolicNorm : l2HyperbolicNorm.IsPositivelyPolarizable := by
  rw [l2HyperbolicNorm.isPositivelyPolarizable_iff_conePairing_bilin isFinite_l2HyperbolicNorm]
  refine ⟨l2HyperbolicNorm.conePairing_comm, fun a b v w u ↦ ?_⟩
  simp only [conePairing_l2HyperbolicNorm]
  change l2MinkowskiBilin ((a : ℝ) • v.1 + (b : ℝ) • w.1) u.1 = _
  rw [BilinForm.add_left, BilinForm.smul_left, BilinForm.smul_left]

/-- `l2HyperbolicNorm` is non-trivial (`0 < l2HyperbolicNorm ⟨(1, 0), ...⟩`). -/
theorem isNontrivial_l2HyperbolicNorm : l2HyperbolicNorm.IsNontrivial :=
  HyperbolicNorm.isNontrivial_iff.mpr ⟨⟨(1, 0), by simp⟩, by simp [l2HyperbolicNorm_apply]⟩

/-- `l2HyperbolicNorm` is strictly hyperbolic on `l2FutureCone`. -/
theorem isStrictlyHyperbolic_l2HyperbolicNorm : l2HyperbolicNorm.IsStrictlyHyperbolic := by
  rw [HyperbolicNorm.isStrictlyHyperbolic_iff]
  intro u v huv
  have hpair := (l2HyperbolicNorm.conePairing_eq_mul_iff isFinite_l2HyperbolicNorm u v).mpr huv
  rw [conePairing_l2HyperbolicNorm, realVal_l2HyperbolicNorm, realVal_l2HyperbolicNorm,
    ← l2CausalNorm_eq, ← l2CausalNorm_eq] at hpair
  have hu_mem := mem_causalFuture_of_l2FutureCone u
  have hv_mem := mem_causalFuture_of_l2FutureCone v
  rcases (apply_eq_causalNorm_mul_iff_of_mem_causalFuture
      isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_unit_self hu_mem hv_mem).mp hpair
    with ⟨c, hc, hcol⟩ | ⟨c, hc, hcol⟩
  · exact Or.inl ⟨⟨c, hc⟩, Subtype.ext hcol⟩
  · exact Or.inr ⟨⟨c, hc⟩, Subtype.ext hcol⟩

/-- The symmetric bilinear form induced by `l2HyperbolicNorm` on
`Algebra.GrothendieckAddGroup l2FutureCone` coincides with the pullback of `l2MinkowskiBilin`
along `l2FutureConeSpanEquiv`. -/
theorem inducedBilin_l2HyperbolicNorm_apply
    (z₁ z₂ : Algebra.GrothendieckAddGroup l2FutureCone) :
    l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
      isPositivelyPolarizable_l2HyperbolicNorm z₁ z₂ =
      l2MinkowskiBilin (l2FutureConeSpanEquiv z₁) (l2FutureConeSpanEquiv z₂) := by
  have hEq : l2MinkowskiBilin.comp l2FutureConeSpanEquiv.toLinearMap
      l2FutureConeSpanEquiv.toLinearMap =
      l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
        isPositivelyPolarizable_l2HyperbolicNorm := by
    refine l2HyperbolicNorm.eq_inducedBilin_of_toSpan isFinite_l2HyperbolicNorm
      isPositivelyPolarizable_l2HyperbolicNorm fun v w ↦ ?_
    simp [conePairing_l2HyperbolicNorm]
  exact DFunLike.congr_fun (DFunLike.congr_fun hEq.symm z₁) z₂

/-- The canonical unit timelike element `(1, 0)` inside `l2FutureCone`. -/
noncomputable def l2UnitConeElem : l2FutureCone := ⟨(1, 0), by simp⟩

theorem l2UnitConeElem_def : (l2UnitConeElem : ℝ × lp (fun _ : ℕ ↦ ℝ) 2) = (1, 0) := rfl

/-- The vector `toSpan ℝ l2UnitConeElem` is unit timelike for `l2HyperbolicNorm.inducedBilin`. -/
theorem inducedBilin_l2UnitConeElem_self :
    l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
      isPositivelyPolarizable_l2HyperbolicNorm
      (toSpan ℝ l2UnitConeElem) (toSpan ℝ l2UnitConeElem) = 1 := by
  rw [inducedBilin_l2HyperbolicNorm_apply, l2FutureConeSpanEquiv_toSpan, l2UnitConeElem_def]
  simp

/-- The induced bilinear form of `l2HyperbolicNorm` is Lorentzian on
`Algebra.GrothendieckAddGroup l2FutureCone`. -/
theorem isLorentzian_inducedBilin_l2HyperbolicNorm :
    IsLorentzian (l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
      isPositivelyPolarizable_l2HyperbolicNorm) := by
  let B := l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
    isPositivelyPolarizable_l2HyperbolicNorm
  let e := l2FutureConeSpanEquiv
  rw [isLorentzian_iff_exists_proper_causalFuture
    (l2HyperbolicNorm.isSymm_inducedBilin isFinite_l2HyperbolicNorm
      isPositivelyPolarizable_l2HyperbolicNorm)]
  refine ⟨toSpan ℝ l2UnitConeElem, by rw [inducedBilin_l2UnitConeElem_self]; exact one_pos,
    fun z hz hnz ↦ e.injective ?_⟩
  rw [map_zero]
  have hz' : e z ∈ causalFuture l2MinkowskiBilin (1, 0) := by
    refine ⟨?_, ?_⟩
    · rw [mem_causalSet_iff, ← inducedBilin_l2HyperbolicNorm_apply]
      exact hz.1
    · rw [← l2UnitConeElem_def, ← l2FutureConeSpanEquiv_toSpan l2UnitConeElem,
        ← inducedBilin_l2HyperbolicNorm_apply]
      exact hz.2
  have hnz' : -(e z) ∈ causalFuture l2MinkowskiBilin (1, 0) := by
    rw [← map_neg]
    refine ⟨?_, ?_⟩
    · rw [mem_causalSet_iff, ← inducedBilin_l2HyperbolicNorm_apply]
      exact hnz.1
    · rw [← l2UnitConeElem_def, ← l2FutureConeSpanEquiv_toSpan l2UnitConeElem,
        ← inducedBilin_l2HyperbolicNorm_apply]
      exact hnz.2
  exact eq_zero_of_mem_causalFuture_of_neg_mem
    isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_unit_self hz' hnz'

private lemma l2MinkowskiBilin_one_zero :
    l2MinkowskiBilin ((1 : ℝ), (0 : lp (fun _ : ℕ ↦ ℝ) 2)) (1, 0) = 1 := by
  simp

private lemma wickNorm_inducedBilin_l2_eq
    (z : Algebra.GrothendieckAddGroup l2FutureCone) :
    wickNorm (l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
      isPositivelyPolarizable_l2HyperbolicNorm)
      isLorentzian_inducedBilin_l2HyperbolicNorm inducedBilin_l2UnitConeElem_self z =
      wickNorm l2MinkowskiBilin isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_one_zero
        (l2FutureConeSpanEquiv z) := by
  let B := l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
    isPositivelyPolarizable_l2HyperbolicNorm
  let e := l2FutureConeSpanEquiv
  let tSpan := toSpan ℝ l2UnitConeElem
  have het : e tSpan = (1, 0) := by simp [e, tSpan, l2UnitConeElem_def]
  rw [wickNorm_apply, wickNorm_apply,
    wickBilin_eq_two_mul_sub isLorentzian_inducedBilin_l2HyperbolicNorm.isSymm
      inducedBilin_l2UnitConeElem_self,
    wickBilin_eq_two_mul_sub isLorentzian_l2MinkowskiBilin.isSymm
      l2MinkowskiBilin_one_zero]
  change √(2 * B z tSpan * B z tSpan - B z z) = _
  rw [inducedBilin_l2HyperbolicNorm_apply, inducedBilin_l2HyperbolicNorm_apply, het]

/-- The induced bilinear form of `l2HyperbolicNorm` makes
`Algebra.GrothendieckAddGroup l2FutureCone` an infinite-dimensional Lorentz–Hilbert space. -/
theorem isLorentzHilbert_inducedBilin_l2HyperbolicNorm :
    IsLorentzHilbert (l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
      isPositivelyPolarizable_l2HyperbolicNorm) := by
  let B := l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
    isPositivelyPolarizable_l2HyperbolicNorm
  let hL₁ := isLorentzian_inducedBilin_l2HyperbolicNorm
  let ht₁ := inducedBilin_l2UnitConeElem_self
  have hComp₂ : @CompleteSpace (ℝ × lp (fun _ : ℕ ↦ ℝ) 2)
      (wickUniformSpace l2MinkowskiBilin isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_one_zero) :=
    (isLorentzHilbert_iff_forall.mp isLorentzHilbert_minkowskiProd_l2Nat).2
      isLorentzian_l2MinkowskiBilin (1, 0) l2MinkowskiBilin_one_zero
  refine ⟨hL₁, toSpan ℝ l2UnitConeElem, ht₁, ?_⟩
  let _ : NormedAddCommGroup (Algebra.GrothendieckAddGroup l2FutureCone) :=
    wickNormedAddCommGroup B hL₁ ht₁
  let ng₂ := wickNormedAddCommGroup l2MinkowskiBilin isLorentzian_l2MinkowskiBilin
    l2MinkowskiBilin_one_zero
  let e := l2FutureConeSpanEquiv
  rw [← wickNormedAddCommGroup_toUniformSpace B hL₁ ht₁]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu₂ : @CauchySeq (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) ℕ ng₂.toUniformSpace _ (fun k ↦ e (u k)) := by
    refine (@Metric.cauchySeq_iff _ _ ng₂.toPseudoMetricSpace _ _).mpr fun ε hε ↦ ?_
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N₀, fun i hi j hj ↦ ?_⟩
    rw [@dist_eq_norm _ ng₂.toSeminormedAddCommGroup,
      wickNormedAddCommGroup_norm l2MinkowskiBilin, ← map_sub, ← wickNorm_inducedBilin_l2_eq]
    simpa only [dist_eq_norm, wickNormedAddCommGroup_norm B hL₁ ht₁] using hN₀ i hi j hj
  obtain ⟨y, hy⟩ := @cauchySeq_tendsto_of_complete _ _ ng₂.toUniformSpace _ hComp₂ _ hu₂
  refine ⟨e.symm y, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ :=
    (@Metric.tendsto_atTop _ _ ng₂.toPseudoMetricSpace _ _ (fun k ↦ e (u k)) y).mp hy ε hε
  refine ⟨N₀, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, wickNormedAddCommGroup_norm B hL₁ ht₁, wickNorm_inducedBilin_l2_eq,
    map_sub, LinearEquiv.apply_symm_apply]
  simpa only [@dist_eq_norm _ ng₂.toSeminormedAddCommGroup,
    wickNormedAddCommGroup_norm l2MinkowskiBilin] using hN₀ k hk

/-- The cone image `Set.range (toSpan ℝ)` of `l2FutureCone` has nonempty `wickTopology`-interior in
`Algebra.GrothendieckAddGroup l2FutureCone`, witnessed explicitly by `toSpan ℝ ⟨(2, 0), ...⟩` with
open-ball radius `1`. -/
theorem nonempty_interior_l2FutureCone :
    (@interior (Algebra.GrothendieckAddGroup l2FutureCone)
      (wickTopology (l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
        isPositivelyPolarizable_l2HyperbolicNorm)
        isLorentzian_inducedBilin_l2HyperbolicNorm inducedBilin_l2UnitConeElem_self)
      (Set.range (toSpan ℝ (F := l2FutureCone)))).Nonempty := by
  let s₀ : l2FutureCone := ⟨(2, 0), by simp⟩
  refine ⟨toSpan ℝ s₀, ?_⟩
  rw [wickTopology_eq_normTopology, mem_interior_normTopology_iff]
  refine ⟨1, one_pos, fun y hy ↦ ?_⟩
  have hy_norm :
      wickNorm l2MinkowskiBilin isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_one_zero
        (l2FutureConeSpanEquiv (y - toSpan ℝ s₀)) < 1 := by
    rw [← wickNorm_inducedBilin_l2_eq]
    exact hy
  let p := l2FutureConeSpanEquiv y
  have hsub_eq : l2FutureConeSpanEquiv (y - toSpan ℝ s₀) = (p.1 - 2, p.2) := by
    rw [map_sub, l2FutureConeSpanEquiv_toSpan]
    ext <;> simp [p, s₀]
  have hsq : (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 < 1 := by
    have hwsq :
        wickNorm l2MinkowskiBilin isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_one_zero
          (p.1 - 2, p.2) ^ 2 < 1 ^ 2 := by
      rw [← hsub_eq]
      exact pow_lt_pow_left₀ hy_norm
        (wickNorm_nonneg l2MinkowskiBilin isLorentzian_l2MinkowskiBilin
          l2MinkowskiBilin_one_zero _) two_ne_zero
    rw [wickNorm_sq l2MinkowskiBilin isLorentzian_l2MinkowskiBilin l2MinkowskiBilin_one_zero,
      wickBilin_apply] at hwsq
    have htc : timeCoord l2MinkowskiBilin (1, 0) (p.1 - 2, p.2) = p.1 - 2 := by
      rw [timeCoord_def]; simp
    have hsp : spaceProj l2MinkowskiBilin (1, 0) (p.1 - 2, p.2) = (0, p.2) := by
      rw [spaceProj_def]; ext <;> simp
    rw [htc, hsp, l2MinkowskiBilin_apply, mul_zero, zero_sub, sub_neg_eq_add,
      real_inner_self_eq_norm_sq] at hwsq
    linarith
  have hp1_gt : 1 < p.1 := by
    have habs : |p.1 - 2| ^ 2 < 1 ^ 2 := by
      rw [sq_abs]; linarith [sq_nonneg ‖p.2‖]
    have hlt1 : |p.1 - 2| < 1 := (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mp habs
    linarith [(abs_lt.mp hlt1).1]
  have hp2_lt : ‖p.2‖ < 1 := by
    have hsq2 : ‖p.2‖ ^ 2 < 1 ^ 2 := by linarith [sq_nonneg (p.1 - 2)]
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq2
  have hp_mem : p ∈ l2FutureCone := (hp2_lt.trans hp1_gt).le
  refine ⟨⟨p, hp_mem⟩, ?_⟩
  apply l2FutureConeSpanEquiv.injective
  simp [p]

/-- `Algebra.GrothendieckAddGroup l2FutureCone` is sequentially forward complete under its
Wick-rotation topology and `conePartialOrder l2FutureCone`. -/
theorem isSeqForwardComplete_l2FutureConeSpan :
    @IsSeqForwardComplete (Algebra.GrothendieckAddGroup l2FutureCone)
      (wickTopology (l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
        isPositivelyPolarizable_l2HyperbolicNorm)
        isLorentzian_inducedBilin_l2HyperbolicNorm inducedBilin_l2UnitConeElem_self)
      (conePartialOrder l2FutureCone).toPreorder :=
  isSeqForwardComplete_of_isLorentzHilbert l2HyperbolicNorm isFinite_l2HyperbolicNorm
    isPositivelyPolarizable_l2HyperbolicNorm isLorentzian_inducedBilin_l2HyperbolicNorm
    inducedBilin_l2UnitConeElem_self isLorentzHilbert_inducedBilin_l2HyperbolicNorm

/-- `Algebra.GrothendieckAddGroup l2FutureCone` is sequentially backward complete under its
Wick-rotation topology and `conePartialOrder l2FutureCone`. -/
theorem isSeqBackwardComplete_l2FutureConeSpan :
    @IsSeqBackwardComplete (Algebra.GrothendieckAddGroup l2FutureCone)
      (wickTopology (l2HyperbolicNorm.inducedBilin isFinite_l2HyperbolicNorm
        isPositivelyPolarizable_l2HyperbolicNorm)
        isLorentzian_inducedBilin_l2HyperbolicNorm inducedBilin_l2UnitConeElem_self)
      (conePartialOrder l2FutureCone).toPreorder :=
  isSeqBackwardComplete_of_isLorentzHilbert l2HyperbolicNorm isFinite_l2HyperbolicNorm
    isPositivelyPolarizable_l2HyperbolicNorm isLorentzian_inducedBilin_l2HyperbolicNorm
    inducedBilin_l2UnitConeElem_self isLorentzHilbert_inducedBilin_l2HyperbolicNorm

end InfiniteDimensionalModel

end LinearCone

end Papers.arxiv_2508_17052
