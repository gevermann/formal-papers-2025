module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Yang Shu, Zixiang Xu, "All
   rectangles exhibit canonical Ramsey property", arXiv:2508.02465,
   https://arxiv.org/abs/2508.02465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EuclideanRamsey.GallaiRamsey
public import PaperLib.Combinatorics.EuclideanRamsey.Configurations
public import Papers.arxiv_2508_02465.PolygonalBridge
public import Papers.arxiv_2508_02465.AuxiliaryLemma
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Data.Finset.Powerset

/-!
# Canonical Euclidean Ramsey Property for All Rectangles

Complete formalization of the main theorem of Ge--Shu--Xu (`arXiv:2508.02465`): every rectangle
exhibits the canonical Euclidean Ramsey property, independently of the aspect ratio and number of
colors. All results hold under standard Lean axioms.

## Main declarations

- `frankl_rodl_simplex`, `frankl_rodl_simplex_range`, `egmrss_product`: cited classical
  Frankl--Rödl simplex Ramsey theorem and Erdős--Graham--Montgomery--Rothschild--Spencer--Straus
  product theorem, realized via `PaperLib.Combinatorics.EuclideanRamsey`.
- `lineSegmentCopies`, `lineSegmentCopies_def`, `mem_lineSegmentCopies_iff`,
  `lineSegmentCopies_finite`, `ncard_lineSegmentCopies_product`,
  `lineSegmentCopies_product_nonempty`: enumeration and exact counting of length-`x` line
  segments inside `regularSimplex (3 * m + 1) x ×₂ polygonalBridge m x y`.
- `rectangle_gallaiArrow_of_le_three`: small-color reduction for `1 ≤ r ≤ 3`.
- `rectangle_canonical_ramsey_of_arrow`, `rectangle_canonical_ramsey_bound`,
  `rectangle_canonical_ramsey_of_le`, `hasCanonicalRamseyProperty_of_isRectangleOfSides`,
  `hasCanonicalRamseyProperty_of_isRectangle`, `rectangle_canonical_ramsey`: dimension-explicit
  canonical Ramsey bound and full theorem for arbitrary rectangles.
- `irrational_sq_aspect_rectangle_hasCanonicalRamseyProperty`: non-vacuity sanity check for a
  rectangle whose squared aspect ratio `(1 + √2)^2` is irrational.

## Source correspondence

Corresponds to Section 1 and Section 2 of Ge--Shu--Xu (`arXiv:2508.02465`):
- : `frankl_rodl_simplex`, `frankl_rodl_simplex_range`.
- : `egmrss_product`.
- Small-`r` reduction (`r ≤ 3`): `rectangle_gallaiArrow_of_le_three`.
- Segment-copy counting (`q = (m + 1) * choose (3 * m + 1) 2 + (3 * m + 1)`):
  `ncard_lineSegmentCopies_product`.
- : `rectangle_canonical_ramsey_of_arrow`,
  `rectangle_canonical_ramsey_bound`, `rectangle_canonical_ramsey_of_le`,
  `hasCanonicalRamseyProperty_of_isRectangleOfSides`, `hasCanonicalRamseyProperty_of_isRectangle`,
  `rectangle_canonical_ramsey`.
-/

public section

namespace Papers.arxiv_2508_02465

/-! ### 1. Cited Classical Theorems -/

section ClassicalResults

/-- The Frankl--Rödl simplex theorem: every finite affinely independent subset of a real inner
product space is Euclidean Ramsey. -/
theorem frankl_rodl_simplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_fin : S.Finite)
    (hS_indep : AffineIndependent ℝ (Subtype.val : S → E)) : S.IsEuclideanRamsey :=
  Set.isEuclideanRamsey_of_affineIndependent hS_fin hS_indep

/-- Indexed range form of the Frankl--Rödl simplex theorem for a finite affinely independent
family `p : ι → E`. -/
theorem frankl_rodl_simplex_range {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] {p : ι → E} (hp : AffineIndependent ℝ p) :
    (Set.range p).IsEuclideanRamsey :=
  EuclideanGeometry.isEuclideanRamsey_range_of_affineIndependent hp

/-- The EGMRSS product theorem: the Euclidean `L²` product of two Euclidean Ramsey sets is
Euclidean Ramsey. -/
theorem egmrss_product {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : Set E} {Y : Set F} (hX : X.IsEuclideanRamsey) (hY : Y.IsEuclideanRamsey) :
    (X.euclidProd Y).IsEuclideanRamsey :=
  hX.euclidProd hY

end ClassicalResults

/-! ### 2. Segment-Copy Counting -/

section SegmentCounting

private lemma prod_dist_sq {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    (f g : WithLp 2 (E₁ × E₂)) :
    dist f g ^ 2 = dist f.fst g.fst ^ 2 + dist f.snd g.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2, show (1 : ℝ) / 2 = 2⁻¹ by norm_num, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)]
  norm_num

/-- The collection of all line segments of length `x` contained in a subset `S` of a pseudometric
space. -/
def lineSegmentCopies {E : Type*} [PseudoMetricSpace E] (x : ℝ) (S : Set E) : Set (Set E) :=
  {L : Set E | L ⊆ S ∧ EuclideanGeometry.IsLineSegment x L}

/-- Definitional unfolding of `lineSegmentCopies`. -/
theorem lineSegmentCopies_def {E : Type*} [PseudoMetricSpace E] (x : ℝ) (S : Set E) :
    lineSegmentCopies x S = {L : Set E | L ⊆ S ∧ EuclideanGeometry.IsLineSegment x L} := by
  rfl

/-- Membership characterization for `lineSegmentCopies`. -/
@[simp, grind =]
theorem mem_lineSegmentCopies_iff {E : Type*} [PseudoMetricSpace E] {x : ℝ} {S L : Set E} :
    L ∈ lineSegmentCopies x S ↔ L ⊆ S ∧ EuclideanGeometry.IsLineSegment x L := by
  rw [lineSegmentCopies_def]
  rfl

/-- Finiteness of `lineSegmentCopies x S` whenever `S` is finite. -/
theorem lineSegmentCopies_finite {E : Type*} [PseudoMetricSpace E] (x : ℝ) {S : Set E}
    (hS : S.Finite) : (lineSegmentCopies x S).Finite := by
  refine hS.powerset.subset fun L hL ↦ ?_
  exact (mem_lineSegmentCopies_iff.mp hL).1

/-- Exact count of length-`x` line segments inside the product `regularSimplex (3 * m + 1) x ×₂
polygonalBridge m x y` when `0 < y < x` and `m = ⌈x / y⌉₊`. -/
theorem ncard_lineSegmentCopies_product {m : ℕ} {x y : ℝ}
    (hy : 0 < y) (hyx : y < x) (hm : m = ⌈x / y⌉₊) :
    (lineSegmentCopies x
      ((EuclideanGeometry.regularSimplex (3 * m + 1) x).euclidProd
        (polygonalBridge m x y))).ncard =
      (m + 1) * Nat.choose (3 * m + 1) 2 + (3 * m + 1) := by
  classical
  have hx : 0 < x := hy.trans hyx
  have hceil_gt : 1 < ⌈x / y⌉₊ := by
    by_contra hle
    push Not at hle
    have hdiv_le : x / y ≤ ((1 : ℕ) : ℝ) := Nat.ceil_le.mp hle
    have hxy_le : x ≤ y := by
      rw [Nat.cast_one] at hdiv_le
      exact (div_le_one hy).mp hdiv_le
    linarith
  have hm_ge : max 2 ⌈x / y⌉₊ ≤ m := by
    rw [hm]
    exact max_le (by omega) le_rfl
  let S := EuclideanGeometry.regularSimplex (3 * m + 1) x
  let v := polygonalBridgePoint m x y
  let P := S.euclidProd (polygonalBridge m x y)
  have hS : EuclideanGeometry.IsRegularSimplex (3 * m + 1) x S :=
    EuclideanGeometry.isRegularSimplex_regularSimplex hx
  have hv : IsPolygonalBridge m x y v := isPolygonalBridge_polygonalBridgePoint hx hy hm_ge
  have hv_inj : Function.Injective v := polygonalBridgePoint_injective hx hy hm_ge
  obtain ⟨_, p, hp_inj, hp_range, _⟩ := EuclideanGeometry.isRegularSimplex_iff.mp hS
  let PairFin := ↥((Finset.univ : Finset (Fin (3 * m + 1))).powersetCard 2)
  let Code := (Fin (m + 1) × PairFin) ⊕ Fin (3 * m + 1)
  let toSet : Code → Set (WithLp 2 (EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin 2)))
    | Sum.inl (j, s) =>
        (fun k : Fin (3 * m + 1) ↦ WithLp.toLp 2 (p k, v j)) '' (s.1 : Set (Fin (3 * m + 1)))
    | Sum.inr k => {WithLp.toLp 2 (p k, v 0), WithLp.toLp 2 (p k, v (Fin.last m))}
  have htoSet_mem : ∀ c : Code, toSet c ∈ lineSegmentCopies x P := by
    intro c
    rw [mem_lineSegmentCopies_iff]
    change toSet c ⊆ S.euclidProd (polygonalBridge m x y) ∧ EuclideanGeometry.IsLineSegment x _
    rw [polygonalBridge_def]
    rw [isLineSegment_euclidProd_bridge_iff hS hv hm]
    rcases c with ⟨j, s⟩ | k
    · refine Or.inl ?_
      have hs_card : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
      obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hs_card
      refine ⟨p a, hp_range ▸ ⟨a, rfl⟩, p b, hp_range ▸ ⟨b, rfl⟩, hp_inj.ne hab, v j, ⟨j, rfl⟩, ?_⟩
      ext z
      simp only [toSet, hs_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr rfl, rfl⟩
    · exact Or.inr ⟨p k, hp_range ▸ ⟨k, rfl⟩, rfl⟩
  let toCopy : Code → ↥(lineSegmentCopies x P) := fun c ↦ ⟨toSet c, htoSet_mem c⟩
  have htoCopy_inj : Function.Injective toCopy := by
    intro c₁ c₂ hc
    have hL : toSet c₁ = toSet c₂ := congrArg Subtype.val hc
    rcases c₁ with ⟨j₁, s₁⟩ | k₁ <;> rcases c₂ with ⟨j₂, s₂⟩ | k₂
    · have hs₁_card : s₁.1.card = 2 := (Finset.mem_powersetCard.mp s₁.2).2
      obtain ⟨a₁, b₁, _, hs₁_eq⟩ := Finset.card_eq_two.mp hs₁_card
      have ha₁_mem : WithLp.toLp 2 (p a₁, v j₁) ∈ toSet (Sum.inl (j₁, s₁)) := by
        refine ⟨a₁, ?_, rfl⟩
        simp [hs₁_eq]
      rw [hL] at ha₁_mem
      rcases ha₁_mem with ⟨a₂, _, ha₂_eq⟩
      have hv_eq : v j₂ = v j₁ :=
        congrArg (fun z ↦ (WithLp.equiv 2 _ z).2) ha₂_eq
      have hj_eq : j₁ = j₂ := hv_inj hv_eq.symm
      subst hj_eq
      have hs_eq : s₁ = s₂ := by
        apply Subtype.ext
        ext k
        constructor
        · intro hk
          have hmem : WithLp.toLp 2 (p k, v j₁) ∈ toSet (Sum.inl (j₁, s₁)) :=
            ⟨k, hk, rfl⟩
          rw [hL] at hmem
          rcases hmem with ⟨k', hk', hk'_eq⟩
          have hp_eq : p k' = p k :=
            congrArg (fun z ↦ (WithLp.equiv 2 _ z).1) hk'_eq
          rw [← hp_inj hp_eq]
          exact hk'
        · intro hk
          have hmem : WithLp.toLp 2 (p k, v j₁) ∈ toSet (Sum.inl (j₁, s₂)) :=
            ⟨k, hk, rfl⟩
          rw [← hL] at hmem
          rcases hmem with ⟨k', hk', hk'_eq⟩
          have hp_eq : p k' = p k :=
            congrArg (fun z ↦ (WithLp.equiv 2 _ z).1) hk'_eq
          rw [← hp_inj hp_eq]
          exact hk'
      rw [hs_eq]
    · exfalso
      have hs₁_card : s₁.1.card = 2 := (Finset.mem_powersetCard.mp s₁.2).2
      obtain ⟨a₁, b₁, hab, hs₁_eq⟩ := Finset.card_eq_two.mp hs₁_card
      have ha₁_mem : WithLp.toLp 2 (p a₁, v j₁) ∈ toSet (Sum.inl (j₁, s₁)) :=
        ⟨a₁, by simp [hs₁_eq], rfl⟩
      have hb₁_mem : WithLp.toLp 2 (p b₁, v j₁) ∈ toSet (Sum.inl (j₁, s₁)) :=
        ⟨b₁, by simp [hs₁_eq], rfl⟩
      rw [hL] at ha₁_mem hb₁_mem
      have hpa : p a₁ = p k₂ := by
        rcases ha₁_mem with ha | ha <;> exact congrArg (fun z ↦ (WithLp.equiv 2 _ z).1) ha
      have hpb : p b₁ = p k₂ := by
        rcases hb₁_mem with hb | hb <;> exact congrArg (fun z ↦ (WithLp.equiv 2 _ z).1) hb
      exact hab (hp_inj (hpa.trans hpb.symm))
    · exfalso
      have hs₂_card : s₂.1.card = 2 := (Finset.mem_powersetCard.mp s₂.2).2
      obtain ⟨a₂, b₂, hab, hs₂_eq⟩ := Finset.card_eq_two.mp hs₂_card
      have ha₂_mem : WithLp.toLp 2 (p a₂, v j₂) ∈ toSet (Sum.inl (j₂, s₂)) :=
        ⟨a₂, by simp [hs₂_eq], rfl⟩
      have hb₂_mem : WithLp.toLp 2 (p b₂, v j₂) ∈ toSet (Sum.inl (j₂, s₂)) :=
        ⟨b₂, by simp [hs₂_eq], rfl⟩
      rw [← hL] at ha₂_mem hb₂_mem
      have hpa : p a₂ = p k₁ := by
        rcases ha₂_mem with ha | ha <;> exact congrArg (fun z ↦ (WithLp.equiv 2 _ z).1) ha
      have hpb : p b₂ = p k₁ := by
        rcases hb₂_mem with hb | hb <;> exact congrArg (fun z ↦ (WithLp.equiv 2 _ z).1) hb
      exact hab (hp_inj (hpa.trans hpb.symm))
    · have hk₁_mem : WithLp.toLp 2 (p k₁, v 0) ∈ toSet (Sum.inr k₁) := Or.inl rfl
      rw [hL] at hk₁_mem
      have hpk : p k₁ = p k₂ := by
        rcases hk₁_mem with hk | hk <;> exact congrArg (fun z ↦ (WithLp.equiv 2 _ z).1) hk
      rw [hp_inj hpk]
  have htoCopy_surj : Function.Surjective toCopy := by
    rintro ⟨L, hL⟩
    obtain ⟨hL_sub, hL_seg⟩ := mem_lineSegmentCopies_iff.mp hL
    change L ⊆ S.euclidProd (polygonalBridge m x y) at hL_sub
    rw [polygonalBridge_def] at hL_sub
    rcases (isLineSegment_euclidProd_bridge_iff hS hv hm L).mp ⟨hL_sub, hL_seg⟩ with
      ⟨a₁, ha₁, a₂, ha₂, hne, w, hw, rfl⟩ | ⟨x₀, hx₀, rfl⟩
    · rw [← hp_range] at ha₁ ha₂
      obtain ⟨k₁, rfl⟩ := ha₁
      obtain ⟨k₂, rfl⟩ := ha₂
      obtain ⟨j, rfl⟩ := hw
      have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (congrArg p h)
      let s : Finset (Fin (3 * m + 1)) := {k₁, k₂}
      have hs : s ∈ (Finset.univ : Finset (Fin (3 * m + 1))).powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hk_ne⟩
      refine ⟨Sum.inl (j, ⟨s, hs⟩), Subtype.ext ?_⟩
      ext z
      dsimp only [toCopy, toSet]
      simp only [Set.mem_image, Finset.mem_coe, s, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht | ht, rfl⟩
        · rw [ht]; exact Or.inl rfl
        · rw [ht]; exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨k₁, Or.inl rfl, rfl⟩
        · exact ⟨k₂, Or.inr rfl, rfl⟩
    · rw [← hp_range] at hx₀
      obtain ⟨k, rfl⟩ := hx₀
      exact ⟨Sum.inr k, Subtype.ext rfl⟩
  let e : Code ≃ ↥(lineSegmentCopies x P) := Equiv.ofBijective toCopy ⟨htoCopy_inj, htoCopy_surj⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_fin,
    Nat.card_fin, Nat.card_eq_fintype_card]
  simp [PairFin]

/-- Nonemptiness of `lineSegmentCopies x (regularSimplex (3 * m + 1) x ×₂ polygonalBridge m x y)`
whenever `0 < x`, `0 < y`, and `max 2 ⌈x / y⌉₊ ≤ m`. -/
theorem lineSegmentCopies_product_nonempty {m : ℕ} {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hm : max 2 ⌈x / y⌉₊ ≤ m) :
    (lineSegmentCopies x
      ((EuclideanGeometry.regularSimplex (3 * m + 1) x).euclidProd
        (polygonalBridge m x y))).Nonempty := by
  let S := EuclideanGeometry.regularSimplex (3 * m + 1) x
  let v := polygonalBridgePoint m x y
  have hS : EuclideanGeometry.IsRegularSimplex (3 * m + 1) x S :=
    EuclideanGeometry.isRegularSimplex_regularSimplex hx
  have hv : IsPolygonalBridge m x y v := isPolygonalBridge_polygonalBridgePoint hx hy hm
  obtain ⟨_, p, _, hp_range, _⟩ := EuclideanGeometry.isRegularSimplex_iff.mp hS
  have hp0 : p 0 ∈ EuclideanGeometry.regularSimplex (3 * m + 1) x := by
    change p 0 ∈ S
    rw [← hp_range]
    exact ⟨0, rfl⟩
  let L : Set (WithLp 2 (EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin 2))) :=
    {WithLp.toLp 2 (p 0, v 0), WithLp.toLp 2 (p 0, v (Fin.last m))}
  refine ⟨L, mem_lineSegmentCopies_iff.mpr ⟨?_, isLineSegment_pair hx ?_⟩⟩
  · rintro z (rfl | hz)
    · exact Set.toLp_mem_euclidProd_iff.mpr
        ⟨hp0, mem_polygonalBridge_iff.mpr ⟨0, rfl⟩⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact Set.toLp_mem_euclidProd_iff.mpr
        ⟨hp0, mem_polygonalBridge_iff.mpr ⟨Fin.last m, rfl⟩⟩
  · rw [← sq_eq_sq₀ dist_nonneg hx.le, prod_dist_sq]
    change dist (p 0) (p 0) ^ 2 + dist (v 0) (v (Fin.last m)) ^ 2 = x ^ 2
    simp [hv.dist_endpoints]

end SegmentCounting

/-! ### 3. Small-Color Reduction -/

section SmallColors

/-- For bounded small color counts `1 ≤ r ≤ 3`, every rectangle satisfies the Euclidean
Gallai--Ramsey arrow in all sufficiently high dimensions (following from Euclidean Ramseyness). -/
theorem rectangle_gallaiArrow_of_le_three {E : Type*} [PseudoMetricSpace E]
    {T : Set E} (hT : EuclideanGeometry.IsRectangle T) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ r : ℕ, 1 ≤ r → r ≤ 3 →
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanGallaiArrow r T T :=
  hT.isEuclideanRamsey.exists_dim_euclideanGallaiArrow_le 3

end SmallColors

/-! ### 4. Main Theorem and Uniform Dimension Proof -/

section MainTheorem

private lemma prod_emb_dist_eq {n₀ m : ℕ}
    (u₁ u₂ : EuclideanSpace ℝ (Fin n₀))
    (v₁ v₂ : WithLp 2 (EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin 2))) :
    dist
      (EuclideanSpace.prodEquivSum n₀ (3 * m + 2)
        (WithLp.toLp 2 (u₁, EuclideanSpace.prodEquivSum (3 * m) 2 v₁)))
      (EuclideanSpace.prodEquivSum n₀ (3 * m + 2)
        (WithLp.toLp 2 (u₂, EuclideanSpace.prodEquivSum (3 * m) 2 v₂))) =
      dist (WithLp.toLp 2 (u₁, v₁)) (WithLp.toLp 2 (u₂, v₂)) := by
  rw [(EuclideanSpace.prodEquivSum n₀ (3 * m + 2)).isometry.dist_eq,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_dist_sq, prod_dist_sq]
  change dist u₁ u₂ ^ 2 +
      dist (EuclideanSpace.prodEquivSum (3 * m) 2 v₁)
        (EuclideanSpace.prodEquivSum (3 * m) 2 v₂) ^ 2 =
    dist u₁ u₂ ^ 2 + dist v₁ v₂ ^ 2
  rw [(EuclideanSpace.prodEquivSum (3 * m) 2).isometry.dist_eq]

private lemma hasRainbowCopy_univ_of_isometry {E F G α : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
    {T : Set F} {S : Set E} {f : E → G} (hf : Isometry f) (hinj_f : Function.Injective f)
    {χ : ↥(Set.univ : Set G) → α}
    (hrain : Set.HasRainbowCopy T S (fun x ↦ χ ⟨f x.1, Set.mem_univ _⟩)) :
    Set.HasRainbowCopy T (Set.univ : Set G) χ := by
  obtain ⟨K', hsub, hcong, hinj_K⟩ := Set.hasRainbowCopy_iff.mp hrain
  refine Set.hasRainbowCopy_iff.mpr
    ⟨f '' K', Set.subset_univ _, hcong.trans (Set.AreCongruent.of_isometry hf hinj_f), ?_⟩
  intro a b hcol
  rcases a with ⟨_, x, hx, rfl⟩
  rcases b with ⟨_, y, hy, rfl⟩
  have hxy : (⟨x, hx⟩ : K') = ⟨y, hy⟩ := hinj_K (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hcol
  exact Subtype.ext (congrArg (fun z : K' ↦ f z.1) hxy)

/-- Dimension-explicit canonical Ramsey theorem for a rectangle of sides `x ≥ y > 0` given an
ordinary `q`-color arrow for `regularSimplex 7 y ×₂ polygonalBridge 2 y x` in dimension `n₀`,
where `q` is the number of length-`x` segments in `regularSimplex (3 * m + 1) x ×₂
polygonalBridge m x y`. -/
theorem rectangle_canonical_ramsey_of_arrow {E : Type*} [PseudoMetricSpace E]
    {x y : ℝ} {T : Set E} {m n₀ q : ℕ}
    (hy : 0 < y) (hyx : y ≤ x) (hm : m = max 2 ⌈x / y⌉₊)
    (hq : q = (lineSegmentCopies x
      ((EuclideanGeometry.regularSimplex (3 * m + 1) x).euclidProd
        (polygonalBridge m x y))).ncard)
    (hT : EuclideanGeometry.IsRectangleOfSides x y T)
    (h_arrow : (Set.univ : Set (EuclideanSpace ℝ (Fin n₀))).EuclideanArrow q
      ((EuclideanGeometry.regularSimplex 7 y).euclidProd (polygonalBridge 2 y x))) :
    ∀ r : ℕ,
      (Set.univ : Set (EuclideanSpace ℝ (Fin (n₀ + (3 * m + 2))))).EuclideanGallaiArrow r T T := by
  classical
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  have hm_ge : max 2 ⌈x / y⌉₊ ≤ m := hm.symm.le
  let Sx := EuclideanGeometry.regularSimplex (3 * m + 1) x
  let Bx := polygonalBridge m x y
  let P := Sx.euclidProd Bx
  let Q := (EuclideanGeometry.regularSimplex 7 y).euclidProd (polygonalBridge 2 y x)
  let emb (u : EuclideanSpace ℝ (Fin n₀))
      (v : WithLp 2 (EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin 2))) :
      EuclideanSpace ℝ (Fin (n₀ + (3 * m + 2))) :=
    EuclideanSpace.prodEquivSum n₀ (3 * m + 2)
      (WithLp.toLp 2 (u, EuclideanSpace.prodEquivSum (3 * m) 2 v))
  have hemb_v_iso : ∀ u : EuclideanSpace ℝ (Fin n₀), Isometry (emb u) := fun u ↦
    Isometry.of_dist_eq fun v₁ v₂ ↦ by
      dsimp only [emb]
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_emb_dist_eq, prod_dist_sq]
      change dist u u ^ 2 + dist v₁ v₂ ^ 2 = dist v₁ v₂ ^ 2
      simp
  have hemb_u_iso :
      ∀ v : WithLp 2 (EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin 2)),
        Isometry (fun u ↦ emb u v) := fun v ↦
    Isometry.of_dist_eq fun u₁ u₂ ↦ by
      dsimp only [emb]
      rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, prod_emb_dist_eq, prod_dist_sq]
      change dist u₁ u₂ ^ 2 + dist v v ^ 2 = dist u₁ u₂ ^ 2
      simp
  have hP_arrow : ∀ r : ℕ,
      P.EuclideanGallaiArrow r (EuclideanGeometry.lineSegment x) T := fun r ↦ by
    dsimp only [P, Sx, Bx]
    rw [polygonalBridge_def]
    exact aux_product_gallai_ramsey
      (EuclideanGeometry.isRegularSimplex_regularSimplex hx)
      (isPolygonalBridge_polygonalBridgePoint hx hy hm_ge)
      hT
  intro r
  rw [Set.euclideanGallaiArrow_iff]
  intro χ
  by_cases hrain :
      ∃ u : EuclideanSpace ℝ (Fin n₀),
        Set.HasRainbowCopy T P (fun v ↦ χ ⟨emb u v.1, Set.mem_univ _⟩)
  · obtain ⟨u, hu_rain⟩ := hrain
    exact Or.inr (hasRainbowCopy_univ_of_isometry (hemb_v_iso u) (hemb_v_iso u).injective hu_rain)
  · push Not at hrain
    have hP_mono : ∀ u : EuclideanSpace ℝ (Fin n₀),
        ∃ (c : Fin r) (L : Set _) (hsub : L ⊆ P),
          EuclideanGeometry.IsLineSegment x L ∧
            ∀ v (hv : v ∈ L), χ ⟨emb u v, Set.mem_univ _⟩ = c := by
      intro u
      rcases Set.euclideanGallaiArrow_iff.mp (hP_arrow r)
          (fun v ↦ χ ⟨emb u v.1, Set.mem_univ _⟩) with hm_copy | hr_copy
      · exact (hasMonochromaticCopy_lineSegment_iff_exists hx).mp hm_copy
      · exact False.elim (hrain u hr_copy)
    have hC_fin : (lineSegmentCopies x P).Finite :=
      lineSegmentCopies_finite x (Set.euclidProd_finite
        (EuclideanGeometry.isRegularSimplex_regularSimplex hx).finite
        (polygonalBridge_finite m x y))
    have : Finite ↥(lineSegmentCopies x P) := hC_fin.to_subtype
    have hcard_q : Nat.card ↥(lineSegmentCopies x P) = q := by
      rw [Nat.card_coe_set_eq, hq]
    let eC : ↥(lineSegmentCopies x P) ≃ Fin q := Finite.equivFinOfCardEq hcard_q
    let L_u (u : EuclideanSpace ℝ (Fin n₀)) : ↥(lineSegmentCopies x P) :=
      ⟨(hP_mono u).choose_spec.choose, mem_lineSegmentCopies_iff.mpr
        ⟨(hP_mono u).choose_spec.choose_spec.1, (hP_mono u).choose_spec.choose_spec.2.1⟩⟩
    have hL_u_mono : ∀ u : EuclideanSpace ℝ (Fin n₀),
        ∃ c : Fin r, ∀ v ∈ (L_u u).1, χ ⟨emb u v, Set.mem_univ _⟩ = c := fun u ↦
      ⟨(hP_mono u).choose, fun v hv ↦ (hP_mono u).choose_spec.choose_spec.2.2 v hv⟩
    let γ : EuclideanSpace ℝ (Fin n₀) → Fin q := fun u ↦ eC (L_u u)
    obtain ⟨c_q, V, hQV, hV_col⟩ := Set.euclideanArrow_univ_iff.mp h_arrow γ
    let L₀ : ↥(lineSegmentCopies x P) := eC.symm c_q
    have hV_L₀ : ∀ u ∈ V, L_u u = L₀ := fun u hu ↦ by
      apply eC.injective
      change γ u = eC (eC.symm c_q)
      rw [eC.apply_symm_apply]
      exact hV_col u hu
    have hL₀_seg : EuclideanGeometry.IsLineSegment x L₀.1 :=
      (mem_lineSegmentCopies_iff.mp L₀.2).2
    obtain ⟨_, v₁, v₂, hv₁₂_ne, hL₀_eq, hdist_v⟩ :=
      EuclideanGeometry.isLineSegment_iff_exists_pair.mp hL₀_seg
    have hV_eq_color : ∀ u ∈ V,
        χ ⟨emb u v₁, Set.mem_univ _⟩ = χ ⟨emb u v₂, Set.mem_univ _⟩ := by
      intro u hu
      obtain ⟨cu, hcu⟩ := hL_u_mono u
      rw [hV_L₀ u hu, hL₀_eq] at hcu
      exact (hcu v₁ (Or.inl rfl)).trans (hcu v₂ (Or.inr rfl)).symm
    have hQ_arrow : Q.EuclideanGallaiArrow r (EuclideanGeometry.lineSegment y) T := by
      have hceil_yx : max 2 ⌈y / x⌉₊ ≤ 2 := by
        refine max_le le_rfl ?_
        exact Nat.ceil_le.mpr (by
          rw [Nat.cast_ofNat]
          exact ((div_le_one hx).mpr hyx).trans (by norm_num))
      dsimp only [Q]
      rw [polygonalBridge_def]
      exact aux_product_gallai_ramsey
        (EuclideanGeometry.isRegularSimplex_regularSimplex hy)
        (isPolygonalBridge_polygonalBridgePoint hy hx hceil_yx)
        hT.symm
    have hV_arrow : V.EuclideanGallaiArrow r (EuclideanGeometry.lineSegment y) T :=
      hQ_arrow.of_areCongruent_left hQV
    let χV : V → Fin r := fun u ↦ χ ⟨emb u.1 v₁, Set.mem_univ _⟩
    rcases Set.euclideanGallaiArrow_iff.mp hV_arrow χV with hmV | hrV
    · obtain ⟨c₀, u₁, u₂, hu₁, hu₂, hdist_u, hcol₁, hcol₂⟩ :=
        (hasMonochromaticCopy_lineSegment_iff_exists_pair hy).mp hmV
      let f : WithLp 2 (EuclideanSpace ℝ (Fin n₀) ×
            WithLp 2 (EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin 2))) →
          EuclideanSpace ℝ (Fin (n₀ + (3 * m + 2))) :=
        fun z ↦ emb z.fst z.snd
      have hf_iso : Isometry f := Isometry.of_dist_eq fun z₁ z₂ ↦ by
        dsimp only [f, emb]
        exact prod_emb_dist_eq z₁.fst z₂.fst z₁.snd z₂.snd
      let R₀ := ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin n₀))).euclidProd ({v₁, v₂} : Set _)
      have hR₀_rect : EuclideanGeometry.IsRectangleOfSides y x R₀ :=
        EuclideanGeometry.isRectangleOfSides_euclidProd_pairs hy hx hdist_u hdist_v
      have hTR₀ : T.AreCongruent R₀ :=
        (EuclideanGeometry.isRectangleOfSides_iff.mp hT.symm).2.2.trans
          (EuclideanGeometry.isRectangleOfSides_iff.mp hR₀_rect).2.2.symm
      have hTf : T.AreCongruent (f '' R₀) :=
        hTR₀.trans (Set.AreCongruent.of_isometry hf_iso hf_iso.injective)
      refine Or.inl (Set.hasMonochromaticCopy_iff.mpr
        ⟨c₀, f '' R₀, Set.subset_univ _, hTf, ?_⟩)
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hzu, hzv⟩ := Set.mem_euclidProd_iff.mp hz
      change z.fst ∈ ({u₁, u₂} : Set _) at hzu
      change z.snd ∈ ({v₁, v₂} : Set _) at hzv
      rcases hzu with hzu | hzu <;> rcases hzv with hzv | hzv
      · simpa [f, hzu, hzv] using hcol₁
      · rw [Set.mem_singleton_iff] at hzv
        simpa [f, hzu, hzv, ← hV_eq_color u₁ hu₁] using hcol₁
      · rw [Set.mem_singleton_iff] at hzu
        simpa [f, hzu, hzv] using hcol₂
      · rw [Set.mem_singleton_iff] at hzu hzv
        simpa [f, hzu, hzv, ← hV_eq_color u₂ hu₂] using hcol₂
    · exact Or.inr
        (hasRainbowCopy_univ_of_isometry (hemb_u_iso v₁) (hemb_u_iso v₁).injective hrV)

/-- Explicit quantitative bound form of the canonical Ramsey theorem for rectangles of side
lengths `x > y > 0` with `m = ⌈x / y⌉₊` and `q = (m + 1) * Nat.choose (3 * m + 1) 2 + (3 * m +
1)`. -/
theorem rectangle_canonical_ramsey_bound {E : Type*} [PseudoMetricSpace E]
    {x y : ℝ} {T : Set E} {m n₀ q : ℕ}
    (hy : 0 < y) (hyx : y < x) (hm : m = ⌈x / y⌉₊)
    (hq : q = (m + 1) * Nat.choose (3 * m + 1) 2 + (3 * m + 1))
    (hT : EuclideanGeometry.IsRectangleOfSides x y T)
    (h_arrow : (Set.univ : Set (EuclideanSpace ℝ (Fin n₀))).EuclideanArrow q
      ((EuclideanGeometry.regularSimplex 7 y).euclidProd (polygonalBridge 2 y x))) :
    ∀ r : ℕ,
      (Set.univ : Set (EuclideanSpace ℝ (Fin (n₀ + (3 * m + 2))))).EuclideanGallaiArrow r T T := by
  have hceil_gt : 1 < ⌈x / y⌉₊ := by
    by_contra hle
    push Not at hle
    have hdiv_le : x / y ≤ ((1 : ℕ) : ℝ) := Nat.ceil_le.mp hle
    have hxy_le : x ≤ y := by
      rw [Nat.cast_one] at hdiv_le
      exact (div_le_one hy).mp hdiv_le
    linarith
  have hm_max : m = max 2 ⌈x / y⌉₊ := hm.trans (max_eq_right (by omega)).symm
  have hq_ncard : q = (lineSegmentCopies x
      ((EuclideanGeometry.regularSimplex (3 * m + 1) x).euclidProd
        (polygonalBridge m x y))).ncard :=
    hq.trans (ncard_lineSegmentCopies_product hy hyx hm).symm
  exact rectangle_canonical_ramsey_of_arrow hy hyx.le hm_max hq_ncard hT h_arrow

/-- Every rectangle of sides `x ≥ y > 0` has the canonical Euclidean Ramsey property. -/
theorem rectangle_canonical_ramsey_of_le {E : Type*} [PseudoMetricSpace E]
    {x y : ℝ} {T : Set E} (hy : 0 < y) (hyx : y ≤ x)
    (hT : EuclideanGeometry.IsRectangleOfSides x y T) :
    T.HasCanonicalRamseyProperty := by
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  let Q := (EuclideanGeometry.regularSimplex 7 y).euclidProd (polygonalBridge 2 y x)
  have hQ_ram : Q.IsEuclideanRamsey :=
    egmrss_product
      (EuclideanGeometry.isEuclideanRamsey_regularSimplex hy)
      (isEuclideanRamsey_polygonalBridge_two hy hx (by linarith))
  let m := max 2 ⌈x / y⌉₊
  let P := (EuclideanGeometry.regularSimplex (3 * m + 1) x).euclidProd (polygonalBridge m x y)
  let q := (lineSegmentCopies x P).ncard
  have hP_fin : P.Finite :=
    Set.euclidProd_finite
      (EuclideanGeometry.isRegularSimplex_regularSimplex hx).finite
      (polygonalBridge_finite m x y)
  have hC_fin : (lineSegmentCopies x P).Finite := lineSegmentCopies_finite x hP_fin
  have hC_ne : (lineSegmentCopies x P).Nonempty := lineSegmentCopies_product_nonempty hx hy le_rfl
  have hq_pos : 1 ≤ q := hC_ne.ncard_pos hC_fin
  obtain ⟨n₀, hn₀⟩ := hQ_ram.exists_dim hq_pos
  have h_all := rectangle_canonical_ramsey_of_arrow hy hyx rfl rfl hT hn₀
  exact Set.hasCanonicalRamseyProperty_iff.mpr ⟨hT.finite, n₀ + (3 * m + 2), fun r _ ↦ h_all r⟩

/-- Every configuration satisfying `EuclideanGeometry.IsRectangleOfSides a b T` has the canonical
Euclidean Ramsey property. -/
theorem hasCanonicalRamseyProperty_of_isRectangleOfSides {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} {T : Set E} (hT : EuclideanGeometry.IsRectangleOfSides a b T) :
    T.HasCanonicalRamseyProperty := by
  have ha : 0 < a := (EuclideanGeometry.isRectangleOfSides_iff.mp hT).1
  have hb : 0 < b := (EuclideanGeometry.isRectangleOfSides_iff.mp hT).2.1
  rcases le_total b a with hba | hab
  · exact rectangle_canonical_ramsey_of_le hb hba hT
  · exact rectangle_canonical_ramsey_of_le ha hab hT.symm

/-- Every rectangle in an arbitrary pseudometric space has the canonical Euclidean Ramsey
property. -/
theorem hasCanonicalRamseyProperty_of_isRectangle {E : Type*} [PseudoMetricSpace E]
    {T : Set E} (hT : EuclideanGeometry.IsRectangle T) :
    T.HasCanonicalRamseyProperty := by
  rcases EuclideanGeometry.isRectangle_iff.mp hT with ⟨a, b, hab⟩
  exact hasCanonicalRamseyProperty_of_isRectangleOfSides hab

/-- **Main Theorem**: for every rectangle `T`, there exists a threshold dimension `n₀ : ℕ`
independent of the color count `r` such that for all `n ≥ n₀` and all `r ≥ 1`, every
`r`-coloring of `ℝ^n` yields either a monochromatic congruent copy or a rainbow congruent copy of
`T`. -/
theorem rectangle_canonical_ramsey {E : Type*} [PseudoMetricSpace E]
    {T : Set E} (hT : EuclideanGeometry.IsRectangle T) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ r : ℕ, 1 ≤ r →
      (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanGallaiArrow r T T :=
  (Set.hasCanonicalRamseyProperty_iff_forall_ge.mp
    (hasCanonicalRamseyProperty_of_isRectangle hT)).2

end MainTheorem

/-! ### 5. Non-Vacuity Check for Irrational Squared Aspect Ratio -/

section NonVacuity

/-- Non-vacuity check: the rectangle `EuclideanGeometry.rectangle 1 (1 + √2)` has irrational
squared aspect ratio `(1 + √2)^2` and exhibits the canonical Euclidean Ramsey property. -/
theorem irrational_sq_aspect_rectangle_hasCanonicalRamseyProperty :
    EuclideanGeometry.IsRectangle (EuclideanGeometry.rectangle 1 (1 + Real.sqrt 2)) ∧
      Irrational (((1 + Real.sqrt 2) / 1) ^ 2) ∧
      (EuclideanGeometry.rectangle 1 (1 + Real.sqrt 2)).HasCanonicalRamseyProperty := by
  have hrect :
      EuclideanGeometry.IsRectangle (EuclideanGeometry.rectangle 1 (1 + Real.sqrt 2)) :=
    EuclideanGeometry.isRectangle_iff.mpr
      ⟨1, 1 + Real.sqrt 2,
        EuclideanGeometry.isRectangleOfSides_iff.mpr
          ⟨one_pos, by positivity, Set.AreCongruent.refl _⟩⟩
  have hirr : Irrational (((1 + Real.sqrt 2) / 1) ^ 2) := by
    rw [div_one, show (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 by
      rw [add_sq, one_pow, mul_one, Real.sq_sqrt (by norm_num)]; ring]
    rw [irrational_iff_ne_rational]
    intro a b hb heq
    apply (irrational_iff_ne_rational (Real.sqrt 2)).mp irrational_sqrt_two (a - 3 * b) (2 * b)
      (mul_ne_zero (by norm_num) hb)
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    push_cast
    field_simp [hbR]
    have heq' : (3 + 2 * Real.sqrt 2) * (b : ℝ) = (a : ℝ) := by
      rw [heq]; field_simp [hbR]
    linarith
  exact ⟨hrect, hirr, hasCanonicalRamseyProperty_of_isRectangle hrect⟩

end NonVacuity

end Papers.arxiv_2508_02465
