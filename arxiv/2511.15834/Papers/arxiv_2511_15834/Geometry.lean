module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Haag, "Circularity and Symmetries of
   $p$ and $p^{2}$-polygons", arXiv:2511.15834, https://arxiv.org/abs/2511.15834. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_15834/README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2511_15834.CircleIsometry
public import Papers.arxiv_2511_15834.Classes

/-!
# Euclidean Unit-Circle Geometry of Inscribed Polygons

Continuous Euclidean realization in $\mathbb{C} \cong \mathbb{R}^2$ of inscribed $n$-polygons as
closed line-segment chord sets and polygonal loci, faithfulness of the geometric realization, and
continuous rotational, reflectional, and $p$-circular symmetry equivalences.

## Main declarations

- **Euclidean chord sets, polygonal loci, and faithfulness**:
  `segment_inter_unitSphere_eq_pair`, `InscribedPolygon.chordSet`, `InscribedPolygon.locus`,
  `InscribedPolygon.ncard_chordSet`, `InscribedPolygon.locus_inter_sphere`,
  `InscribedPolygon.chordSet_injective`, `InscribedPolygon.locus_injective`,
  `InscribedPolygon.image_dihedralComplexIsometry_chordSet`,
  `InscribedPolygon.image_dihedralComplexIsometry_locus`.
- **Continuous Euclidean symmetry and $p$-circularity characterizations**:
  `InscribedPolygon.rotEquiv_iff_exists_planar_rotation`,
  `InscribedPolygon.mem_symmetryAxes_iff_locus`,
  `InscribedPolygon.unit_reflection_locus_eq_image_symmetryAxes`,
  `InscribedPolygon.ncard_unit_reflection_locus_eq_numSymmetryAxes`,
  `InscribedPolygon.isPCircular_iff_locus`.

## Source correspondence

Corresponds to `p_und_pQuadrat_merged_for_Arxiv.tex`:
- Part I, Section 2:
  `InscribedPolygon.chordSet`, `InscribedPolygon.locus`, `InscribedPolygon.ncard_chordSet`,
  `InscribedPolygon.locus_inter_sphere`, `InscribedPolygon.chordSet_injective`,
  `InscribedPolygon.locus_injective`.
- Part I, Section 3:
  `InscribedPolygon.isPCircular_iff_locus`.
- Part I, Section 4:
  `InscribedPolygon.image_dihedralComplexIsometry_locus`,
  `InscribedPolygon.rotEquiv_iff_exists_planar_rotation`,
  `InscribedPolygon.mem_symmetryAxes_iff_locus`,
  `InscribedPolygon.ncard_unit_reflection_locus_eq_numSymmetryAxes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15834

open scoped Papers.arxiv_2511_15834

/-! ### 1. Strict-Convexity Chord–Circle Intersection -/

section ChordGeometry

private lemma normSq_affine_comb (u v : ℂ) (t : ℝ) :
    Complex.normSq ((1 - t) • u + t • v) =
      (1 - t) * Complex.normSq u + t * Complex.normSq v -
        t * (1 - t) * Complex.normSq (u - v) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma affine_comb_mem_unitSphere_iff {u v : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1) (hv : v ∈ Metric.sphere (0 : ℂ) 1) (huv : u ≠ v)
    (t : ℝ) :
    (1 - t) • u + t • v ∈ Metric.sphere (0 : ℂ) 1 ↔ t = 0 ∨ t = 1 := by
  have hu1 : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hu, one_pow]
  have hv1 : Complex.normSq v = 1 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv, one_pow]
  have hpos : Complex.normSq (u - v) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr huv)).ne'
  rw [mem_sphere_zero_iff_norm]
  have hnorm_iff : ‖(1 - t) • u + t • v‖ = 1 ↔ Complex.normSq ((1 - t) • u + t • v) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg ((1 - t) • u + t • v)]⟩
  rw [hnorm_iff, normSq_affine_comb, hu1, hv1]
  constructor
  · intro h
    have hmul : t * (1 - t) * Complex.normSq (u - v) = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos) with ht | ht
    · exact Or.inl ht
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- **Strict-convexity chord–circle intersection**: the closed Euclidean segment joining two
distinct points `u ≠ v` on the unit circle `Metric.sphere (0 : ℂ) 1` intersects the unit circle
solely at `{u, v}`. -/
theorem segment_inter_unitSphere_eq_pair {u v : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1) (hv : v ∈ Metric.sphere (0 : ℂ) 1) (huv : u ≠ v) :
    segment ℝ u v ∩ Metric.sphere (0 : ℂ) 1 = {u, v} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz_seg, hz_sph⟩
    rw [segment_eq_image] at hz_seg
    obtain ⟨t, _, rfl⟩ := hz_seg
    rcases (affine_comb_mem_unitSphere_iff hu hv huv t).mp hz_sph with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨left_mem_segment ℝ z v, hu⟩
    · exact ⟨right_mem_segment ℝ u z, hv⟩

end ChordGeometry

/-! ### 2. Geometric Realization (`chordSet` and `locus`) and Faithfulness -/

namespace InscribedPolygon
section Realization

variable {n : ℕ}

/-- The set of closed Euclidean line-segment chords in `ℂ` realizing the edges of an inscribed
`n`-polygon `P`. -/
noncomputable def chordSet (P : InscribedPolygon n) : Set (Set ℂ) :=
  Sym2.lift ⟨fun a b ↦ segment ℝ (circleVertex n a) (circleVertex n b),
    fun a b ↦ segment_symm ℝ (circleVertex n a) (circleVertex n b)⟩ '' P.graph.edgeSet

theorem chordSet_def (P : InscribedPolygon n) :
    P.chordSet =
      Sym2.lift ⟨fun a b ↦ segment ℝ (circleVertex n a) (circleVertex n b),
        fun a b ↦ segment_symm ℝ (circleVertex n a) (circleVertex n b)⟩ '' P.graph.edgeSet := by rfl

@[simp, grind =] theorem mem_chordSet_iff {P : InscribedPolygon n} {c : Set ℂ} :
    c ∈ P.chordSet ↔
      ∃ a b : ZMod n, P.graph.Adj a b ∧ segment ℝ (circleVertex n a) (circleVertex n b) = c := by
  rw [chordSet_def]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e with | h a b =>
    exact ⟨a, b, (P.graph.mem_edgeSet).mp he, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨s(a, b), (P.graph.mem_edgeSet).mpr hab, rfl⟩

/-- The continuous planar geometric locus $\bigcup_{c \in \mathrm{chordSet}(P)} c \subset
\mathbb{C}$ of an inscribed `n`-polygon `P`. -/
noncomputable def locus (P : InscribedPolygon n) : Set ℂ :=
  ⋃ c ∈ P.chordSet, c

theorem locus_def (P : InscribedPolygon n) : P.locus = ⋃ c ∈ P.chordSet, c := by rfl

@[simp, grind =] theorem mem_locus_iff {P : InscribedPolygon n} {z : ℂ} :
    z ∈ P.locus ↔
      ∃ a b : ZMod n, P.graph.Adj a b ∧ z ∈ segment ℝ (circleVertex n a) (circleVertex n b) := by
  rw [locus_def]
  simp only [Set.mem_iUnion, mem_chordSet_iff]
  constructor
  · rintro ⟨_, ⟨a, b, hab, rfl⟩, hz⟩
    exact ⟨a, b, hab, hz⟩
  · rintro ⟨a, b, hab, hz⟩
    exact ⟨segment ℝ (circleVertex n a) (circleVertex n b), ⟨a, b, hab, rfl⟩, hz⟩

private lemma sym2_eq_of_pair_eq [NeZero n] {a b c d : ZMod n} (hab : a ≠ b)
    (hpair : ({circleVertex n a, circleVertex n b} : Set ℂ) =
      {circleVertex n c, circleVertex n d}) :
    s(a, b) = s(c, d) := by
  have ha : circleVertex n a ∈ ({circleVertex n c, circleVertex n d} : Set ℂ) := by
    rw [← hpair]; exact Set.mem_insert _ _
  have hb : circleVertex n b ∈ ({circleVertex n c, circleVertex n d} : Set ℂ) := by
    rw [← hpair]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rcases Set.mem_insert_iff.mp ha with hac | had
  · have hac' := circleVertex_injective n hac
    subst hac'
    rcases Set.mem_insert_iff.mp hb with hbc | hbd
    · exact absurd (circleVertex_injective n hbc).symm hab
    · rw [circleVertex_injective n (Set.mem_singleton_iff.mp hbd)]
  · have had' := circleVertex_injective n (Set.mem_singleton_iff.mp had)
    subst had'
    rcases Set.mem_insert_iff.mp hb with hbc | hbd
    · rw [circleVertex_injective n hbc, Sym2.eq_swap]
    · exact absurd (circleVertex_injective n (Set.mem_singleton_iff.mp hbd)).symm hab

private lemma injOn_chordLift [NeZero n] :
    Set.InjOn
      (Sym2.lift ⟨fun a b : ZMod n ↦ segment ℝ (circleVertex n a) (circleVertex n b),
        fun a b ↦ segment_symm ℝ (circleVertex n a) (circleVertex n b)⟩)
      {e : Sym2 (ZMod n) | ¬e.IsDiag} := by
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ with | h a b =>
  induction e₂ with | h c d =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he₁
  have hcd : c ≠ d := Sym2.mk_isDiag_iff.not.mp he₂
  have huv : circleVertex n a ≠ circleVertex n b := (circleVertex_injective n).ne hab
  have hwd : circleVertex n c ≠ circleVertex n d := (circleVertex_injective n).ne hcd
  have hpair : ({circleVertex n a, circleVertex n b} : Set ℂ) =
      {circleVertex n c, circleVertex n d} := by
    rw [← segment_inter_unitSphere_eq_pair (circleVertex_mem_sphere n a)
        (circleVertex_mem_sphere n b) huv,
      ← segment_inter_unitSphere_eq_pair (circleVertex_mem_sphere n c)
        (circleVertex_mem_sphere n d) hwd]
    exact congrArg (· ∩ Metric.sphere (0 : ℂ) 1) heq
  exact sym2_eq_of_pair_eq hab hpair

/-- Every inscribed `n`-polygon `P` has `n` distinct Euclidean chords. -/
theorem ncard_chordSet (P : InscribedPolygon n) : P.chordSet.ncard = n := by
  have : NeZero n := P.neZero
  have hsub : P.graph.edgeSet ⊆ {e : Sym2 (ZMod n) | ¬e.IsDiag} := fun e he ↦
    P.graph.not_isDiag_of_mem_edgeSet he
  rw [chordSet_def, (injOn_chordLift.mono hsub).ncard_image, P.ncard_edgeSet]

/-- Intersecting the planar locus `P.locus` of any inscribed `n`-polygon `P` with the unit circle
recovers the full regular vertex set `circleVertexSet n`. -/
theorem locus_inter_sphere (P : InscribedPolygon n) :
    P.locus ∩ Metric.sphere (0 : ℂ) 1 = circleVertexSet n := by
  have : NeZero n := P.neZero
  ext z
  simp only [Set.mem_inter_iff, mem_locus_iff, mem_circleVertexSet_iff]
  constructor
  · rintro ⟨⟨a, b, hab, hz_seg⟩, hz_sph⟩
    have huv : circleVertex n a ≠ circleVertex n b :=
      (circleVertex_injective n).ne (P.graph.ne_of_adj hab)
    have hmem : z ∈ ({circleVertex n a, circleVertex n b} : Set ℂ) := by
      rw [← segment_inter_unitSphere_eq_pair (circleVertex_mem_sphere n a)
        (circleVertex_mem_sphere n b) huv]
      exact ⟨hz_seg, hz_sph⟩
    rcases Set.mem_insert_iff.mp hmem with rfl | hz'
    · exact ⟨a, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz']
      exact ⟨b, rfl⟩
  · rintro ⟨k, rfl⟩
    have hne : (P.graph.neighborSet k).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [P.ncard_neighborSet k]; omega)
    obtain ⟨w, hw⟩ := hne
    exact ⟨⟨k, w, (P.graph.mem_neighborSet k w).mp hw, left_mem_segment ℝ _ _⟩,
      circleVertex_mem_sphere n k⟩

private lemma adj_of_chord_mem {P Q : InscribedPolygon n} {a b : ZMod n}
    (hab : P.graph.Adj a b) (hmem : segment ℝ (circleVertex n a) (circleVertex n b) ∈ Q.chordSet) :
    Q.graph.Adj a b := by
  have : NeZero n := P.neZero
  obtain ⟨c, d, hcd, hseg⟩ := mem_chordSet_iff.mp hmem
  have hsym : s(c, d) = s(a, b) := injOn_chordLift
    (Q.graph.not_isDiag_of_mem_edgeSet ((Q.graph.mem_edgeSet).mpr hcd))
    (P.graph.not_isDiag_of_mem_edgeSet ((P.graph.mem_edgeSet).mpr hab)) hseg
  exact (Q.graph.mem_edgeSet).mp (hsym ▸ (Q.graph.mem_edgeSet).mpr hcd)

/-- Two inscribed `n`-polygons have the same chord set iff they are equal. -/
theorem chordSet_injective : Function.Injective (@InscribedPolygon.chordSet n) := by
  intro P₁ P₂ heq
  exact ext_adj fun a b ↦
    ⟨fun hab ↦ adj_of_chord_mem hab (heq ▸ mem_chordSet_iff.mpr ⟨a, b, hab, rfl⟩),
      fun hab ↦ adj_of_chord_mem hab (heq.symm ▸ mem_chordSet_iff.mpr ⟨a, b, hab, rfl⟩)⟩

private lemma vertex_mem_pair_of_comb {a b : ZMod n}
    (huv : circleVertex n a ≠ circleVertex n b) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1)
    {τ : ℝ} (heq : w = (1 - τ) • circleVertex n a + τ • circleVertex n b) :
    w ∈ ({circleVertex n a, circleVertex n b} : Set ℂ) := by
  have hsph : (1 - τ) • circleVertex n a + τ • circleVertex n b ∈ Metric.sphere (0 : ℂ) 1 :=
    heq ▸ hw
  rcases (affine_comb_mem_unitSphere_iff (circleVertex_mem_sphere n a)
    (circleVertex_mem_sphere n b) huv τ).mp hsph with rfl | rfl
  · rw [sub_zero, one_smul, zero_smul, add_zero] at heq
    exact Set.mem_insert_iff.mpr (Or.inl heq)
  · rw [sub_self, zero_smul, one_smul, zero_add] at heq
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr heq))

private lemma adj_of_locus_subset {P₁ P₂ : InscribedPolygon n}
    (hsub : P₁.locus ⊆ P₂.locus) {a b : ZMod n} (hab : P₁.graph.Adj a b) :
    P₂.graph.Adj a b := by
  classical
  have : NeZero n := P₁.neZero
  let u := circleVertex n a
  let v := circleVertex n b
  have huv : u ≠ v := (circleVertex_injective n).ne (P₁.graph.ne_of_adj hab)
  let t : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let pt : ℕ → ℂ := fun m ↦ (1 - t m) • u + t m • v
  have hpt_mem : ∀ m : ℕ, pt m ∈ P₂.locus := fun m ↦
    hsub <| mem_locus_iff.mpr ⟨a, b, hab, segment_eq_image ℝ u v ▸
      ⟨t m, ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (by positivity)⟩, rfl⟩⟩
  let edgeChoice : ℕ → ZMod n × ZMod n := fun m ↦
    ((mem_locus_iff.mp (hpt_mem m)).choose, (mem_locus_iff.mp (hpt_mem m)).choose_spec.choose)
  obtain ⟨m₁, m₂, hm_ne, hedge_eq⟩ := Finite.exists_ne_map_eq_of_infinite edgeChoice
  let c := (edgeChoice m₁).1
  let d := (edgeChoice m₁).2
  have hcd_adj : P₂.graph.Adj c d := (mem_locus_iff.mp (hpt_mem m₁)).choose_spec.choose_spec.1
  have hpt₁_seg : pt m₁ ∈ segment ℝ (circleVertex n c) (circleVertex n d) :=
    (mem_locus_iff.mp (hpt_mem m₁)).choose_spec.choose_spec.2
  have hpt₂_seg : pt m₂ ∈ segment ℝ (circleVertex n c) (circleVertex n d) := by
    have h₂ := (mem_locus_iff.mp (hpt_mem m₂)).choose_spec.choose_spec.2
    change pt m₂ ∈ segment ℝ (circleVertex n (edgeChoice m₂).1) (circleVertex n (edgeChoice m₂).2)
      at h₂
    rwa [← hedge_eq] at h₂
  rw [segment_eq_image] at hpt₁_seg hpt₂_seg
  obtain ⟨s₁, _, hs₁⟩ := hpt₁_seg
  obtain ⟨s₂, _, hs₂⟩ := hpt₂_seg
  dsimp only at hs₁ hs₂
  have hpt_ne : pt m₁ ≠ pt m₂ := by
    intro h_eq
    have hdiff : (t m₁ - t m₂) • (v - u) = 0 := by
      calc
        (t m₁ - t m₂) • (v - u) = pt m₁ - pt m₂ := by
          dsimp only [pt]; simp only [Complex.real_smul]; push_cast; ring
        _ = 0 := sub_eq_zero.mpr h_eq
    have ht_eq : t m₁ = t m₂ :=
      sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr huv.symm))
    have hm₁_pos : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
    have hm₂_pos : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
    have hm_real : (m₁ : ℝ) = (m₂ : ℝ) := by
      dsimp only [t] at ht_eq; field_simp [hm₁_pos, hm₂_pos] at ht_eq; linarith
    exact hm_ne (by exact_mod_cast hm_real)
  have hs_ne : s₂ - s₁ ≠ 0 := fun hs0 ↦ hpt_ne (by rw [← hs₁, ← hs₂, sub_eq_zero.mp hs0])
  have hcomb : ∀ μ : ℝ,
      (1 - ((1 - μ) * s₁ + μ * s₂)) • circleVertex n c +
          ((1 - μ) * s₁ + μ * s₂) • circleVertex n d =
        (1 - ((1 - μ) * t m₁ + μ * t m₂)) • u + ((1 - μ) * t m₁ + μ * t m₂) • v := fun μ ↦ by
    calc
      (1 - ((1 - μ) * s₁ + μ * s₂)) • circleVertex n c +
          ((1 - μ) * s₁ + μ * s₂) • circleVertex n d
        = (1 - μ) • ((1 - s₁) • circleVertex n c + s₁ • circleVertex n d) +
            μ • ((1 - s₂) • circleVertex n c + s₂ • circleVertex n d) := by
          simp only [Complex.real_smul]; push_cast; ring
      _ = (1 - μ) • pt m₁ + μ • pt m₂ := by rw [hs₁, hs₂]
      _ = (1 - ((1 - μ) * t m₁ + μ * t m₂)) • u + ((1 - μ) * t m₁ + μ * t m₂) • v := by
          dsimp only [pt]; simp only [Complex.real_smul]; push_cast; ring
  have hc_mem : circleVertex n c ∈ ({u, v} : Set ℂ) := by
    let μ₁ := -s₁ / (s₂ - s₁)
    have hμ₁ : (1 - μ₁) * s₁ + μ₁ * s₂ = 0 := by dsimp only [μ₁]; field_simp [hs_ne]; ring
    have hc_eq := hcomb μ₁
    rw [hμ₁, sub_zero, one_smul, zero_smul, add_zero] at hc_eq
    exact vertex_mem_pair_of_comb huv (circleVertex_mem_sphere n c) hc_eq
  have hd_mem : circleVertex n d ∈ ({u, v} : Set ℂ) := by
    let μ₂ := (1 - s₁) / (s₂ - s₁)
    have hμ₂ : (1 - μ₂) * s₁ + μ₂ * s₂ = 1 := by dsimp only [μ₂]; field_simp [hs_ne]; ring
    have hd_eq := hcomb μ₂
    rw [hμ₂, sub_self, zero_smul, one_smul, zero_add] at hd_eq
    exact vertex_mem_pair_of_comb huv (circleVertex_mem_sphere n d) hd_eq
  have hsym := sym2_eq_of_pair_eq (P₂.graph.ne_of_adj hcd_adj)
    (Set.eq_of_subset_of_ncard_le (by
      rintro x (rfl | hx)
      · exact hc_mem
      · rw [Set.mem_singleton_iff.mp hx]; exact hd_mem)
      (by rw [Set.ncard_pair huv, Set.ncard_pair ((circleVertex_injective n).ne
        (P₂.graph.ne_of_adj hcd_adj))]))
  exact (P₂.graph.mem_edgeSet).mp (hsym ▸ (P₂.graph.mem_edgeSet).mpr hcd_adj)

/-- **Geometric faithfulness of `InscribedPolygon.locus`**: two inscribed `n`-polygons have the same
continuous planar locus in `ℂ` iff they are equal as combinatorial graphs on `ZMod n`. -/
theorem locus_injective : Function.Injective (@InscribedPolygon.locus n) := by
  intro P₁ P₂ heq
  exact ext_adj fun a b ↦
    ⟨fun hab ↦ adj_of_locus_subset (P₁ := P₁) (P₂ := P₂) heq.subset hab,
      fun hab ↦ adj_of_locus_subset (P₁ := P₂) (P₂ := P₁) heq.symm.subset hab⟩

private lemma image_linear_segment (f : ℂ →ₗ[ℝ] ℂ) (x y : ℂ) :
    f '' segment ℝ x y = segment ℝ (f x) (f y) := by
  simp only [segment_eq_image, ← Set.image_comp]
  refine Set.image_congr fun t _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [map_add, map_smul, map_smul]

/-- Equivariance of `InscribedPolygon.chordSet` under planar dihedral isometries. -/
theorem image_dihedralComplexIsometry_chordSet (g : DihedralGroup n) (P : InscribedPolygon n) :
    Set.image (dihedralComplexIsometry n g) '' P.chordSet = (g • P).chordSet := by
  have : NeZero n := P.neZero
  ext c
  simp only [Set.mem_image, mem_chordSet_iff]
  constructor
  · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
    refine ⟨g • a, g • b, ?_, ?_⟩
    · rw [adj_smul_iff, inv_smul_smul, inv_smul_smul]
      exact hab
    · have hlin := image_linear_segment (dihedralComplexIsometry n g).toLinearEquiv.toLinearMap
        (circleVertex n a) (circleVertex n b)
      simpa [dihedralComplexIsometry_circleVertex] using hlin.symm
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨segment ℝ (circleVertex n (g⁻¹ • u)) (circleVertex n (g⁻¹ • v)),
      ⟨g⁻¹ • u, g⁻¹ • v, (adj_smul_iff g P).mp huv, rfl⟩, ?_⟩
    have hlin := image_linear_segment (dihedralComplexIsometry n g).toLinearEquiv.toLinearMap
      (circleVertex n (g⁻¹ • u)) (circleVertex n (g⁻¹ • v))
    simpa [dihedralComplexIsometry_circleVertex, smul_inv_smul] using hlin

/-- Equivariance of `InscribedPolygon.locus` under planar dihedral isometries: applying
`dihedralComplexIsometry n g` to `P.locus` yields `(g • P).locus`. -/
theorem image_dihedralComplexIsometry_locus (g : DihedralGroup n) (P : InscribedPolygon n) :
    dihedralComplexIsometry n g '' P.locus = (g • P).locus := by
  rw [locus_def, locus_def, ← image_dihedralComplexIsometry_chordSet, Set.image_iUnion₂,
    Set.biUnion_image]

end Realization

/-! ### 3. Continuous Euclidean Rotational, Reflectional, and $p$-Circular Equivalences -/

section SymmetryEquivalences

variable {n : ℕ}

/-- **Continuous planar rotational equivalence**: two inscribed `n`-polygons `P₁` and `P₂` are
rotationally equivalent (`P₁.RotEquiv P₂`) iff there exists a real angle `θ : ℝ` whose planar
rotation `z ↦ exp(θ i) z` carries `P₁.locus` onto `P₂.locus`. -/
theorem rotEquiv_iff_exists_planar_rotation {P₁ P₂ : InscribedPolygon n} :
    P₁.RotEquiv P₂ ↔
      ∃ θ : ℝ, (fun z : ℂ ↦ Complex.exp (θ * Complex.I) * z) '' P₁.locus = P₂.locus := by
  have : NeZero n := P₁.neZero
  rw [rotEquiv_iff_exists_r]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨2 * Real.pi * ((-r).val : ℝ) / (n : ℝ), ?_⟩
    have hexp := (circleVertex_eq_exp_ofReal_mul_I n (-r)).symm
    have hfun : (fun z : ℂ ↦
        Complex.exp (↑(2 * Real.pi * ((-r).val : ℝ) / (n : ℝ)) * Complex.I) * z) =
        dihedralComplexIsometry n (.r r) := by ext z; rw [hexp, dihedralComplexIsometry_r_apply]
    rw [hfun, image_dihedralComplexIsometry_locus]
  · rintro ⟨θ, hθ⟩
    let u : ℂ := Complex.exp (θ * Complex.I)
    have hu_sph : u ∈ Metric.sphere (0 : ℂ) 1 :=
      mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
    have hone_mem : (1 : ℂ) ∈ P₁.locus := by
      have h1 : (1 : ℂ) ∈ circleVertexSet n := mem_circleVertexSet_iff.mpr ⟨0, circleVertex_zero n⟩
      exact (P₁.locus_inter_sphere ▸ h1).1
    have hu_mem : u ∈ P₂.locus := hθ ▸ ⟨1, hone_mem, mul_one u⟩
    have hu_vert : u ∈ circleVertexSet n := P₂.locus_inter_sphere ▸ ⟨hu_mem, hu_sph⟩
    obtain ⟨k, hk⟩ := mem_circleVertexSet_iff.mp hu_vert
    refine ⟨-k, locus_injective ?_⟩
    rw [← image_dihedralComplexIsometry_locus, ← hθ]
    have hfun : (dihedralComplexIsometry n (.r (-k)) : ℂ → ℂ) = fun z ↦ u * z := by
      ext z; rw [dihedralComplexIsometry_r_apply, neg_neg, hk]
    rw [hfun]

/-- Reflection index `s : ZMod n` lies in `P.symmetryAxes` iff the Euclidean axial reflection
`dihedralComplexIsometry n (.sr s)` maps `P.locus` onto itself. -/
theorem mem_symmetryAxes_iff_locus (P : InscribedPolygon n) (s : ZMod n) :
    s ∈ P.symmetryAxes ↔ dihedralComplexIsometry n (.sr s) '' P.locus = P.locus := by
  rw [mem_symmetryAxes_iff, ← locus_injective.eq_iff, ← image_dihedralComplexIsometry_locus]

/-- The set of unit complex numbers `u` (`‖u‖ = 1`) whose Euclidean reflection
`z ↦ u * starRingEnd ℂ z` preserves `P.locus` is the image of `P.symmetryAxes` under
`circleVertex n`. -/
theorem unit_reflection_locus_eq_image_symmetryAxes (P : InscribedPolygon n) :
    {u : ℂ | ‖u‖ = 1 ∧ (fun z : ℂ ↦ u * starRingEnd ℂ z) '' P.locus = P.locus} =
      circleVertex n '' P.symmetryAxes := by
  have : NeZero n := P.neZero
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hu_norm, hu_loc⟩
    have hone_mem : (1 : ℂ) ∈ P.locus := by
      have h1 : (1 : ℂ) ∈ circleVertexSet n := mem_circleVertexSet_iff.mpr ⟨0, circleVertex_zero n⟩
      exact (P.locus_inter_sphere ▸ h1).1
    have hu_mem : u ∈ P.locus := hu_loc ▸ ⟨1, hone_mem, by simp⟩
    have hu_vert : u ∈ circleVertexSet n :=
      P.locus_inter_sphere ▸ ⟨hu_mem, mem_sphere_zero_iff_norm.mpr hu_norm⟩
    obtain ⟨s, rfl⟩ := mem_circleVertexSet_iff.mp hu_vert
    refine ⟨s, (P.mem_symmetryAxes_iff_locus s).mpr ?_, rfl⟩
    have hfun : (dihedralComplexIsometry n (.sr s) : ℂ → ℂ) =
        fun z ↦ circleVertex n s * starRingEnd ℂ z :=
      funext (dihedralComplexIsometry_sr_apply n s)
    rwa [hfun]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨norm_circleVertex n s, ?_⟩
    have hfun : (fun z : ℂ ↦ circleVertex n s * starRingEnd ℂ z) =
        dihedralComplexIsometry n (.sr s) :=
      (funext (dihedralComplexIsometry_sr_apply n s)).symm
    rw [hfun]; exact (P.mem_symmetryAxes_iff_locus s).mp hs

/-- The number of planar Euclidean reflections `z ↦ u * starRingEnd ℂ z` (`‖u‖ = 1`) preserving
`P.locus` equals `P.numSymmetryAxes`. -/
theorem ncard_unit_reflection_locus_eq_numSymmetryAxes (P : InscribedPolygon n) :
    {u : ℂ | ‖u‖ = 1 ∧ (fun z : ℂ ↦ u * starRingEnd ℂ z) '' P.locus = P.locus}.ncard =
      P.numSymmetryAxes := by
  have : NeZero n := P.neZero
  rw [P.unit_reflection_locus_eq_image_symmetryAxes,
    Set.ncard_image_of_injective _ (circleVertex_injective n), P.numSymmetryAxes_def]

/-- **Continuous planar characterization of $p$-circularity**: an inscribed `p ^ 2`-polygon `P` is
$p$-circular iff it has `0` symmetry axes and its Euclidean locus `P.locus` is invariant under
counterclockwise rotation by $2\pi / p$. -/
theorem isPCircular_iff_locus {p : ℕ} (P : InscribedPolygon (p ^ 2)) :
    P.IsPCircular ↔
      P.numSymmetryAxes = 0 ∧
        (fun z : ℂ ↦ Complex.exp (2 * ↑Real.pi * Complex.I / (p : ℂ)) * z) '' P.locus =
          P.locus := by
  have : NeZero (p ^ 2) := P.neZero
  have hp2 : 2 ≤ p := by nlinarith [P.three_le]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvert : circleVertex (p ^ 2) (p : ZMod (p ^ 2)) =
      Complex.exp (2 * ↑Real.pi * Complex.I / (p : ℂ)) := by
    rw [circleVertex_def, ZMod.val_natCast_of_lt (by nlinarith : p < p ^ 2)]
    congr 1; push_cast; field_simp [hp0]
  rw [P.isPCircular_iff_neg]
  refine and_congr_right' ?_
  rw [← locus_injective.eq_iff, ← image_dihedralComplexIsometry_locus]
  have hfun : (dihedralComplexIsometry (p ^ 2) (.r (-p : ZMod (p ^ 2))) : ℂ → ℂ) =
      fun z ↦ Complex.exp (2 * ↑Real.pi * Complex.I / (p : ℂ)) * z := by
    ext z; rw [dihedralComplexIsometry_r_apply, neg_neg, hvert]
  rw [hfun]

end SymmetryEquivalences
end InscribedPolygon

end Papers.arxiv_2511_15834
