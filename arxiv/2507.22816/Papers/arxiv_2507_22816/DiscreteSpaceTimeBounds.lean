module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Arya, Justin Curry, "Kan
   Approximations of the Persistent Homology Transform", arXiv:2507.22816,
   https://arxiv.org/abs/2507.22816. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22816.GlobalAndReparamBounds

/-!
# Fully Discrete Space-Time Kan Extensions, `2ε_A + ε_T` Stability, and Disk Non-Vacuity

This module formalizes under standard Lean axioms the doubly discrete space-time category
`𝔸𝕋 = A × (X ∩ T)` (directions and sampled filtration heights), upper `ε_T`-parameter nets, the
pointwise left Kan extension from `𝔸𝕋` to `𝕊^{d-1}𝕏`, the global `2 * ε_A + ε_T` stability
theorem in both Euclidean height (`𝕀`) and angular (`Θ`) coordinates, and a concrete joint
intended-domain non-vacuity realization on the closed unit disk `𝔻²`, following Section 4.4 and
Appendix B.3 of Shreya Arya and Justin Curry, *Kan Approximations of the Persistent Homology
Transform* (`arXiv:2507.22816`).

## Main declarations

- `Papers.arxiv_2507_22816.DiscreteSpaceTime`, `discreteSpaceTimeIncl`,
  `discreteSpaceTimeLeftKan`, `discreteLeftKanSliceExt`,
  `discreteSpaceTimeLeftKanRestrictionIso`, `isCoherentCappedMap_discreteLeftKanSliceExt`:
  doubly discrete space-time category `𝔸𝕋`, full faithful inclusion `𝔸𝕋 ↪ Y × ↥X`, pointwise left
  Kan extension, and coherence.
- `Papers.arxiv_2507_22816.IsUpperParamNet`, `sSup_mem_of_isUpperParamNet`,
  `discreteLeftKanSliceExt_interleaving`: upper parameter `ε_T`-nets and `(2 * ε_A + ε_T)`
  interleaving.
- `Papers.arxiv_2507_22816.discreteLeftKanPHTUnitHeight`, `discreteLeftKanPHTAngular`,
  `phtUnitHeight_discreteLeftKan_interleaving`, `phtAngular_discreteLeftKan_interleaving`,
  `phtUnitHeight_discreteLeftKan_dist_le`, `phtAngular_discreteLeftKan_dist_le`: `2 * ε_A + ε_T`
  stability theorem for `phtUnitHeight` and `phtAngular`.
- `Papers.arxiv_2507_22816.cardinalSphereDirs`, `cardinalAngularGrid`, `cardinalHeightGrid`,
  `isDirNet_geodesic_cardinalSphereDirs`, `isDirNet_euclid_cardinalSphereDirs`,
  `isUpperParamNet_cardinalAngularGrid`, `isUpperParamNet_cardinalHeightGrid`,
  `unitClosedBall_two_joint_kan_stability_nonvacuity`: concrete joint non-vacuity on `𝔻²`.

## Source correspondence

- Section 4.4, Theorem 4.12 & Appendix B.3 (`\label{thm:stability_discrete_kan_ext}`, lines
  918–950 & 1135–1155):
  `DiscreteSpaceTime`, `discreteSpaceTimeIncl`, `discreteSpaceTimeLeftKan`, `IsUpperParamNet`,
  `phtUnitHeight_discreteLeftKan_dist_le`, `phtAngular_discreteLeftKan_dist_le`, and
  `unitClosedBall_two_joint_kan_stability_nonvacuity`.

## Formalization Notes

None.
-/

public section

open CategoryTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Section 1: Fully Discrete Space-Time Extension `𝔸𝕋` and `2ε_A + ε_T` Stability -/

/-- Fully discrete space-time category `𝔸𝕋 = ↥A × ↥(X ∩ T)` equipped with the induced
`CappedSpaceTime Y X` causal preorder. -/
@[ext]
structure DiscreteSpaceTime {Y : Type u} (A : Set Y) (X T : Set ℝ) where
  /-- Sampled direction in `↥A`. -/
  dir : ↥A
  /-- Sampled filtration parameter in `↥(X ∩ T)`. -/
  param : ↥(X ∩ T)

/-- Induced capped causal preorder on `DiscreteSpaceTime A X T`. -/
instance instPreorderDiscreteSpaceTime {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X T : Set ℝ) : Preorder (DiscreteSpaceTime A X T) where
  le p q := (p.param : ℝ) + dist p.dir.1 q.dir.1 ≤ (q.param : ℝ) ∨
    (BddAbove X ∧ (q.param : ℝ) = sSup X)
  le_refl p := Or.inl (by simp [dist_self])
  le_trans p q r hpq hqr := by
    rcases hqr with hqr | ⟨hbdd, hr⟩
    · rcases hpq with hpq | ⟨hbdd, hq⟩
      · exact Or.inl (by linarith [dist_triangle p.dir.1 q.dir.1 r.dir.1])
      · exact Or.inr ⟨hbdd,
          by linarith [le_csSup hbdd r.param.2.1, dist_nonneg (x := q.dir.1) (y := r.dir.1)]⟩
    · exact Or.inr ⟨hbdd, hr⟩

/-- Definitional unfolding of `≤` on `DiscreteSpaceTime`. -/
lemma DiscreteSpaceTime.le_def {Y : Type u} [PseudoMetricSpace Y] {A : Set Y} {X T : Set ℝ}
    {p q : DiscreteSpaceTime A X T} :
    p ≤ q ↔ (p.param : ℝ) + dist p.dir.1 q.dir.1 ≤ (q.param : ℝ) ∨
      (BddAbove X ∧ (q.param : ℝ) = sSup X) := by rfl

/-- Order characterization on `DiscreteSpaceTime` over a capped interval `X`. -/
lemma DiscreteSpaceTime.le_iff_of_isCappedInterval {Y : Type u} [PseudoMetricSpace Y] {A : Set Y}
    {X T : Set ℝ} (hX : IsCappedInterval X) {p q : DiscreteSpaceTime A X T} :
    p ≤ q ↔ (p.param : ℝ) + dist p.dir.1 q.dir.1 ≤ (q.param : ℝ) ∨ (q.param : ℝ) = sSup X := by
  rw [DiscreteSpaceTime.le_def]; simp [hX.bddAbove]

/-- Full and faithful inclusion `DiscreteSpaceTime A X T ⥤ CappedSpaceTime Y X` (`𝔸𝕋 ↪ 𝕊^{d-1}𝕏`).
-/
def discreteSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y) (X T : Set ℝ) :
    DiscreteSpaceTime A X T ⥤ CappedSpaceTime Y X :=
  { obj := fun p ↦ ⟨p.dir.1, ⟨p.param.1, p.param.2.1⟩⟩, map := fun h ↦ homOfLE h.le }

@[simp, grind =] lemma discreteSpaceTimeIncl_obj {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X T : Set ℝ) (p : DiscreteSpaceTime A X T) :
    (discreteSpaceTimeIncl A X T).obj p = ⟨p.dir.1, ⟨p.param.1, p.param.2.1⟩⟩ := by rfl

/-- `discreteSpaceTimeIncl A X T` is a full functor. -/
instance instFullDiscreteSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X T : Set ℝ) : (discreteSpaceTimeIncl A X T).Full :=
  ⟨fun f ↦ ⟨homOfLE f.le, Subsingleton.elim _ _⟩⟩

/-- `discreteSpaceTimeIncl A X T` is a faithful functor. -/
instance instFaithfulDiscreteSpaceTimeIncl {Y : Type u} [PseudoMetricSpace Y] (A : Set Y)
    (X T : Set ℝ) : (discreteSpaceTimeIncl A X T).Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩

/-- Pointwise left Kan extension from `DiscreteSpaceTime A X T` to `CappedSpaceTime Y X`. -/
def discreteSpaceTimeLeftKan {Y : Type} [PseudoMetricSpace Y] {E : Type*} [Category* E]
    [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y) (X T : Set ℝ)
    (G : DiscreteSpaceTime A X T ⥤ E) : CappedSpaceTime Y X ⥤ E :=
  (discreteSpaceTimeIncl A X T).pointwiseLeftKanExtension G

/-- Slice extension `Y → (↥X ⥤ E)` induced by `discreteSpaceTimeLeftKan A X T G`. -/
def discreteLeftKanSliceExt {Y : Type} [PseudoMetricSpace Y] {E : Type*} [Category* E]
    [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y) (X T : Set ℝ)
    (G : DiscreteSpaceTime A X T ⥤ E) (w : Y) : ↥X ⥤ E :=
  cappedSliceFunctor w ⋙ discreteSpaceTimeLeftKan A X T G

/-- Exact restriction isomorphism of `discreteSpaceTimeLeftKan` on `DiscreteSpaceTime A X T`. -/
def discreteSpaceTimeLeftKanRestrictionIso {Y : Type} [PseudoMetricSpace Y] {E : Type*}
    [Category* E] [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y) (X T : Set ℝ)
    (G : DiscreteSpaceTime A X T ⥤ E) :
    discreteSpaceTimeIncl A X T ⋙ discreteSpaceTimeLeftKan A X T G ≅ G :=
  pointwiseLeftKanRestrictionIso (discreteSpaceTimeIncl A X T) G

/-- Coherence of `discreteLeftKanSliceExt A X T G`. -/
theorem isCoherentCappedMap_discreteLeftKanSliceExt {Y : Type} [PseudoMetricSpace Y] {E : Type*}
    [Category* E] [Limits.HasColimitsOfSize.{0, 0} E] (A : Set Y) (X T : Set ℝ)
    (G : DiscreteSpaceTime A X T ⥤ E) : IsCoherentCappedMap (discreteLeftKanSliceExt A X T G) :=
  ⟨discreteSpaceTimeLeftKan A X T G, fun _ ↦ rfl⟩

/-- Upper parameter `ε_T`-net condition for `T ⊆ X`: `0 ≤ ε_T`, `T ⊆ X`, and every `y ∈ X` admits
some `t' ∈ T` in `[y, y + ε_T]`. -/
def IsUpperParamNet (T X : Set ℝ) (ε_T : ℝ) : Prop :=
  0 ≤ ε_T ∧ T ⊆ X ∧ ∀ y ∈ X, ∃ t' ∈ T, y ≤ t' ∧ t' ≤ y + ε_T

lemma isUpperParamNet_def (T X : Set ℝ) (ε_T : ℝ) :
    IsUpperParamNet T X ε_T = (0 ≤ ε_T ∧ T ⊆ X ∧ ∀ y ∈ X, ∃ t' ∈ T, y ≤ t' ∧ t' ≤ y + ε_T) := by
  rfl

@[simp, grind =] lemma isUpperParamNet_iff {T X : Set ℝ} {ε_T : ℝ} :
    IsUpperParamNet T X ε_T ↔ 0 ≤ ε_T ∧ T ⊆ X ∧ ∀ y ∈ X, ∃ t' ∈ T, y ≤ t' ∧ t' ≤ y + ε_T := by
  rfl

lemma IsUpperParamNet.nonneg {T X : Set ℝ} {ε_T : ℝ} (hT : IsUpperParamNet T X ε_T) : 0 ≤ ε_T :=
  (isUpperParamNet_iff.mp hT).1

/-- Every upper parameter net `T` of a capped interval `X` contains `sSup X`. -/
theorem sSup_mem_of_isUpperParamNet {T X : Set ℝ} {ε_T : ℝ} (hX : IsCappedInterval X)
    (hT : IsUpperParamNet T X ε_T) : sSup X ∈ T := by
  obtain ⟨_, hTX, hex⟩ := isUpperParamNet_iff.mp hT
  obtain ⟨t', ht'T, hle, _⟩ := hex (sSup X) hX.sSup_mem
  rwa [← le_antisymm (hX.le_sSup (hTX ht'T)) hle]

/-- Pointwise `(2 * ε_A + ε_T)` capped interleaving between `discreteLeftKanSliceExt` and
`cappedSliceFunctor w ⋙ G_full`. -/
def discreteLeftKanSliceExt_interleaving {Y : Type} [PseudoMetricSpace Y] {X : Set ℝ}
    (hX : IsCappedInterval X) (A : Set Y) (T : Set ℝ) {ε_A ε_T : ℝ} (hε_A : 0 ≤ ε_A)
    (hT : IsUpperParamNet T X ε_T) {𝓀 : Type u} [Field 𝓀]
    (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) {v : Y} (hv : v ∈ A) (w : Y)
    (hvw : dist v w ≤ ε_A) :
    CappedInterleaving hX
      (discreteLeftKanSliceExt A X T (discreteSpaceTimeIncl A X T ⋙ G_full) w)
      (cappedSliceFunctor w ⋙ G_full) (add_nonneg (mul_nonneg zero_le_two hε_A) hT.nonneg) := by
  classical
  obtain ⟨_, hTX, hT_net⟩ := isUpperParamNet_iff.mp hT
  let y_of : ↥X → ↥X := fun β ↦ (cappedShiftFunctor hX ε_A hε_A).obj β
  have hex : ∀ β : ↥X, ∃ t' ∈ T, ((y_of β : ↥X) : ℝ) ≤ t' ∧ t' ≤ ((y_of β : ↥X) : ℝ) + ε_T :=
    fun β ↦ hT_net ((y_of β : ↥X) : ℝ) (y_of β).2
  let t_choice : ↥X → ℝ := fun β ↦ (hex β).choose
  have ht_memT : ∀ β : ↥X, t_choice β ∈ T := fun β ↦ (hex β).choose_spec.1
  have ht_ge : ∀ β : ↥X, ((y_of β : ↥X) : ℝ) ≤ t_choice β := fun β ↦ (hex β).choose_spec.2.1
  have ht_le : ∀ β : ↥X, t_choice β ≤ ((y_of β : ↥X) : ℝ) + ε_T := fun β ↦ (hex β).choose_spec.2.2
  let q_choice : ↥X → DiscreteSpaceTime A X T := fun β ↦
    ⟨⟨v, hv⟩, ⟨t_choice β, ⟨hTX (ht_memT β), ht_memT β⟩⟩⟩
  refine pointwiseLeftKanSlice_interleaving hX (discreteSpaceTimeIncl A X T) G_full w
    (add_nonneg (mul_nonneg zero_le_two hε_A) hT.nonneg) q_choice ?_ ?_ ?_ ?_
  · intro β; rw [cappedSliceFunctor_obj, discreteSpaceTimeIncl_obj]
    exact (cappedSpaceTime_le_shift_of_dist_le hX hε_A ((dist_comm w v).trans_le hvw) β).trans
      (Or.inl (by change ((y_of β : ↥X) : ℝ) + dist v v ≤ t_choice β; simpa using ht_ge β))
  · intro β; rw [discreteSpaceTimeIncl_obj, cappedSliceFunctor_obj,
      CappedSpaceTime.le_iff_of_isCappedInterval hX, cappedShiftFunctor_obj_coe]
    rcases le_total ((β : ℝ) + (2 * ε_A + ε_T)) (sSup X) with hcap | hcap
    · rw [min_eq_left hcap]
      have hy_le : ((y_of β : ↥X) : ℝ) ≤ (β : ℝ) + ε_A := by
        dsimp only [y_of]; rw [cappedShiftFunctor_obj_coe]; exact min_le_left _ _
      change t_choice β + dist v w ≤ (β : ℝ) + (2 * ε_A + ε_T) ∨ _
      exact Or.inl (by linarith [ht_le β])
    · exact Or.inr (min_eq_right hcap)
  · intro β₁ β₂
    exact (le_total (t_choice β₁) (t_choice β₂)).imp
      (fun h ↦ Or.inl (by change t_choice β₁ + dist v v ≤ t_choice β₂; simpa using h))
      (fun h ↦ Or.inl (by change t_choice β₂ + dist v v ≤ t_choice β₁; simpa using h))
  · intro β q φ; rw [DiscreteSpaceTime.le_iff_of_isCappedInterval hX]
    rcases lt_or_ge ((β : ℝ) + ε_A) (sSup X) with hlt | hge
    · have hy_eq : ((y_of β : ↥X) : ℝ) = (β : ℝ) + ε_A := min_eq_left hlt.le
      have hβ_lt : (β : ℝ) < sSup X := by linarith
      have hφ' : (discreteSpaceTimeIncl A X T).obj q ≤ ⟨w, β⟩ := by
        simpa only [cappedSliceFunctor_obj] using φ.le
      have hq_le : (q.param : ℝ) + dist q.dir.1 w ≤ (β : ℝ) :=
        ((CappedSpaceTime.le_iff_of_isCappedInterval hX).mp hφ').elim id (False.elim ∘ hβ_lt.ne)
      change (q.param : ℝ) + dist q.dir.1 v ≤ t_choice β ∨ _
      exact Or.inl (by linarith [ht_ge β, dist_triangle q.dir.1 w v, dist_comm w v])
    · have hy_eq : ((y_of β : ↥X) : ℝ) = sSup X := min_eq_right hge
      exact Or.inr (le_antisymm (hX.le_sSup (hTX (ht_memT β))) (hy_eq ▸ ht_ge β))

section DiscretePHTStability
variable (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
  (n : ℕ) (A : Set (SphereDir d)) (T : Set ℝ)

/-- Fully discrete left Kan extension of `phtUnitHeight` from `A × (unitHeightInterval ∩ T)`. -/
def discreteLeftKanPHTUnitHeight (w : SphereDir d) :
    IntervalPersistenceModule unitHeightInterval 𝓀 :=
  discreteLeftKanSliceExt A unitHeightInterval T
    (discreteSpaceTimeIncl A unitHeightInterval T ⋙ phtEuclidSpaceTimeFunctor 𝓀 hM n) w

/-- Fully discrete left Kan extension of `phtAngular` from `A × (angularInterval ∩ T)`. -/
def discreteLeftKanPHTAngular (w : SphereDir d) :
    IntervalPersistenceModule angularInterval 𝓀 :=
  discreteLeftKanSliceExt (geodesicSpherePreimage A) angularInterval T
    (discreteSpaceTimeIncl (geodesicSpherePreimage A) angularInterval T ⋙
      phtGeodesicSpaceTimeFunctor 𝓀 hM n) ⟨w⟩

/-- Pointwise `(2 * ε_A + ε_T)` capped interleaving on `𝕀` for `discreteLeftKanPHTUnitHeight`. -/
def phtUnitHeight_discreteLeftKan_interleaving {ε_A ε_T : ℝ} (hε_A : 0 ≤ ε_A)
    (hT : IsUpperParamNet T unitHeightInterval ε_T) (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) (hvw : euclidSphereDist v w ≤ ε_A) :
    CappedInterleaving isCappedInterval_unitHeightInterval
      (phtUnitHeight 𝓀 M n w) (discreteLeftKanPHTUnitHeight 𝓀 hM n A T w)
      (add_nonneg (mul_nonneg zero_le_two hε_A) hT.nonneg) :=
  (discreteLeftKanSliceExt_interleaving isCappedInterval_unitHeightInterval A T hε_A hT
    (phtEuclidSpaceTimeFunctor 𝓀 hM n) hv w hvw).symm

/-- Pointwise `(2 * ε_A + ε_T)` capped interleaving on `Θ` for `discreteLeftKanPHTAngular`. -/
def phtAngular_discreteLeftKan_interleaving {ε_A ε_T : ℝ} (hε_A : 0 ≤ ε_A)
    (hT : IsUpperParamNet T angularInterval ε_T) (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) (hvw : geodesicSphereDist v w ≤ ε_A) :
    CappedInterleaving isCappedInterval_angularInterval
      (phtAngular 𝓀 M n w) (discreteLeftKanPHTAngular 𝓀 hM n A T w)
      (add_nonneg (mul_nonneg zero_le_two hε_A) hT.nonneg) :=
  (discreteLeftKanSliceExt_interleaving isCappedInterval_angularInterval
    (geodesicSpherePreimage A) T hε_A hT (phtGeodesicSpaceTimeFunctor 𝓀 hM n)
    (v := ⟨v⟩) hv ⟨w⟩ hvw).symm

/-- Stability of the fully discrete Kan extension in Euclidean coordinates (`X = 𝕀 = [-1, 1]`):
error bounded by `2 * ε_A + ε_T`. -/
theorem phtUnitHeight_discreteLeftKan_dist_le {ε_A ε_T : ℝ} (hA : IsDirNet A ε_A)
    (hT : IsUpperParamNet T unitHeightInterval ε_T) :
    phtInterleavingDist isCappedInterval_unitHeightInterval
        (phtUnitHeight 𝓀 M n) (discreteLeftKanPHTUnitHeight 𝓀 hM n A T) ≤
      ENNReal.ofReal (2 * ε_A + ε_T) := by
  rw [phtInterleavingDist_def]; refine iSup_le fun w ↦ ?_
  obtain ⟨hε_A, hA_net⟩ := isDirNet_iff.mp hA; obtain ⟨v, hv, hvw⟩ := hA_net w
  exact cappedInterleavingDist_le_of_interleaving
    (phtUnitHeight_discreteLeftKan_interleaving 𝓀 hM n A T hε_A hT v hv w hvw)

/-- Stability of the fully discrete Kan extension in angular coordinates (`X = Θ = [-π, 0]`):
error bounded by `2 * ε_A + ε_T`. -/
theorem phtAngular_discreteLeftKan_dist_le {ε_A ε_T : ℝ}
    (hA : IsDirNet (geodesicSpherePreimage A) ε_A)
    (hT : IsUpperParamNet T angularInterval ε_T) :
    phtInterleavingDist isCappedInterval_angularInterval
        (phtAngular 𝓀 M n) (discreteLeftKanPHTAngular 𝓀 hM n A T) ≤
      ENNReal.ofReal (2 * ε_A + ε_T) := by
  rw [phtInterleavingDist_def]; refine iSup_le fun w ↦ ?_
  obtain ⟨hε_A, hA_net⟩ := isDirNet_iff.mp hA; obtain ⟨v_g, hv_g, hvw⟩ := hA_net ⟨w⟩
  rw [dist_geodesicSphere] at hvw
  exact cappedInterleavingDist_le_of_interleaving
    (phtAngular_discreteLeftKan_interleaving 𝓀 hM n A T hε_A hT v_g.toSphereDir hv_g w hvw)
end DiscretePHTStability

/-! ### Section 2: Concrete Joint Intended-Domain Non-Vacuity on `unitClosedBall 2` -/

/-- Four-direction cardinal sample `{(1, 0), (0, 1), (-1, 0), (0, -1)} ⊆ 𝕊¹`. -/
def cardinalSphereDirs : Set (SphereDir 2) :=
  {stdSphereDirX, stdSphereDirY, westSphereDir, southSphereDir}

/-- Three-point angular parameter grid `{-π, -π / 2, 0} ⊆ Θ = [-π, 0]`. -/
def cardinalAngularGrid : Set ℝ := {-Real.pi, -Real.pi / 2, 0}

/-- Three-point Euclidean height grid `{-1, 0, 1} ⊆ 𝕀 = [-1, 1]`. -/
def cardinalHeightGrid : Set ℝ := {-1, 0, 1}

/-- Finiteness of `cardinalSphereDirs`. -/
theorem finite_cardinalSphereDirs : cardinalSphereDirs.Finite := by simp [cardinalSphereDirs]

/-- Finiteness of `cardinalAngularGrid`. -/
theorem finite_cardinalAngularGrid : cardinalAngularGrid.Finite := by simp [cardinalAngularGrid]

/-- Finiteness of `cardinalHeightGrid`. -/
theorem finite_cardinalHeightGrid : cardinalHeightGrid.Finite := by simp [cardinalHeightGrid]

private lemma sqrt_two_div_two_le_abs_of_sq {z : ℝ} (hz : 1 / 2 ≤ z ^ 2) :
    Real.sqrt 2 / 2 ≤ |z| := by
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ |z| ^ 2 := by
    rw [sq_abs]; nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  nlinarith [abs_nonneg z, (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2)]

private lemma exists_cardinal_inner_ge_sqrt_two_div_two (w : SphereDir 2) :
    ∃ v ∈ cardinalSphereDirs,
      Real.sqrt 2 / 2 ≤ @inner ℝ (Euclid 2) _ (v : Euclid 2) (w : Euclid 2) := by
  have hx_in : @inner ℝ (Euclid 2) _ (stdSphereDirX : Euclid 2) (w : Euclid 2) =
      WithLp.ofLp (w : Euclid 2) 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hy_in : @inner ℝ (Euclid 2) _ (stdSphereDirY : Euclid 2) (w : Euclid 2) =
      WithLp.ofLp (w : Euclid 2) 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  let x : ℝ := WithLp.ofLp (w : Euclid 2) 0; let y : ℝ := WithLp.ofLp (w : Euclid 2) 1
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have hn : ‖(w : Euclid 2)‖ ^ 2 = 1 := by rw [norm_sphereDir, one_pow]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
      sq_abs] at hn
  rcases le_total (x ^ 2) (y ^ 2) with hxy | hyx
  · have habs := sqrt_two_div_two_le_abs_of_sq (z := y) (by linarith)
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨stdSphereDirY, by simp [cardinalSphereDirs], by linarith [abs_of_nonneg hy0]⟩
    · refine ⟨southSphereDir, by simp [cardinalSphereDirs], ?_⟩
      rw [southSphereDir_coe, inner_neg_left, hy_in]; linarith [abs_of_nonpos hy0]
  · have habs := sqrt_two_div_two_le_abs_of_sq (z := x) (by linarith)
    rcases le_total 0 x with hx0 | hx0
    · exact ⟨stdSphereDirX, by simp [cardinalSphereDirs], by linarith [abs_of_nonneg hx0]⟩
    · refine ⟨westSphereDir, by simp [cardinalSphereDirs], ?_⟩
      rw [westSphereDir_coe, inner_neg_left, hx_in]; linarith [abs_of_nonpos hx0]

/-- `cardinalSphereDirs` forms a geodesic `(π / 4)`-net of `GeodesicSphere 2`. -/
theorem isDirNet_geodesic_cardinalSphereDirs :
    IsDirNet (geodesicSpherePreimage cardinalSphereDirs) (Real.pi / 4) := by
  rw [isDirNet_iff]
  refine ⟨by positivity, fun w ↦ ?_⟩
  obtain ⟨v, hv, hinner⟩ := exists_cardinal_inner_ge_sqrt_two_div_two w.toSphereDir
  refine ⟨⟨v⟩, hv, ?_⟩; rw [dist_geodesicSphere, geodesicSphereDist_def,
    Real.arccos_eq_pi_div_two_sub_arcsin]; linarith [Real.pi_div_four_le_arcsin.mpr hinner]

/-- `cardinalSphereDirs` forms a Euclidean `√(2 - √2)`-net (and `1`-net) of `SphereDir 2`. -/
theorem isDirNet_euclid_cardinalSphereDirs :
    IsDirNet cardinalSphereDirs (Real.sqrt (2 - Real.sqrt 2)) ∧ IsDirNet cardinalSphereDirs 1 := by
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hchord_le_one : Real.sqrt (2 - Real.sqrt 2) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hnet_exact : IsDirNet cardinalSphereDirs (Real.sqrt (2 - Real.sqrt 2)) := by
    rw [isDirNet_iff]
    refine ⟨Real.sqrt_nonneg _, fun w ↦ ?_⟩
    obtain ⟨v, hv, hinner⟩ := exists_cardinal_inner_ge_sqrt_two_div_two w
    refine ⟨v, hv, Real.le_sqrt_of_sq_le ?_⟩
    rw [← euclidSphereDist_def, euclidSphereDist_sq_eq]; linarith
  exact ⟨hnet_exact, isDirNet_iff.mpr ⟨zero_le_one, fun w ↦
    let ⟨v, hv, hd⟩ := (isDirNet_iff.mp hnet_exact).2 w; ⟨v, hv, hd.trans hchord_le_one⟩⟩⟩

/-- `cardinalAngularGrid` is an upper `(π / 2)`-net of `angularInterval = [-π, 0]`. -/
theorem isUpperParamNet_cardinalAngularGrid :
    IsUpperParamNet cardinalAngularGrid angularInterval (Real.pi / 2) := by
  refine ⟨by positivity, ?_, fun y hy ↦ ?_⟩
  · rintro x (rfl | rfl | rfl) <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · exact (le_total y (-Real.pi / 2)).elim
      (fun h ↦ ⟨-Real.pi / 2, by simp [cardinalAngularGrid], h, by linarith [hy.1]⟩)
      (fun h ↦ ⟨0, by simp [cardinalAngularGrid], hy.2, by linarith⟩)

/-- `cardinalHeightGrid` is an upper `1`-net of `unitHeightInterval = [-1, 1]`. -/
theorem isUpperParamNet_cardinalHeightGrid :
    IsUpperParamNet cardinalHeightGrid unitHeightInterval 1 := by
  refine ⟨zero_le_one, ?_, fun y hy ↦ ?_⟩
  · rintro x (rfl | rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩
  · exact (le_total y 0).elim
      (fun h ↦ ⟨0, by simp [cardinalHeightGrid], h, by linarith [hy.1]⟩)
      (fun h ↦ ⟨1, by simp [cardinalHeightGrid], hy.2, by linarith⟩)

/-- Concrete joint intended-domain non-vacuity theorem on `M = unitClosedBall 2`: simultaneously
instantiates semialgebraic constructibility, unit-ball containment, finite direction and parameter
nets, global Hausdorff stability, acute-regime reparameterized angular stability across all of
`𝕊¹`, and fully discrete space-time `2ε_A + ε_T` stability in every homological degree `n`. -/
theorem unitClosedBall_two_joint_kan_stability_nonvacuity (𝓀 : Type u) [Field 𝓀] (n : ℕ) :
    let M : Set (Euclid 2) := unitClosedBall 2; let hM : M ⊆ unitClosedBall 2 := Set.Subset.rfl
    IsConstructible Real.semialgebraicOMinimalStructure M ∧
    cardinalSphereDirs.Finite ∧ cardinalAngularGrid.Finite ∧ cardinalHeightGrid.Finite ∧
    IsDirNet (geodesicSpherePreimage cardinalSphereDirs) (Real.pi / 4) ∧
    IsDirNet cardinalSphereDirs 1 ∧
    IsUpperParamNet cardinalAngularGrid angularInterval (Real.pi / 2) ∧
    IsUpperParamNet cardinalHeightGrid unitHeightInterval 1 ∧
    phtInterleavingDist isCappedInterval_angularInterval (phtAngular 𝓀 M n)
      (leftKanPHTAngular 𝓀 hM n cardinalSphereDirs) ≤ ENNReal.ofReal (Real.pi / 2) ∧
    phtInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n)
      (leftKanPHTUnitHeight 𝓀 hM n cardinalSphereDirs) ≤
      ENNReal.ofReal (2 * Real.sqrt (2 - Real.sqrt 2)) ∧
    (∀ w : SphereDir 2, ∃ v ∈ cardinalSphereDirs, geodesicSphereDist v w ≤ Real.pi / 2 ∧
      cappedInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n w)
        (negArccosFunctor ⋙ leftKanPHTAngular 𝓀 hM n cardinalSphereDirs w) ≤
        ENNReal.ofReal (Real.sqrt 2)) ∧
    phtInterleavingDist isCappedInterval_angularInterval (phtAngular 𝓀 M n)
      (discreteLeftKanPHTAngular 𝓀 hM n cardinalSphereDirs cardinalAngularGrid) ≤
      ENNReal.ofReal Real.pi ∧
    phtInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n)
      (discreteLeftKanPHTUnitHeight 𝓀 hM n cardinalSphereDirs cardinalHeightGrid) ≤
      ENNReal.ofReal 3 := by
  intro M hM
  refine ⟨isConstructible_unitClosedBall Real.semialgebraicOMinimalStructure 2,
    finite_cardinalSphereDirs, finite_cardinalAngularGrid, finite_cardinalHeightGrid,
    isDirNet_geodesic_cardinalSphereDirs, isDirNet_euclid_cardinalSphereDirs.2,
    isUpperParamNet_cardinalAngularGrid, isUpperParamNet_cardinalHeightGrid, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (phtAngular_kan_le_of_isDirNet 𝓀 hM n cardinalSphereDirs
      isDirNet_geodesic_cardinalSphereDirs).1
    rwa [show 2 * (Real.pi / 4) = Real.pi / 2 by ring] at h
  · exact (phtUnitHeight_kan_le_of_isDirNet 𝓀 hM n cardinalSphereDirs
      isDirNet_euclid_cardinalSphereDirs.1).1
  · intro w
    obtain ⟨v_g, hv_g, hdist⟩ := (isDirNet_iff.mp isDirNet_geodesic_cardinalSphereDirs).2 ⟨w⟩
    rw [dist_geodesicSphere] at hdist
    have hacute : geodesicSphereDist v_g.toSphereDir w ≤ Real.pi / 2 :=
      hdist.trans (by linarith [Real.pi_pos])
    refine ⟨v_g.toSphereDir, hv_g, hacute, ?_⟩
    have hrep := (cappedInterleavingDist_reparamAngular_kan_le 𝓀 hM n cardinalSphereDirs
      v_g.toSphereDir hv_g w hacute).2.2.2
    have hsin_le : 2 * Real.sin (geodesicSphereDist v_g.toSphereDir w) ≤ Real.sqrt 2 := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, geodesicSphereDist_nonneg v_g.toSphereDir w])
        (by linarith [Real.pi_pos]) hdist
      rw [Real.sin_pi_div_four] at hmono; linarith
    exact hrep.trans (ENNReal.ofReal_le_ofReal hsin_le)
  · have h := phtAngular_discreteLeftKan_dist_le 𝓀 hM n cardinalSphereDirs cardinalAngularGrid
      isDirNet_geodesic_cardinalSphereDirs isUpperParamNet_cardinalAngularGrid
    rwa [show 2 * (Real.pi / 4) + Real.pi / 2 = Real.pi by ring] at h
  · have h := phtUnitHeight_discreteLeftKan_dist_le 𝓀 hM n cardinalSphereDirs cardinalHeightGrid
      isDirNet_euclid_cardinalSphereDirs.2 isUpperParamNet_cardinalHeightGrid
    rwa [show (2 : ℝ) * 1 + 1 = 3 by norm_num] at h

end

end Papers.arxiv_2507_22816
