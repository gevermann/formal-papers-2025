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

public import Papers.arxiv_2507_22816.SpaceTimeKan

/-!
# Direction-Wise Interleaving Bounds for Kan Extensions of the PHT

This module formalizes under standard Lean axioms the direction-wise `2 * d(v, w)` interleaving
error bounds comparing the true Persistent Homology Transform (PHT) slice at any target direction
`w` with its pointwise left, center, and right Kan extensions from a sample subset `A`, in both
Euclidean height (`𝕀 = [-1, 1]`, metric `d_2`) and angular (`Θ = [-π, 0]`, metric `d_g`)
coordinates, following Section 4.1 of Shreya Arya and Justin Curry, *Kan Approximations of the
Persistent Homology Transform* (`arXiv:2507.22816`).

## Main declarations

- `Papers.arxiv_2507_22816.leftKanFactorMap`, `preorderLeftKanSlice_laws`,
  `pointwiseLeftKanSlice_interleaving`, `cappedSpaceTime_le_shift_of_dist_le`: reusable preorder
  left Kan slice interleaving infrastructure.
- `Papers.arxiv_2507_22816.leftKanSliceExt_interleaving`,
  `Papers.arxiv_2507_22816.rightKanSliceExt_interleaving`,
  `Papers.arxiv_2507_22816.centerKanSliceExt_interleaving`,
  `Papers.arxiv_2507_22816.cappedInterleavingDist_kanSliceExt_le`: general `2 * dist v.1 w`
  capped interleavings and distance bounds for all three Kan slice extensions.
- `Papers.arxiv_2507_22816.phtUnitHeight_leftKan_interleaving`,
  `Papers.arxiv_2507_22816.phtUnitHeight_centerKan_interleaving`,
  `Papers.arxiv_2507_22816.phtUnitHeight_rightKan_interleaving`,
  `Papers.arxiv_2507_22816.cappedInterleavingDist_phtUnitHeight_kan_le`: direction-wise
  `2 * d_2(v, w)` stability bounds on `𝕀`.
- `Papers.arxiv_2507_22816.phtAngular_leftKan_interleaving`,
  `Papers.arxiv_2507_22816.phtAngular_centerKan_interleaving`,
  `Papers.arxiv_2507_22816.phtAngular_rightKan_interleaving`,
  `Papers.arxiv_2507_22816.cappedInterleavingDist_phtAngular_kan_le`: direction-wise
  `2 * d_g(v, w)` stability bounds on `Θ`.

## Source correspondence

- Section 4.1 (`\label{lem: interleaving Kan}`, lines
  790–828): `leftKanSliceExt_interleaving`, `rightKanSliceExt_interleaving`,
  `centerKanSliceExt_interleaving`, `cappedInterleavingDist_phtUnitHeight_kan_le`, and
  `cappedInterleavingDist_phtAngular_kan_le`.

## Formalization Notes

None.
-/

public section

open CategoryTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2507_22816

noncomputable section

universe u

/-! ### Reusable Preorder Left Kan Interleaving Infrastructure -/

section GeneralPreorderLeftKanInterleaving
variable {C D X₀ : Type} [Preorder C] [Preorder D] [Preorder X₀]

/-- Factorization morphism `G_full(p_src) ⟶ (Lan_L (L ⋙ G_full))(p_tgt)` through a sample object
`c : C` satisfying `p_src ≤ L(c) ≤ p_tgt`. -/
def leftKanFactorMap (L : C ⥤ D) {𝓀 : Type u} [Field 𝓀] (G_full : D ⥤ ModuleCat.{u} 𝓀)
    (p_src p_tgt : D) (c : C) (h₁ : p_src ≤ L.obj c) (h₂ : L.obj c ≤ p_tgt) :
    G_full.obj p_src ⟶ (L.pointwiseLeftKanExtension (L ⋙ G_full)).obj p_tgt :=
  G_full.map (homOfLE h₁) ≫ (L.pointwiseLeftKanExtensionUnit (L ⋙ G_full)).app c ≫
    (L.pointwiseLeftKanExtension (L ⋙ G_full)).map (homOfLE h₂)

private lemma leftKanFactorMap_eq_of_le (L : C ⥤ D) {𝓀 : Type u} [Field 𝓀]
    (G_full : D ⥤ ModuleCat.{u} 𝓀) (p_src p_tgt : D) {c₁ c₂ : C} (hc : c₁ ≤ c₂)
    (h₁₁ : p_src ≤ L.obj c₁) (h₁₂ : L.obj c₁ ≤ p_tgt)
    (h₂₁ : p_src ≤ L.obj c₂) (h₂₂ : L.obj c₂ ≤ p_tgt) :
    leftKanFactorMap L G_full p_src p_tgt c₁ h₁₁ h₁₂ =
      leftKanFactorMap L G_full p_src p_tgt c₂ h₂₁ h₂₂ := by
  let G := L ⋙ G_full; let Lan := L.pointwiseLeftKanExtension G
  let η := L.pointwiseLeftKanExtensionUnit G; dsimp only [leftKanFactorMap]
  have h_right : Lan.map (homOfLE h₁₂) = (L ⋙ Lan).map (homOfLE hc) ≫ Lan.map (homOfLE h₂₂) := by
    change Lan.map _ = Lan.map (L.map (homOfLE hc)) ≫ Lan.map _
    rw [← Lan.map_comp]; exact congrArg Lan.map (Subsingleton.elim _ _)
  have h_left : G_full.map (homOfLE h₁₁) ≫ G.map (homOfLE hc) = G_full.map (homOfLE h₂₁) := by
    change G_full.map _ ≫ G_full.map (L.map (homOfLE hc)) = G_full.map _
    rw [← G_full.map_comp]; exact congrArg G_full.map (Subsingleton.elim _ _)
  rw [h_right, ← Category.assoc (η.app c₁), ← η.naturality (homOfLE hc)]
  simp only [← Category.assoc]; rw [h_left]

private lemma leftKanFactorMap_eq_of_comparable (L : C ⥤ D) {𝓀 : Type u} [Field 𝓀]
    (G_full : D ⥤ ModuleCat.{u} 𝓀) (p_src p_tgt : D) {c₁ c₂ : C} (hc : c₁ ≤ c₂ ∨ c₂ ≤ c₁)
    (h₁₁ : p_src ≤ L.obj c₁) (h₁₂ : L.obj c₁ ≤ p_tgt)
    (h₂₁ : p_src ≤ L.obj c₂) (h₂₂ : L.obj c₂ ≤ p_tgt) :
    leftKanFactorMap L G_full p_src p_tgt c₁ h₁₁ h₁₂ =
      leftKanFactorMap L G_full p_src p_tgt c₂ h₂₁ h₂₂ :=
  hc.elim (fun h ↦ leftKanFactorMap_eq_of_le L G_full p_src p_tgt h h₁₁ h₁₂ h₂₁ h₂₂)
    fun h ↦ (leftKanFactorMap_eq_of_le L G_full p_src p_tgt h h₂₁ h₂₂ h₁₁ h₁₂).symm

/-- Naturality and triangle laws for an interleaving between a slice `S ⋙ Lan` of a pointwise
left Kan extension and `S ⋙ G_full` induced by a shift `sh : X₀ → X₀` and comparable choice
map `c_of : X₀ → C`. -/
lemma preorderLeftKanSlice_laws (L : C ⥤ D) (S : X₀ ⥤ D) {𝓀 : Type u} [Field 𝓀]
    (G_full : D ⥤ ModuleCat.{u} 𝓀) (sh : X₀ → X₀) (sh_mono : Monotone sh) (le_sh : ∀ x, x ≤ sh x)
    (c_of : X₀ → C) (h_src : ∀ x, S.obj x ≤ L.obj (c_of x))
    (h_tgt : ∀ x, L.obj (c_of x) ≤ S.obj (sh x))
    (h_comp : ∀ x₁ x₂, c_of x₁ ≤ c_of x₂ ∨ c_of x₂ ≤ c_of x₁)
    (h_past : ∀ (x : X₀) (q : C), (L.obj q ⟶ S.obj x) → q ≤ c_of x) :
    let G := L ⋙ G_full; let Lan := L.pointwiseLeftKanExtension G
    let τ : Lan ⟶ G_full := Lan.descOfIsLeftKanExtension
      (L.pointwiseLeftKanExtensionUnit G) G_full (𝟙 G)
    let φ_fn : ∀ x : X₀, (S ⋙ Lan).obj x ⟶ (S ⋙ G_full).obj (sh x) := fun x ↦
      τ.app (S.obj x) ≫ (S ⋙ G_full).map (homOfLE (le_sh x))
    let ψ_fn : ∀ x : X₀, (S ⋙ G_full).obj x ⟶ (S ⋙ Lan).obj (sh x) := fun x ↦
      leftKanFactorMap L G_full (S.obj x) (S.obj (sh x)) (c_of x) (h_src x) (h_tgt x)
    (∀ {x₁ x₂ : X₀} (h : x₁ ≤ x₂), (S ⋙ Lan).map (homOfLE h) ≫ φ_fn x₂ =
      φ_fn x₁ ≫ (S ⋙ G_full).map (homOfLE (sh_mono h))) ∧
    (∀ {x₁ x₂ : X₀} (h : x₁ ≤ x₂), (S ⋙ G_full).map (homOfLE h) ≫ ψ_fn x₂ =
      ψ_fn x₁ ≫ (S ⋙ Lan).map (homOfLE (sh_mono h))) ∧
    (∀ x : X₀, φ_fn x ≫ ψ_fn (sh x) =
      (S ⋙ Lan).map (homOfLE ((le_sh x).trans (le_sh (sh x))))) ∧
    (∀ x : X₀, ψ_fn x ≫ φ_fn (sh x) =
      (S ⋙ G_full).map (homOfLE ((le_sh x).trans (le_sh (sh x))))) := by
  intro G Lan τ φ_fn ψ_fn; let η := L.pointwiseLeftKanExtensionUnit G
  have hτ_comp : ∀ {c : C} {Z : ModuleCat.{u} 𝓀} (g : G_full.obj (L.obj c) ⟶ Z),
      η.app c ≫ τ.app (L.obj c) ≫ g = g := fun {c} {Z} g ↦ by
    change (η.app c ≫ τ.app (L.obj c)) ≫ g = g
    have h1 := (Functor.descOfIsLeftKanExtension_fac_app Lan η G_full (𝟙 G) c).trans
      (NatTrans.id_app G c)
    change η.app c ≫ τ.app (L.obj c) = 𝟙 (G.obj c) at h1; rw [h1]; exact Category.id_comp g
  have hψ_nat : ∀ {x₁ x₂ : X₀} (h : x₁ ≤ x₂), (S ⋙ G_full).map (homOfLE h) ≫ ψ_fn x₂ =
      ψ_fn x₁ ≫ (S ⋙ Lan).map (homOfLE (sh_mono h)) := fun {x₁ x₂} h ↦ by
    have hLHS : (S ⋙ G_full).map (homOfLE h) ≫ ψ_fn x₂ = leftKanFactorMap L G_full (S.obj x₁)
        (S.obj (sh x₂)) (c_of x₂) ((S.map (homOfLE h)).le.trans (h_src x₂)) (h_tgt x₂) := by
      dsimp only [ψ_fn, leftKanFactorMap]
      change G_full.map (S.map (homOfLE h)) ≫ G_full.map _ ≫ _ = _
      rw [← Category.assoc, ← G_full.map_comp]
      exact congrArg (G_full.map · ≫ _) (Subsingleton.elim _ _)
    have hRHS : ψ_fn x₁ ≫ (S ⋙ Lan).map (homOfLE (sh_mono h)) = leftKanFactorMap L G_full (S.obj x₁)
        (S.obj (sh x₂)) (c_of x₁) (h_src x₁) ((h_tgt x₁).trans (S.map (homOfLE (sh_mono h))).le) :=
      by dsimp only [ψ_fn, leftKanFactorMap]; change (_ ≫ _ ≫ Lan.map _) ≫ Lan.map (S.map _) = _
         rw [Category.assoc, Category.assoc, ← Lan.map_comp]
         exact congrArg (_ ≫ _ ≫ Lan.map ·) (Subsingleton.elim _ _)
    rw [hLHS, hRHS]; exact leftKanFactorMap_eq_of_comparable L G_full _ _ (h_comp x₂ x₁) _ _ _ _
  have h_one : ∀ x : X₀, τ.app (S.obj x) ≫ ψ_fn x = (S ⋙ Lan).map (homOfLE (le_sh x)) := fun x ↦ by
    apply (L.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension G (S.obj x)).hom_ext'
    intro q φ; have hqc : q ≤ c_of x := h_past x q φ
    change η.app q ≫ Lan.map φ ≫ τ.app (S.obj x) ≫ ψ_fn x =
      η.app q ≫ Lan.map φ ≫ Lan.map (S.map (homOfLE (le_sh x)))
    dsimp only [ψ_fn, leftKanFactorMap]
    rw [← Category.assoc (Lan.map φ), τ.naturality φ, Category.assoc (τ.app _), hτ_comp]
    have hφ' : G_full.map φ ≫ G_full.map (homOfLE (h_src x)) = G.map (homOfLE hqc) := by
      change G_full.map φ ≫ G_full.map _ = G_full.map (L.map (homOfLE hqc))
      rw [← G_full.map_comp]; exact congrArg G_full.map (Subsingleton.elim _ _)
    rw [← Category.assoc (G_full.map φ), hφ', ← Category.assoc (G.map (homOfLE hqc)),
      η.naturality (homOfLE hqc), Category.assoc]
    congr 1; change Lan.map (L.map (homOfLE hqc)) ≫ Lan.map _ = Lan.map φ ≫ Lan.map _
    rw [← Lan.map_comp, ← Lan.map_comp]; exact congrArg Lan.map (Subsingleton.elim _ _)
  refine ⟨fun {x₁ x₂} h ↦ ?_, hψ_nat, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [φ_fn]
    change Lan.map (S.map (homOfLE h)) ≫ τ.app (S.obj x₂) ≫ G_full.map (S.map _) =
      (τ.app (S.obj x₁) ≫ G_full.map (S.map _)) ≫ G_full.map (S.map _)
    rw [← Category.assoc, τ.naturality (S.map (homOfLE h)), Category.assoc, Category.assoc,
      ← G_full.map_comp, ← G_full.map_comp]
    exact congrArg (τ.app (S.obj x₁) ≫ G_full.map ·) (Subsingleton.elim _ _)
  · dsimp only [φ_fn]; rw [Category.assoc, hψ_nat (le_sh x), ← Category.assoc, h_one x,
      ← (S ⋙ Lan).map_comp]; exact congrArg (S ⋙ Lan).map (Subsingleton.elim _ _)
  · dsimp only [φ_fn, ψ_fn, leftKanFactorMap]
    change (G_full.map _ ≫ η.app _ ≫ Lan.map _) ≫ τ.app (S.obj (sh x)) ≫
      G_full.map (S.map _) = G_full.map (S.map _)
    rw [Category.assoc, Category.assoc, ← Category.assoc (Lan.map _),
      τ.naturality (homOfLE (h_tgt x)), Category.assoc (τ.app _), hτ_comp,
      ← Category.assoc, ← G_full.map_comp, ← G_full.map_comp]
    exact congrArg G_full.map (Subsingleton.elim _ _)

/-- Packaged `CappedInterleaving` between `cappedSliceFunctor w ⋙ Lan_L (L ⋙ G_full)` and
`cappedSliceFunctor w ⋙ G_full` derived from `preorderLeftKanSlice_laws`. -/
def pointwiseLeftKanSlice_interleaving {Y : Type} [PseudoMetricSpace Y] {X : Set ℝ}
    (hX : IsCappedInterval X) (L : C ⥤ CappedSpaceTime Y X) {𝓀 : Type u} [Field 𝓀]
    (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) (w : Y) {ε : ℝ} (hε : 0 ≤ ε) (c_of : ↥X → C)
    (h_src : ∀ β : ↥X, (cappedSliceFunctor w).obj β ≤ L.obj (c_of β))
    (h_tgt : ∀ β : ↥X, L.obj (c_of β) ≤
      (cappedSliceFunctor w).obj ((cappedShiftFunctor hX ε hε).obj β))
    (h_comp : ∀ β₁ β₂ : ↥X, c_of β₁ ≤ c_of β₂ ∨ c_of β₂ ≤ c_of β₁)
    (h_past : ∀ (β : ↥X) (q : C), (L.obj q ⟶ (cappedSliceFunctor w).obj β) → q ≤ c_of β) :
    CappedInterleaving hX (cappedSliceFunctor w ⋙ L.pointwiseLeftKanExtension (L ⋙ G_full))
      (cappedSliceFunctor w ⋙ G_full) hε :=
  let G := L ⋙ G_full; let S := cappedSliceFunctor (X := X) w; let Tε := cappedShiftFunctor hX ε hε
  let hlaws := preorderLeftKanSlice_laws L S G_full Tε.obj
    (fun _ _ h ↦ cappedShiftFunctor_mono hX hε h) (le_cappedShiftFunctor_obj hX hε)
    c_of h_src h_tgt h_comp h_past
  { φ := fun β ↦ ((L.pointwiseLeftKanExtension G).descOfIsLeftKanExtension
      (L.pointwiseLeftKanExtensionUnit G) G_full (𝟙 G)).app (S.obj β) ≫
      (S ⋙ G_full).map (homOfLE (le_cappedShiftFunctor_obj hX hε β))
    ψ := fun β ↦ leftKanFactorMap L G_full (S.obj β) (S.obj (Tε.obj β)) (c_of β) (h_src β) (h_tgt β)
    naturality_φ := hlaws.1, naturality_ψ := hlaws.2.1,
    φ_ψ := hlaws.2.2.1, ψ_φ := hlaws.2.2.2 }
end GeneralPreorderLeftKanInterleaving

/-! ### Direction-Wise Interleaving Bounds for Left, Right, and Center Kan Extensions -/

section DirectionwiseKanBounds
variable {Y : Type} [PseudoMetricSpace Y] {X : Set ℝ}

/-- Causal shift inequality in `CappedSpaceTime Y X` whenever `dist y₁ y₂ ≤ η`. -/
lemma cappedSpaceTime_le_shift_of_dist_le (hX : IsCappedInterval X) {y₁ y₂ : Y}
    {η : ℝ} (hη : 0 ≤ η) (hdist : dist y₁ y₂ ≤ η) (β : ↥X) :
    (⟨y₁, β⟩ : CappedSpaceTime Y X) ≤ ⟨y₂, (cappedShiftFunctor hX η hη).obj β⟩ := by
  rw [CappedSpaceTime.le_iff_of_isCappedInterval hX, cappedShiftFunctor_obj_coe]
  exact (le_total ((β : ℝ) + η) (sSup X)).imp
    (fun hcap ↦ by rw [min_eq_left hcap]; linarith) (min_eq_right ·)

private lemma cappedSpaceTime_slice_le_incl_mid (hX : IsCappedInterval X) (A : Set Y) (v : ↥A)
    (w : Y) (β : ↥X) : (cappedSliceFunctor w).obj β ≤
      (cappedSpaceTimeIncl A X).obj
        ⟨v, (cappedShiftFunctor hX (dist v.1 w) dist_nonneg).obj β⟩ := by
  rw [cappedSliceFunctor_obj, cappedSpaceTimeIncl_obj]
  exact cappedSpaceTime_le_shift_of_dist_le hX dist_nonneg (dist_comm w v.1).le β

private lemma cappedSpaceTime_incl_mid_le_two_shift (hX : IsCappedInterval X) (A : Set Y) (v : ↥A)
    (w : Y) (β : ↥X) :
    (cappedSpaceTimeIncl A X).obj ⟨v, (cappedShiftFunctor hX (dist v.1 w) dist_nonneg).obj β⟩ ≤
      (cappedSliceFunctor w).obj ((cappedShiftFunctor hX (2 * dist v.1 w)
        (mul_nonneg zero_le_two dist_nonneg)).obj β) := by
  rw [cappedSpaceTimeIncl_obj, cappedSliceFunctor_obj,
    ← cappedShiftFunctor_two_mul_obj hX dist_nonneg β]
  exact cappedSpaceTime_le_shift_of_dist_le hX dist_nonneg le_rfl _

private lemma cappedSpaceTime_past_le_mid (hX : IsCappedInterval X) {A : Set Y} (v : ↥A) (w : Y)
    (β : ↥X) (q : CappedSpaceTime ↥A X)
    (hq : (cappedSpaceTimeIncl A X).obj q ⟶ (cappedSliceFunctor w).obj β) :
    q ≤ ⟨v, (cappedShiftFunctor hX (dist v.1 w) dist_nonneg).obj β⟩ := by
  rw [CappedSpaceTime.le_iff_of_isCappedInterval hX, cappedShiftFunctor_obj_coe]
  rcases lt_or_ge ((β : ℝ) + dist v.1 w) (sSup X) with hlt | hge
  · rw [min_eq_left hlt.le]
    have hβ_lt : (β : ℝ) < sSup X := by linarith [dist_nonneg (x := v.1) (y := w)]
    have hq' : (cappedSpaceTimeIncl A X).obj q ≤ ⟨w, β⟩ := by
      simpa only [cappedSliceFunctor_obj] using hq.le
    have hq_le : (q.param : ℝ) + dist q.dir.1 w ≤ (β : ℝ) :=
      ((CappedSpaceTime.le_iff_of_isCappedInterval hX).mp hq').elim id (False.elim ∘ hβ_lt.ne)
    have htri : dist q.dir v ≤ dist q.dir.1 w + dist v.1 w := by
      rw [Subtype.dist_eq, dist_comm v.1 w]; exact dist_triangle q.dir.1 w v.1
    exact Or.inl (by linarith)
  · exact Or.inr (min_eq_right hge)

private lemma cappedSpaceTime_mid_le_future (hX : IsCappedInterval X) {A : Set Y} (v : ↥A) (w : Y)
    (β : ↥X) (q : CappedSpaceTime ↥A X)
    (hq : (cappedSliceFunctor w).obj
        ((cappedShiftFunctor hX (2 * dist v.1 w) (mul_nonneg zero_le_two dist_nonneg)).obj β) ⟶
      (cappedSpaceTimeIncl A X).obj q) :
    (⟨v, (cappedShiftFunctor hX (dist v.1 w) dist_nonneg).obj β⟩ : CappedSpaceTime ↥A X) ≤ q := by
  let δ := dist v.1 w; let hε : 0 ≤ 2 * δ := mul_nonneg zero_le_two dist_nonneg
  have hq' : (⟨w, (cappedShiftFunctor hX (2 * δ) hε).obj β⟩ : CappedSpaceTime Y X) ≤
      ⟨q.dir.1, q.param⟩ := by
    simpa only [cappedSliceFunctor_obj, cappedSpaceTimeIncl_obj] using hq.le
  rw [CappedSpaceTime.le_iff_of_isCappedInterval hX]
  rcases (CappedSpaceTime.le_iff_of_isCappedInterval hX).mp hq' with hle | htop
  · change (((cappedShiftFunctor hX (2 * δ) hε).obj β : ↥X) : ℝ) + dist w q.dir.1 ≤
      (q.param : ℝ) at hle
    rw [cappedShiftFunctor_obj_coe] at hle
    rcases le_total ((β : ℝ) + 2 * δ) (sSup X) with hcap | hcap
    · rw [min_eq_left hcap] at hle
      have hm : (((cappedShiftFunctor hX δ dist_nonneg).obj β : ↥X) : ℝ) ≤ (β : ℝ) + δ := by
        rw [cappedShiftFunctor_obj_coe]; exact min_le_left _ _
      have htri : dist v q.dir ≤ δ + dist w q.dir.1 := by
        rw [Subtype.dist_eq]; exact dist_triangle v.1 w q.dir.1
      dsimp only [δ] at hm htri ⊢
      exact Or.inl (by linarith)
    · rw [min_eq_right hcap] at hle
      exact Or.inr (le_antisymm (hX.le_sSup q.param.2)
        (by linarith [dist_nonneg (x := w) (y := q.dir.1)]))
  · exact Or.inr htop

private def pointwiseLeftKanSpaceTime_interleaving (hX : IsCappedInterval X) (A : Set Y)
    {𝓀 : Type u} [Field 𝓀] (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) (v : ↥A) (w : Y) :
    CappedInterleaving hX
      (cappedSliceFunctor w ⋙
        (cappedSpaceTimeIncl A X).pointwiseLeftKanExtension (cappedSpaceTimeIncl A X ⋙ G_full))
      (cappedSliceFunctor w ⋙ G_full) (mul_nonneg zero_le_two (dist_nonneg : 0 ≤ dist v.1 w)) :=
  pointwiseLeftKanSlice_interleaving hX (cappedSpaceTimeIncl A X) G_full w
    (mul_nonneg zero_le_two dist_nonneg)
    (fun β ↦ ⟨v, (cappedShiftFunctor hX (dist v.1 w) dist_nonneg).obj β⟩)
    (cappedSpaceTime_slice_le_incl_mid hX A v w) (cappedSpaceTime_incl_mid_le_two_shift hX A v w)
    (fun β₁ β₂ ↦ (le_total β₁ β₂).imp
      (fun h ↦ Or.inl (by change _ + dist v v ≤ _; rw [dist_self, add_zero]; exact
        Subtype.coe_le_coe.mpr (cappedShiftFunctor_mono hX dist_nonneg h)))
      (fun h ↦ Or.inl (by change _ + dist v v ≤ _; rw [dist_self, add_zero]; exact
        Subtype.coe_le_coe.mpr (cappedShiftFunctor_mono hX dist_nonneg h))))
    (cappedSpaceTime_past_le_mid hX v w)

/-- Explicit `2 * dist v.1 w` capped interleaving between `leftKanSliceExt` and the true slice. -/
def leftKanSliceExt_interleaving (hX : IsCappedInterval X) (A : Set Y) {𝓀 : Type u} [Field 𝓀]
    (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) (v : ↥A) (w : Y) :
    CappedInterleaving hX (leftKanSliceExt A (cappedSpaceTimeIncl A X ⋙ G_full) w)
      (cappedSliceFunctor w ⋙ G_full) (mul_nonneg zero_le_two (dist_nonneg : 0 ≤ dist v.1 w)) :=
  pointwiseLeftKanSpaceTime_interleaving hX A G_full v w

section RightAndCenterHelpers
variable (hX : IsCappedInterval X) (A : Set Y) {𝓀 : Type u} [Field 𝓀]
  (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) (v : ↥A) (w : Y)

private def pointwiseLeftToFull :
    (cappedSpaceTimeIncl A X).pointwiseLeftKanExtension (cappedSpaceTimeIncl A X ⋙ G_full) ⟶
      G_full :=
  let L := cappedSpaceTimeIncl A X
  (L.pointwiseLeftKanExtension (L ⋙ G_full)).descOfIsLeftKanExtension
    (L.pointwiseLeftKanExtensionUnit (L ⋙ G_full)) G_full (𝟙 (L ⋙ G_full))

private def fullToPointwiseRight : G_full ⟶
    (cappedSpaceTimeIncl A X).pointwiseRightKanExtension (cappedSpaceTimeIncl A X ⋙ G_full) :=
  let L := cappedSpaceTimeIncl A X
  (L.pointwiseRightKanExtension (L ⋙ G_full)).liftOfIsRightKanExtension
    (L.pointwiseRightKanExtensionCounit (L ⋙ G_full)) G_full (𝟙 (L ⋙ G_full))

private lemma pointwiseLeftToFull_comp_fullToPointwiseRight :
    pointwiseLeftToFull A G_full ≫ fullToPointwiseRight A G_full =
      leftToRightKanNatTrans (cappedSpaceTimeIncl A X) (cappedSpaceTimeIncl A X ⋙ G_full) := by
  let L := cappedSpaceTimeIncl A X; let G := L ⋙ G_full
  have := isIso_pointwiseRightKanExtensionCounit L G
  apply (L.pointwiseLeftKanExtension G).hom_ext_of_isLeftKanExtension
    (L.pointwiseLeftKanExtensionUnit G)
  have hR : Functor.whiskerLeft L (fullToPointwiseRight A G_full) =
      inv (L.pointwiseRightKanExtensionCounit G) := by
    dsimp only [fullToPointwiseRight]; rw [← Category.comp_id (Functor.whiskerLeft L _),
      ← IsIso.hom_inv_id (L.pointwiseRightKanExtensionCounit G), ← Category.assoc,
      Functor.liftOfIsRightKanExtension_fac, Category.id_comp]
  dsimp only [pointwiseLeftToFull]
  rw [Functor.whiskerLeft_comp, ← Category.assoc, Functor.descOfIsLeftKanExtension_fac,
    Category.id_comp, hR]; exact (Functor.descOfIsLeftKanExtension_fac _ _ _ _).symm

private lemma fullToRight_counit_fac {Z : CappedSpaceTime Y X} {c : CappedSpaceTime ↥A X}
    (g : Z ⟶ (cappedSpaceTimeIncl A X).obj c) :
    (G_full.map g ≫ (fullToPointwiseRight A G_full).app ((cappedSpaceTimeIncl A X).obj c)) ≫
      ((cappedSpaceTimeIncl A X).pointwiseRightKanExtensionCounit
        (cappedSpaceTimeIncl A X ⋙ G_full)).app c = G_full.map g := by
  let L := cappedSpaceTimeIncl A X; let G := L ⋙ G_full; rw [Category.assoc]
  have h1 : (fullToPointwiseRight A G_full).app (L.obj c) ≫
      (L.pointwiseRightKanExtensionCounit G).app c = 𝟙 (G.obj c) :=
    (Functor.liftOfIsRightKanExtension_fac_app _ _ _ _ c).trans (NatTrans.id_app G c)
  rw [h1]; exact Category.comp_id (G_full.map g)

private def rightKanForwardMap (β : ↥X) :
    (cappedSliceFunctor w ⋙ (cappedSpaceTimeIncl A X).pointwiseRightKanExtension
      (cappedSpaceTimeIncl A X ⋙ G_full)).obj β ⟶ (cappedSliceFunctor w ⋙ G_full).obj
        ((cappedShiftFunctor hX (2 * dist v.1 w) (mul_nonneg zero_le_two dist_nonneg)).obj β) :=
  let L := cappedSpaceTimeIncl A X; let G := L ⋙ G_full
  (L.pointwiseRightKanExtension G).map (homOfLE (cappedSpaceTime_slice_le_incl_mid hX A v w β)) ≫
    (L.pointwiseRightKanExtensionCounit G).app
      ⟨v, (cappedShiftFunctor hX (dist v.1 w) dist_nonneg).obj β⟩ ≫
    G_full.map (homOfLE (cappedSpaceTime_incl_mid_le_two_shift hX A v w β))

private lemma rightKanForwardMap_naturality {β₁ β₂ : ↥X} (h : β₁ ≤ β₂) :
    ((cappedSpaceTimeIncl A X).pointwiseRightKanExtension
        (cappedSpaceTimeIncl A X ⋙ G_full)).map ((cappedSliceFunctor w).map (homOfLE h)) ≫
        rightKanForwardMap hX A G_full v w β₂ =
      rightKanForwardMap hX A G_full v w β₁ ≫ (cappedSliceFunctor w ⋙ G_full).map
        ((cappedShiftFunctor hX (2 * dist v.1 w)
          (mul_nonneg zero_le_two dist_nonneg)).map (homOfLE h)) := by
  let L := cappedSpaceTimeIncl A X; let G := L ⋙ G_full
  let Ran := L.pointwiseRightKanExtension G; let S := cappedSliceFunctor (X := X) w
  let δ := dist v.1 w
  let m₁ : CappedSpaceTime ↥A X := ⟨v, (cappedShiftFunctor hX δ dist_nonneg).obj β₁⟩
  let m₂ : CappedSpaceTime ↥A X := ⟨v, (cappedShiftFunctor hX δ dist_nonneg).obj β₂⟩
  have hm : m₁ ≤ m₂ := Or.inl (by
    change _ + dist v v ≤ _; rw [dist_self, add_zero]
    exact Subtype.coe_le_coe.mpr (cappedShiftFunctor_mono hX dist_nonneg h))
  dsimp only [rightKanForwardMap]
  have hsq₁ : Ran.map (S.map (homOfLE h)) ≫
      Ran.map (homOfLE (cappedSpaceTime_slice_le_incl_mid hX A v w β₂)) =
      Ran.map (homOfLE (cappedSpaceTime_slice_le_incl_mid hX A v w β₁)) ≫
        (L ⋙ Ran).map (homOfLE hm) := by
    change Ran.map (S.map (homOfLE h)) ≫ Ran.map _ = Ran.map _ ≫ Ran.map (L.map (homOfLE hm))
    rw [← Ran.map_comp, ← Ran.map_comp]; exact congrArg Ran.map (Subsingleton.elim _ _)
  have hsq₃ : G.map (homOfLE hm) ≫
      G_full.map (homOfLE (cappedSpaceTime_incl_mid_le_two_shift hX A v w β₂)) =
      G_full.map (homOfLE (cappedSpaceTime_incl_mid_le_two_shift hX A v w β₁)) ≫
        (S ⋙ G_full).map ((cappedShiftFunctor hX (2 * δ)
          (mul_nonneg zero_le_two dist_nonneg)).map (homOfLE h)) := by
    change G_full.map (L.map (homOfLE hm)) ≫ G_full.map _ = G_full.map _ ≫ G_full.map (S.map _)
    rw [← G_full.map_comp, ← G_full.map_comp]; exact congrArg G_full.map (Subsingleton.elim _ _)
  rw [← Category.assoc, hsq₁, Category.assoc, ← Category.assoc ((L ⋙ Ran).map (homOfLE hm)),
    (L.pointwiseRightKanExtensionCounit G).naturality (homOfLE hm)]
  simp only [Category.assoc]; rw [hsq₃]

private lemma fullToRight_comp_rightKanForwardMap (β : ↥X) :
    (fullToPointwiseRight A G_full).app ((cappedSliceFunctor w).obj β) ≫
        rightKanForwardMap hX A G_full v w β = (cappedSliceFunctor w ⋙ G_full).map
      (homOfLE (le_cappedShiftFunctor_obj hX (mul_nonneg zero_le_two dist_nonneg) β)) := by
  dsimp only [rightKanForwardMap]
  rw [← Category.assoc, ← Category.assoc, ← (fullToPointwiseRight A G_full).naturality
    (homOfLE (cappedSpaceTime_slice_le_incl_mid hX A v w β)), fullToRight_counit_fac]
  change G_full.map _ ≫ G_full.map _ = G_full.map ((cappedSliceFunctor w).map _)
  rw [← G_full.map_comp]; exact congrArg G_full.map (Subsingleton.elim _ _)

private lemma rightKanForwardMap_comp_fullToRight (β : ↥X) :
    rightKanForwardMap hX A G_full v w β ≫ (fullToPointwiseRight A G_full).app
        ((cappedSliceFunctor w).obj ((cappedShiftFunctor hX (2 * dist v.1 w)
          (mul_nonneg zero_le_two dist_nonneg)).obj β)) =
      (cappedSliceFunctor w ⋙ (cappedSpaceTimeIncl A X).pointwiseRightKanExtension
        (cappedSpaceTimeIncl A X ⋙ G_full)).map
        (homOfLE (le_cappedShiftFunctor_obj hX (mul_nonneg zero_le_two dist_nonneg) β)) := by
  let L := cappedSpaceTimeIncl A X; let G := L ⋙ G_full
  let Ran := L.pointwiseRightKanExtension G; let S := cappedSliceFunctor (X := X) w
  let hε : 0 ≤ 2 * dist v.1 w := mul_nonneg zero_le_two dist_nonneg
  apply (L.pointwiseRightKanExtensionIsPointwiseRightKanExtension G
    (S.obj ((cappedShiftFunctor hX (2 * dist v.1 w) hε).obj β))).hom_ext'
  intro q φ; have hmq := cappedSpaceTime_mid_le_future hX v w β q φ
  change (rightKanForwardMap hX A G_full v w β ≫ (fullToPointwiseRight A G_full).app _) ≫
      Ran.map φ ≫ (L.pointwiseRightKanExtensionCounit G).app q =
    Ran.map (S.map (homOfLE (le_cappedShiftFunctor_obj hX hε β))) ≫
      Ran.map φ ≫ (L.pointwiseRightKanExtensionCounit G).app q
  dsimp only [rightKanForwardMap]
  rw [Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc ((fullToPointwiseRight A G_full).app _),
    ← (fullToPointwiseRight A G_full).naturality φ, fullToRight_counit_fac A G_full φ]
  have hφ : G_full.map (homOfLE (cappedSpaceTime_incl_mid_le_two_shift hX A v w β)) ≫
      G_full.map φ = G.map (homOfLE hmq) := by
    change G_full.map _ ≫ G_full.map φ = G_full.map (L.map (homOfLE hmq))
    rw [← G_full.map_comp]; exact congrArg G_full.map (Subsingleton.elim _ _)
  rw [hφ, ← (L.pointwiseRightKanExtensionCounit G).naturality (homOfLE hmq),
    ← Category.assoc (Ran.map _), ← Category.assoc (Ran.map _)]
  refine congrArg (· ≫ (L.pointwiseRightKanExtensionCounit G).app q) ?_
  change Ran.map _ ≫ Ran.map (L.map (homOfLE hmq)) = Ran.map _ ≫ Ran.map φ
  rw [← Ran.map_comp, ← Ran.map_comp]; exact congrArg Ran.map (Subsingleton.elim _ _)
end RightAndCenterHelpers

/-- Explicit `2 * dist v.1 w` capped interleaving between `rightKanSliceExt` and the true slice. -/
def rightKanSliceExt_interleaving (hX : IsCappedInterval X) (A : Set Y) {𝓀 : Type u} [Field 𝓀]
    (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) (v : ↥A) (w : Y) :
    CappedInterleaving hX (rightKanSliceExt A (cappedSpaceTimeIncl A X ⋙ G_full) w)
      (cappedSliceFunctor w ⋙ G_full) (mul_nonneg zero_le_two (dist_nonneg : 0 ≤ dist v.1 w)) :=
  let L := cappedSpaceTimeIncl A X; let Ran := L.pointwiseRightKanExtension (L ⋙ G_full)
  let S := cappedSliceFunctor (X := X) w
  let hε : 0 ≤ 2 * dist v.1 w := mul_nonneg zero_le_two dist_nonneg
  { φ := rightKanForwardMap hX A G_full v w
    ψ := fun β ↦ (fullToPointwiseRight A G_full).app (S.obj β) ≫
      (S ⋙ Ran).map (homOfLE (le_cappedShiftFunctor_obj hX hε β))
    naturality_φ := fun h ↦ rightKanForwardMap_naturality hX A G_full v w h
    naturality_ψ := fun {β₁ β₂} h ↦ by
      change G_full.map (S.map (homOfLE h)) ≫ (fullToPointwiseRight A G_full).app (S.obj β₂) ≫
          Ran.map (S.map _) =
        ((fullToPointwiseRight A G_full).app (S.obj β₁) ≫ Ran.map (S.map _)) ≫ Ran.map (S.map _)
      rw [← Category.assoc, (fullToPointwiseRight A G_full).naturality (S.map (homOfLE h)),
        Category.assoc, Category.assoc, ← Ran.map_comp, ← Ran.map_comp]
      exact congrArg (_ ≫ Ran.map ·) (Subsingleton.elim _ _)
    φ_ψ := fun β ↦ by
      change rightKanForwardMap hX A G_full v w β ≫
          (fullToPointwiseRight A G_full).app _ ≫ (S ⋙ Ran).map _ = (S ⋙ Ran).map _
      rw [← Category.assoc, rightKanForwardMap_comp_fullToRight hX A G_full v w β,
        ← (S ⋙ Ran).map_comp]; exact congrArg (S ⋙ Ran).map (Subsingleton.elim _ _)
    ψ_φ := fun β ↦ by
      change ((fullToPointwiseRight A G_full).app (S.obj β) ≫ Ran.map (S.map _)) ≫
        rightKanForwardMap hX A G_full v w _ = (S ⋙ G_full).map _
      rw [Category.assoc, rightKanForwardMap_naturality hX A G_full v w
        (le_cappedShiftFunctor_obj hX hε β), ← Category.assoc,
        fullToRight_comp_rightKanForwardMap hX A G_full v w β, ← (S ⋙ G_full).map_comp]
      exact congrArg (S ⋙ G_full).map (Subsingleton.elim _ _) }

/-- Explicit `2 * dist v.1 w` capped interleaving between `centerKanSliceExt` and the true slice. -/
def centerKanSliceExt_interleaving (hX : IsCappedInterval X) (A : Set Y) {𝓀 : Type u} [Field 𝓀]
    (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) (v : ↥A) (w : Y) :
    CappedInterleaving hX (centerKanSliceExt A (cappedSpaceTimeIncl A X ⋙ G_full) w)
      (cappedSliceFunctor w ⋙ G_full) (mul_nonneg zero_le_two (dist_nonneg : 0 ≤ dist v.1 w)) := by
  let L := cappedSpaceTimeIncl A X; let G := L ⋙ G_full; let S := cappedSliceFunctor (X := X) w
  let hε : 0 ≤ 2 * dist v.1 w := mul_nonneg zero_le_two dist_nonneg
  let Tε := cappedShiftFunctor hX (2 * dist v.1 w) hε
  let IL := pointwiseLeftKanSpaceTime_interleaving hX A G_full v w
  have hψ_toFull : ∀ γ : ↥X, IL.ψ γ ≫ (pointwiseLeftToFull A G_full).app (S.obj (Tε.obj γ)) =
      (S ⋙ G_full).map (homOfLE (le_cappedShiftFunctor_obj hX hε γ)) := fun γ ↦ by
    have hfac : ∀ {c : CappedSpaceTime ↥A X} {Z : CappedSpaceTime Y X} (g : L.obj c ⟶ Z),
        (L.pointwiseLeftKanExtensionUnit G).app c ≫
          (pointwiseLeftToFull A G_full).app (L.obj c) ≫ G_full.map g = G_full.map g :=
      fun {c} {Z} g ↦ by
        rw [← Category.assoc]
        have h1 : (L.pointwiseLeftKanExtensionUnit G).app c ≫
            (pointwiseLeftToFull A G_full).app (L.obj c) = 𝟙 (G.obj c) :=
          (Functor.descOfIsLeftKanExtension_fac_app
            (L.pointwiseLeftKanExtension G) _ G_full _ c).trans (NatTrans.id_app G c)
        rw [h1]; exact Category.id_comp (G_full.map g)
    dsimp only [IL, pointwiseLeftKanSpaceTime_interleaving, pointwiseLeftKanSlice_interleaving,
      leftKanFactorMap]
    change (G_full.map _ ≫ (L.pointwiseLeftKanExtensionUnit G).app _ ≫
        (L.pointwiseLeftKanExtension G).map _) ≫ _ = G_full.map (S.map _)
    rw [Category.assoc, Category.assoc, (pointwiseLeftToFull A G_full).naturality
      (homOfLE (cappedSpaceTime_incl_mid_le_two_shift hX A v w γ)), hfac, ← G_full.map_comp]
    exact congrArg G_full.map (Subsingleton.elim _ _)
  have hfac_nat : ∀ p : CappedSpaceTime Y X, (leftToCenterKanNatTrans L G).app p ≫
      (centerToRightKanNatTrans L G).app p =
      (pointwiseLeftToFull A G_full).app p ≫ (fullToPointwiseRight A G_full).app p := fun p ↦ by
    rw [← NatTrans.comp_app, leftToCenter_comp_centerToRight,
      ← pointwiseLeftToFull_comp_fullToPointwiseRight A G_full, NatTrans.comp_app]
  refine
    { φ := fun β ↦ (centerToRightKanNatTrans L G).app (S.obj β) ≫
        rightKanForwardMap hX A G_full v w β
      ψ := fun β ↦ IL.ψ β ≫ (leftToCenterKanNatTrans L G).app (S.obj (Tε.obj β))
      naturality_φ := fun {β₁ β₂} h ↦ ?_, naturality_ψ := fun {β₁ β₂} h ↦ ?_,
      φ_ψ := fun β ↦ ?_, ψ_φ := fun β ↦ ?_ }
  · change (pointwiseCenterKanExtension L G).map (S.map (homOfLE h)) ≫
        (centerToRightKanNatTrans L G).app (S.obj β₂) ≫ rightKanForwardMap hX A G_full v w β₂ =
      ((centerToRightKanNatTrans L G).app (S.obj β₁) ≫ rightKanForwardMap hX A G_full v w β₁) ≫ _
    rw [← Category.assoc, (centerToRightKanNatTrans L G).naturality (S.map (homOfLE h)),
      Category.assoc, rightKanForwardMap_naturality hX A G_full v w h, Category.assoc]
  · change (S ⋙ G_full).map (homOfLE h) ≫ IL.ψ β₂ ≫
        (leftToCenterKanNatTrans L G).app (S.obj (Tε.obj β₂)) =
      (IL.ψ β₁ ≫ (leftToCenterKanNatTrans L G).app (S.obj (Tε.obj β₁))) ≫
        (pointwiseCenterKanExtension L G).map (S.map (Tε.map (homOfLE h)))
    rw [← Category.assoc, IL.naturality_ψ h]
    change (IL.ψ β₁ ≫ (L.pointwiseLeftKanExtension G).map (S.map (Tε.map (homOfLE h)))) ≫ _ = _
    rw [Category.assoc, (leftToCenterKanNatTrans L G).naturality (S.map (Tε.map (homOfLE h))),
      Category.assoc]
  · let β₂ := Tε.obj (Tε.obj β)
    have hmono : Mono ((centerToRightKanNatTrans L G).app (S.obj β₂)) :=
      ⟨fun f₁ f₂ h ↦ (inferInstance :
        Mono (Limits.image.ι ((leftToRightKanNatTrans L G).app (S.obj β₂)))).right_cancellation
        f₁ f₂ h⟩
    apply (cancel_mono ((centerToRightKanNatTrans L G).app (S.obj β₂))).mp
    change ((centerToRightKanNatTrans L G).app (S.obj β) ≫ rightKanForwardMap hX A G_full v w β) ≫
        (IL.ψ (Tε.obj β) ≫ (leftToCenterKanNatTrans L G).app (S.obj β₂)) ≫
        (centerToRightKanNatTrans L G).app (S.obj β₂) =
      (pointwiseCenterKanExtension L G).map (S.map _) ≫
        (centerToRightKanNatTrans L G).app (S.obj β₂)
    rw [Category.assoc (IL.ψ (Tε.obj β)), hfac_nat (S.obj β₂),
      ← Category.assoc (IL.ψ (Tε.obj β)), hψ_toFull (Tε.obj β)]; simp only [Category.assoc]
    change (centerToRightKanNatTrans L G).app (S.obj β) ≫ rightKanForwardMap hX A G_full v w β ≫
      G_full.map (S.map _) ≫ (fullToPointwiseRight A G_full).app (S.obj β₂) = _
    rw [(fullToPointwiseRight A G_full).naturality
      (S.map (homOfLE (le_cappedShiftFunctor_obj hX hε (Tε.obj β)))),
      ← Category.assoc (rightKanForwardMap hX A G_full v w β),
      rightKanForwardMap_comp_fullToRight hX A G_full v w β]
    change (centerToRightKanNatTrans L G).app (S.obj β) ≫
      (L.pointwiseRightKanExtension G).map (S.map _) ≫
      (L.pointwiseRightKanExtension G).map (S.map _) = _
    rw [← (L.pointwiseRightKanExtension G).map_comp, ← S.map_comp]
    have hcomm := ((centerToRightKanNatTrans L G).naturality (S.map (homOfLE
      ((le_cappedShiftFunctor_obj hX hε β).trans
        (le_cappedShiftFunctor_obj hX hε (Tε.obj β)))))).symm
    exact (congrArg (fun f ↦ (centerToRightKanNatTrans L G).app (S.obj β) ≫
      (L.pointwiseRightKanExtension G).map (S.map f)) (Subsingleton.elim _ _)).trans hcomm
  · let β' := Tε.obj β
    change (IL.ψ β ≫ (leftToCenterKanNatTrans L G).app (S.obj β')) ≫
      (centerToRightKanNatTrans L G).app (S.obj β') ≫ rightKanForwardMap hX A G_full v w β' =
      (S ⋙ G_full).map _
    rw [Category.assoc, ← Category.assoc ((leftToCenterKanNatTrans L G).app (S.obj β')),
      hfac_nat (S.obj β'), Category.assoc, ← Category.assoc (IL.ψ β), hψ_toFull β,
      fullToRight_comp_rightKanForwardMap hX A G_full v w β', ← (S ⋙ G_full).map_comp]
    exact congrArg (S ⋙ G_full).map (Subsingleton.elim _ _)

/-- Direction-wise `2 * dist v.1 w` capped interleaving distance bounds for all three Kan slices. -/
theorem cappedInterleavingDist_kanSliceExt_le (hX : IsCappedInterval X) (A : Set Y) {𝓀 : Type u}
    [Field 𝓀] (G_full : CappedSpaceTime Y X ⥤ ModuleCat.{u} 𝓀) (v : ↥A) (w : Y) :
    let G := cappedSpaceTimeIncl A X ⋙ G_full; let bnd := ENNReal.ofReal (2 * dist v.1 w)
    cappedInterleavingDist hX (cappedSliceFunctor w ⋙ G_full) (leftKanSliceExt A G w) ≤ bnd ∧
    cappedInterleavingDist hX (cappedSliceFunctor w ⋙ G_full) (centerKanSliceExt A G w) ≤ bnd ∧
    cappedInterleavingDist hX (cappedSliceFunctor w ⋙ G_full) (rightKanSliceExt A G w) ≤ bnd :=
  ⟨cappedInterleavingDist_le_of_interleaving (leftKanSliceExt_interleaving hX A G_full v w).symm,
    cappedInterleavingDist_le_of_interleaving (centerKanSliceExt_interleaving hX A G_full v w).symm,
    cappedInterleavingDist_le_of_interleaving (rightKanSliceExt_interleaving hX A G_full v w).symm⟩
end DirectionwiseKanBounds

/-! ### Direction-Wise `2 * d_2` and `2 * d_g` PHT Kan Error Bounds -/

section PHTDirectionwiseBounds
variable (𝓀 : Type u) [Field 𝓀] {d : ℕ} {M : Set (Euclid d)} (hM : M ⊆ unitClosedBall d)
  (n : ℕ) (A : Set (SphereDir d))

/-- Explicit `2 * d_2(v, w)` capped interleaving on `𝕀` for `leftKanPHTUnitHeight`. -/
def phtUnitHeight_leftKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d) :
    CappedInterleaving isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n w)
      (leftKanPHTUnitHeight 𝓀 hM n A w) (mul_nonneg zero_le_two (euclidSphereDist_nonneg v w)) :=
  (leftKanSliceExt_interleaving isCappedInterval_unitHeightInterval A
    (phtEuclidSpaceTimeFunctor 𝓀 hM n) ⟨v, hv⟩ w).symm

/-- Explicit `2 * d_2(v, w)` capped interleaving on `𝕀` for `centerKanPHTUnitHeight`. -/
def phtUnitHeight_centerKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d) :
    CappedInterleaving isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n w)
      (centerKanPHTUnitHeight 𝓀 hM n A w) (mul_nonneg zero_le_two (euclidSphereDist_nonneg v w)) :=
  (centerKanSliceExt_interleaving isCappedInterval_unitHeightInterval A
    (phtEuclidSpaceTimeFunctor 𝓀 hM n) ⟨v, hv⟩ w).symm

/-- Explicit `2 * d_2(v, w)` capped interleaving on `𝕀` for `rightKanPHTUnitHeight`. -/
def phtUnitHeight_rightKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d) :
    CappedInterleaving isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n w)
      (rightKanPHTUnitHeight 𝓀 hM n A w) (mul_nonneg zero_le_two (euclidSphereDist_nonneg v w)) :=
  (rightKanSliceExt_interleaving isCappedInterval_unitHeightInterval A
    (phtEuclidSpaceTimeFunctor 𝓀 hM n) ⟨v, hv⟩ w).symm

/-- Direction-wise `2 * d_2(v, w)` interleaving distance bounds on `𝕀` for `phtUnitHeight`. -/
theorem cappedInterleavingDist_phtUnitHeight_kan_le (v : SphereDir d) (hv : v ∈ A)
    (w : SphereDir d) :
    let dI := cappedInterleavingDist isCappedInterval_unitHeightInterval (phtUnitHeight 𝓀 M n w)
    let bnd := ENNReal.ofReal (2 * euclidSphereDist v w)
    dI (leftKanPHTUnitHeight 𝓀 hM n A w) ≤ bnd ∧ dI (centerKanPHTUnitHeight 𝓀 hM n A w) ≤ bnd ∧
      dI (rightKanPHTUnitHeight 𝓀 hM n A w) ≤ bnd :=
  ⟨cappedInterleavingDist_le_of_interleaving (phtUnitHeight_leftKan_interleaving 𝓀 hM n A v hv w),
    cappedInterleavingDist_le_of_interleaving
      (phtUnitHeight_centerKan_interleaving 𝓀 hM n A v hv w),
    cappedInterleavingDist_le_of_interleaving (phtUnitHeight_rightKan_interleaving 𝓀 hM n A v hv w)⟩

/-- Explicit `2 * d_g(v, w)` capped interleaving on `Θ` for `leftKanPHTAngular`. -/
def phtAngular_leftKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d) :
    CappedInterleaving isCappedInterval_angularInterval (phtAngular 𝓀 M n w)
      (leftKanPHTAngular 𝓀 hM n A w) (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w)) :=
  (leftKanSliceExt_interleaving isCappedInterval_angularInterval (geodesicSpherePreimage A)
    (phtGeodesicSpaceTimeFunctor 𝓀 hM n) ⟨⟨v⟩, hv⟩ ⟨w⟩).symm

/-- Explicit `2 * d_g(v, w)` capped interleaving on `Θ` for `centerKanPHTAngular`. -/
def phtAngular_centerKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d) :
    CappedInterleaving isCappedInterval_angularInterval (phtAngular 𝓀 M n w)
      (centerKanPHTAngular 𝓀 hM n A w) (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w)) :=
  (centerKanSliceExt_interleaving isCappedInterval_angularInterval (geodesicSpherePreimage A)
    (phtGeodesicSpaceTimeFunctor 𝓀 hM n) ⟨⟨v⟩, hv⟩ ⟨w⟩).symm

/-- Explicit `2 * d_g(v, w)` capped interleaving on `Θ` for `rightKanPHTAngular`. -/
def phtAngular_rightKan_interleaving (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d) :
    CappedInterleaving isCappedInterval_angularInterval (phtAngular 𝓀 M n w)
      (rightKanPHTAngular 𝓀 hM n A w) (mul_nonneg zero_le_two (geodesicSphereDist_nonneg v w)) :=
  (rightKanSliceExt_interleaving isCappedInterval_angularInterval (geodesicSpherePreimage A)
    (phtGeodesicSpaceTimeFunctor 𝓀 hM n) ⟨⟨v⟩, hv⟩ ⟨w⟩).symm

/-- Direction-wise `2 * d_g(v, w)` interleaving distance bounds on `Θ` for `phtAngular`. -/
theorem cappedInterleavingDist_phtAngular_kan_le (v : SphereDir d) (hv : v ∈ A) (w : SphereDir d) :
    let dA := cappedInterleavingDist isCappedInterval_angularInterval (phtAngular 𝓀 M n w)
    let bnd := ENNReal.ofReal (2 * geodesicSphereDist v w)
    dA (leftKanPHTAngular 𝓀 hM n A w) ≤ bnd ∧ dA (centerKanPHTAngular 𝓀 hM n A w) ≤ bnd ∧
      dA (rightKanPHTAngular 𝓀 hM n A w) ≤ bnd :=
  ⟨cappedInterleavingDist_le_of_interleaving (phtAngular_leftKan_interleaving 𝓀 hM n A v hv w),
    cappedInterleavingDist_le_of_interleaving (phtAngular_centerKan_interleaving 𝓀 hM n A v hv w),
    cappedInterleavingDist_le_of_interleaving (phtAngular_rightKan_interleaving 𝓀 hM n A v hv w)⟩
end PHTDirectionwiseBounds

end

end Papers.arxiv_2507_22816
