module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01368.FutureCover

/-!
# Krieger's Theorem on the Canonicity of the Future Cover (§2.4)

Formalization of Krieger's theorem, the canonical section diagram
`\eqref{24-11-24x}`, Lemma `\label{03-02-25ax}`, and their proof (§2.4) from Klaus Thomsen,
*On the future cover of a sofic shift* (`arXiv:2512.01368`), under standard Lean axioms.

## Main declarations

* `isRegularPoint_of_subshiftEquiv` and `isRegularPoint_iff_of_subshiftEquiv`: conjugacy
  invariance of regular points (`\eqref{02-09-25ex}`).
* `thm_Krieger`: Krieger's theorem — every topological conjugacy `ψ : Y ≃ Z`
  between sofic shifts lifts uniquely to a topological conjugacy
  `ψ_{\mathbb{K}} : X_{\mathbb{K}(Y)} ≃ X_{\mathbb{K}(Z)}` intertwining `L_{\mathbb{K}(Y)}` and
  `L_{\mathbb{K}(Z)}`, and this unique conjugacy also intertwines `\alpha_Y` and `\alpha_Z`
  (`\eqref{24-11-24x}`).
* `lemma_03_02_25ax`: Krieger's 1984 uniqueness statement.
* `futureCoverConjugacy` (`\psi_{\mathbb{K}}`) and its uniqueness, intertwining, regular-ray,
  and functoriality API.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

universe u v w

/-! ### 1. Conjugacy invariance of regular points and auxiliary helpers -/

section RegularPointConjugacy

/-- A topological conjugacy `φ : X₁ ≃ X₂` intertwining factor maps `π₁ : X₁ → Y₁` and
`π₂ : X₂ → Y₂` over a conjugacy `ψ : Y₁ ≃ Y₂` maps regular points of `π₁` to regular points of
`π₂` (cf. `\eqref{02-09-25ex}`). -/
theorem isRegularPoint_of_subshiftEquiv {A₁ A₂ B₁ B₂ : Type*}
    [TopologicalSpace A₁] [DiscreteTopology A₁] [CompactSpace A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [CompactSpace A₂]
    [TopologicalSpace B₁] [DiscreteTopology B₁] [CompactSpace B₁]
    [TopologicalSpace B₂] [DiscreteTopology B₂] [CompactSpace B₂]
    {X₁ : Subshift A₁ ℤ} {X₂ : Subshift A₂ ℤ}
    {Y₁ : Subshift B₁ ℤ} {Y₂ : Subshift B₂ ℤ}
    {π₁ : X₁ → Y₁} {π₂ : X₂ → Y₂}
    (φ : SubshiftEquiv X₁ X₂) (ψ : SubshiftEquiv Y₁ Y₂)
    (hcomm : ∀ x : X₁, π₂ (φ x) = ψ (π₁ x)) {x : X₁}
    (hx : Subshift.IsRegularPoint X₁ Y₁ π₁ x) :
    Subshift.IsRegularPoint X₂ Y₂ π₂ (φ x) := by
  rw [Subshift.isRegularPoint_iff] at hx ⊢
  intro y₂ hy₂
  rw [hcomm x, ← ψ.image_unstableSet (π₁ x)] at hy₂
  obtain ⟨y₁, hy₁, rfl⟩ := hy₂
  obtain ⟨z₁, hz₁, rfl⟩ := hx hy₁
  refine ⟨φ z₁, ?_, hcomm z₁⟩
  rw [← φ.image_unstableSet x]
  exact mem_image_of_mem φ hz₁

/-- Two-sided conjugacy invariance of regular points. -/
theorem isRegularPoint_iff_of_subshiftEquiv {A₁ A₂ B₁ B₂ : Type*}
    [TopologicalSpace A₁] [DiscreteTopology A₁] [CompactSpace A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [CompactSpace A₂]
    [TopologicalSpace B₁] [DiscreteTopology B₁] [CompactSpace B₁]
    [TopologicalSpace B₂] [DiscreteTopology B₂] [CompactSpace B₂]
    {X₁ : Subshift A₁ ℤ} {X₂ : Subshift A₂ ℤ}
    {Y₁ : Subshift B₁ ℤ} {Y₂ : Subshift B₂ ℤ}
    {π₁ : X₁ → Y₁} {π₂ : X₂ → Y₂}
    (φ : SubshiftEquiv X₁ X₂) (ψ : SubshiftEquiv Y₁ Y₂)
    (hcomm : ∀ x : X₁, π₂ (φ x) = ψ (π₁ x)) (x : X₁) :
    Subshift.IsRegularPoint X₂ Y₂ π₂ (φ x) ↔ Subshift.IsRegularPoint X₁ Y₁ π₁ x := by
  refine ⟨fun h ↦ ?_, isRegularPoint_of_subshiftEquiv φ ψ hcomm⟩
  have hcomm' : ∀ x₂ : X₂, π₁ (φ.symm x₂) = ψ.symm (π₂ x₂) := fun x₂ ↦
    EquivLike.injective ψ <| by rw [ψ.apply_symm_apply, ← hcomm, φ.apply_symm_apply]
  simpa using isRegularPoint_of_subshiftEquiv φ.symm ψ.symm hcomm' h

private def subshiftEquivOfEq {B : Type*} [TopologicalSpace B]
    {Y₁ Y₂ : Subshift B ℤ} (h : Y₁ = Y₂) : SubshiftEquiv Y₁ Y₂ :=
  SubshiftEquiv.ofEquiv
    ⟨fun y ↦ ⟨y.1, h ▸ y.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    (continuous_subtype_val.subtype_mk _)
    (continuous_subtype_val.subtype_mk _)
    fun _ _ ↦ Subtype.ext rfl

private theorem coe_subshiftEquivOfEq {B : Type*} [TopologicalSpace B]
    {Y₁ Y₂ : Subshift B ℤ} (h : Y₁ = Y₂) (y : Y₁) :
    ((subshiftEquivOfEq h y : Y₂) : ℤ → B) = y.1 := rfl

private theorem exists_edgeShift_src_eq {V : Type*} {E : Type*} {A : Type*}
    [TopologicalSpace E] [DiscreteTopology E] {G : LabeledGraph V E A}
    (hG : G.IsEssential) (v : V) :
    ∃ x : G.edgeShift, G.src (x.1 0) = v := by
  obtain ⟨γ, hγ, hγ0⟩ := hG.hasNoSinks.exists_mem_oneSidedShift_src_eq v
  obtain ⟨z, hz, hzγ⟩ := hG.hasNoSources.exists_mem_edgeShift_of_mem_oneSidedShift hγ
  refine ⟨⟨z, hz⟩, ?_⟩
  have h0 : z 0 = γ 0 := by simpa using hzγ 0
  change G.src (z 0) = v
  rw [h0, hγ0]

private theorem exists_window_radius_of_isMorphism {A₁ A₂ : Type*}
    [TopologicalSpace A₁] [DiscreteTopology A₁] [Finite A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂]
    {X₁ : Subshift A₁ ℤ} {X₂ : Subshift A₂ ℤ} {φ : X₁ → X₂} (hφ : X₁.IsMorphism X₂ φ) :
    ∃ R : ℕ, ∀ x z : X₁, (∀ i ≥ -(R : ℤ), z.1 i = x.1 i) → (φ z).1 0 = (φ x).1 0 := by
  obtain ⟨U, f₀, hf₀⟩ := (X₁.isMorphism_iff_exists_restrictedSlidingBlockCode X₂ φ).mp hφ
  refine ⟨U.sup Int.natAbs, fun x z hz ↦ ?_⟩
  rw [congrFun (hf₀ z) 0, congrFun (hf₀ x) 0,
    Subshift.restrictedSlidingBlockCode_apply, Subshift.restrictedSlidingBlockCode_apply]
  congr 1
  refine Subtype.ext (funext fun u ↦ ?_)
  have hu : u.1.natAbs ≤ U.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) u.2
  simpa [zero_add] using hz u.1 (by omega)

/-- Any conjugacy `φ : X_{\mathbb{K}(Y)} ≃ X_{\mathbb{K}(Z)}` intertwining `L_{\mathbb{K}(Y)}`
and `L_{\mathbb{K}(Z)}` over `ψ : Y ≃ Z` preserves regular rays. -/
theorem mapsTo_regularRays_of_subshiftEquiv {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (φ : SubshiftEquiv
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
      (futureCoverGraph (Z : Set (ℤ → B))).edgeShift)
    (ψ : SubshiftEquiv Y Z)
    (hcomm : ∀ x, futureCoverLabelMap Z (φ x) = ψ (futureCoverLabelMap Y x)) :
    MapsTo φ
      (regularRays (futureCoverGraph (Y : Set (ℤ → A))))
      (regularRays (futureCoverGraph (Z : Set (ℤ → B)))) := by
  have _ : CompactSpace A := Finite.compactSpace
  have _ : CompactSpace B := Finite.compactSpace
  have _ : CompactSpace (FutureCoverEdge (Y : Set (ℤ → A))) := Finite.compactSpace
  have _ : CompactSpace (FutureCoverEdge (Z : Set (ℤ → B))) := Finite.compactSpace
  intro x hx
  rw [mem_regularRays_futureCoverGraph_iff Z]
  rw [mem_regularRays_futureCoverGraph_iff Y] at hx
  exact isRegularPoint_of_subshiftEquiv φ ψ hcomm hx

end RegularPointConjugacy

/-! ### 2. One-way sliding block code construction (§2.4) -/

section OneWayConstruction

/-- Given a conjugacy `ψ : Y ≃ Z` between nonempty sofic shifts, there exists a subshift morphism
`φ' : X_{\mathbb{K}(Y)} → X_{\mathbb{K}(Z)}` sending regular rays to regular rays and intertwining
`L_{\mathbb{K}(Y)}` with `L_{\mathbb{K}(Z)}` via `ψ`. -/
private theorem exists_krieger_morphism {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    [Nonempty Y] (ψ : SubshiftEquiv Y Z) :
    ∃ φ' : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift →
        (futureCoverGraph (Z : Set (ℤ → B))).edgeShift,
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.IsMorphism
        (futureCoverGraph (Z : Set (ℤ → B))).edgeShift φ' ∧
      MapsTo φ'
        (regularRays (futureCoverGraph (Y : Set (ℤ → A))))
        (regularRays (futureCoverGraph (Z : Set (ℤ → B)))) ∧
      ∀ x, futureCoverLabelMap Z (φ' x) = ψ (futureCoverLabelMap Y x) := by
  let y₀ : Y := Classical.arbitrary Y
  have _ : Inhabited (FutureCoverEdge (Y : Set (ℤ → A))) := ⟨(alphaMap Y y₀).1 0⟩
  have _ : CompactSpace A := Finite.compactSpace
  have _ : CompactSpace B := Finite.compactSpace
  have _ : CompactSpace (FutureCoverEdge (Y : Set (ℤ → A))) := Finite.compactSpace
  have hX_sft : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.IsOfFiniteType :=
    (futureCoverGraph (Y : Set (ℤ → A))).edgeShift_isOfFiniteType
  have hπ_fac : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.IsFactorMap Z
      (ψ ∘ futureCoverLabelMap Y) :=
    ⟨⟨ψ.continuous.comp (isFactorMap_futureCoverLabelMap Y).1.1, fun k x ↦ by
        simp only [Function.comp_apply, (isFactorMap_futureCoverLabelMap Y).1.2,
          ψ.map_restrictShift]⟩,
      (EquivLike.surjective ψ).comp (isFactorMap_futureCoverLabelMap Y).2⟩
  have hπ_rc : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift.IsRightClosing Z
      (ψ ∘ futureCoverLabelMap Y) :=
    (Subshift.subshiftEquiv_comp_isRightClosing_iff ψ).mpr (isRightClosing_futureCoverLabelMap Y)
  obtain ⟨V, E, _, _, _, _, G, φ, hG_ess, hG_rr, hG_pres, hφ_lbl⟩ :=
    lemma_05_05_25x hX_sft hπ_fac hπ_rc
  have _ : CompactSpace E := Finite.compactSpace
  have hφ_reg : MapsTo φ (regularRays (futureCoverGraph (Y : Set (ℤ → A)))) (regularRays G) := by
    intro x hx
    rw [mem_regularRays_iff]
    rw [mem_regularRays_futureCoverGraph_iff Y] at hx
    let ψ' : SubshiftEquiv Y G.presentedShift := ψ.trans (subshiftEquivOfEq hG_pres.symm)
    have hcomm : ∀ w : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift,
        G.labelMap (φ w) = ψ' (futureCoverLabelMap Y w) := fun w ↦
      Subtype.ext <| (G.coe_labelMap (φ w)).trans <|
        (hφ_lbl w).trans (coe_subshiftEquivOfEq hG_pres.symm (ψ (futureCoverLabelMap Y w))).symm
    exact isRegularPoint_of_subshiftEquiv φ ψ' hcomm hx
  have hG_reg : IsRegularGraph G := by
    rw [isRegularGraph_iff]
    intro v
    obtain ⟨x, hx_src⟩ := exists_edgeShift_src_eq hG_ess v
    let z := φ.symm x
    obtain ⟨R, hR⟩ := exists_window_radius_of_isMorphism φ.isMorphism
    obtain ⟨z', hz'_reg, hz'_agree⟩ := cor_12_09_25 Y z (-(R : ℤ))
    have h0 : (φ z').1 0 = x.1 0 := by
      have h1 := hR z z' hz'_agree
      rwa [φ.apply_symm_apply x] at h1
    have hreg0 : IsRegularVertex G (G.src ((φ z').1 0)) :=
      lemma_12_09_25b hG_rr (hφ_reg hz'_reg) 0
    rwa [h0, hx_src] at hreg0
  obtain ⟨θ₀, hθ₀_reg, _⟩ := lemma_02_09_25dx hG_rr hG_reg hG_pres
  refine ⟨θ₀.edgeShiftMap ∘ φ, ?_, fun x hx ↦ hθ₀_reg (hφ_reg hx), fun x ↦ ?_⟩
  · exact ⟨θ₀.isMorphism_edgeShiftMap.1.comp φ.continuous, fun k x ↦ by
      simp only [Function.comp_apply, φ.map_restrictShift, θ₀.isMorphism_edgeShiftMap.2]⟩
  · refine Subtype.ext ?_
    simp only [Function.comp_apply, coe_futureCoverLabelMap,
      θ₀.oneBlockCode_label_edgeShiftMap (φ x), hφ_lbl x]

end OneWayConstruction

/-! ### 3. Krieger's theorem and Lemma `\label{03-02-25ax}` -/

section KriegerMain

private theorem krieger_unique {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z)
    {φ₁ φ₂ : SubshiftEquiv
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
      (futureCoverGraph (Z : Set (ℤ → B))).edgeShift}
    (h₁ : ∀ x, futureCoverLabelMap Z (φ₁ x) = ψ (futureCoverLabelMap Y x))
    (h₂ : ∀ x, futureCoverLabelMap Z (φ₂ x) = ψ (futureCoverLabelMap Y x)) :
    φ₁ = φ₂ := by
  have hreg₁ := mapsTo_regularRays_of_subshiftEquiv φ₁ ψ h₁
  have hreg₂ := mapsTo_regularRays_of_subshiftEquiv φ₂ ψ h₂
  have heq_reg : EqOn φ₁ φ₂ (regularRays (futureCoverGraph (Y : Set (ℤ → A)))) := fun x hx ↦ by
    refine lemma_02_09_25bx (futureCoverGraph_isRightResolving _) (lemma_02_10_24fx Z).2
      (hreg₁ hx) (hreg₂ hx) (Subtype.ext ?_)
    rw [coe_futureCoverLabelMap_eq_labelMap Z (φ₁ x),
      coe_futureCoverLabelMap_eq_labelMap Z (φ₂ x), h₁ x, h₂ x]
  have heq_fun : (φ₁ : _ → _) = φ₂ :=
    Continuous.ext_on (dense_regularRays_futureCoverGraph Y) φ₁.continuous φ₂.continuous heq_reg
  exact SubshiftEquiv.ext fun x ↦ congrFun heq_fun x

private theorem krieger_alphaMap {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z)
    (ψK : SubshiftEquiv
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
      (futureCoverGraph (Z : Set (ℤ → B))).edgeShift)
    (hcomm : ∀ x, futureCoverLabelMap Z (ψK x) = ψ (futureCoverLabelMap Y x))
    (y : Y) :
    ψK (alphaMap Y y) = alphaMap Z (ψ y) := by
  have hcomm_symm : ∀ z, futureCoverLabelMap Y (ψK.symm z) = ψ.symm (futureCoverLabelMap Z z) :=
    fun z ↦ EquivLike.injective ψ <| by
      rw [ψ.apply_symm_apply, ← hcomm, ψK.apply_symm_apply]
  let γ : Y → (futureCoverGraph (Y : Set (ℤ → A))).edgeShift :=
    fun w ↦ ψK.symm (alphaMap Z (ψ w))
  have hγ_reg : ∀ w : Y, γ w ∈ regularRays (futureCoverGraph (Y : Set (ℤ → A))) := fun w ↦
    mapsTo_regularRays_of_subshiftEquiv ψK.symm ψ.symm hcomm_symm (lemma_11_09_25g Z (ψ w))
  have hγ_sec : ∀ w : Y, futureCoverLabelMap Y (γ w) = w := fun w ↦ by
    dsimp only [γ]
    rw [hcomm_symm, futureCoverLabelMap_alphaMap, ψ.symm_apply_apply]
  have hγ_eq : γ = alphaMap Y := lemma_12_09_25j Y hγ_reg hγ_sec
  have hy : ψK.symm (alphaMap Z (ψ y)) = alphaMap Y y := congrFun hγ_eq y
  rw [← hy, ψK.apply_symm_apply]

private theorem krieger_exists_of_isEmpty {A : Type u} {B : Type v}
    [TopologicalSpace A] [Finite A] [TopologicalSpace B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY_empty : IsEmpty Y) (ψ : SubshiftEquiv Y Z) :
    ∃ ψK : SubshiftEquiv
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
      (futureCoverGraph (Z : Set (ℤ → B))).edgeShift,
      ∀ x, futureCoverLabelMap Z (ψK x) = ψ (futureCoverLabelMap Y x) := by
  have hZ_empty : IsEmpty Z := ⟨fun z ↦ hY_empty.false (ψ.symm z)⟩
  have hVY : IsEmpty (FutureCoverVertex (Y : Set (ℤ → A))) :=
    ⟨fun v ↦ let ⟨y, hy, _⟩ := v.2; hY_empty.false ⟨y, hy⟩⟩
  have hVZ : IsEmpty (FutureCoverVertex (Z : Set (ℤ → B))) :=
    ⟨fun v ↦ let ⟨z, hz, _⟩ := v.2; hZ_empty.false ⟨z, hz⟩⟩
  have hXY : IsEmpty (futureCoverGraph (Y : Set (ℤ → A))).edgeShift :=
    ⟨fun x ↦ hVY.false (x.1 0).src⟩
  have hXZ : IsEmpty (futureCoverGraph (Z : Set (ℤ → B))).edgeShift :=
    ⟨fun z ↦ hVZ.false (z.1 0).src⟩
  let e : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift ≃
      (futureCoverGraph (Z : Set (ℤ → B))).edgeShift := Equiv.equivOfIsEmpty _ _
  refine ⟨SubshiftEquiv.ofEquiv e
    (continuous_iff_continuousAt.mpr fun x ↦ isEmptyElim x)
    (continuous_iff_continuousAt.mpr fun z ↦ isEmptyElim z)
    (fun _ x ↦ isEmptyElim x), fun x ↦ isEmptyElim x⟩

/-- **Krieger's theorem**: for any topological conjugacy `ψ : Y ≃ Z` between
sofic shifts, there is a unique topological conjugacy
`ψ_{\mathbb{K}} : X_{\mathbb{K}(Y)} ≃ X_{\mathbb{K}(Z)}` satisfying
`L_{\mathbb{K}(Z)} ∘ ψ_{\mathbb{K}} = ψ ∘ L_{\mathbb{K}(Y)}`, and this conjugacy automatically
intertwines the canonical sections: `ψ_{\mathbb{K}} ∘ \alpha_Y = \alpha_Z ∘ ψ`
(`\eqref{24-11-24x}`). -/
theorem thm_Krieger {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ} (hY : Y.IsSofic) (hZ : Z.IsSofic)
    (ψ : SubshiftEquiv Y Z) :
    (∃! ψK : SubshiftEquiv
        (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
        (futureCoverGraph (Z : Set (ℤ → B))).edgeShift,
      ∀ x, futureCoverLabelMap Z (ψK x) = ψ (futureCoverLabelMap Y x)) ∧
    (∀ ψK : SubshiftEquiv
        (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
        (futureCoverGraph (Z : Set (ℤ → B))).edgeShift,
      (∀ x, futureCoverLabelMap Z (ψK x) = ψ (futureCoverLabelMap Y x)) →
      ∀ y, ψK (alphaMap Y y) = alphaMap Z (ψ y)) := by
  have _ : Finite (FutureCoverVertex (Y : Set (ℤ → A))) := finite_futureCoverVertex hY
  have _ : Finite (FutureCoverVertex (Z : Set (ℤ → B))) := finite_futureCoverVertex hZ
  refine ⟨?_, fun ψK hcomm y ↦ krieger_alphaMap ψ ψK hcomm y⟩
  by_cases hne : Nonempty Y
  · have _ : Nonempty Z := ⟨ψ (Classical.arbitrary Y)⟩
    obtain ⟨φ', hφ'_m, hφ'_reg, hφ'_comm⟩ := exists_krieger_morphism (Y := Y) (Z := Z) ψ
    obtain ⟨φ'', hφ''_m, hφ''_reg, hφ''_comm⟩ := exists_krieger_morphism (Y := Z) (Z := Y) ψ.symm
    have hleft_reg : EqOn (φ'' ∘ φ') id (regularRays (futureCoverGraph (Y : Set (ℤ → A)))) :=
      fun x hx ↦ by
        refine lemma_02_09_25bx (futureCoverGraph_isRightResolving _) (lemma_02_10_24fx Y).2
          (hφ''_reg (hφ'_reg hx)) hx (Subtype.ext ?_)
        simp only [id_eq]
        rw [coe_futureCoverLabelMap_eq_labelMap Y (φ'' (φ' x)),
          coe_futureCoverLabelMap_eq_labelMap Y x, hφ''_comm, hφ'_comm, ψ.symm_apply_apply]
    have hright_reg : EqOn (φ' ∘ φ'') id (regularRays (futureCoverGraph (Z : Set (ℤ → B)))) :=
      fun z hz ↦ by
        refine lemma_02_09_25bx (futureCoverGraph_isRightResolving _) (lemma_02_10_24fx Z).2
          (hφ'_reg (hφ''_reg hz)) hz (Subtype.ext ?_)
        simp only [id_eq]
        rw [coe_futureCoverLabelMap_eq_labelMap Z (φ' (φ'' z)),
          coe_futureCoverLabelMap_eq_labelMap Z z, hφ'_comm, hφ''_comm, ψ.apply_symm_apply]
    have hleft : LeftInverse φ'' φ' := fun x ↦
      congrFun (Continuous.ext_on (dense_regularRays_futureCoverGraph Y)
        (hφ''_m.1.comp hφ'_m.1) continuous_id hleft_reg) x
    have hright : RightInverse φ'' φ' := fun z ↦
      congrFun (Continuous.ext_on (dense_regularRays_futureCoverGraph Z)
        (hφ'_m.1.comp hφ''_m.1) continuous_id hright_reg) z
    let ψK : SubshiftEquiv
        (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
        (futureCoverGraph (Z : Set (ℤ → B))).edgeShift :=
      SubshiftEquiv.ofEquiv ⟨φ', φ'', hleft, hright⟩ hφ'_m.1 hφ''_m.1 hφ'_m.2
    exact ⟨ψK, fun x ↦ hφ'_comm x, fun ψK' hψK' ↦ krieger_unique ψ hψK' (fun x ↦ hφ'_comm x)⟩
  · obtain ⟨ψK, hψK⟩ := krieger_exists_of_isEmpty (not_nonempty_iff.mp hne) ψ
    exact ⟨ψK, hψK, fun ψK' hψK' ↦ krieger_unique ψ hψK' hψK⟩

/-- **Lemma (`\label{03-02-25ax}`, Krieger 1984)**: for any conjugacy `ψ : Y ≃ Z` between sofic
shifts, there is a unique conjugacy `ψ_{\mathbb{K}} : X_{\mathbb{K}(Y)} ≃ X_{\mathbb{K}(Z)}`
intertwining both `(L_{\mathbb{K}(Y)}, L_{\mathbb{K}(Z)})` and `(\alpha_Y, \alpha_Z)`. -/
theorem lemma_03_02_25ax {A : Type u} {B : Type v}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {Y : Subshift A ℤ} {Z : Subshift B ℤ} (hY : Y.IsSofic) (hZ : Z.IsSofic)
    (ψ : SubshiftEquiv Y Z) :
    ∃! ψK : SubshiftEquiv
        (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
        (futureCoverGraph (Z : Set (ℤ → B))).edgeShift,
      (∀ x, futureCoverLabelMap Z (ψK x) = ψ (futureCoverLabelMap Y x)) ∧
      (∀ y, ψK (alphaMap Y y) = alphaMap Z (ψ y)) := by
  obtain ⟨⟨ψK, hψK, huniq⟩, hα⟩ := thm_Krieger hY hZ ψ
  exact ⟨ψK, ⟨hψK, hα ψK hψK⟩, fun ψK' hψK' ↦ huniq ψK' hψK'.1⟩

end KriegerMain

/-! ### 4. Canonical future-cover lift `\psi_{\mathbb{K}}` and functoriality -/

section FutureCoverConjugacyAPI

variable {A : Type u} {B : Type v} {C : Type w}
  [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  [TopologicalSpace B] [DiscreteTopology B] [Finite B]
  [TopologicalSpace C] [DiscreteTopology C] [Finite C]

/-- The canonical lift `\psi_{\mathbb{K}} : X_{\mathbb{K}(Y)} ≃ X_{\mathbb{K}(Z)}` of a
topological conjugacy `ψ : Y ≃ Z` between sofic shifts (Theorem `\label{Krieger}`). -/
def futureCoverConjugacy {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic) (ψ : SubshiftEquiv Y Z) :
    SubshiftEquiv
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
      (futureCoverGraph (Z : Set (ℤ → B))).edgeShift :=
  Classical.choose (thm_Krieger hY hZ ψ).1

@[simp, grind =] theorem futureCoverLabelMap_futureCoverConjugacy
    {Y : Subshift A ℤ} {Z : Subshift B ℤ} (hY : Y.IsSofic) (hZ : Z.IsSofic)
    (ψ : SubshiftEquiv Y Z) (x : (futureCoverGraph (Y : Set (ℤ → A))).edgeShift) :
    futureCoverLabelMap Z (futureCoverConjugacy hY hZ ψ x) = ψ (futureCoverLabelMap Y x) :=
  (Classical.choose_spec (thm_Krieger hY hZ ψ).1).1 x

@[simp, grind =] theorem futureCoverConjugacy_alphaMap
    {Y : Subshift A ℤ} {Z : Subshift B ℤ} (hY : Y.IsSofic) (hZ : Z.IsSofic)
    (ψ : SubshiftEquiv Y Z) (y : Y) :
    futureCoverConjugacy hY hZ ψ (alphaMap Y y) = alphaMap Z (ψ y) :=
  (thm_Krieger hY hZ ψ).2 (futureCoverConjugacy hY hZ ψ)
    (futureCoverLabelMap_futureCoverConjugacy hY hZ ψ) y

/-- Uniqueness characterization of `futureCoverConjugacy`. -/
theorem futureCoverConjugacy_unique {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic) (ψ : SubshiftEquiv Y Z)
    (ψK : SubshiftEquiv
      (futureCoverGraph (Y : Set (ℤ → A))).edgeShift
      (futureCoverGraph (Z : Set (ℤ → B))).edgeShift)
    (hcomm : ∀ x, futureCoverLabelMap Z (ψK x) = ψ (futureCoverLabelMap Y x)) :
    ψK = futureCoverConjugacy hY hZ ψ :=
  (Classical.choose_spec (thm_Krieger hY hZ ψ).1).2 ψK hcomm

/-- `futureCoverConjugacy` maps regular rays into regular rays. -/
theorem mapsTo_regularRays_futureCoverConjugacy {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic)
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    [Finite (FutureCoverVertex (Z : Set (ℤ → B)))]
    (ψ : SubshiftEquiv Y Z) :
    MapsTo (futureCoverConjugacy hY hZ ψ)
      (regularRays (futureCoverGraph (Y : Set (ℤ → A))))
      (regularRays (futureCoverGraph (Z : Set (ℤ → B)))) :=
  mapsTo_regularRays_of_subshiftEquiv (futureCoverConjugacy hY hZ ψ) ψ
    (futureCoverLabelMap_futureCoverConjugacy hY hZ ψ)

/-- Functoriality on identity conjugacies: `(id_Y)_{\mathbb{K}} = id_{X_{\mathbb{K}(Y)}}`. -/
@[simp] theorem futureCoverConjugacy_refl {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    futureCoverConjugacy hY hY (SubshiftEquiv.refl Y) =
      SubshiftEquiv.refl (futureCoverGraph (Y : Set (ℤ → A))).edgeShift :=
  (futureCoverConjugacy_unique hY hY (SubshiftEquiv.refl Y) (SubshiftEquiv.refl _)
    (fun _ ↦ rfl)).symm

/-- Functoriality on inverses: `(ψ⁻¹)_{\mathbb{K}} = (ψ_{\mathbb{K}})⁻¹`. -/
@[simp] theorem futureCoverConjugacy_symm {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    (hY : Y.IsSofic) (hZ : Z.IsSofic) (ψ : SubshiftEquiv Y Z) :
    futureCoverConjugacy hZ hY ψ.symm = (futureCoverConjugacy hY hZ ψ).symm := by
  symm
  refine futureCoverConjugacy_unique hZ hY ψ.symm (futureCoverConjugacy hY hZ ψ).symm fun z ↦ ?_
  apply EquivLike.injective ψ
  rw [ψ.apply_symm_apply, ← futureCoverLabelMap_futureCoverConjugacy hY hZ ψ,
    (futureCoverConjugacy hY hZ ψ).apply_symm_apply]

/-- Functoriality on composition: `(φ ∘ ψ)_{\mathbb{K}} = φ_{\mathbb{K}} ∘ ψ_{\mathbb{K}}`. -/
theorem futureCoverConjugacy_trans {Y : Subshift A ℤ} {Z : Subshift B ℤ}
    {W : Subshift C ℤ} (hY : Y.IsSofic) (hZ : Z.IsSofic) (hW : W.IsSofic)
    (ψ : SubshiftEquiv Y Z) (φ : SubshiftEquiv Z W) :
    futureCoverConjugacy hY hW (ψ.trans φ) =
      (futureCoverConjugacy hY hZ ψ).trans (futureCoverConjugacy hZ hW φ) := by
  symm
  refine futureCoverConjugacy_unique hY hW (ψ.trans φ)
    ((futureCoverConjugacy hY hZ ψ).trans (futureCoverConjugacy hZ hW φ)) fun x ↦ ?_
  simp [SubshiftEquiv.trans_apply]

end FutureCoverConjugacyAPI

end Papers.arxiv_2512_01368
