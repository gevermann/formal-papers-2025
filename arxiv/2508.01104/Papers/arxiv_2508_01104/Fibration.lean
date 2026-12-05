module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Braun and Filipe Fernandes,
   "Bifurcations of polynomial functions with diffeomorphic fibers", arXiv:2508.01104
   (2025-08-01), https://arxiv.org/abs/2508.01104. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.Topology.FiberBundle.IntervalTrivial
public import TauCeti.Topology.Circle.Degree

/-!
# Locally Trivial Fibrations, Bifurcation Sets, and Obstruction Criteria

Formalization of locally trivial fibrations at a value, the bifurcation set `bifurcationSet f`,
invariance under homeomorphisms and open preimage restrictions, topological obstruction lemmas via
loop contractibility and fiber splitting, and explicit positive and negative witnesses on `Prod.fst`
and `fun x : ℝ ↦ x ^ 2`.

## Main declarations

* `Papers.arxiv_2508_01104.IsLocallyTrivialAt`,
  `Papers.arxiv_2508_01104.isLocallyTrivialAt_def`,
  `Papers.arxiv_2508_01104.isLocallyTrivialAt_iff`,
  `Papers.arxiv_2508_01104.isLocallyTrivialAt_iff_exists_isOpen`,
  `Papers.arxiv_2508_01104.isLocallyTrivialAt_iff_diagram`,
  `Papers.arxiv_2508_01104.isLocallyTrivialAt_real_iff_exists_ball`: local triviality at a point
  and its open-neighborhood, diagrammatic, and real-interval characterizations.
* `Papers.arxiv_2508_01104.bifurcationSet`, `Papers.arxiv_2508_01104.bifurcationSet_def`,
  `Papers.arxiv_2508_01104.mem_bifurcationSet_iff`,
  `Papers.arxiv_2508_01104.notMem_bifurcationSet_iff`,
  `Papers.arxiv_2508_01104.nonempty_fiber_homeomorph_of_notMem_bifurcationSet`,
  `Papers.arxiv_2508_01104.exists_isOpen_fiber_homeomorph_of_notMem_bifurcationSet`,
  `Papers.arxiv_2508_01104.eventually_fiber_homeomorph_of_notMem_bifurcationSet`: the
  bifurcation set and local constancy of fiber homeomorphism type outside the bifurcation set.
* `Papers.arxiv_2508_01104.IsLocallyTrivialAt.comp_homeomorph`,
  `Papers.arxiv_2508_01104.isLocallyTrivialAt_comp_homeomorph_iff`,
  `Papers.arxiv_2508_01104.bifurcationSet_comp_homeomorph`,
  `Papers.arxiv_2508_01104.isLocallyTrivialAt_iff_of_preimage_subset`,
  `Papers.arxiv_2508_01104.mem_bifurcationSet_iff_of_preimage_subset`: invariance of local
  triviality and the bifurcation set under domain homeomorphisms and open preimage restrictions.
* `Papers.arxiv_2508_01104.zero_mem_bifurcationSet_of_loop_contractible`,
  `Papers.arxiv_2508_01104.zero_mem_bifurcationSet_of_splitting`: topological bifurcation
  criteria at `0` via contractibility of loops and connectedness splitting of nearby fibers.
* `Papers.arxiv_2508_01104.zero_notMem_bifurcationSet_fst`,
  `Papers.arxiv_2508_01104.zero_mem_bifurcationSet_sq`: positive and negative witnesses on
  `Prod.fst : ℝ × ℝ → ℝ` and `fun x : ℝ ↦ x ^ 2`.

## Source correspondence

* `Example_Arxiv.tex`:
  - Lines 63–74 (locally trivial fibration at `λ`, commutative diagram, bifurcation set `B(f)`,
    and homeomorphism of nearby fibers for `λ ∉ B(f)`):
    `Papers.arxiv_2508_01104.IsLocallyTrivialAt`,
    `Papers.arxiv_2508_01104.isLocallyTrivialAt_iff_diagram`,
    `Papers.arxiv_2508_01104.bifurcationSet`,
    `Papers.arxiv_2508_01104.nonempty_fiber_homeomorph_of_notMem_bifurcationSet`.
  - Lines 159–163 and lines 165–190 (`\label{456}`, open preimage reduction via
    homeomorphism): `Papers.arxiv_2508_01104.mem_bifurcationSet_iff_of_preimage_subset`,
    `Papers.arxiv_2508_01104.bifurcationSet_comp_homeomorph`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_01104

open Filter Topology unitInterval

/-! ### 1. Locally Trivial Fibrations and Bifurcation Sets -/

private def fiberToDiagram {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (lam : Y) (U : Set Y)
    (e : f ⁻¹' U ≃ₜ U × {x : X // f x = lam}) :
    {x : X // f x = lam} × U ≃ₜ f ⁻¹' U :=
  (Homeomorph.prodComm {x : X // f x = lam} U).trans e.symm

private lemma fiberToDiagram_proj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {lam : Y} {U : Set Y}
    (e : f ⁻¹' U ≃ₜ U × {x : X // f x = lam})
    (he : ∀ x : f ⁻¹' U, (e x).1 = (⟨f x.1, x.2⟩ : U))
    (u : {x : X // f x = lam} × U) :
    f (fiberToDiagram f lam U e u) = u.2.1 := by
  have h1 := congrArg Subtype.val (he (fiberToDiagram f lam U e u))
  have h2 : e (fiberToDiagram f lam U e u) = (u.2, u.1) := e.apply_symm_apply (u.2, u.1)
  rw [h2] at h1
  exact h1.symm

private def diagramToFiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (lam : Y) (U : Set Y)
    (φ : {x : X // f x = lam} × U ≃ₜ f ⁻¹' U) :
    f ⁻¹' U ≃ₜ U × {x : X // f x = lam} :=
  φ.symm.trans (Homeomorph.prodComm {x : X // f x = lam} U)

private lemma diagramToFiber_proj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {lam : Y} {U : Set Y}
    (φ : {x : X // f x = lam} × U ≃ₜ f ⁻¹' U)
    (hφ : ∀ u : {x : X // f x = lam} × U, f (φ u) = u.2.1)
    (x : f ⁻¹' U) :
    (diagramToFiber f lam U φ x).1 = (⟨f x.1, x.2⟩ : U) := by
  apply Subtype.ext
  have h := hφ (φ.symm x)
  rw [φ.apply_symm_apply] at h
  exact h.symm

private def fiberHomeomorphOfDiagram {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {lam : Y} {U : Set Y}
    (φ : {x : X // f x = lam} × U ≃ₜ f ⁻¹' U)
    (hφ : ∀ u : {x : X // f x = lam} × U, f (φ u) = u.2.1)
    (t : U) : {x : X // f x = lam} ≃ₜ {x : X // f x = t.1} where
  toFun x := ⟨(φ (x, t)).1, hφ (x, t)⟩
  invFun y := (φ.symm ⟨y.1, show f y.1 ∈ U from y.2.symm ▸ t.2⟩).1
  left_inv x := by
    dsimp only
    have hin : (⟨(φ (x, t)).1, show f (φ (x, t)).1 ∈ U from (hφ (x, t)).symm ▸ t.2⟩ :
        f ⁻¹' U) = φ (x, t) := Subtype.ext rfl
    rw [hin, φ.symm_apply_apply]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    set u := φ.symm ⟨y.1, show f y.1 ∈ U from y.2.symm ▸ t.2⟩
    have hu2 : u.2 = t := by
      apply Subtype.ext
      have h := hφ u
      have hphi : φ u = ⟨y.1, show f y.1 ∈ U from y.2.symm ▸ t.2⟩ := φ.apply_symm_apply _
      rw [hphi] at h
      exact h.symm.trans y.2
    have hpair : (u.1, t) = u := Prod.ext rfl hu2.symm
    rw [hpair]
    exact congrArg Subtype.val (φ.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section Basic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `f : X → Y` is a **locally trivial fibration at `lam : Y`** if there exists a
neighborhood `U ∈ 𝓝 lam` such that the restriction `f ⁻¹' U → U` is a trivial fiber bundle with
model fiber `{x : X // f x = lam}`. -/
def IsLocallyTrivialAt (f : X → Y) (lam : Y) : Prop :=
  ∃ U ∈ 𝓝 lam,
    Topology.IsTrivialFiberBundle (fun x : f ⁻¹' U ↦ (⟨f x.1, x.2⟩ : U)) {x : X // f x = lam}

theorem isLocallyTrivialAt_def (f : X → Y) (lam : Y) :
    IsLocallyTrivialAt f lam =
      ∃ U ∈ 𝓝 lam,
        Topology.IsTrivialFiberBundle (fun x : f ⁻¹' U ↦ (⟨f x.1, x.2⟩ : U))
          {x : X // f x = lam} :=
  propext Iff.rfl

@[grind =]
theorem isLocallyTrivialAt_iff (f : X → Y) (lam : Y) :
    IsLocallyTrivialAt f lam ↔
      ∃ U ∈ 𝓝 lam,
        Topology.IsTrivialFiberBundle (fun x : f ⁻¹' U ↦ (⟨f x.1, x.2⟩ : U))
          {x : X // f x = lam} :=
  Iff.rfl

/-- `f : X → Y` is locally trivial at `lam` if and only if there exists an open neighborhood `U`
of `lam` over which `f ⁻¹' U → U` is a trivial fiber bundle with fiber `{x : X // f x = lam}`. -/
theorem isLocallyTrivialAt_iff_exists_isOpen (f : X → Y) (lam : Y) :
    IsLocallyTrivialAt f lam ↔
      ∃ U : Set Y, IsOpen U ∧ lam ∈ U ∧
        Topology.IsTrivialFiberBundle (fun x : f ⁻¹' U ↦ (⟨f x.1, x.2⟩ : U))
          {x : X // f x = lam} := by
  constructor
  · rintro ⟨U, hU, htriv⟩
    obtain ⟨V, hVU, hVo, hlamV⟩ := mem_nhds_iff.mp hU
    exact ⟨V, hVo, hlamV, htriv.restrict_subset hVU⟩
  · rintro ⟨U, hUo, hlamU, htriv⟩
    exact ⟨U, hUo.mem_nhds hlamU, htriv⟩

/-- Diagrammatic characterization of local triviality at `lam`: there exist an open neighborhood
`U` of `lam` and a homeomorphism `φ : {x : X // f x = lam} × U ≃ₜ f ⁻¹' U` such that
`f (φ u) = u.2.1` for all `u`. -/
theorem isLocallyTrivialAt_iff_diagram (f : X → Y) (lam : Y) :
    IsLocallyTrivialAt f lam ↔
      ∃ U : Set Y, IsOpen U ∧ lam ∈ U ∧
        ∃ φ : {x : X // f x = lam} × U ≃ₜ f ⁻¹' U, ∀ u, f (φ u) = u.2.1 := by
  rw [isLocallyTrivialAt_iff_exists_isOpen]
  constructor
  · rintro ⟨U, hUo, hlamU, htriv⟩
    obtain ⟨e, he⟩ := Topology.isTrivialFiberBundle_iff.mp htriv
    exact ⟨U, hUo, hlamU, fiberToDiagram f lam U e, fiberToDiagram_proj e he⟩
  · rintro ⟨U, hUo, hlamU, φ, hφ⟩
    refine ⟨U, hUo, hlamU, Topology.isTrivialFiberBundle_iff.mpr ?_⟩
    exact ⟨diagramToFiber f lam U φ, diagramToFiber_proj φ hφ⟩

end Basic

section BasicReal

variable {X : Type*} [TopologicalSpace X]

/-- For a real-valued map `f : X → ℝ`, local triviality at `lam : ℝ` is equivalent to the
existence of `δ > 0` and a homeomorphism
`φ : {x : X // f x = lam} × Set.Ioo (lam - δ) (lam + δ) ≃ₜ f ⁻¹' Set.Ioo (lam - δ) (lam + δ)`
satisfying `∀ u, f (φ u) = u.2.1`. -/
theorem isLocallyTrivialAt_real_iff_exists_ball (f : X → ℝ) (lam : ℝ) :
    IsLocallyTrivialAt f lam ↔
      ∃ δ > 0, ∃ φ : {x : X // f x = lam} × Set.Ioo (lam - δ) (lam + δ) ≃ₜ
        f ⁻¹' Set.Ioo (lam - δ) (lam + δ), ∀ u, f (φ u) = u.2.1 := by
  constructor
  · intro h
    rw [isLocallyTrivialAt_iff_exists_isOpen] at h
    obtain ⟨U, hUo, hlamU, htriv⟩ := h
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo lam hlamU
    rw [Real.ball_eq_Ioo] at hball
    obtain ⟨e, he⟩ := Topology.isTrivialFiberBundle_iff.mp (htriv.restrict_subset hball)
    exact ⟨δ, hδ, fiberToDiagram f lam _ e, fiberToDiagram_proj e he⟩
  · rintro ⟨δ, hδ, φ, hφ⟩
    rw [isLocallyTrivialAt_iff_diagram]
    exact ⟨Set.Ioo (lam - δ) (lam + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩, φ, hφ⟩

end BasicReal

section Basic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **bifurcation set** `bifurcationSet f` is the set of values `lam : Y` at which `f` is not
a locally trivial fibration. -/
def bifurcationSet (f : X → Y) : Set Y :=
  {lam : Y | ¬ IsLocallyTrivialAt f lam}

theorem bifurcationSet_def (f : X → Y) :
    bifurcationSet f = {lam : Y | ¬ IsLocallyTrivialAt f lam} :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =]
theorem mem_bifurcationSet_iff (f : X → Y) (lam : Y) :
    lam ∈ bifurcationSet f ↔ ¬ IsLocallyTrivialAt f lam :=
  Iff.rfl

@[grind =]
theorem notMem_bifurcationSet_iff (f : X → Y) (lam : Y) :
    lam ∉ bifurcationSet f ↔ IsLocallyTrivialAt f lam :=
  not_not

/-- If `lam ∉ bifurcationSet f`, then all fibers `f ⁻¹' {t}` for `t` in a suitable open
neighborhood `U` of `lam` are mutually homeomorphic. -/
theorem nonempty_fiber_homeomorph_of_notMem_bifurcationSet {f : X → Y} {lam : Y}
    (h : lam ∉ bifurcationSet f) :
    ∃ U ∈ 𝓝 lam, IsOpen U ∧
      ∀ t₁ ∈ U, ∀ t₂ ∈ U, Nonempty ({x : X // f x = t₁} ≃ₜ {x : X // f x = t₂}) := by
  obtain ⟨U, hUo, hlamU, φ, hφ⟩ :=
    (isLocallyTrivialAt_iff_diagram f lam).mp ((notMem_bifurcationSet_iff f lam).mp h)
  refine ⟨U, hUo.mem_nhds hlamU, hUo, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  exact ⟨(fiberHomeomorphOfDiagram φ hφ ⟨t₁, ht₁⟩).symm.trans
    (fiberHomeomorphOfDiagram φ hφ ⟨t₂, ht₂⟩)⟩

/-- If `lam ∉ bifurcationSet f`, then there exists an open neighborhood `U` of `lam` over which
every fiber `{x : X // f x = t}` (`t ∈ U`) is homeomorphic to `{x : X // f x = lam}`. -/
theorem exists_isOpen_fiber_homeomorph_of_notMem_bifurcationSet {f : X → Y} {lam : Y}
    (h : lam ∉ bifurcationSet f) :
    ∃ U ∈ 𝓝 lam, IsOpen U ∧
      ∀ t ∈ U, Nonempty ({x : X // f x = t} ≃ₜ {x : X // f x = lam}) := by
  obtain ⟨U, hU_nhds, hUo, hfib⟩ := nonempty_fiber_homeomorph_of_notMem_bifurcationSet h
  exact ⟨U, hU_nhds, hUo, fun t ht ↦ hfib t ht lam (mem_of_mem_nhds hU_nhds)⟩

/-- If `lam ∉ bifurcationSet f`, then eventually in `𝓝 lam` the fiber `{x : X // f x = t}` is
homeomorphic to `{x : X // f x = lam}`. -/
theorem eventually_fiber_homeomorph_of_notMem_bifurcationSet {f : X → Y} {lam : Y}
    (h : lam ∉ bifurcationSet f) :
    ∀ᶠ t in 𝓝 lam, Nonempty ({x : X // f x = t} ≃ₜ {x : X // f x = lam}) := by
  obtain ⟨U, hU_nhds, _, hfib⟩ := exists_isOpen_fiber_homeomorph_of_notMem_bifurcationSet h
  exact Eventually.mono hU_nhds hfib

end Basic

/-! ### 2. Invariance under Homeomorphism and Open Preimage Restriction -/

private def preimageHomeomorph {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {f₁ : X₁ → Y} {f₂ : X₂ → Y} {W V : Set Y} (hVW : V ⊆ W)
    (U : TopologicalSpace.Opens X₁) (hpre : f₁ ⁻¹' W ⊆ (U : Set X₁)) (T : U ≃ₜ X₂)
    (hcomp : ∀ x : U, f₂ (T x) = f₁ x.1) :
    f₁ ⁻¹' V ≃ₜ f₂ ⁻¹' V where
  toFun x := ⟨T ⟨x.1, hpre (hVW x.2)⟩, by
    change f₂ (T ⟨x.1, hpre (hVW x.2)⟩) ∈ V
    rw [hcomp]
    exact x.2⟩
  invFun y := ⟨(T.symm y.1).1, by
    change f₁ (T.symm y.1).1 ∈ V
    have hy : f₂ (T (T.symm y.1)) = f₁ (T.symm y.1).1 := hcomp (T.symm y.1)
    rw [T.apply_symm_apply] at hy
    rw [← hy]
    exact y.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [T.symm_apply_apply]
  right_inv y := Subtype.ext <| by
    dsimp only
    have hsub : (⟨(T.symm y.1).1, hpre (hVW (by
        have hy : f₂ (T (T.symm y.1)) = f₁ (T.symm y.1).1 := hcomp (T.symm y.1)
        rw [T.apply_symm_apply] at hy
        exact hy ▸ y.2))⟩ : U) = T.symm y.1 := Subtype.ext rfl
    rw [hsub, T.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def fiberHomeomorphOfPreimageSubset {X₁ X₂ Y : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {f₁ : X₁ → Y} {f₂ : X₂ → Y} {lam : Y} {W : Set Y}
    (hlam : lam ∈ W) (U : TopologicalSpace.Opens X₁) (hpre : f₁ ⁻¹' W ⊆ (U : Set X₁))
    (T : U ≃ₜ X₂) (hcomp : ∀ x : U, f₂ (T x) = f₁ x.1) :
    {x : X₁ // f₁ x = lam} ≃ₜ {y : X₂ // f₂ y = lam} where
  toFun x := ⟨T ⟨x.1, hpre (by change f₁ x.1 ∈ W; rw [x.2]; exact hlam)⟩, by
    rw [hcomp]
    exact x.2⟩
  invFun y := ⟨(T.symm y.1).1, by
    have hy := hcomp (T.symm y.1)
    rw [T.apply_symm_apply] at hy
    exact hy.symm.trans y.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [T.symm_apply_apply]
  right_inv y := Subtype.ext <| by
    dsimp only
    have hsub : (⟨(T.symm y.1).1, hpre (by
        change f₁ (T.symm y.1).1 ∈ W
        have hy := hcomp (T.symm y.1)
        rw [T.apply_symm_apply] at hy
        rw [← hy, y.2]
        exact hlam)⟩ : U) = T.symm y.1 :=
      Subtype.ext rfl
    rw [hsub, T.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

section CompHomeomorph

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

/-- Local triviality at `lam` is preserved under precomposition with a domain homeomorphism
`e : X' ≃ₜ X`. -/
protected theorem IsLocallyTrivialAt.comp_homeomorph {f : X → Y} {lam : Y}
    (h : IsLocallyTrivialAt f lam) (e : X' ≃ₜ X) :
    IsLocallyTrivialAt (f ∘ e) lam := by
  rw [isLocallyTrivialAt_iff_exists_isOpen] at h ⊢
  obtain ⟨U, hUo, hlamU, htriv⟩ := h
  refine ⟨U, hUo, hlamU, htriv.congr ?_ (Homeomorph.refl U) ?_ fun x ↦ Subtype.ext ?_⟩
  · refine
      { toFun := fun x ↦ ⟨e.symm x.1, by
          change f (e (e.symm x.1)) ∈ U
          rw [e.apply_symm_apply]
          exact x.2⟩
        invFun := fun y ↦ ⟨e y.1, y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · refine
      { toFun := fun x ↦ ⟨e.symm x.1, by
          change f (e (e.symm x.1)) = lam
          rw [e.apply_symm_apply]
          exact x.2⟩
        invFun := fun y ↦ ⟨e y.1, y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · exact congrArg f (e.apply_symm_apply x.1)

@[simp]
theorem isLocallyTrivialAt_comp_homeomorph_iff (f : X → Y) (e : X' ≃ₜ X) (lam : Y) :
    IsLocallyTrivialAt (f ∘ e) lam ↔ IsLocallyTrivialAt f lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_homeomorph e⟩
  simpa [Function.comp_def] using h.comp_homeomorph e.symm

/-- The bifurcation set is invariant under precomposition with a domain homeomorphism
`e : X' ≃ₜ X`. -/
@[simp]
theorem bifurcationSet_comp_homeomorph (f : X → Y) (e : X' ≃ₜ X) :
    bifurcationSet (f ∘ e) = bifurcationSet f := by
  ext lam
  simp [mem_bifurcationSet_iff, isLocallyTrivialAt_comp_homeomorph_iff]

end CompHomeomorph

section PreimageSubset

variable {X₁ X₂ Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]

/-- If `W : Set Y` is open with `lam ∈ W`, `U : TopologicalSpace.Opens X₁` satisfies
`f₁ ⁻¹' W ⊆ (U : Set X₁)`, and `T : U ≃ₜ X₂` satisfies `f₂ (T x) = f₁ x.1` for all `x : U`, then
`IsLocallyTrivialAt f₁ lam ↔ IsLocallyTrivialAt f₂ lam`. -/
theorem isLocallyTrivialAt_iff_of_preimage_subset {f₁ : X₁ → Y} {f₂ : X₂ → Y} {lam : Y}
    {W : Set Y} (hW : IsOpen W) (hlam : lam ∈ W) (U : TopologicalSpace.Opens X₁)
    (hpre : f₁ ⁻¹' W ⊆ (U : Set X₁)) (T : U ≃ₜ X₂) (hcomp : ∀ x : U, f₂ (T x) = f₁ x.1) :
    IsLocallyTrivialAt f₁ lam ↔ IsLocallyTrivialAt f₂ lam := by
  let eF := fiberHomeomorphOfPreimageSubset hlam U hpre T hcomp
  constructor
  · intro h₁
    rw [isLocallyTrivialAt_iff_exists_isOpen] at h₁ ⊢
    obtain ⟨V₀, hV₀, hlamV₀, htriv⟩ := h₁
    refine ⟨V₀ ∩ W, hV₀.inter hW, ⟨hlamV₀, hlam⟩, ?_⟩
    have htrivV := htriv.restrict_subset (Set.inter_subset_left (s := V₀) (t := W))
    let eE := preimageHomeomorph (Set.inter_subset_right (s := V₀) (t := W)) U hpre T hcomp
    refine htrivV.congr eE (Homeomorph.refl _) eF fun x ↦ Subtype.ext ?_
    exact hcomp ⟨x.1, hpre x.2.2⟩
  · intro h₂
    rw [isLocallyTrivialAt_iff_exists_isOpen] at h₂ ⊢
    obtain ⟨V₀, hV₀, hlamV₀, htriv⟩ := h₂
    refine ⟨V₀ ∩ W, hV₀.inter hW, ⟨hlamV₀, hlam⟩, ?_⟩
    have htrivV := htriv.restrict_subset (Set.inter_subset_left (s := V₀) (t := W))
    let eE := preimageHomeomorph (Set.inter_subset_right (s := V₀) (t := W)) U hpre T hcomp
    refine htrivV.congr eE.symm (Homeomorph.refl _) eF.symm fun y ↦ Subtype.ext ?_
    have hy := hcomp (T.symm y.1)
    rw [T.apply_symm_apply] at hy
    exact hy.symm

/-- If `W : Set Y` is open with `lam ∈ W`, `U : TopologicalSpace.Opens X₁` satisfies
`f₁ ⁻¹' W ⊆ (U : Set X₁)`, and `T : U ≃ₜ X₂` satisfies `f₂ (T x) = f₁ x.1` for all `x : U`, then
`lam ∈ bifurcationSet f₁ ↔ lam ∈ bifurcationSet f₂`. -/
theorem mem_bifurcationSet_iff_of_preimage_subset {f₁ : X₁ → Y} {f₂ : X₂ → Y} {lam : Y}
    {W : Set Y} (hW : IsOpen W) (hlam : lam ∈ W) (U : TopologicalSpace.Opens X₁)
    (hpre : f₁ ⁻¹' W ⊆ (U : Set X₁)) (T : U ≃ₜ X₂) (hcomp : ∀ x : U, f₂ (T x) = f₁ x.1) :
    lam ∈ bifurcationSet f₁ ↔ lam ∈ bifurcationSet f₂ := by
  simp only [mem_bifurcationSet_iff]
  exact not_congr (isLocallyTrivialAt_iff_of_preimage_subset hW hlam U hpre T hcomp)

end PreimageSubset

/-! ### 3. Topological Bifurcation Obstruction Lemmas -/

private lemma zero_mem_Ioo_neg_add {δ : ℝ} (hδ : 0 < δ) :
    (0 : ℝ) ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) :=
  ⟨by linarith, by linarith⟩

private def fiberZeroRetract {E : Type*} [TopologicalSpace E] {f : E → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (φ : {x : E // f x = 0} × Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) ≃ₜ
      f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ))
    (hφ : ∀ u, f (φ u) = u.2.1)
    (x : f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) : {x : E // f x = 0} :=
  ⟨(φ ((φ.symm x).1, ⟨0, zero_mem_Ioo_neg_add hδ⟩)).1, hφ _⟩

private lemma continuous_fiberZeroRetract {E : Type*} [TopologicalSpace E] {f : E → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (φ : {x : E // f x = 0} × Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) ≃ₜ
      f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ))
    (hφ : ∀ u, f (φ u) = u.2.1) :
    Continuous (fiberZeroRetract hδ φ hφ) :=
  Continuous.subtype_mk
    (continuous_subtype_val.comp
      (φ.continuous.comp ((continuous_fst.comp φ.symm.continuous).prodMk continuous_const)))
    _

private lemma fiberZeroRetract_of_eq_zero {E : Type*} [TopologicalSpace E] {f : E → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (φ : {x : E // f x = 0} × Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) ≃ₜ
      f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ))
    (hφ : ∀ u, f (φ u) = u.2.1) {x : E} (hx : f x = 0)
    (hxI : x ∈ f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) :
    fiberZeroRetract hδ φ hφ ⟨x, hxI⟩ = ⟨x, hx⟩ := by
  apply Subtype.ext
  dsimp only [fiberZeroRetract]
  set u := φ.symm ⟨x, hxI⟩
  have hu2 : u.2 = ⟨0, zero_mem_Ioo_neg_add hδ⟩ := by
    apply Subtype.ext
    have h := hφ u
    have hphi : φ u = ⟨x, hxI⟩ := φ.apply_symm_apply ⟨x, hxI⟩
    rw [hphi] at h
    exact h.symm.trans hx
  have hpair : (u.1, (⟨0, zero_mem_Ioo_neg_add hδ⟩ : Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ))) = u :=
    Prod.ext rfl hu2.symm
  rw [hpair]
  exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxI⟩)

private lemma fiberZeroRetract_apply_phi {E : Type*} [TopologicalSpace E] {f : E → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (φ : {x : E // f x = 0} × Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) ≃ₜ
      f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ))
    (hφ : ∀ u, f (φ u) = u.2.1) {x₀ : E} (hx₀ : f x₀ = 0)
    (hx₀I : x₀ ∈ f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ))
    (r : Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) :
    fiberZeroRetract hδ φ hφ (φ ((φ.symm ⟨x₀, hx₀I⟩).1, r)) = ⟨x₀, hx₀⟩ := by
  have hsymm : (φ.symm (φ ((φ.symm ⟨x₀, hx₀I⟩).1, r))).1 = (φ.symm ⟨x₀, hx₀I⟩).1 := by
    rw [φ.symm_apply_apply]
  have h1 : fiberZeroRetract hδ φ hφ (φ ((φ.symm ⟨x₀, hx₀I⟩).1, r)) =
      fiberZeroRetract hδ φ hφ ⟨x₀, hx₀I⟩ := by
    apply Subtype.ext
    dsimp only [fiberZeroRetract]
    rw [hsymm]
  exact h1.trans (fiberZeroRetract_of_eq_zero hδ φ hφ hx₀ hx₀I)

section Obstructions

/-- **Loop-contraction obstruction to local triviality at `0`**: if `V : Set E` is open, `γ₀` is a
loop in `{x : E // f x = 0}` inside `V` whose image under `π₀ : C({x : E // f x = 0}, Circle)` has
nonzero degree, and for every sufficiently small `c > 0` every loop `γc` in `V ∩ f ⁻¹' {c}` is
null-homotopic inside `f ⁻¹' {c}`, then `0 ∈ bifurcationSet f`. -/
theorem zero_mem_bifurcationSet_of_loop_contractible {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) {V : Set E} (hV : IsOpen V) {w₀ : {x : E // f x = 0}} (γ₀ : Path w₀ w₀)
    (hγ₀ : ∀ t, (γ₀ t).1 ∈ V) (π₀ : C({x : E // f x = 0}, Circle))
    (hdeg : Circle.degree (γ₀.map π₀.continuous) ≠ 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcontract : ∀ c ∈ Set.Ioo 0 δ₀, ∀ γc : C(unitInterval, E), γc 0 = γc 1 →
      (∀ t, γc t ∈ V ∧ f (γc t) = c) →
      ∃ y₁ : E, ∃ H : C(unitInterval × unitInterval, E),
        (∀ t, H (0, t) = γc t) ∧ (∀ t, H (1, t) = y₁) ∧
        (∀ s, H (s, 0) = H (s, 1)) ∧ (∀ p, f (H p) = c)) :
    (0 : ℝ) ∈ bifurcationSet f := by
  by_contra hnot
  obtain ⟨δ, hδ, φ, hφ⟩ :=
    (isLocallyTrivialAt_real_iff_exists_ball f 0).mp ((notMem_bifurcationSet_iff f 0).mp hnot)
  have h0I : (0 : ℝ) ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := zero_mem_Ioo_neg_add hδ
  let α : unitInterval → {x : E // f x = 0} :=
    fun t ↦ (φ.symm ⟨(γ₀ t).1, show f (γ₀ t).1 ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) by
      rw [(γ₀ t).2]; exact h0I⟩).1
  have hα_cont : Continuous α := by
    dsimp only [α]
    fun_prop
  have hα_loop : α 0 = α 1 := by
    simp only [α, γ₀.source, γ₀.target]
  let Φ : unitInterval × Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) → E :=
    fun p ↦ (φ (α p.1, p.2)).1
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ]
    exact continuous_subtype_val.comp (φ.continuous.comp (hα_cont.prodMap continuous_id))
  have hΦ_zero : ∀ t : unitInterval, Φ (t, ⟨0, h0I⟩) = (γ₀ t).1 := by
    intro t
    have hret := fiberZeroRetract_of_eq_zero hδ φ hφ (γ₀ t).2
      (show f (γ₀ t).1 ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) by rw [(γ₀ t).2]; exact h0I)
    exact congrArg Subtype.val hret
  have htube_sub : (Set.univ : Set unitInterval) ×ˢ ({⟨0, h0I⟩} : Set (Set.Ioo _ _)) ⊆
      Φ ⁻¹' V := by
    rintro ⟨t, r⟩ ⟨_, hr⟩
    rw [Set.mem_singleton_iff] at hr
    obtain rfl : r = ⟨0, h0I⟩ := hr
    rw [Set.mem_preimage, hΦ_zero t]
    exact hγ₀ t
  obtain ⟨U_I, W, _, hWo, hUI_sub, h0W, hW_sub⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hV.preimage hΦ_cont) htube_sub
  rw [isOpen_induced_iff] at hWo
  obtain ⟨W₀, hW₀o, rfl⟩ := hWo
  have h0W₀ : (0 : ℝ) ∈ W₀ ∩ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) :=
    ⟨h0W (Set.mem_singleton _), h0I⟩
  obtain ⟨δ₁, hδ₁, hball⟩ :=
    Metric.isOpen_iff.mp (hW₀o.inter isOpen_Ioo) 0 h0W₀
  let c : ℝ := min δ₁ δ₀ / 2
  have hc_pos : 0 < c := by positivity
  have hc_lt_δ₁ : c < δ₁ := (half_lt_self (lt_min hδ₁ hδ₀)).trans_le (min_le_left _ _)
  have hc_lt_δ₀ : c < δ₀ := (half_lt_self (lt_min hδ₁ hδ₀)).trans_le (min_le_right _ _)
  have hc_ball : c ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_pos]
    exact hc_lt_δ₁
  have hc_W₀ : c ∈ W₀ := (hball hc_ball).1
  have hc_I : c ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := (hball hc_ball).2
  let γc : C(unitInterval, E) :=
    { toFun := fun t ↦ Φ (t, ⟨c, hc_I⟩)
      continuous_toFun := hΦ_cont.comp (continuous_id.prodMk continuous_const) }
  have hγc_loop : γc 0 = γc 1 := by
    simp only [γc, ContinuousMap.coe_mk, Φ, hα_loop]
  have hγc_prop : ∀ t, γc t ∈ V ∧ f (γc t) = c := fun t ↦
    ⟨hW_sub (Set.mk_mem_prod (hUI_sub (Set.mem_univ t)) hc_W₀), hφ (α t, ⟨c, hc_I⟩)⟩
  obtain ⟨y₁, H, hH0, hH1, hHloop, hHf⟩ :=
    hcontract c ⟨hc_pos, hc_lt_δ₀⟩ γc hγc_loop hγc_prop
  have hH_mem : ∀ p, H p ∈ f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := fun p ↦ by
    change f (H p) ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)
    rw [hHf p]
    exact hc_I
  let K : C(unitInterval × unitInterval, Circle) :=
    { toFun := fun p ↦ π₀ (fiberZeroRetract hδ φ hφ ⟨H p, hH_mem p⟩)
      continuous_toFun := π₀.continuous.comp
        ((continuous_fiberZeroRetract hδ φ hφ).comp (H.continuous.subtype_mk hH_mem)) }
  have hy₁_mem : y₁ ∈ f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := by
    rw [← hH1 0]
    exact hH_mem (1, 0)
  let z₁ : Circle := π₀ (fiberZeroRetract hδ φ hφ ⟨y₁, hy₁_mem⟩)
  have hK0 : ∀ t, K (0, t) = (γ₀.map π₀.continuous) t := by
    intro t
    have hH0_sub : (⟨H (0, t), hH_mem (0, t)⟩ : f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) =
        φ (α t, ⟨c, hc_I⟩) :=
      Subtype.ext (hH0 t)
    have hret := fiberZeroRetract_apply_phi hδ φ hφ (γ₀ t).2
      (show f (γ₀ t).1 ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) by rw [(γ₀ t).2]; exact h0I)
      ⟨c, hc_I⟩
    change π₀ (fiberZeroRetract hδ φ hφ ⟨H (0, t), hH_mem (0, t)⟩) = π₀ (γ₀ t)
    rw [hH0_sub]
    exact congrArg π₀ hret
  have hK1 : ∀ t, K (1, t) = (Path.refl z₁) t := by
    intro t
    change π₀ (fiberZeroRetract hδ φ hφ ⟨H (1, t), hH_mem (1, t)⟩) = z₁
    have hsub : (⟨H (1, t), hH_mem (1, t)⟩ : f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) =
        ⟨y₁, hy₁_mem⟩ :=
      Subtype.ext (hH1 t)
    rw [hsub]
  have hK_loop : ∀ s, K (s, 0) = K (s, 1) := by
    intro s
    change π₀ (fiberZeroRetract hδ φ hφ ⟨H (s, 0), hH_mem (s, 0)⟩) =
      π₀ (fiberZeroRetract hδ φ hφ ⟨H (s, 1), hH_mem (s, 1)⟩)
    have hsub : (⟨H (s, 0), hH_mem (s, 0)⟩ : f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) =
        ⟨H (s, 1), hH_mem (s, 1)⟩ :=
      Subtype.ext (hHloop s)
    rw [hsub]
  have hdeg0 := Circle.degree_eq_of_homotopy (γ₀.map π₀.continuous) (Path.refl z₁) K hK0 hK1 hK_loop
  rw [Circle.degree_refl] at hdeg0
  exact hdeg hdeg0

/-- **Splitting obstruction to local triviality at `0`**: if `V : Set E` is open, `p₁, p₂ ∈ V`
lie in `f ⁻¹' {0}` without being path-joined inside `f ⁻¹' {0}`, and for every sufficiently small
`c > 0` any two points of `V ∩ f ⁻¹' {c}` are path-joined inside `f ⁻¹' {c}`, then
`0 ∈ bifurcationSet f`. -/
theorem zero_mem_bifurcationSet_of_splitting {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) {V : Set E} (hV : IsOpen V) {p₁ p₂ : {x : E // f x = 0}}
    (hp₁ : p₁.1 ∈ V) (hp₂ : p₂.1 ∈ V) (hdisj : ¬ JoinedIn (f ⁻¹' {0}) p₁.1 p₂.1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hjoin : ∀ c ∈ Set.Ioo 0 δ₀, ∀ q₁ ∈ V ∩ f ⁻¹' {c}, ∀ q₂ ∈ V ∩ f ⁻¹' {c},
      JoinedIn (f ⁻¹' {c}) q₁ q₂) :
    (0 : ℝ) ∈ bifurcationSet f := by
  by_contra hnot
  obtain ⟨δ, hδ, φ, hφ⟩ :=
    (isLocallyTrivialAt_real_iff_exists_ball f 0).mp ((notMem_bifurcationSet_iff f 0).mp hnot)
  have h0I : (0 : ℝ) ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := zero_mem_Ioo_neg_add hδ
  have hp₁I : p₁.1 ∈ f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := by
    change f p₁.1 ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)
    rw [p₁.2]
    exact h0I
  have hp₂I : p₂.1 ∈ f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := by
    change f p₂.1 ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)
    rw [p₂.2]
    exact h0I
  let u₁ := (φ.symm ⟨p₁.1, hp₁I⟩).1
  let u₂ := (φ.symm ⟨p₂.1, hp₂I⟩).1
  let ψ₁ : Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) → E := fun r ↦ (φ (u₁, r)).1
  let ψ₂ : Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) → E := fun r ↦ (φ (u₂, r)).1
  have hψ₁_cont : Continuous ψ₁ := by dsimp only [ψ₁]; fun_prop
  have hψ₂_cont : Continuous ψ₂ := by dsimp only [ψ₂]; fun_prop
  have hψ₁_zero : ψ₁ ⟨0, h0I⟩ = p₁.1 :=
    congrArg Subtype.val (fiberZeroRetract_of_eq_zero hδ φ hφ p₁.2 hp₁I)
  have hψ₂_zero : ψ₂ ⟨0, h0I⟩ = p₂.1 :=
    congrArg Subtype.val (fiberZeroRetract_of_eq_zero hδ φ hφ p₂.2 hp₂I)
  have hopen_sub : IsOpen (ψ₁ ⁻¹' V ∩ ψ₂ ⁻¹' V) :=
    (hV.preimage hψ₁_cont).inter (hV.preimage hψ₂_cont)
  rw [isOpen_induced_iff] at hopen_sub
  obtain ⟨W₀, hW₀o, hW₀_eq⟩ := hopen_sub
  have h0_pre : (⟨0, h0I⟩ : Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) ∈ ψ₁ ⁻¹' V ∩ ψ₂ ⁻¹' V :=
    ⟨by simpa [hψ₁_zero] using hp₁, by simpa [hψ₂_zero] using hp₂⟩
  have h0W₀ : (0 : ℝ) ∈ W₀ ∩ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := by
    refine ⟨?_, h0I⟩
    change (⟨0, h0I⟩ : Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) ∈ Subtype.val ⁻¹' W₀
    rw [hW₀_eq]
    exact h0_pre
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp (hW₀o.inter isOpen_Ioo) 0 h0W₀
  let c : ℝ := min δ₁ δ₀ / 2
  have hc_pos : 0 < c := by positivity
  have hc_lt_δ₁ : c < δ₁ := (half_lt_self (lt_min hδ₁ hδ₀)).trans_le (min_le_left _ _)
  have hc_lt_δ₀ : c < δ₀ := (half_lt_self (lt_min hδ₁ hδ₀)).trans_le (min_le_right _ _)
  have hc_ball : c ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc_pos]
    exact hc_lt_δ₁
  have hc_W₀ : c ∈ W₀ := (hball hc_ball).1
  have hc_I : c ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := (hball hc_ball).2
  have hc_pre : (⟨c, hc_I⟩ : Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) ∈ ψ₁ ⁻¹' V ∩ ψ₂ ⁻¹' V := by
    rw [← hW₀_eq]
    exact hc_W₀
  let q₁ : E := ψ₁ ⟨c, hc_I⟩
  let q₂ : E := ψ₂ ⟨c, hc_I⟩
  have hq₁ : q₁ ∈ V ∩ f ⁻¹' {c} := ⟨hc_pre.1, hφ (u₁, ⟨c, hc_I⟩)⟩
  have hq₂ : q₂ ∈ V ∩ f ⁻¹' {c} := ⟨hc_pre.2, hφ (u₂, ⟨c, hc_I⟩)⟩
  obtain ⟨γ, hγ⟩ := hjoin c ⟨hc_pos, hc_lt_δ₀⟩ q₁ hq₁ q₂ hq₂
  have hγ_mem : ∀ t, γ t ∈ f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ) := fun t ↦ by
    change f (γ t) ∈ Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)
    rw [show f (γ t) = c from hγ t]
    exact hc_I
  have h0_eq : fiberZeroRetract hδ φ hφ ⟨γ 0, hγ_mem 0⟩ = p₁ := by
    have hsub : (⟨γ 0, hγ_mem 0⟩ : f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) =
        φ (u₁, ⟨c, hc_I⟩) :=
      Subtype.ext γ.source
    rw [hsub]
    exact fiberZeroRetract_apply_phi hδ φ hφ p₁.2 hp₁I ⟨c, hc_I⟩
  have h1_eq : fiberZeroRetract hδ φ hφ ⟨γ 1, hγ_mem 1⟩ = p₂ := by
    have hsub : (⟨γ 1, hγ_mem 1⟩ : f ⁻¹' Set.Ioo ((0 : ℝ) - δ) ((0 : ℝ) + δ)) =
        φ (u₂, ⟨c, hc_I⟩) :=
      Subtype.ext γ.target
    rw [hsub]
    exact fiberZeroRetract_apply_phi hδ φ hφ p₂.2 hp₂I ⟨c, hc_I⟩
  refine hdisj ⟨{
    toFun := fun t ↦ (fiberZeroRetract hδ φ hφ ⟨γ t, hγ_mem t⟩).1
    continuous_toFun := continuous_subtype_val.comp
      ((continuous_fiberZeroRetract hδ φ hφ).comp (γ.continuous.subtype_mk hγ_mem))
    source' := congrArg Subtype.val h0_eq
    target' := congrArg Subtype.val h1_eq
  }, fun t ↦ (fiberZeroRetract hδ φ hφ ⟨γ t, hγ_mem t⟩).2⟩

end Obstructions

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Prod.fst : ℝ × ℝ → ℝ` is locally trivial at `0`, so
`0 ∉ bifurcationSet Prod.fst`. -/
theorem zero_notMem_bifurcationSet_fst : (0 : ℝ) ∉ bifurcationSet (Prod.fst : ℝ × ℝ → ℝ) := by
  rw [notMem_bifurcationSet_iff, isLocallyTrivialAt_iff_diagram]
  let φ : {x : ℝ × ℝ // x.1 = 0} × (Set.univ : Set ℝ) ≃ₜ
      (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.univ :=
    { toFun := fun u ↦ ⟨(u.2.1, u.1.1.2), Set.mem_univ _⟩
      invFun := fun x ↦ (⟨(0, x.1.2), rfl⟩, ⟨x.1.1, Set.mem_univ _⟩)
      left_inv := fun u ↦ Prod.ext (Subtype.ext (Prod.ext u.1.2.symm rfl)) (Subtype.ext rfl)
      right_inv := fun x ↦ Subtype.ext (Prod.ext rfl rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ 0, φ, fun _ ↦ rfl⟩

/-- Negative witness: `fun x : ℝ ↦ x ^ 2` has a bifurcation value at `0` because its fibers over
negative values are empty while the fiber over `0` is nonempty. -/
theorem zero_mem_bifurcationSet_sq : (0 : ℝ) ∈ bifurcationSet (fun x : ℝ ↦ x ^ 2) := by
  by_contra hnot
  obtain ⟨U, hU_nhds, hUo, hfib⟩ :=
    exists_isOpen_fiber_homeomorph_of_notMem_bifurcationSet hnot
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo 0 (mem_of_mem_nhds hU_nhds)
  have hc_mem : -(r / 2) ∈ U := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
    linarith
  obtain ⟨e⟩ := hfib (-(r / 2)) hc_mem
  have hsq : ((e.symm ⟨0, by norm_num⟩).1) ^ 2 = -(r / 2) := (e.symm ⟨0, by norm_num⟩).2
  linarith [sq_nonneg ((e.symm ⟨0, by norm_num⟩).1)]

end Witnesses

end Papers.arxiv_2508_01104
