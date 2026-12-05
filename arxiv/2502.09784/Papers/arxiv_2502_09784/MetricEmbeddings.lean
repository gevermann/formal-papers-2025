module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Topology.UniformSpace.Equiv
public import TauCeti.Topology.JordanCurve.Basic

/-!
# Uniform Equivalence Invariants, Dense Embeddings, and Berg Jordan Curves (`arXiv:2502.09784v1`)

This module formalizes the uniform-embedding and Berg Jordan curve foundations from Section 3 of
Douglas S. Bridges, *On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved
under standard Lean axioms on canonical `Mathlib` and `TauCeti` carriers. It covers uniform
invariants under uniform equivalences, dense extension of uniform embeddings, uniform continuity
of inverses on compact domains, and the Berg notion of Jordan curve on the unit circle
`Metric.sphere (0 : ℂ) 1` together with its bridges to `Homeomorph`, `UniformEquiv`, and
`TauCeti.IsJordanCurve`.

## Main declarations

- **Compact-domain inverse uniform continuity**:
  `uniformContinuousOn_invFunOn_of_isCompact_domain`.
- **Uniform equivalence invariants**:
  `cauchySeq_comp_uniformEquiv_iff`, `completeSpace_iff_of_uniformEquiv`,
  `compactSpace_iff_of_uniformEquiv`, `isComplete_image_iff_of_uniformContinuousOn_invFunOn`,
  `isCompact_image_iff_of_uniformContinuousOn_invFunOn`.
- **Dense extension of uniform embeddings**:
  `injective_and_uniformContinuousOn_invFun_of_dense`,
  `range_eq_closure_image_of_dense_complete`.
- **Berg Jordan curves**:
  `IsBergJordanCurve`, `isBergJordanCurve_def`, `isBergJordanCurve_iff`,
  `IsBergJordanCurve.image_eq`, `IsBergJordanCurve.injOn`,
  `IsBergJordanCurve.uniformContinuousOn`, `IsBergJordanCurve.uniformContinuousOn_invFunOn`,
  `IsBergJordanCurve.uniformEquiv`, `IsBergJordanCurve.uniformEquiv_apply`,
  `IsBergJordanCurve.uniformEquiv_symm_apply`, `IsBergJordanCurve.exists_homeomorph`,
  `IsBergJordanCurve.isCompact`, `IsBergJordanCurve.isJordanCurve`,
  `isBergJordanCurve_of_continuousOn_injOn`, `exists_isBergJordanCurve_of_homeomorph`,
  `exists_isBergJordanCurve_iff_isJordanCurve`.

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 3:
  - Berg Jordan curves (lines 542–558): `IsBergJordanCurve`, `IsBergJordanCurve.uniformEquiv`,
    `IsBergJordanCurve.exists_homeomorph`, `IsBergJordanCurve.isCompact`,
    `IsBergJordanCurve.isJordanCurve`, `exists_isBergJordanCurve_iff_isJordanCurve`.
  - Lemma `\label{dec23p1}` (lines 612–626): `cauchySeq_comp_uniformEquiv_iff`,
    `completeSpace_iff_of_uniformEquiv`, `compactSpace_iff_of_uniformEquiv`,
    `isComplete_image_iff_of_uniformContinuousOn_invFunOn`,
    `isCompact_image_iff_of_uniformContinuousOn_invFunOn`.
  - Lemma `\label{nov25l1}` (lines 978–1043):
    `injective_and_uniformContinuousOn_invFun_of_dense`,
    `range_eq_closure_image_of_dense_complete`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology

/-! ### 1. Compact-domain inverse uniform continuity -/

/-- If $f : X \to Y$ is injective on $s \subseteq X$ and continuous on a compact subset
$K \subseteq s$ with Hausdorff codomain $Y$, then $(f|_s)^{-1}$ is uniformly continuous on
$f(K)$. -/
theorem uniformContinuousOn_invFunOn_of_isCompact_domain {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] [T2Space Y] [Nonempty X] {f : X → Y} {s K : Set X} (hKs : K ⊆ s)
    (hK : IsCompact K) (hcont : ContinuousOn f K) (hinj : InjOn f s) :
    UniformContinuousOn (Function.invFunOn f s) (f '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let bij : BijOn f K (f '' K) := (hinj.mono hKs).bijOn_image
  let e : K ≃ₜ f '' K :=
    Continuous.homeoOfEquivCompactToT2 (f := bij.equiv f) (hcont.mapsToRestrict bij.mapsTo)
  have hinv_cont : ContinuousOn (Function.invFunOn f s) (f '' K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun z ↦ ?_
    obtain ⟨x, hxK, hxz⟩ := z.2
    have he : e ⟨x, hxK⟩ = z := Subtype.ext hxz
    have hsymm : (e.symm z : X) = x := congrArg Subtype.val (e.symm_apply_eq.mpr he.symm)
    change (e.symm z : X) = Function.invFunOn f s z.1
    rw [hsymm, ← hxz, hinj.leftInvOn_invFunOn (hKs hxK)]
  exact (hK.image_of_continuousOn hcont).uniformContinuousOn_of_continuous hinv_cont

/-! ### 2. Uniform equivalence invariants -/

section UniformEquivInvariants

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y]

/-- A uniform equivalence $e : X \simeq_u Y$ preserves and reflects Cauchy sequences. -/
theorem cauchySeq_comp_uniformEquiv_iff (e : X ≃ᵤ Y) {x : ℕ → X} :
    CauchySeq x ↔ CauchySeq (e ∘ x) :=
  ⟨fun hx ↦ e.uniformContinuous.comp_cauchySeq hx, fun hx ↦ by
    simpa only [Function.comp_def, e.symm_apply_apply] using
      e.symm.uniformContinuous.comp_cauchySeq hx⟩

/-- A uniform equivalence $e : X \simeq_u Y$ preserves and reflects completeness. -/
theorem completeSpace_iff_of_uniformEquiv (e : X ≃ᵤ Y) : CompleteSpace X ↔ CompleteSpace Y :=
  e.completeSpace_iff

/-- A uniform equivalence $e : X \simeq_u Y$ preserves and reflects compactness. -/
theorem compactSpace_iff_of_uniformEquiv (e : X ≃ᵤ Y) : CompactSpace X ↔ CompactSpace Y :=
  ⟨fun _ ↦ e.toHomeomorph.compactSpace, fun _ ↦ e.symm.toHomeomorph.compactSpace⟩

private def uniformEquivOfInvFunOn [Nonempty X] {f : X → Y} {S : Set X} {T : Set Y}
    (himg : f '' S = T) (hf : UniformContinuousOn f S) (hinj : InjOn f S)
    (hinv : UniformContinuousOn (Function.invFunOn f S) T) : S ≃ᵤ T where
  toFun x := ⟨f x.1, himg ▸ mem_image_of_mem f x.2⟩
  invFun y := ⟨Function.invFunOn f S y.1, Function.invFunOn_mem (himg.symm ▸ y.2)⟩
  left_inv x := Subtype.ext (hinj.leftInvOn_invFunOn x.2)
  right_inv y := Subtype.ext (Function.invFunOn_eq (himg.symm ▸ y.2))
  uniformContinuous_toFun :=
    (uniformContinuousOn_iff_restrict.mp hf).subtype_mk fun x ↦ himg ▸ mem_image_of_mem f x.2
  uniformContinuous_invFun :=
    (uniformContinuousOn_iff_restrict.mp hinv).subtype_mk fun y ↦
      Function.invFunOn_mem (himg.symm ▸ y.2)

/-- If $f : X \to Y$ is uniformly continuous and injective on $S \subseteq X$ with uniformly
continuous inverse on $f(S)$, then $f(S)$ is complete if and only if $S$ is complete. -/
theorem isComplete_image_iff_of_uniformContinuousOn_invFunOn [Nonempty X] {f : X → Y} {S : Set X}
    (hf : UniformContinuousOn f S) (hinj : InjOn f S)
    (hinv : UniformContinuousOn (Function.invFunOn f S) (f '' S)) :
    IsComplete (f '' S) ↔ IsComplete S := by
  rw [← completeSpace_coe_iff_isComplete, ← completeSpace_coe_iff_isComplete]
  exact (completeSpace_iff_of_uniformEquiv (uniformEquivOfInvFunOn rfl hf hinj hinv)).symm

/-- If $f : X \to Y$ is uniformly continuous and injective on $S \subseteq X$ with uniformly
continuous inverse on $f(S)$, then $f(S)$ is compact if and only if $S$ is compact. -/
theorem isCompact_image_iff_of_uniformContinuousOn_invFunOn [Nonempty X] {f : X → Y} {S : Set X}
    (hf : UniformContinuousOn f S) (hinj : InjOn f S)
    (hinv : UniformContinuousOn (Function.invFunOn f S) (f '' S)) :
    IsCompact (f '' S) ↔ IsCompact S := by
  rw [isCompact_iff_compactSpace, isCompact_iff_compactSpace]
  exact (compactSpace_iff_of_uniformEquiv (uniformEquivOfInvFunOn rfl hf hinj hinv)).symm

end UniformEquivInvariants

/-! ### 3. Dense extension of uniform embeddings -/

section DenseExtension

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- If $D \subseteq X$ is dense, $F : X \to Y$ is uniformly continuous, $F|_D$ is injective, and
$(F|_D)^{-1}$ is uniformly continuous on $F(D)$, then $F$ is injective on $X$ and $F^{-1}$ is
uniformly continuous on $\mathrm{range}(F)$. -/
theorem injective_and_uniformContinuousOn_invFun_of_dense [Nonempty X] {D : Set X} (hD : Dense D)
    {F : X → Y} (hF : UniformContinuous F) (hinj : InjOn F D)
    (hinv : UniformContinuousOn (Function.invFunOn F D) (F '' D)) :
    Function.Injective F ∧ UniformContinuousOn (Function.invFun F) (range F) := by
  have hmod : ∀ ε > 0, ∃ δ > 0, ∀ x x' : X, dist (F x) (F x') < δ → dist x x' < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_inv⟩ := Metric.uniformContinuousOn_iff.mp hinv (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x x' hdist ↦ ?_⟩
    set η := δ - dist (F x) (F x')
    have hη : 0 < η := sub_pos.mpr hdist
    obtain ⟨r₁, hr₁, hF₁⟩ := Metric.continuousAt_iff.mp (hF.continuous.continuousAt (x := x))
      (η / 2) (half_pos hη)
    obtain ⟨r₂, hr₂, hF₂⟩ := Metric.continuousAt_iff.mp (hF.continuous.continuousAt (x := x'))
      (η / 2) (half_pos hη)
    set r := min (min r₁ r₂) (ε / 4)
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by positivity)
    obtain ⟨z, hxz_ball, hzD⟩ := Metric.dense_iff.mp hD x r hr
    obtain ⟨z', hx'z'_ball, hz'D⟩ := Metric.dense_iff.mp hD x' r hr
    have hxz : dist z x < r := Metric.mem_ball.mp hxz_ball
    have hx'z' : dist z' x' < r := Metric.mem_ball.mp hx'z'_ball
    have hzr₁ : dist z x < r₁ :=
      hxz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hz'r₂ : dist z' x' < r₂ :=
      hx'z'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hFz : dist (F z) (F z') < δ := by
      have h1 : dist (F z) (F x) < η / 2 := hF₁ hzr₁
      have h2 : dist (F x') (F z') < η / 2 := by rw [dist_comm]; exact hF₂ hz'r₂
      linarith [dist_triangle (F z) (F x) (F z'), dist_triangle (F x) (F x') (F z')]
    have hzz' : dist z z' < ε / 2 := by
      have h := hδ_inv (F z) (mem_image_of_mem F hzD) (F z') (mem_image_of_mem F hz'D) hFz
      rwa [hinj.leftInvOn_invFunOn hzD, hinj.leftInvOn_invFunOn hz'D] at h
    have hxz_eps : dist x z < ε / 4 := by
      rw [dist_comm]; exact hxz.trans_le (min_le_right _ _)
    have hz'x'_eps : dist z' x' < ε / 4 := hx'z'.trans_le (min_le_right _ _)
    linarith [dist_triangle x z x', dist_triangle z z' x']
  have hFinj : Function.Injective F := by
    intro x x' hFx
    by_contra hne
    obtain ⟨δ, hδ, hstep⟩ := hmod (dist x x') (dist_pos.mpr hne)
    exact lt_irrefl _ (hstep x x' (by rwa [hFx, dist_self]))
  refine ⟨hFinj, Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstep⟩ := hmod ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hdist
  rw [Function.leftInverse_invFun hFinj x, Function.leftInverse_invFun hFinj x']
  exact hstep x x' hdist

/-- Under the hypotheses of `injective_and_uniformContinuousOn_invFun_of_dense`, if $X$ is
complete, then $\mathrm{range}(F) = \overline{F(D)}$. -/
theorem range_eq_closure_image_of_dense_complete [Nonempty X] [CompleteSpace X] {D : Set X}
    (hD : Dense D) {F : X → Y} (hF : UniformContinuous F) (hinj : InjOn F D)
    (hinv : UniformContinuousOn (Function.invFunOn F D) (F '' D)) :
    range F = closure (F '' D) := by
  obtain ⟨hFinj, hFinv⟩ := injective_and_uniformContinuousOn_invFun_of_dense hD hF hinj hinv
  have hcomp_range : IsComplete (range F) := by
    have hinv_univ : UniformContinuousOn (Function.invFunOn F univ) (F '' univ) := by
      rw [image_univ]
      refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hFinv ε hε
      refine ⟨δ, hδ, ?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hdist
      have h1 := hδ' (F x) (mem_range_self x) (F x') (mem_range_self x') hdist
      rw [Function.leftInverse_invFun hFinj x, Function.leftInverse_invFun hFinj x'] at h1
      rw [hFinj.injOn.leftInvOn_invFunOn (mem_univ x),
        hFinj.injOn.leftInvOn_invFunOn (mem_univ x')]
      exact h1
    have hiff := isComplete_image_iff_of_uniformContinuousOn_invFunOn
      (f := F) (S := univ) hF.uniformContinuousOn hFinj.injOn hinv_univ
    rw [image_univ] at hiff
    exact hiff.mpr isComplete_univ
  refine Subset.antisymm ?_ (closure_minimal (image_subset_range F D) hcomp_range.isClosed)
  calc
    range F = F '' univ := image_univ.symm
    _ = F '' closure D := by rw [hD.closure_eq]
    _ ⊆ closure (F '' D) := image_closure_subset_closure_image hF.continuous

end DenseExtension

/-! ### 4. Berg Jordan curves -/

section BergJordanCurve

/-- A **Berg Jordan curve** $(S, F)$ in $\mathbb{C}$: $F$ maps the unit circle
`Metric.sphere (0 : ℂ) 1` bijectively onto $S$, and both $F$ (on the unit circle) and its inverse
`Function.invFunOn F (Metric.sphere (0 : ℂ) 1)` (on $S$) are uniformly continuous. -/
def IsBergJordanCurve (S : Set ℂ) (F : ℂ → ℂ) : Prop :=
  F '' Metric.sphere (0 : ℂ) 1 = S ∧
    InjOn F (Metric.sphere (0 : ℂ) 1) ∧
    UniformContinuousOn F (Metric.sphere (0 : ℂ) 1) ∧
    UniformContinuousOn (Function.invFunOn F (Metric.sphere (0 : ℂ) 1)) S

/-- Definitional unfolding of `IsBergJordanCurve`. -/
theorem isBergJordanCurve_def (S : Set ℂ) (F : ℂ → ℂ) :
    IsBergJordanCurve S F =
      (F '' Metric.sphere (0 : ℂ) 1 = S ∧
        InjOn F (Metric.sphere (0 : ℂ) 1) ∧
        UniformContinuousOn F (Metric.sphere (0 : ℂ) 1) ∧
        UniformContinuousOn (Function.invFunOn F (Metric.sphere (0 : ℂ) 1)) S) := by
  exact rfl

/-- Characterization of `IsBergJordanCurve` in terms of image, injectivity, and uniform continuity
of the map and its inverse. -/
@[simp, grind =]
theorem isBergJordanCurve_iff {S : Set ℂ} {F : ℂ → ℂ} :
    IsBergJordanCurve S F ↔
      F '' Metric.sphere (0 : ℂ) 1 = S ∧
        InjOn F (Metric.sphere (0 : ℂ) 1) ∧
        UniformContinuousOn F (Metric.sphere (0 : ℂ) 1) ∧
        UniformContinuousOn (Function.invFunOn F (Metric.sphere (0 : ℂ) 1)) S := by
  rw [isBergJordanCurve_def]

/-- Image equality `F '' Metric.sphere (0 : ℂ) 1 = S` for a Berg Jordan curve. -/
theorem IsBergJordanCurve.image_eq {S : Set ℂ} {F : ℂ → ℂ} (h : IsBergJordanCurve S F) :
    F '' Metric.sphere (0 : ℂ) 1 = S := h.1

/-- Injectivity of `F` on `Metric.sphere (0 : ℂ) 1` for a Berg Jordan curve. -/
theorem IsBergJordanCurve.injOn {S : Set ℂ} {F : ℂ → ℂ} (h : IsBergJordanCurve S F) :
    InjOn F (Metric.sphere (0 : ℂ) 1) := h.2.1

/-- Uniform continuity of `F` on `Metric.sphere (0 : ℂ) 1` for a Berg Jordan curve. -/
theorem IsBergJordanCurve.uniformContinuousOn {S : Set ℂ} {F : ℂ → ℂ}
    (h : IsBergJordanCurve S F) :
    UniformContinuousOn F (Metric.sphere (0 : ℂ) 1) := h.2.2.1

/-- Uniform continuity of `Function.invFunOn F (Metric.sphere (0 : ℂ) 1)` on `S`. -/
theorem IsBergJordanCurve.uniformContinuousOn_invFunOn {S : Set ℂ} {F : ℂ → ℂ}
    (h : IsBergJordanCurve S F) :
    UniformContinuousOn (Function.invFunOn F (Metric.sphere (0 : ℂ) 1)) S := h.2.2.2

/-- Every Berg Jordan curve $(S, F)$ induces a uniform equivalence `Metric.sphere (0 : ℂ) 1 ≃ᵤ S`
whose underlying map is the restriction of $F$. -/
def IsBergJordanCurve.uniformEquiv {S : Set ℂ} {F : ℂ → ℂ} (h : IsBergJordanCurve S F) :
    Metric.sphere (0 : ℂ) 1 ≃ᵤ S :=
  uniformEquivOfInvFunOn h.image_eq h.uniformContinuousOn h.injOn h.uniformContinuousOn_invFunOn

/-- The underlying map of `IsBergJordanCurve.uniformEquiv` agrees with `F` on the unit circle. -/
@[simp, grind =]
theorem IsBergJordanCurve.uniformEquiv_apply {S : Set ℂ} {F : ℂ → ℂ} (h : IsBergJordanCurve S F)
    (z : Metric.sphere (0 : ℂ) 1) : (h.uniformEquiv z : ℂ) = F z := by
  exact rfl

/-- The inverse of `IsBergJordanCurve.uniformEquiv` agrees with
`Function.invFunOn F (Metric.sphere (0 : ℂ) 1)` on `S`. -/
@[simp, grind =]
theorem IsBergJordanCurve.uniformEquiv_symm_apply {S : Set ℂ} {F : ℂ → ℂ}
    (h : IsBergJordanCurve S F) (w : S) :
    (h.uniformEquiv.symm w : ℂ) = Function.invFunOn F (Metric.sphere (0 : ℂ) 1) w := by
  exact rfl

/-- Every Berg Jordan curve $(S, F)$ yields a homeomorphism `Metric.sphere (0 : ℂ) 1 ≃ₜ S` whose
underlying map is `F`. -/
theorem IsBergJordanCurve.exists_homeomorph {S : Set ℂ} {F : ℂ → ℂ} (h : IsBergJordanCurve S F) :
    ∃ e : Metric.sphere (0 : ℂ) 1 ≃ₜ S, ∀ z : Metric.sphere (0 : ℂ) 1, (e z : ℂ) = F z :=
  ⟨h.uniformEquiv.toHomeomorph, fun _ ↦ rfl⟩

/-- Every Berg Jordan curve has a compact image in $\mathbb{C}$. -/
theorem IsBergJordanCurve.isCompact {S : Set ℂ} {F : ℂ → ℂ} (h : IsBergJordanCurve S F) :
    IsCompact S :=
  h.image_eq ▸
    (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn h.uniformContinuousOn.continuousOn

/-- Every Berg Jordan curve is a topological Jordan curve (`TauCeti.IsJordanCurve`). -/
theorem IsBergJordanCurve.isJordanCurve {S : Set ℂ} {F : ℂ → ℂ} (h : IsBergJordanCurve S F) :
    TauCeti.IsJordanCurve S :=
  h.image_eq ▸ (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).image
    h.uniformContinuousOn.continuousOn h.injOn

/-- Any continuous injection `F : ℂ → ℂ` on the compact unit circle `Metric.sphere (0 : ℂ) 1` onto
`S` yields a Berg Jordan curve `(S, F)`. -/
theorem isBergJordanCurve_of_continuousOn_injOn {S : Set ℂ} {F : ℂ → ℂ}
    (himg : F '' Metric.sphere (0 : ℂ) 1 = S) (hcont : ContinuousOn F (Metric.sphere (0 : ℂ) 1))
    (hinj : InjOn F (Metric.sphere (0 : ℂ) 1)) : IsBergJordanCurve S F :=
  ⟨himg, hinj, (isCompact_sphere (0 : ℂ) 1).uniformContinuousOn_of_continuous hcont,
    himg ▸ uniformContinuousOn_invFunOn_of_isCompact_domain Subset.rfl
      (isCompact_sphere (0 : ℂ) 1) hcont hinj⟩

/-- Any homeomorphism `e : Metric.sphere (0 : ℂ) 1 ≃ₜ S` extends to a Berg Jordan curve `(S, F)`
agreeing with `e` on the unit circle. -/
theorem exists_isBergJordanCurve_of_homeomorph {S : Set ℂ} (e : Metric.sphere (0 : ℂ) 1 ≃ₜ S) :
    ∃ F : ℂ → ℂ, IsBergJordanCurve S F ∧ ∀ z : Metric.sphere (0 : ℂ) 1, F z = e z := by
  let F : ℂ → ℂ := Function.extend Subtype.val (fun z : Metric.sphere (0 : ℂ) 1 ↦ (e z : ℂ))
    (fun _ ↦ 0)
  have hF_eq : ∀ z : Metric.sphere (0 : ℂ) 1, F z = e z := fun z ↦
    Subtype.val_injective.extend_apply _ _ z
  have himg : F '' Metric.sphere (0 : ℂ) 1 = S := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hF_eq ⟨z, hz⟩]
      exact (e ⟨z, hz⟩).2
    · intro hw
      refine ⟨(e.symm ⟨w, hw⟩ : ℂ), (e.symm ⟨w, hw⟩).2, ?_⟩
      rw [hF_eq, e.apply_symm_apply]
  have hcont : ContinuousOn F (Metric.sphere (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun z ↦ (hF_eq z).symm
  have hinj : InjOn F (Metric.sphere (0 : ℂ) 1) := by
    intro z hz z' hz' hEq
    rw [hF_eq ⟨z, hz⟩, hF_eq ⟨z', hz'⟩] at hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  exact ⟨F, isBergJordanCurve_of_continuousOn_injOn himg hcont hinj, hF_eq⟩

/-- A subset $S \subseteq \mathbb{C}$ is the image of some Berg Jordan curve if and only if it is
a topological Jordan curve (`TauCeti.IsJordanCurve`). -/
theorem exists_isBergJordanCurve_iff_isJordanCurve {S : Set ℂ} :
    (∃ F : ℂ → ℂ, IsBergJordanCurve S F) ↔ TauCeti.IsJordanCurve S := by
  refine ⟨fun ⟨_, h⟩ ↦ h.isJordanCurve, fun hJ ↦ ?_⟩
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hJ
  obtain ⟨F, hB, -⟩ :=
    exists_isBergJordanCurve_of_homeomorph (Circle.homeomorphSphere.symm.trans e.symm)
  exact ⟨F, hB⟩

end BergJordanCurve

end Papers.arxiv_2502_09784
