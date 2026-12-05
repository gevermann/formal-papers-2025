module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fraser Aidan Kelvin Sanders, "Contact
   geometry in infinite dimensions", arXiv:2512.15389, https://arxiv.org/abs/2512.15389.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Contact.Flat
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

/-!
# Core Definitions and Appendix Lemmata for Infinite-Dimensional Contact Geometry

This module formalizes the foundational linear-algebraic, topological-vector-space, and
manifold-level definitions of Fraser A.K. Sanders, *Contact geometry in infinite dimensions*
(`arXiv:2512.15389`), together with all results of Appendix A (`910_Useful_Lemmata.tex`):

- Weakly and strongly symplectic topological vector spaces (Definition 2.13).
- Codimension of a subspace and the Codimension Lemma (Definition A.1, Lemma A.2).
- Split short exact sequences in topological vector spaces and splitting of
  `0 → ker λ → E → ℝ → 0` (Definition A.3, Lemma A.4).
- Continuous dual of a direct sum `(V × W)' ≃ₗ[ℝ] V' × W'` (Lemma A.5).
- Direct sums of weakly and strongly symplectic topological vector spaces (Lemmas A.6, A.7).
- Shared manifold-level distributions (`horizontalDist`, `verticalDist`,
  `almostContactHorizontal`, `almostContactVertical`, `cocontactHorT`, `cocontactHorZ`,
  `cocontactHorTZ`, `cocontactVerT`, `cocontactVerZ`) and flat maps (`almostContactFlat`,
  `cocontactFlat`) for Sections 3, 4, 5, and 6.
-/

public section

noncomputable section

open Module Submodule TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2512_15389

/-! ### Section 2 & Appendix A: Linear Algebra and Topological Vector Spaces -/

section LinearAlgebra

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Definition A.1: The **codimension** of a subspace `V ≤ W` is the vector-space dimension
(cardinal rank) of the quotient `W ⧸ V`. -/
def codim (V : Submodule ℝ W) : Cardinal :=
  Module.rank ℝ (W ⧸ V)

theorem codim_def (V : Submodule ℝ W) : codim V = Module.rank ℝ (W ⧸ V) := (rfl)

/-- The finite codimension (`finrank ℝ (W ⧸ V)`) of a subspace `V ≤ W`. -/
def fincodim (V : Submodule ℝ W) : ℕ :=
  Module.finrank ℝ (W ⧸ V)

theorem fincodim_def (V : Submodule ℝ W) : fincodim V = Module.finrank ℝ (W ⧸ V) := (rfl)

/-- The quotient map restricted to `U` is injective whenever `U ⊓ V = ⊥`. -/
theorem mkQ_restrict_injective {U V : Submodule ℝ W} (hUV : U ⊓ V = ⊥) :
    Function.Injective (V.mkQ.comp U.subtype) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have huV : (u : W) ∈ V := (Submodule.Quotient.mk_eq_zero V).1 hu
  have huBot : (u : W) ∈ U ⊓ V := ⟨u.2, huV⟩
  rw [hUV] at huBot
  exact Subtype.ext huBot

/-- Lemma A.2 (Part 1, Codimension Lemma): If `U ⊓ V = ⊥`, then `dim U ≤ codim_W V`. -/
theorem codimension_lemma_le {U V : Submodule ℝ W} (hUV : U ⊓ V = ⊥) :
    Module.rank ℝ U ≤ codim V :=
  LinearMap.rank_le_of_injective (V.mkQ.comp U.subtype) (mkQ_restrict_injective hUV)

/-- Lemma A.2 (Part 2, Codimension Lemma): If `U ⊓ V = ⊥`, `W ⧸ V` is finite-dimensional, and
`finrank ℝ U = fincodim V`, then `W = U ⊕ V` (i.e. `IsCompl U V`). -/
theorem codimension_lemma_isCompl {U V : Submodule ℝ W} (hUV : U ⊓ V = ⊥)
    [FiniteDimensional ℝ (W ⧸ V)] (hdim : Module.finrank ℝ U = fincodim V) :
    IsCompl U V := by
  have hinj : Function.Injective (V.mkQ.comp U.subtype) := mkQ_restrict_injective hUV
  have hfinU : FiniteDimensional ℝ U :=
    Module.Finite.of_injective (V.mkQ.comp U.subtype) hinj
  have hrange : LinearMap.range (V.mkQ.comp U.subtype) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [LinearMap.finrank_range_of_inj hinj, hdim, fincodim_def]
  have hsurj : Function.Surjective (V.mkQ.comp U.subtype) :=
    LinearMap.range_eq_top.1 hrange
  refine ⟨disjoint_iff.2 hUV, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro w _
  obtain ⟨u, hu⟩ := hsurj (V.mkQ w)
  have hsub : (u : W) - w ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero V]
    change V.mkQ ((u : W) - w) = 0
    rw [map_sub, sub_eq_zero]
    exact hu
  have hmem : w = (u : W) + -((u : W) - w) := by abel
  rw [hmem]
  exact Submodule.add_mem_sup u.2 (V.neg_mem hsub)

/-- Corollary of Lemma A.2: If `U ⊓ V = ⊥` and `W ⧸ V` is finite-dimensional, then
`finrank ℝ U ≤ fincodim V`. -/
theorem codimension_lemma_finrank_le {U V : Submodule ℝ W} (hUV : U ⊓ V = ⊥)
    [FiniteDimensional ℝ (W ⧸ V)] :
    Module.finrank ℝ U ≤ fincodim V :=
  LinearMap.finrank_le_finrank_of_injective (mkQ_restrict_injective hUV)

/-- If `U` and `V` are complementary (`IsCompl U V`), then `codim V = Module.rank ℝ U`. -/
theorem codim_eq_rank_of_isCompl {U V : Submodule ℝ W} (h : IsCompl U V) :
    codim V = Module.rank ℝ U := by
  have hbij : Function.Bijective (V.mkQ.comp U.subtype) := by
    refine ⟨mkQ_restrict_injective (disjoint_iff.1 h.disjoint), ?_⟩
    intro q
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective V q
    have hw : w ∈ U ⊔ V := by rw [h.sup_eq_top]; trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    refine ⟨⟨u, hu⟩, ?_⟩
    change V.mkQ u = V.mkQ (u + v)
    have hv0 : V.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero V).2 hv
    rw [map_add, hv0, add_zero]
  exact (LinearEquiv.ofBijective (V.mkQ.comp U.subtype) hbij).rank_eq.symm

end LinearAlgebra

/-! ### Appendix A: Split Short Exact Sequences and Symplectic Direct Sums in TVSs -/

section TopologicalVectorSpaces

/-- Definition A.3 (TVS specialization): A short exact sequence `0 → A → B → C → 0` of continuous
linear maps between real topological vector spaces splits if there exist continuous linear
retraction `f : B →L[ℝ] A` and section `g : C →L[ℝ] B` with `f ∘ i = id_A` and `p ∘ g = id_C`. -/
structure IsSplitShortExactTVS {A B C : Type*}
    [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℝ C] [TopologicalSpace C]
    (i : A →L[ℝ] B) (p : B →L[ℝ] C) : Prop where
  injective_left : Function.Injective i
  surjective_right : Function.Surjective p
  exact_middle : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap
  exists_retraction : ∃ f : B →L[ℝ] A, f.comp i = ContinuousLinearMap.id ℝ A
  exists_section : ∃ g : C →L[ℝ] B, p.comp g = ContinuousLinearMap.id ℝ C

/-- Lemma A.4 (Part 1): For any real topological vector space `E` (in particular any Fréchet
space) and any nonzero continuous linear functional `λ : E →L[ℝ] ℝ`, the short exact sequence
`0 → ker λ → E → ℝ → 0` splits in the category of topological vector spaces. -/
theorem ker_continuousLinearMap_split_shortExact {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (lam : E →L[ℝ] ℝ) (hlam : lam ≠ 0) :
    IsSplitShortExactTVS (LinearMap.ker lam.toLinearMap).subtypeL lam := by
  have hex : ∃ v : E, lam v = 1 := by
    by_contra h
    push Not at h
    apply hlam
    ext x
    by_contra hx
    exact h ((lam x)⁻¹ • x) (by simp [map_smul, inv_mul_cancel₀ hx])
  obtain ⟨v, hv⟩ := hex
  let proj : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - lam.smulRight v
  have hproj_mem : ∀ x : E, proj x ∈ LinearMap.ker lam.toLinearMap := by
    intro x
    simp [proj, hv]
  let f : E →L[ℝ] LinearMap.ker lam.toLinearMap := proj.codRestrict _ hproj_mem
  let g : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  refine ⟨Subtype.val_injective, ?_, ?_, ⟨f, ?_⟩, ⟨g, ?_⟩⟩
  · intro r
    exact ⟨r • v, by simp [hv]⟩
  · ext x
    simp [LinearMap.mem_ker]
  · ext x
    simp [f, proj]
  · ext
    simp [g, hv]

/-- Lemma A.4 (Part 2): For any real topological vector space `E` (in particular any Fréchet
space) and nonzero `λ : E →L[ℝ] ℝ`, `E ≃L[ℝ] ker λ × ℝ`. -/
def continuousLinearEquiv_ker_prod_real {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (lam : E →L[ℝ] ℝ) {v : E} (hv : lam v = 1) :
    E ≃L[ℝ] LinearMap.ker lam.toLinearMap × ℝ := by
  let proj : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - lam.smulRight v
  have hproj_mem : ∀ x : E, proj x ∈ LinearMap.ker lam.toLinearMap := fun x ↦ by
    simp [proj, hv]
  let P : E →L[ℝ] LinearMap.ker lam.toLinearMap := proj.codRestrict _ hproj_mem
  let toFun : E →L[ℝ] LinearMap.ker lam.toLinearMap × ℝ := P.prod lam
  let invFun : LinearMap.ker lam.toLinearMap × ℝ →L[ℝ] E :=
    (LinearMap.ker lam.toLinearMap).subtypeL.comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      (ContinuousLinearMap.snd ℝ _ ℝ).smulRight v
  exact
    { toLinearMap := toFun.toLinearMap
      invFun := invFun
      left_inv := fun y ↦ by
        change (y - lam y • v) + lam y • v = y
        abel
      right_inv := fun ⟨x, r⟩ ↦ by
        ext
        · change (x : E) + r • v - lam ((x : E) + r • v) • v = x
          simp [map_add, hv]
        · change lam ((x : E) + r • v) = r
          simp [map_add, hv]
      continuous_toFun := toFun.continuous
      continuous_invFun := invFun.continuous }

@[simp]
theorem continuousLinearEquiv_ker_prod_real_apply {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (lam : E →L[ℝ] ℝ) {v : E} (hv : lam v = 1) (y : E) :
    continuousLinearEquiv_ker_prod_real lam hv y =
      (⟨y - lam y • v, by simp [hv]⟩, lam y) := (rfl)

@[simp]
theorem continuousLinearEquiv_ker_prod_real_symm_apply {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (lam : E →L[ℝ] ℝ) {v : E} (hv : lam v = 1)
    (p : LinearMap.ker lam.toLinearMap × ℝ) :
    (continuousLinearEquiv_ker_prod_real lam hv).symm p = (p.1 : E) + p.2 • v := (rfl)

/-- Lemma A.4 (combined): For any real topological vector space `E` (including any Fréchet
space) and nonzero continuous linear functional `lam : E →L[ℝ] ℝ`, the short exact sequence
`0 → ker lam → E → ℝ → 0` splits in TVSs and `E ≃L[ℝ] ker lam × ℝ`. -/
theorem tvs_ker_split_and_equiv {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (lam : E →L[ℝ] ℝ) (hlam : lam ≠ 0) :
    IsSplitShortExactTVS (LinearMap.ker lam.toLinearMap).subtypeL lam ∧
      Nonempty (E ≃L[ℝ] LinearMap.ker lam.toLinearMap × ℝ) := by
  have hex : ∃ v : E, lam v = 1 := by
    by_contra h
    push Not at h
    apply hlam
    ext x
    by_contra hx
    exact h ((lam x)⁻¹ • x) (by simp [map_smul, inv_mul_cancel₀ hx])
  obtain ⟨v, hv⟩ := hex
  exact ⟨ker_continuousLinearMap_split_shortExact lam hlam,
    ⟨continuousLinearEquiv_ker_prod_real lam hv⟩⟩

/-- Lemma A.5: Continuous dual of a direct sum `(V × W)' ≃ₗ[ℝ] V' × W'`. -/
def strongDual_prod_equiv (V W : Type*)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] :
    StrongDual ℝ (V × W) ≃ₗ[ℝ] StrongDual ℝ V × StrongDual ℝ W where
  toFun φ := (φ.comp (ContinuousLinearMap.inl ℝ V W), φ.comp (ContinuousLinearMap.inr ℝ V W))
  invFun fg := fg.1.coprod fg.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    change φ (v, 0) + φ (0, w) = φ (v, w)
    rw [← map_add]
    simp
  right_inv fg := by
    ext v <;> simp

@[simp]
theorem strongDual_prod_equiv_apply {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (φ : StrongDual ℝ (V × W)) :
    strongDual_prod_equiv V W φ =
      (φ.comp (ContinuousLinearMap.inl ℝ V W), φ.comp (ContinuousLinearMap.inr ℝ V W)) := (rfl)

@[simp]
theorem strongDual_prod_equiv_symm_apply {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (f : StrongDual ℝ V) (g : StrongDual ℝ W) (v : V) (w : W) :
    (strongDual_prod_equiv V W).symm (f, g) (v, w) = f v + g w := (rfl)

/-- Definition 2.13 (Weakly symplectic TVS): A continuous alternating bilinear form
`Ω : E →ₗ[ℝ] StrongDual ℝ E` (induced by a jointly continuous bilinear form `E × E → ℝ`) is
**weakly symplectic** when it is antisymmetric and its flat map `v ↦ Ω v` is injective. -/
structure IsWeaklySymplecticForm {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (Ω : E →ₗ[ℝ] StrongDual ℝ E) : Prop where
  antisymm : ∀ v w : E, Ω v w = -Ω w v
  injective : Function.Injective Ω

/-- Definition 2.13 (Strongly symplectic TVS): An alternating bilinear form `Ω : E →ₗ[ℝ] E'` is
**strongly symplectic** when it is antisymmetric and its flat map `E → E'` is bijective
(hence an isomorphism onto the continuous dual). -/
structure IsStronglySymplecticForm {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (Ω : E →ₗ[ℝ] StrongDual ℝ E) : Prop where
  antisymm : ∀ v w : E, Ω v w = -Ω w v
  bijective : Function.Bijective Ω

theorem IsStronglySymplecticForm.toWeakly {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {Ω : E →ₗ[ℝ] StrongDual ℝ E} (h : IsStronglySymplecticForm Ω) :
    IsWeaklySymplecticForm Ω :=
  ⟨h.antisymm, h.bijective.1⟩

/-- The direct sum bilinear form `(v, w) ↦ ((v', w') ↦ Ω₁ v v' + Ω₂ w w')` on `V × W`, defined
for arbitrary real topological vector spaces `V` and `W`. -/
def prodSymplecticForm {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (Ω₁ : V →ₗ[ℝ] StrongDual ℝ V) (Ω₂ : W →ₗ[ℝ] StrongDual ℝ W) :
    (V × W) →ₗ[ℝ] StrongDual ℝ (V × W) where
  toFun p := (Ω₁ p.1).coprod (Ω₂ p.2)
  map_add' p q := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    simp only [ContinuousLinearMap.coprod_apply, Prod.fst_add, Prod.snd_add, map_add]
    change (Ω₁ p.1 v + Ω₁ q.1 v) + (Ω₂ p.2 w + Ω₂ q.2 w) =
      (Ω₁ p.1 v + Ω₂ p.2 w) + (Ω₁ q.1 v + Ω₂ q.2 w)
    ring
  map_smul' c p := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    simp only [ContinuousLinearMap.coprod_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
      map_smul]
    change c * Ω₁ p.1 v + c * Ω₂ p.2 w = c * (Ω₁ p.1 v + Ω₂ p.2 w)
    ring

@[simp]
theorem prodSymplecticForm_apply {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (Ω₁ : V →ₗ[ℝ] StrongDual ℝ V) (Ω₂ : W →ₗ[ℝ] StrongDual ℝ W)
    (p q : V × W) :
    prodSymplecticForm Ω₁ Ω₂ p q = Ω₁ p.1 q.1 + Ω₂ p.2 q.2 := (rfl)

/-- Lemma A.6: The direct sum of two weakly symplectic topological vector spaces is weakly
symplectic. -/
theorem isWeaklySymplecticForm_prod {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {Ω₁ : V →ₗ[ℝ] StrongDual ℝ V} {Ω₂ : W →ₗ[ℝ] StrongDual ℝ W}
    (h₁ : IsWeaklySymplecticForm Ω₁) (h₂ : IsWeaklySymplecticForm Ω₂) :
    IsWeaklySymplecticForm (prodSymplecticForm Ω₁ Ω₂) where
  antisymm p q := by
    simp only [prodSymplecticForm_apply, h₁.antisymm p.1 q.1, h₂.antisymm p.2 q.2]
    ring
  injective := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, w⟩ hvw
    have hv : Ω₁ v = 0 := by
      ext v'
      have h := ContinuousLinearMap.ext_iff.1 hvw (v', 0)
      simpa [prodSymplecticForm_apply] using h
    have hw : Ω₂ w = 0 := by
      ext w'
      have h := ContinuousLinearMap.ext_iff.1 hvw (0, w')
      simpa [prodSymplecticForm_apply] using h
    exact Prod.ext (h₁.injective (hv.trans (map_zero Ω₁).symm))
      (h₂.injective (hw.trans (map_zero Ω₂).symm))

/-- Lemma A.7: The direct sum of two strongly symplectic topological vector spaces is strongly
symplectic. -/
theorem isStronglySymplecticForm_prod {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {Ω₁ : V →ₗ[ℝ] StrongDual ℝ V} {Ω₂ : W →ₗ[ℝ] StrongDual ℝ W}
    (h₁ : IsStronglySymplecticForm Ω₁) (h₂ : IsStronglySymplecticForm Ω₂) :
    IsStronglySymplecticForm (prodSymplecticForm Ω₁ Ω₂) where
  antisymm := (isWeaklySymplecticForm_prod h₁.toWeakly h₂.toWeakly).antisymm
  bijective := by
    refine ⟨(isWeaklySymplecticForm_prod h₁.toWeakly h₂.toWeakly).injective, ?_⟩
    intro α
    obtain ⟨v, hv⟩ := h₁.bijective.2 (α.comp (ContinuousLinearMap.inl ℝ V W))
    obtain ⟨w, hw⟩ := h₂.bijective.2 (α.comp (ContinuousLinearMap.inr ℝ V W))
    refine ⟨(v, w), ?_⟩
    apply ContinuousLinearMap.ext
    rintro ⟨v', w'⟩
    simp only [prodSymplecticForm_apply]
    have hv' := ContinuousLinearMap.ext_iff.1 hv v'
    have hw' := ContinuousLinearMap.ext_iff.1 hw w'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply] at hv' hw'
    rw [hv', hw', ← map_add]
    simp

end TopologicalVectorSpaces

/-! ### Manifold-Level Distributions, Flat Maps, and Geometric Structures -/

section ManifoldStructures

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **horizontal distribution** `ℋ = ker η` of a smooth 1-form `η`. -/
def horizontalDist (η : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  η.kerDistribution x

theorem horizontalDist_def (η : SmoothForm I M ℝ 1) (x : M) :
    horizontalDist η x = η.kerDistribution x := (rfl)

@[simp]
theorem mem_horizontalDist {η : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ horizontalDist η x ↔ η.1 x ![v] = 0 :=
  SmoothForm.mem_kerDistribution

/-- The **vertical distribution** `𝒱 = ker dη` of a smooth 1-form `η`. -/
def verticalDist (η : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker ((mextDerivₗ I 1 η).bilinFormAt x)

theorem verticalDist_def (η : SmoothForm I M ℝ 1) (x : M) :
    verticalDist η x = LinearMap.ker ((mextDerivₗ I 1 η).bilinFormAt x) := (rfl)

@[simp]
theorem mem_verticalDist {η : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ verticalDist η x ↔ ∀ w : TangentSpace I x, mextDeriv η.1 x ![v, w] = 0 := by
  simp only [verticalDist, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
  refine forall_congr' fun w ↦ ?_
  rw [← SmoothForm.mextDeriv_eq_bilinFormAt]

/-- A smooth 2-form `σ` is **pointwise degenerate** when `ker σ_x ≠ ⊥` at every `x ∈ M`. -/
def IsPointwiseDegenerate (σ : SmoothTwoForm I M) : Prop :=
  ∀ x : M, LinearMap.ker (σ.bilinFormAt x) ≠ ⊥

theorem isPointwiseDegenerate_def (σ : SmoothTwoForm I M) :
    IsPointwiseDegenerate σ ↔ ∀ x : M, LinearMap.ker (σ.bilinFormAt x) ≠ ⊥ := (Iff.rfl)

theorem isPointwiseDegenerate_iff (σ : SmoothTwoForm I M) :
    IsPointwiseDegenerate σ ↔
      ∀ x : M, ∃ v : TangentSpace I x, v ≠ 0 ∧ ∀ w : TangentSpace I x, σ.eval₂ x v w = 0 := by
  simp only [IsPointwiseDegenerate, ne_eq, Submodule.eq_bot_iff, not_forall]
  refine forall_congr' fun x ↦ ?_
  constructor
  · rintro ⟨v, hv, hne⟩
    refine ⟨v, hne, fun w ↦ ?_⟩
    have := LinearMap.ext_iff.1 (LinearMap.mem_ker.1 hv) w
    simpa [SmoothForm.bilinFormAt_apply] using this
  · rintro ⟨v, hne, hv⟩
    refine ⟨v, LinearMap.mem_ker.2 ?_, hne⟩
    ext w
    simpa [SmoothForm.bilinFormAt_apply] using hv w

/-- A smooth 2-form `σ` is **weakly non-degenerate** on a pointwise distribution `D`. -/
def WeaklyNondegenerateOn (σ : SmoothTwoForm I M)
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, ∀ v ∈ D x, (∀ w ∈ D x, σ.eval₂ x v w = 0) → v = 0

theorem weaklyNondegenerateOn_iff (σ : SmoothTwoForm I M)
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) :
    WeaklyNondegenerateOn σ D ↔
      ∀ x : M, ∀ v ∈ D x, (∀ w ∈ D x, σ.eval₂ x v w = 0) → v = 0 := (Iff.rfl)

/-- The restriction of a 2-form `σ` to a subspace `D x` as a linear map `D x →ₗ[ℝ] (D x)'`. -/
def restrictFlat (σ : SmoothTwoForm I M) (D : (x : M) → Submodule ℝ (TangentSpace I x)) (x : M) :
    D x →ₗ[ℝ] StrongDual ℝ (D x) where
  toFun v := (σ.flat x v).comp (D x).subtypeL
  map_add' u v := by
    ext w
    simp [map_add]
  map_smul' c v := by
    ext w
    simp [map_smul]

@[simp]
theorem restrictFlat_apply (σ : SmoothTwoForm I M)
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) (x : M) (v w : D x) :
    restrictFlat σ D x v w = σ.eval₂ x v w := by
  simp [restrictFlat, SmoothTwoForm.flat_apply]

/-- A smooth 2-form `σ` is **strongly non-degenerate** on a distribution `D` when its restricted
flat map `D x → (D x)'` is bijective at every point `x ∈ M`. -/
def StronglyNondegenerateOn (σ : SmoothTwoForm I M)
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x : M, Function.Bijective (restrictFlat σ D x)

theorem stronglyNondegenerateOn_iff (σ : SmoothTwoForm I M)
    (D : (x : M) → Submodule ℝ (TangentSpace I x)) :
    StronglyNondegenerateOn σ D ↔
      ∀ x : M, Function.Bijective (restrictFlat σ D x) := (Iff.rfl)

/-- Definition 3.3 / 3.11: A smooth 1-form `η` is a **weakly contact form** when `dη` is
pointwise degenerate and `η` satisfies the contact condition (`IsCompl ℋ 𝒱`, equivalently
`η.IsContactForm`). -/
structure IsWeaklyContactForm (η : SmoothForm I M ℝ 1) : Prop where
  degenerate : IsPointwiseDegenerate (mextDerivₗ I 1 η)
  isContactForm : η.IsContactForm

/-- Definition 3.11: A weakly contact form `η` is a **strongly contact form** when `dη` is
strongly non-degenerate on `ℋ = ker η`. -/
structure IsStronglyContactForm (η : SmoothForm I M ℝ 1) : Prop
    extends IsWeaklyContactForm η where
  stronglyNondegenerate : StronglyNondegenerateOn (mextDerivₗ I 1 η) (horizontalDist η)

/-! #### Almost Contact and Cosymplectic Structures (Section 6.1) -/

/-- The horizontal distribution `ℋ = ker θ` of an almost contact pair `(θ, σ)`. -/
def almostContactHorizontal (θ : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  θ.kerDistribution x

theorem almostContactHorizontal_def (θ : SmoothForm I M ℝ 1) (x : M) :
    almostContactHorizontal θ x = θ.kerDistribution x := (rfl)

@[simp]
theorem mem_almostContactHorizontal {θ : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ almostContactHorizontal θ x ↔ θ.1 x ![v] = 0 :=
  SmoothForm.mem_kerDistribution

/-- The vertical distribution `𝒱 = ker σ` of an almost contact pair `(θ, σ)`. -/
def almostContactVertical (σ : SmoothTwoForm I M) (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (σ.bilinFormAt x)

theorem almostContactVertical_def (σ : SmoothTwoForm I M) (x : M) :
    almostContactVertical σ x = LinearMap.ker (σ.bilinFormAt x) := (rfl)

@[simp]
theorem mem_almostContactVertical {σ : SmoothTwoForm I M} {x : M} {v : TangentSpace I x} :
    v ∈ almostContactVertical σ x ↔ ∀ w : TangentSpace I x, σ.eval₂ x v w = 0 := by
  simp only [almostContactVertical, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    SmoothForm.bilinFormAt_apply]

/-- The almost contact flat map `♭_{θ, σ}(v) = ι_v σ + θ(v) θ` at `x ∈ M`. -/
def almostContactFlat (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) (x : M) :
    TangentSpace I x →L[ℝ] StrongDual ℝ (TangentSpace I x) :=
  σ.flat x + (SmoothForm.degreeOneEquiv θ x).smulRight (SmoothForm.degreeOneEquiv θ x)

@[simp]
theorem almostContactFlat_apply (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M)
    (x : M) (v w : TangentSpace I x) :
    almostContactFlat θ σ x v w = σ.eval₂ x v w + θ.1 x ![v] * θ.1 x ![w] := by
  simp [almostContactFlat, SmoothTwoForm.flat_apply]

/-- Definition 6.2 (Almost contact structure): `(θ, σ)` with `σ` pointwise degenerate and
`TM = ℋ ⊕ 𝒱`. -/
structure IsAlmostContact (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) : Prop where
  degenerate : IsPointwiseDegenerate σ
  isCompl : ∀ x : M, IsCompl (almostContactHorizontal θ x) (almostContactVertical σ x)

/-- Definition 6.2 (Cosymplectic structure): An almost contact structure `(θ, σ)` for which both
`θ` and `σ` are closed (`dθ = 0`, `dσ = 0`). -/
structure IsCosymplectic (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) : Prop
    extends IsAlmostContact θ σ where
  theta_closed : θ.IsClosed
  omega_closed : σ.IsClosed

/-! #### Cocontact Structures (Section 6.2) -/

/-- `ℋ_t = ker θ`. -/
def cocontactHorT (θ : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  θ.kerDistribution x

theorem cocontactHorT_def (θ : SmoothForm I M ℝ 1) (x : M) :
    cocontactHorT θ x = θ.kerDistribution x := (rfl)

@[simp]
theorem mem_cocontactHorT {θ : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ cocontactHorT θ x ↔ θ.1 x ![v] = 0 :=
  SmoothForm.mem_kerDistribution

/-- `ℋ_z = ker η`. -/
def cocontactHorZ (η : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  η.kerDistribution x

theorem cocontactHorZ_def (η : SmoothForm I M ℝ 1) (x : M) :
    cocontactHorZ η x = η.kerDistribution x := (rfl)

@[simp]
theorem mem_cocontactHorZ {η : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ cocontactHorZ η x ↔ η.1 x ![v] = 0 :=
  SmoothForm.mem_kerDistribution

/-- `ℋ_{tz} = ker θ ∩ ker η`. -/
def cocontactHorTZ (θ η : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  cocontactHorT θ x ⊓ cocontactHorZ η x

theorem cocontactHorTZ_def (θ η : SmoothForm I M ℝ 1) (x : M) :
    cocontactHorTZ θ η x = cocontactHorT θ x ⊓ cocontactHorZ η x := (rfl)

/-- `𝒱_t = ker dη ∩ ker η`. -/
def cocontactVerT (η : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  verticalDist η x ⊓ cocontactHorZ η x

theorem cocontactVerT_def (η : SmoothForm I M ℝ 1) (x : M) :
    cocontactVerT η x = verticalDist η x ⊓ cocontactHorZ η x := (rfl)

/-- `𝒱_z = ker dη ∩ ker θ`. -/
def cocontactVerZ (θ η : SmoothForm I M ℝ 1) (x : M) : Submodule ℝ (TangentSpace I x) :=
  verticalDist η x ⊓ cocontactHorT θ x

theorem cocontactVerZ_def (θ η : SmoothForm I M ℝ 1) (x : M) :
    cocontactVerZ θ η x = verticalDist η x ⊓ cocontactHorT θ x := (rfl)

@[simp]
theorem mem_cocontactHorTZ {θ η : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ cocontactHorTZ θ η x ↔ θ.1 x ![v] = 0 ∧ η.1 x ![v] = 0 := by
  simp [cocontactHorTZ, cocontactHorT, cocontactHorZ]

@[simp]
theorem mem_cocontactVerT {η : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ cocontactVerT η x ↔
      (∀ w : TangentSpace I x, mextDeriv η.1 x ![v, w] = 0) ∧ η.1 x ![v] = 0 := by
  simp [cocontactVerT, cocontactHorZ]

@[simp]
theorem mem_cocontactVerZ {θ η : SmoothForm I M ℝ 1} {x : M} {v : TangentSpace I x} :
    v ∈ cocontactVerZ θ η x ↔
      (∀ w : TangentSpace I x, mextDeriv η.1 x ![v, w] = 0) ∧ θ.1 x ![v] = 0 := by
  simp [cocontactVerZ, cocontactHorT]

/-- The cocontact flat map `♭_{θ, η}(v) = θ(v) θ + ι_v dη + η(v) η` at `x ∈ M`. -/
def cocontactFlat (θ η : SmoothForm I M ℝ 1) (x : M) :
    TangentSpace I x →L[ℝ] StrongDual ℝ (TangentSpace I x) :=
  (SmoothForm.degreeOneEquiv θ x).smulRight (SmoothForm.degreeOneEquiv θ x) +
    SmoothTwoForm.flat (mextDerivₗ I 1 η) x +
    (SmoothForm.degreeOneEquiv η x).smulRight (SmoothForm.degreeOneEquiv η x)

@[simp]
theorem cocontactFlat_apply (θ η : SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    cocontactFlat θ η x v w =
      θ.1 x ![v] * θ.1 x ![w] + mextDeriv η.1 x ![v, w] + η.1 x ![v] * η.1 x ![w] := by
  simp [cocontactFlat, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]

/-- Internal 3-way direct sum `T_x M = ℋ_{tz} ⊕ 𝒱_t ⊕ 𝒱_z`. -/
def IsCocontactSplitting (θ η : SmoothForm I M ℝ 1) (x : M) : Prop :=
  IsCompl (cocontactHorTZ θ η x) (cocontactVerT η x ⊔ cocontactVerZ θ η x) ∧
    Disjoint (cocontactVerT η x) (cocontactVerZ θ η x)

theorem isCocontactSplitting_iff (θ η : SmoothForm I M ℝ 1) (x : M) :
    IsCocontactSplitting θ η x ↔
      IsCompl (cocontactHorTZ θ η x) (cocontactVerT η x ⊔ cocontactVerZ θ η x) ∧
        Disjoint (cocontactVerT η x) (cocontactVerZ θ η x) := (Iff.rfl)

/-- Definition 6.7 (Repaired Cocontact structure): `θ` is closed, both vertical line
distributions `𝒱_t` and `𝒱_z` are pointwise nontrivial, and `TM = ℋ_{tz} ⊕ 𝒱_t ⊕ 𝒱_z`. -/
structure IsCocontact (θ η : SmoothForm I M ℝ 1) : Prop where
  theta_closed : θ.IsClosed
  verT_nontrivial : ∀ x : M, cocontactVerT η x ≠ ⊥
  verZ_nontrivial : ∀ x : M, cocontactVerZ θ η x ≠ ⊥
  splitting : ∀ x : M, IsCocontactSplitting θ η x

end ManifoldStructures

end Papers.arxiv_2512_15389
