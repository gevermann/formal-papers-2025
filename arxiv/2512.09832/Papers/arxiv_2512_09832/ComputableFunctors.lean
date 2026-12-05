module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.TuringOperators

/-!
# Computable Functors, CBF-Reducibility, and BBF-Reducibility

This module formalizes Definitions 4.4–4.7 (`ComputableFunctor`, `EffectiveIso`, `CBFReducible`,
`OnTopCBF`, `BorelFunctor`, `BorelIso`, `BBFReducible`, `OnTopBBF`), transitivity of
CBF-reducibility, the hierarchy `CBF → BBF → Borel`, automorphism group preservation under
BBF-reducibility (`BBFReducible.exists_autGroup_iso`), and Fact (b)
(`cbfReducible_freeClass_compl`).
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

/-! ### 6. Computable functors, effective isomorphisms, and CBF-reducibility (Defs 4.4–4.7) -/

section ComputableFunctors

/-- Isomorphism closure of a class of configurations `S`. -/
@[expose] def isoClosure {L : Language.{0, 0}} [L.IsRelational]
    (S : Set (RelationalConfiguration L ℕ)) : Set (RelationalConfiguration L ℕ) :=
  {d | ∃ c ∈ S, isoSetoid L ℕ c d}

theorem subset_isoClosure {L : Language.{0, 0}} [L.IsRelational]
    (S : Set (RelationalConfiguration L ℕ)) : S ⊆ isoClosure S :=
  fun c hc => ⟨c, hc, (isoSetoid L ℕ).refl c⟩

theorem isoClosure_subset_of_isomorphismInvariant {L : Language.{0, 0}} [L.IsRelational]
    {S D : Set (RelationalConfiguration L ℕ)} (hSD : S ⊆ D) (hD : IsomorphismInvariant D) :
    isoClosure S ⊆ D := by
  rintro d ⟨c, hc, hcd⟩
  exact (isomorphismInvariant_iff.mp hD) hcd (hSD hc)

theorem isomorphismInvariant_isoClosure {L : Language.{0, 0}} [L.IsRelational]
    (S : Set (RelationalConfiguration L ℕ)) : IsomorphismInvariant (isoClosure S) := by
  rw [isomorphismInvariant_iff]
  rintro d e hde ⟨c, hc, hcd⟩
  exact ⟨c, hc, (isoSetoid L ℕ).trans hcd hde⟩

/-- The set of triple oracles `D(c) ⊕ f ⊕ D(d)` for isomorphisms `f : c ≅ d` in `C`. -/
@[expose] def isoOracleSet {L : Language.{0, 0}} [Encodable (Σ n, L.Relations n)]
    (C : Set (RelationalConfiguration L ℕ)) : Set (ℕ → ℕ) :=
  {O | ∃ c ∈ C, ∃ d ∈ C, ∃ f : Equiv.Perm ℕ, f • c = d ∧
    O = join3 (atomicDiag c) f (atomicDiag d)}

/-- **Definition 4.4 (`ComputableFunctor`)**: A computable functor `F : C → D` between classes of
countable structures, witnessed by Turing operators `Φ` (for objects) and `Φ_*` (for
isomorphisms). -/
structure ComputableFunctor {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    (C : Set (RelationalConfiguration L₁ ℕ))
    (D : Set (RelationalConfiguration L₂ ℕ)) where
  /-- Action on objects (structures on `ℕ`). -/
  obj : RelationalConfiguration L₁ ℕ → RelationalConfiguration L₂ ℕ
  /-- Action on isomorphisms `f : c ≅ d`. -/
  map : RelationalConfiguration L₁ ℕ → RelationalConfiguration L₁ ℕ → Equiv.Perm ℕ → Equiv.Perm ℕ
  /-- `obj` maps `C` into `D`. -/
  obj_mem : ∀ c ∈ C, obj c ∈ D
  /-- `map` carries isomorphisms `f : c ≅ d` to isomorphisms `F(f) : F(c) ≅ F(d)`. -/
  map_iso : ∀ c ∈ C, ∀ d ∈ C, ∀ f : Equiv.Perm ℕ, f • c = d → map c d f • obj c = obj d
  /-- Functoriality: preserves identity isomorphisms. -/
  map_id : ∀ c ∈ C, map c c 1 = 1
  /-- Functoriality: preserves composition of isomorphisms. -/
  map_comp : ∀ c ∈ C, ∀ d ∈ C, ∀ e ∈ C, ∀ f g : Equiv.Perm ℕ,
    f • c = d → g • d = e → map c e (g * f) = map d e g * map c d f
  /-- `obj` is witnessed by a Turing operator on atomic diagrams. -/
  obj_computable : ∃ Φ : (ℕ → ℕ) → (ℕ → ℕ), IsTuringOpOn (atomicDiag '' C) Φ ∧
    ∀ c ∈ C, Φ (atomicDiag c) = atomicDiag (obj c)
  /-- `map` is witnessed by a Turing operator on `D(c) ⊕ f ⊕ D(d)`. -/
  map_computable : ∃ Φs : (ℕ → ℕ) → (ℕ → ℕ), IsTuringOpOn (isoOracleSet C) Φs ∧
    ∀ c ∈ C, ∀ d ∈ C, ∀ f : Equiv.Perm ℕ, f • c = d →
      Φs (join3 (atomicDiag c) f (atomicDiag d)) = (map c d f : ℕ → ℕ)

namespace ComputableFunctor

variable {L₁ L₂ L₃ : Language.{0, 0}}
  [L₁.IsRelational] [L₂.IsRelational] [L₃.IsRelational]
  [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
  [Encodable (Σ n, L₃.Relations n)]

/-- The identity computable functor on `C`. -/
@[expose] def id (C : Set (RelationalConfiguration L₁ ℕ)) : ComputableFunctor C C where
  obj c := c
  map _ _ f := f
  obj_mem _ hc := hc
  map_iso _ _ _ _ _ hf := hf
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ _ _ _ := rfl
  obj_computable := ⟨_root_.id, IsTuringOpOn.id _, fun _ _ => rfl⟩
  map_computable := ⟨fun O n => O (2 * (2 * n) + 1), IsTuringOp.proj2_join3.toOn,
    fun _ _ _ _ _ _ => funext fun n => join3_proj2 _ _ _ n⟩

/-- Restricting the domain and widening the codomain of a computable functor. -/
@[expose] def restrict {C' C : Set (RelationalConfiguration L₁ ℕ)}
    {D D' : Set (RelationalConfiguration L₂ ℕ)}
    (F : ComputableFunctor C D) (hC : C' ⊆ C) (hD : D ⊆ D') : ComputableFunctor C' D' where
  obj := F.obj
  map := F.map
  obj_mem c hc := hD (F.obj_mem c (hC hc))
  map_iso c hc d hd f hf := F.map_iso c (hC hc) d (hC hd) f hf
  map_id c hc := F.map_id c (hC hc)
  map_comp c hc d hd e he f g hf hg := F.map_comp c (hC hc) d (hC hd) e (hC he) f g hf hg
  obj_computable :=
    let ⟨Φ, hΦ, heq⟩ := F.obj_computable
    ⟨Φ, hΦ.mono (Set.image_mono hC), fun c hc => heq c (hC hc)⟩
  map_computable :=
    let ⟨Φs, hΦs, heq⟩ := F.map_computable
    ⟨Φs, hΦs.mono (by
      rintro O ⟨c, hc, d, hd, f, hf, rfl⟩
      exact ⟨c, hC hc, d, hC hd, f, hf, rfl⟩),
      fun c hc d hd f hf => heq c (hC hc) d (hC hd) f hf⟩

/-- Composition of computable functors. -/
@[expose] def comp {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)}
    {E : Set (RelationalConfiguration L₃ ℕ)}
    (G : ComputableFunctor D E) (F : ComputableFunctor C D) : ComputableFunctor C E where
  obj c := G.obj (F.obj c)
  map c d f := G.map (F.obj c) (F.obj d) (F.map c d f)
  obj_mem c hc := G.obj_mem (F.obj c) (F.obj_mem c hc)
  map_iso c hc d hd f hf :=
    G.map_iso (F.obj c) (F.obj_mem c hc) (F.obj d) (F.obj_mem d hd) (F.map c d f)
      (F.map_iso c hc d hd f hf)
  map_id c hc := by
    rw [F.map_id c hc, G.map_id (F.obj c) (F.obj_mem c hc)]
  map_comp c hc d hd e he f g hf hg := by
    rw [F.map_comp c hc d hd e he f g hf hg,
      G.map_comp (F.obj c) (F.obj_mem c hc) (F.obj d) (F.obj_mem d hd)
        (F.obj e) (F.obj_mem e he) (F.map c d f) (F.map d e g)
        (F.map_iso c hc d hd f hf) (F.map_iso d hd e he g hg)]
  obj_computable := by
    obtain ⟨Φ, hΦ, hΦeq⟩ := F.obj_computable
    obtain ⟨Ψ, hΨ, hΨeq⟩ := G.obj_computable
    refine ⟨Ψ ∘ Φ, hΨ.comp hΦ ?_, fun c hc => by
      dsimp only [Function.comp_apply]
      rw [hΦeq c hc, hΨeq (F.obj c) (F.obj_mem c hc)]⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [hΦeq c hc]
    exact ⟨F.obj c, F.obj_mem c hc, rfl⟩
  map_computable := by
    obtain ⟨Φ, hΦ, hΦeq⟩ := F.obj_computable
    obtain ⟨Φs, hΦs, hΦseq⟩ := F.map_computable
    obtain ⟨Ψs, hΨs, hΨseq⟩ := G.map_computable
    have hp1 : IsTuringOpOn (isoOracleSet C) (fun O => Φ (fun n => O (2 * n))) :=
      hΦ.comp IsTuringOp.proj1_join3.toOn (by
        rintro _ ⟨c, hc, d, hd, f, _, rfl⟩
        exact ⟨c, hc, funext fun n => (join3_proj1 _ _ _ n).symm⟩)
    have hp3 : IsTuringOpOn (isoOracleSet C) (fun O => Φ (fun n => O (2 * (2 * n + 1) + 1))) :=
      hΦ.comp IsTuringOp.proj3_join3.toOn (by
        rintro _ ⟨c, hc, d, hd, f, _, rfl⟩
        exact ⟨d, hd, funext fun n => (join3_proj3 _ _ _ n).symm⟩)
    let J : (ℕ → ℕ) → (ℕ → ℕ) :=
      fun O => join3 (Φ (fun n => O (2 * n))) (Φs O) (Φ (fun n => O (2 * (2 * n + 1) + 1)))
    have hJ : IsTuringOpOn (isoOracleSet C) J := hp1.join3 hΦs hp3
    have hJmem : ∀ O ∈ isoOracleSet C, J O ∈ isoOracleSet D := by
      rintro _ ⟨c, hc, d, hd, f, hf, rfl⟩
      refine ⟨F.obj c, F.obj_mem c hc, F.obj d, F.obj_mem d hd, F.map c d f,
        F.map_iso c hc d hd f hf, ?_⟩
      have he1 : (fun n => join3 (atomicDiag c) (⇑f) (atomicDiag d) (2 * n)) = atomicDiag c :=
        funext fun n => join3_proj1 _ _ _ n
      have he3 : (fun n => join3 (atomicDiag c) (⇑f) (atomicDiag d) (2 * (2 * n + 1) + 1)) =
          atomicDiag d :=
        funext fun n => join3_proj3 _ _ _ n
      simp only [J, he1, he3, hΦeq c hc, hΦeq d hd, hΦseq c hc d hd f hf]
    refine ⟨Ψs ∘ J, hΨs.comp hJ hJmem, fun c hc d hd f hf => ?_⟩
    have he1 : (fun n => join3 (atomicDiag c) (⇑f) (atomicDiag d) (2 * n)) = atomicDiag c :=
      funext fun n => join3_proj1 _ _ _ n
    have he3 : (fun n => join3 (atomicDiag c) (⇑f) (atomicDiag d) (2 * (2 * n + 1) + 1)) =
      atomicDiag d :=
      funext fun n => join3_proj3 _ _ _ n
    dsimp only [Function.comp_apply, J]
    rw [he1, he3, hΦeq c hc, hΦeq d hd, hΦseq c hc d hd f hf]
    exact hΨseq (F.obj c) (F.obj_mem c hc) (F.obj d) (F.obj_mem d hd) (F.map c d f)
      (F.map_iso c hc d hd f hf)

theorem map_inv {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (F : ComputableFunctor C D) {c d : RelationalConfiguration L₁ ℕ} (hc : c ∈ C) (hd : d ∈ C)
    {f : Equiv.Perm ℕ} (hf : f • c = d) :
    F.map d c f⁻¹ = (F.map c d f)⁻¹ := by
  have hfinv : f⁻¹ • d = c := by rw [← hf, inv_smul_smul]
  have h1 : F.map d c f⁻¹ * F.map c d f = 1 := by
    rw [← F.map_comp c hc d hd c hc f f⁻¹ hf hfinv, inv_mul_cancel, F.map_id c hc]
  exact eq_inv_of_mul_eq_one_left h1

end ComputableFunctor

/-- **Definition 4.5 (`EffectiveIso`)**: An effective natural isomorphism `Λ : F ≅ G` between
computable functors `F, G : C → D`. -/
structure EffectiveIso {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)}
    (F G : ComputableFunctor C D) where
  /-- Component isomorphism `Λ^c : F(c) ≅ G(c)` for each `c ∈ C`. -/
  iso : RelationalConfiguration L₁ ℕ → Equiv.Perm ℕ
  /-- Each `Λ^c` is an isomorphism from `F(c)` to `G(c)`. -/
  iso_mem : ∀ c ∈ C, iso c • F.obj c = G.obj c
  /-- Naturality: `Λ^d ∘ F(f) = G(f) ∘ Λ^c` for every isomorphism `f : c ≅ d`. -/
  naturality : ∀ c ∈ C, ∀ d ∈ C, ∀ f : Equiv.Perm ℕ, f • c = d →
    iso d * F.map c d f = G.map c d f * iso c
  /-- `Λ` is witnessed by a Turing operator on `D(c)`. -/
  iso_computable : ∃ Λ : (ℕ → ℕ) → (ℕ → ℕ), IsTuringOpOn (atomicDiag '' C) Λ ∧
    ∀ c ∈ C, Λ (atomicDiag c) = (iso c : ℕ → ℕ)

/-- Narrow the codomain of `F : C → D` to `isoClosure (F.obj '' C)`. -/
@[expose] def ComputableFunctor.toIsoClosure {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (F : ComputableFunctor C D) : ComputableFunctor C (isoClosure (F.obj '' C)) where
  obj := F.obj
  map := F.map
  obj_mem c hc := subset_isoClosure (F.obj '' C) ⟨c, hc, rfl⟩
  map_iso := F.map_iso
  map_id := F.map_id
  map_comp := F.map_comp
  obj_computable := F.obj_computable
  map_computable := F.map_computable

/-- **Definition 4.6 (`CBFReducible`)**: `C` is **CBF-reducible** to `D` if there are computable
functors `F : C → D` and `G : isoClosure (F '' C) → C` that are effective pseudo-inverses
(satisfying the natural isomorphisms and both triangle coherence identities). -/
@[expose] def CBFReducible {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    (C : Set (RelationalConfiguration L₁ ℕ))
    (D : Set (RelationalConfiguration L₂ ℕ)) : Prop :=
  ∃ (F : ComputableFunctor C D)
    (G : ComputableFunctor (isoClosure (F.obj '' C)) C)
    (ΛC : EffectiveIso (G.comp F.toIsoClosure) (ComputableFunctor.id C))
    (ΛD : EffectiveIso (F.toIsoClosure.comp G)
            (ComputableFunctor.id (isoClosure (F.obj '' C)))),
    (∀ c ∈ C, F.map (G.obj (F.obj c)) c (ΛC.iso c) = ΛD.iso (F.obj c)) ∧
    (∀ d ∈ isoClosure (F.obj '' C), G.map (F.obj (G.obj d)) d (ΛD.iso d) = ΛC.iso (G.obj d))

/-- **Definition 4.7 (`OnTopCBF`)**: A class `D` of countable structures is **on top for effective
bi-interpretability** (CBF-reducibility) if every Borel isomorphism-invariant class `C` of
countable structures in a computably presented relational vocabulary CBF-reduces to `D`. -/
@[expose] def OnTopCBF {L : Language.{0, 0}} [L.IsRelational] [Encodable (Σ n, L.Relations n)]
    (D : Set (RelationalConfiguration L ℕ)) : Prop :=
  ∀ (L' : Language.{0, 0}) [L'.IsRelational] [Encodable (Σ n, L'.Relations n)]
    (C : Set (RelationalConfiguration L' ℕ)),
    IsomorphismInvariant C → MeasurableSet C → CBFReducible C D

theorem CBFReducible.refl {L : Language.{0, 0}} [L.IsRelational] [Encodable (Σ n, L.Relations n)]
    (C : Set (RelationalConfiguration L ℕ)) (hinv : IsomorphismInvariant C) :
    CBFReducible C C := by
  let F : ComputableFunctor C C := ComputableFunctor.id C
  have hcl : isoClosure (F.obj '' C) ⊆ C := by
    rintro d ⟨c, ⟨c', hc', rfl⟩, hcd⟩
    exact (isomorphismInvariant_iff.mp hinv) hcd hc'
  let G : ComputableFunctor (isoClosure (F.obj '' C)) C :=
    (ComputableFunctor.id C).restrict hcl subset_rfl
  let ΛC : EffectiveIso (G.comp F.toIsoClosure) (ComputableFunctor.id C) :=
    { iso := fun _ => 1
      iso_mem := fun c _ => one_smul _ _
      naturality := fun _ _ _ _ _ _ => by simp [F, G, ComputableFunctor.id,
        ComputableFunctor.restrict, ComputableFunctor.comp, ComputableFunctor.toIsoClosure]
      iso_computable := ⟨fun _ n => n, (IsTuringOp.const_of_computable Computable.id).toOn,
        fun _ _ => rfl⟩ }
  let ΛD : EffectiveIso (F.toIsoClosure.comp G)
      (ComputableFunctor.id (isoClosure (F.obj '' C))) :=
    { iso := fun _ => 1
      iso_mem := fun d _ => one_smul _ _
      naturality := fun _ _ _ _ _ _ => by simp [F, G, ComputableFunctor.id,
        ComputableFunctor.restrict, ComputableFunctor.comp, ComputableFunctor.toIsoClosure]
      iso_computable := ⟨fun _ n => n, (IsTuringOp.const_of_computable Computable.id).toOn,
        fun _ _ => rfl⟩ }
  exact ⟨F, G, ΛC, ΛD, fun _ _ => rfl, fun _ _ => rfl⟩

theorem CBFReducible.mono_right {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D D' : Set (RelationalConfiguration L₂ ℕ)}
    (h : CBFReducible C D) (hDD' : D ⊆ D') : CBFReducible C D' := by
  obtain ⟨F, G, ΛC, ΛD, htriC, htriD⟩ := h
  exact ⟨F.restrict subset_rfl hDD', G, ΛC, ΛD, htriC, htriD⟩

/-- Transitivity of `CBFReducible`. -/
theorem CBFReducible.trans {L₁ L₂ L₃ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational] [L₃.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    [Encodable (Σ n, L₃.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)}
    {E : Set (RelationalConfiguration L₃ ℕ)}
    (h₁ : CBFReducible C D) (h₂ : CBFReducible D E) : CBFReducible C E := by
  obtain ⟨F₁, G₁, ΛC₁, ΛD₁, htriC₁, htriD₁⟩ := h₁
  obtain ⟨F₂, G₂, ΛD₂, ΛE₂, htriD₂, htriE₂⟩ := h₂
  let F : ComputableFunctor C E := F₂.comp F₁
  have hclE : isoClosure (F.obj '' C) ⊆ isoClosure (F₂.obj '' D) := by
    rintro e ⟨_, ⟨c, hc, rfl⟩, hce⟩
    exact ⟨F₂.obj (F₁.obj c), ⟨F₁.obj c, F₁.obj_mem c hc, rfl⟩, hce⟩
  have hG2_mem : ∀ e ∈ isoClosure (F.obj '' C), G₂.obj e ∈ isoClosure (F₁.obj '' C) := by
    rintro e ⟨_, ⟨c, hc, rfl⟩, hce⟩
    obtain ⟨f, hf⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hce
    have hF1 : F₁.obj c ∈ D := F₁.obj_mem c hc
    have hF2 : F₂.obj (F₁.obj c) ∈ isoClosure (F₂.obj '' D) :=
      subset_isoClosure _ ⟨F₁.obj c, hF1, rfl⟩
    have he2 : e ∈ isoClosure (F₂.obj '' D) := hclE ⟨_, ⟨c, hc, rfl⟩, hce⟩
    have h1 : G₂.map (F₂.obj (F₁.obj c)) e f • G₂.obj (F₂.obj (F₁.obj c)) = G₂.obj e :=
      G₂.map_iso _ hF2 e he2 f hf
    have h2 : ΛD₂.iso (F₁.obj c) • G₂.obj (F₂.obj (F₁.obj c)) = F₁.obj c :=
      ΛD₂.iso_mem (F₁.obj c) hF1
    have h2inv : (ΛD₂.iso (F₁.obj c))⁻¹ • F₁.obj c = G₂.obj (F₂.obj (F₁.obj c)) :=
      inv_smul_eq_iff.mpr h2.symm
    refine ⟨F₁.obj c, ⟨c, hc, rfl⟩, isoSetoid_iff_exists_perm_smul_eq.mpr
      ⟨G₂.map (F₂.obj (F₁.obj c)) e f * (ΛD₂.iso (F₁.obj c))⁻¹, ?_⟩⟩
    rw [mul_smul, h2inv, h1]
  let G₂' : ComputableFunctor (isoClosure (F.obj '' C)) (isoClosure (F₁.obj '' C)) :=
    { obj := G₂.obj
      map := G₂.map
      obj_mem := hG2_mem
      map_iso := fun e₁ he₁ e₂ he₂ f hf => G₂.map_iso e₁ (hclE he₁) e₂ (hclE he₂) f hf
      map_id := fun e he => G₂.map_id e (hclE he)
      map_comp := fun e₁ he₁ e₂ he₂ e₃ he₃ f g hf hg =>
        G₂.map_comp e₁ (hclE he₁) e₂ (hclE he₂) e₃ (hclE he₃) f g hf hg
      obj_computable :=
        let ⟨Ψ, hΨ, hΨeq⟩ := G₂.obj_computable
        ⟨Ψ, hΨ.mono (Set.image_mono hclE), fun e he => hΨeq e (hclE he)⟩
      map_computable :=
        let ⟨Ψs, hΨs, hΨseq⟩ := G₂.map_computable
        ⟨Ψs, hΨs.mono (by
          rintro O ⟨e₁, he₁, e₂, he₂, f, hf, rfl⟩
          exact ⟨e₁, hclE he₁, e₂, hclE he₂, f, hf, rfl⟩),
          fun e₁ he₁ e₂ he₂ f hf => hΨseq e₁ (hclE he₁) e₂ (hclE he₂) f hf⟩ }
  let G : ComputableFunctor (isoClosure (F.obj '' C)) C := G₁.comp G₂'
  -- Build `ΛC : G ∘ F ≅ Id_C`: `c ↦ ΛC₁ c * G₁.map (G₂ (F c)) (F₁ c) (ΛD₂ (F₁ c))`.
  have hΛC_comp : ∃ Λ : (ℕ → ℕ) → (ℕ → ℕ), IsTuringOpOn (atomicDiag '' C) Λ ∧
      ∀ c ∈ C, Λ (atomicDiag c) =
        ((ΛC₁.iso c * G₁.map (G₂.obj (F₂.obj (F₁.obj c))) (F₁.obj c) (ΛD₂.iso (F₁.obj c)) :
          Equiv.Perm ℕ) : ℕ → ℕ) := by
    obtain ⟨Φ₁, hΦ₁, hΦ₁eq⟩ := F₁.obj_computable
    obtain ⟨Φ₂, hΦ₂, hΦ₂eq⟩ := F₂.obj_computable
    obtain ⟨Ψ₂, hΨ₂, hΨ₂eq⟩ := G₂.obj_computable
    obtain ⟨Ψ₁s, hΨ₁s, hΨ₁seq⟩ := G₁.map_computable
    obtain ⟨L1, hL1, hL1eq⟩ := ΛC₁.iso_computable
    obtain ⟨L2, hL2, hL2eq⟩ := ΛD₂.iso_computable
    have hD1 : IsTuringOpOn (atomicDiag '' C) (fun O => Φ₁ O) := hΦ₁
    have hD2 : IsTuringOpOn (atomicDiag '' C) (fun O => L2 (Φ₁ O)) :=
      hL2.comp hΦ₁ (by rintro _ ⟨c, hc, rfl⟩; rw [hΦ₁eq c hc]; exact ⟨_, F₁.obj_mem c hc, rfl⟩)
    have hF12 : IsTuringOpOn (atomicDiag '' C) (fun O => Φ₂ (Φ₁ O)) :=
      hΦ₂.comp hΦ₁ (by rintro _ ⟨c, hc, rfl⟩; rw [hΦ₁eq c hc]; exact ⟨_, F₁.obj_mem c hc, rfl⟩)
    have hG2F : IsTuringOpOn (atomicDiag '' C) (fun O => Ψ₂ (Φ₂ (Φ₁ O))) :=
      hΨ₂.comp hF12 (by
        rintro _ ⟨c, hc, rfl⟩
        rw [hΦ₁eq c hc, hΦ₂eq _ (F₁.obj_mem c hc)]
        exact ⟨_, subset_isoClosure _ ⟨_, F₁.obj_mem c hc, rfl⟩, rfl⟩)
    let J : (ℕ → ℕ) → (ℕ → ℕ) := fun O => join3 (Ψ₂ (Φ₂ (Φ₁ O))) (L2 (Φ₁ O)) (Φ₁ O)
    have hJ : IsTuringOpOn (atomicDiag '' C) J := hG2F.join3 hD2 hD1
    have hJmem : ∀ O ∈ atomicDiag '' C, J O ∈ isoOracleSet (isoClosure (F₁.obj '' C)) := by
      rintro _ ⟨c, hc, rfl⟩
      have hF1c : F₁.obj c ∈ D := F₁.obj_mem c hc
      have hF2c : F₂.obj (F₁.obj c) ∈ isoClosure (F₂.obj '' D) :=
        subset_isoClosure _ ⟨_, hF1c, rfl⟩
      refine ⟨G₂.obj (F₂.obj (F₁.obj c)), hG2_mem _ (subset_isoClosure _ ⟨c, hc, rfl⟩),
        F₁.obj c, subset_isoClosure _ ⟨c, hc, rfl⟩, ΛD₂.iso (F₁.obj c),
        ΛD₂.iso_mem (F₁.obj c) hF1c, ?_⟩
      simp only [J, hΦ₁eq c hc, hΦ₂eq _ hF1c, hΨ₂eq _ hF2c, hL2eq _ hF1c]
    have hG1map : IsTuringOpOn (atomicDiag '' C) (Ψ₁s ∘ J) := hΨ₁s.comp hJ hJmem
    refine ⟨fun O n => L1 O ((Ψ₁s ∘ J) O n), hL1.eval_comp hG1map, fun c hc => funext fun n => ?_⟩
    have hF1c : F₁.obj c ∈ D := F₁.obj_mem c hc
    have hF2c : F₂.obj (F₁.obj c) ∈ isoClosure (F₂.obj '' D) :=
      subset_isoClosure _ ⟨_, hF1c, rfl⟩
    have hG2Fc : G₂.obj (F₂.obj (F₁.obj c)) ∈ isoClosure (F₁.obj '' C) :=
      hG2_mem _ (subset_isoClosure _ ⟨c, hc, rfl⟩)
    dsimp only [Function.comp_apply, J]
    rw [hL1eq c hc, hΦ₁eq c hc, hΦ₂eq _ hF1c, hΨ₂eq _ hF2c, hL2eq _ hF1c,
      hΨ₁seq _ hG2Fc _ (subset_isoClosure _ ⟨c, hc, rfl⟩) (ΛD₂.iso (F₁.obj c))
        (ΛD₂.iso_mem _ hF1c)]
    rfl
  let ΛC : EffectiveIso (G.comp F.toIsoClosure) (ComputableFunctor.id C) :=
    { iso := fun c =>
        ΛC₁.iso c * G₁.map (G₂.obj (F₂.obj (F₁.obj c))) (F₁.obj c) (ΛD₂.iso (F₁.obj c))
      iso_mem := fun c hc => by
        have hF1c : F₁.obj c ∈ D := F₁.obj_mem c hc
        have hG2Fc : G₂.obj (F₂.obj (F₁.obj c)) ∈ isoClosure (F₁.obj '' C) :=
          hG2_mem _ (subset_isoClosure _ ⟨c, hc, rfl⟩)
        have h1 := G₁.map_iso _ hG2Fc
          _ (subset_isoClosure _ ⟨c, hc, rfl⟩) (ΛD₂.iso (F₁.obj c)) (ΛD₂.iso_mem _ hF1c)
        change (ΛC₁.iso c * G₁.map _ _ (ΛD₂.iso (F₁.obj c))) •
          G₁.obj (G₂.obj (F₂.obj (F₁.obj c))) = c
        rw [mul_smul, h1]
        exact ΛC₁.iso_mem c hc
      naturality := fun c hc d hd f hf => by
        have hF1c := F₁.obj_mem c hc
        have hF1d := F₁.obj_mem d hd
        have hF1f := F₁.map_iso c hc d hd f hf
        have hG2Fc : G₂.obj (F₂.obj (F₁.obj c)) ∈ isoClosure (F₁.obj '' C) :=
          hG2_mem _ (subset_isoClosure _ ⟨c, hc, rfl⟩)
        have hG2Fd : G₂.obj (F₂.obj (F₁.obj d)) ∈ isoClosure (F₁.obj '' C) :=
          hG2_mem _ (subset_isoClosure _ ⟨d, hd, rfl⟩)
        have hnat2 := ΛD₂.naturality (F₁.obj c) hF1c (F₁.obj d) hF1d (F₁.map c d f) hF1f
        have hnat1 := ΛC₁.naturality c hc d hd f hf
        change ΛC₁.iso d * G₁.map _ _ (ΛD₂.iso (F₁.obj d)) *
            G₁.map (G₂.obj (F₂.obj (F₁.obj c))) (G₂.obj (F₂.obj (F₁.obj d)))
              (G₂.map (F₂.obj (F₁.obj c)) (F₂.obj (F₁.obj d))
                (F₂.map (F₁.obj c) (F₁.obj d) (F₁.map c d f))) =
          f * (ΛC₁.iso c * G₁.map _ _ (ΛD₂.iso (F₁.obj c)))
        rw [mul_assoc, ← G₁.map_comp _ hG2Fc _ hG2Fd _ (subset_isoClosure _ ⟨d, hd, rfl⟩)
            (G₂.map _ _ (F₂.map _ _ (F₁.map c d f))) (ΛD₂.iso (F₁.obj d))
            (G₂.map_iso _ (subset_isoClosure _ ⟨_, hF1c, rfl⟩)
              _ (subset_isoClosure _ ⟨_, hF1d, rfl⟩) _
              (F₂.map_iso _ hF1c _ hF1d _ hF1f))
            (ΛD₂.iso_mem _ hF1d)]
        have hnat2' : ΛD₂.iso (F₁.obj d) * G₂.map (F₂.obj (F₁.obj c)) (F₂.obj (F₁.obj d))
            (F₂.map (F₁.obj c) (F₁.obj d) (F₁.map c d f)) = F₁.map c d f * ΛD₂.iso (F₁.obj c) :=
          hnat2
        rw [hnat2', G₁.map_comp _ hG2Fc
            _ (subset_isoClosure _ ⟨c, hc, rfl⟩)
            _ (subset_isoClosure _ ⟨d, hd, rfl⟩)
            (ΛD₂.iso (F₁.obj c)) (F₁.map c d f)
            (ΛD₂.iso_mem _ hF1c) hF1f]
        have hnat1' : ΛC₁.iso d * G₁.map (F₁.obj c) (F₁.obj d) (F₁.map c d f) =
            f * ΛC₁.iso c := hnat1
        rw [← mul_assoc, hnat1', mul_assoc]
      iso_computable := hΛC_comp }
  -- Build `ΛE : F ∘ G ≅ Id_{isoClosure (F '' C)}`:
  -- `e ↦ ΛE₂ e * F₂.map (F₁ (G e)) (G₂ e) (ΛD₁ (G₂ e))`.
  have hΛE_comp : ∃ Λ : (ℕ → ℕ) → (ℕ → ℕ),
      IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) Λ ∧
      ∀ e ∈ isoClosure (F.obj '' C), Λ (atomicDiag e) =
        ((ΛE₂.iso e * F₂.map (F₁.obj (G₁.obj (G₂.obj e))) (G₂.obj e) (ΛD₁.iso (G₂.obj e)) :
          Equiv.Perm ℕ) : ℕ → ℕ) := by
    obtain ⟨Φ₁, hΦ₁, hΦ₁eq⟩ := F₁.obj_computable
    obtain ⟨Φ₂s, hΦ₂s, hΦ₂seq⟩ := F₂.map_computable
    obtain ⟨Ψ₁, hΨ₁, hΨ₁eq⟩ := G₁.obj_computable
    obtain ⟨Ψ₂, hΨ₂, hΨ₂eq⟩ := G₂.obj_computable
    obtain ⟨L1, hL1, hL1eq⟩ := ΛD₁.iso_computable
    obtain ⟨L2, hL2, hL2eq⟩ := ΛE₂.iso_computable
    have hS : atomicDiag '' isoClosure (F.obj '' C) ⊆ atomicDiag '' isoClosure (F₂.obj '' D) :=
      Set.image_mono hclE
    have hL2' : IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) L2 := hL2.mono hS
    have hG2' : IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) Ψ₂ := hΨ₂.mono hS
    have hG2_im : ∀ O ∈ atomicDiag '' isoClosure (F.obj '' C),
        Ψ₂ O ∈ atomicDiag '' isoClosure (F₁.obj '' C) := by
      rintro _ ⟨e, he, rfl⟩
      rw [hΨ₂eq e (hclE he)]
      exact ⟨_, hG2_mem e he, rfl⟩
    have hL1' : IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) (L1 ∘ Ψ₂) :=
      hL1.comp hG2' hG2_im
    have hG1' : IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) (Ψ₁ ∘ Ψ₂) :=
      hΨ₁.comp hG2' hG2_im
    have hF1G : IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) (Φ₁ ∘ (Ψ₁ ∘ Ψ₂)) :=
      hΦ₁.comp hG1' (by
        rintro _ ⟨e, he, rfl⟩
        dsimp only [Function.comp_apply]
        rw [hΨ₂eq e (hclE he), hΨ₁eq _ (hG2_mem e he)]
        exact ⟨_, G₁.obj_mem _ (hG2_mem e he), rfl⟩)
    let J : (ℕ → ℕ) → (ℕ → ℕ) := fun O => join3 (Φ₁ (Ψ₁ (Ψ₂ O))) (L1 (Ψ₂ O)) (Ψ₂ O)
    have hJ : IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) J := hF1G.join3 hL1' hG2'
    have hJmem : ∀ O ∈ atomicDiag '' isoClosure (F.obj '' C), J O ∈ isoOracleSet D := by
      rintro _ ⟨e, he, rfl⟩
      have hG2e := hG2_mem e he
      have hG2eD : G₂.obj e ∈ D := G₂.obj_mem e (hclE he)
      have hF1GeD : F₁.obj (G₁.obj (G₂.obj e)) ∈ D := F₁.obj_mem _ (G₁.obj_mem _ hG2e)
      refine ⟨F₁.obj (G₁.obj (G₂.obj e)), hF1GeD, G₂.obj e, hG2eD, ΛD₁.iso (G₂.obj e),
        ΛD₁.iso_mem _ hG2e, ?_⟩
      simp only [J, hΨ₂eq e (hclE he), hΨ₁eq _ hG2e, hΦ₁eq _ (G₁.obj_mem _ hG2e), hL1eq _ hG2e]
    have hF2map : IsTuringOpOn (atomicDiag '' isoClosure (F.obj '' C)) (Φ₂s ∘ J) :=
      hΦ₂s.comp hJ hJmem
    refine ⟨fun O n => L2 O ((Φ₂s ∘ J) O n), hL2'.eval_comp hF2map, fun e he => funext fun n => ?_⟩
    have hG2e := hG2_mem e he
    have hG2eD : G₂.obj e ∈ D := G₂.obj_mem e (hclE he)
    have hF1GeD : F₁.obj (G₁.obj (G₂.obj e)) ∈ D := F₁.obj_mem _ (G₁.obj_mem _ hG2e)
    dsimp only [Function.comp_apply, J]
    rw [hL2eq e (hclE he), hΨ₂eq e (hclE he), hΨ₁eq _ hG2e, hΦ₁eq _ (G₁.obj_mem _ hG2e),
      hL1eq _ hG2e, hΦ₂seq _ hF1GeD _ hG2eD _ (ΛD₁.iso_mem _ hG2e)]
    rfl
  let ΛE : EffectiveIso (F.toIsoClosure.comp G) (ComputableFunctor.id (isoClosure (F.obj '' C))) :=
    { iso := fun e =>
        ΛE₂.iso e * F₂.map (F₁.obj (G₁.obj (G₂.obj e))) (G₂.obj e) (ΛD₁.iso (G₂.obj e))
      iso_mem := fun e he => by
        have hG2e := hG2_mem e he
        have h1 := F₂.map_iso _ (F₁.obj_mem _ (G₁.obj_mem _ hG2e)) _ (G₂.obj_mem e (hclE he))
          (ΛD₁.iso (G₂.obj e)) (ΛD₁.iso_mem _ hG2e)
        change (ΛE₂.iso e * F₂.map _ _ (ΛD₁.iso (G₂.obj e))) •
            F₂.obj (F₁.obj (G₁.obj (G₂.obj e))) = e
        rw [mul_smul, h1]
        exact ΛE₂.iso_mem e (hclE he)
      naturality := fun e₁ he₁ e₂ he₂ f hf => by
        have hG21 := hG2_mem e₁ he₁
        have hG22 := hG2_mem e₂ he₂
        have hG21D := G₂.obj_mem e₁ (hclE he₁)
        have hG22D := G₂.obj_mem e₂ (hclE he₂)
        have hG2f := G₂.map_iso e₁ (hclE he₁) e₂ (hclE he₂) f hf
        have hnat1 := ΛD₁.naturality (G₂.obj e₁) hG21 (G₂.obj e₂) hG22 (G₂.map e₁ e₂ f) hG2f
        have hnat2 := ΛE₂.naturality e₁ (hclE he₁) e₂ (hclE he₂) f hf
        change ΛE₂.iso e₂ * F₂.map _ _ (ΛD₁.iso (G₂.obj e₂)) *
            F₂.map (F₁.obj (G₁.obj (G₂.obj e₁))) (F₁.obj (G₁.obj (G₂.obj e₂)))
              (F₁.map (G₁.obj (G₂.obj e₁)) (G₁.obj (G₂.obj e₂))
                (G₁.map (G₂.obj e₁) (G₂.obj e₂) (G₂.map e₁ e₂ f))) =
          f * (ΛE₂.iso e₁ * F₂.map _ _ (ΛD₁.iso (G₂.obj e₁)))
        rw [mul_assoc, ← F₂.map_comp _ (F₁.obj_mem _ (G₁.obj_mem _ hG21))
            _ (F₁.obj_mem _ (G₁.obj_mem _ hG22)) _ hG22D
            (F₁.map _ _ (G₁.map _ _ (G₂.map e₁ e₂ f))) (ΛD₁.iso (G₂.obj e₂))
            (F₁.map_iso _ (G₁.obj_mem _ hG21) _ (G₁.obj_mem _ hG22) _
              (G₁.map_iso _ hG21 _ hG22 _ hG2f))
            (ΛD₁.iso_mem _ hG22)]
        have hnat1' : ΛD₁.iso (G₂.obj e₂) *
            F₁.map (G₁.obj (G₂.obj e₁)) (G₁.obj (G₂.obj e₂))
              (G₁.map (G₂.obj e₁) (G₂.obj e₂) (G₂.map e₁ e₂ f)) =
            G₂.map e₁ e₂ f * ΛD₁.iso (G₂.obj e₁) := hnat1
        have hnat2' : ΛE₂.iso e₂ * F₂.map (G₂.obj e₁) (G₂.obj e₂) (G₂.map e₁ e₂ f) =
            f * ΛE₂.iso e₁ := hnat2
        rw [hnat1', F₂.map_comp _ (F₁.obj_mem _ (G₁.obj_mem _ hG21)) _ hG21D _ hG22D
            (ΛD₁.iso (G₂.obj e₁)) (G₂.map e₁ e₂ f) (ΛD₁.iso_mem _ hG21) hG2f]
        rw [← mul_assoc, hnat2', mul_assoc]
      iso_computable := hΛE_comp }
  refine ⟨F, G, ΛC, ΛE, fun c hc => ?_, fun e he => ?_⟩
  · -- Triangle 1: `F(ΛC c) = ΛE(F c)`
    have hF1c := F₁.obj_mem c hc
    have hG2Fc : G₂.obj (F₂.obj (F₁.obj c)) ∈ isoClosure (F₁.obj '' C) :=
      hG2_mem (F.obj c) (subset_isoClosure _ ⟨c, hc, rfl⟩)
    have hG1G2Fc := G₁.obj_mem _ hG2Fc
    have hL2 : ΛD₂.iso (F₁.obj c) • G₂.obj (F₂.obj (F₁.obj c)) = F₁.obj c := ΛD₂.iso_mem _ hF1c
    have hG1L2 : G₁.map _ _ (ΛD₂.iso (F₁.obj c)) • G₁.obj (G₂.obj (F₂.obj (F₁.obj c))) =
        G₁.obj (F₁.obj c) :=
      G₁.map_iso _ hG2Fc _ (subset_isoClosure _ ⟨c, hc, rfl⟩) _ hL2
    have hL1 : ΛC₁.iso c • G₁.obj (F₁.obj c) = c := ΛC₁.iso_mem c hc
    have hnatD1 : ΛD₁.iso (F₁.obj c) *
        F₁.map (G₁.obj (G₂.obj (F₂.obj (F₁.obj c)))) (G₁.obj (F₁.obj c))
          (G₁.map (G₂.obj (F₂.obj (F₁.obj c))) (F₁.obj c) (ΛD₂.iso (F₁.obj c))) =
        ΛD₂.iso (F₁.obj c) * ΛD₁.iso (G₂.obj (F₂.obj (F₁.obj c))) :=
      ΛD₁.naturality _ hG2Fc _ (subset_isoClosure _ ⟨c, hc, rfl⟩) _ hL2
    change F₂.map (F₁.obj (G₁.obj (G₂.obj (F₂.obj (F₁.obj c))))) (F₁.obj c)
        (F₁.map (G₁.obj (G₂.obj (F₂.obj (F₁.obj c)))) c
          (ΛC₁.iso c * G₁.map (G₂.obj (F₂.obj (F₁.obj c))) (F₁.obj c) (ΛD₂.iso (F₁.obj c)))) =
      ΛE₂.iso (F₂.obj (F₁.obj c)) *
        F₂.map (F₁.obj (G₁.obj (G₂.obj (F₂.obj (F₁.obj c))))) (G₂.obj (F₂.obj (F₁.obj c)))
          (ΛD₁.iso (G₂.obj (F₂.obj (F₁.obj c))))
    have hG2FcD : G₂.obj (F₂.obj (F₁.obj c)) ∈ D :=
      G₂.obj_mem _ (hclE (subset_isoClosure _ ⟨c, hc, rfl⟩))
    rw [F₁.map_comp _ hG1G2Fc _ (G₁.obj_mem _ (subset_isoClosure _ ⟨c, hc, rfl⟩)) _ hc
        _ _ hG1L2 hL1,
      htriC₁ c hc, hnatD1,
      F₂.map_comp _ (F₁.obj_mem _ hG1G2Fc) _ hG2FcD _ hF1c _ _ (ΛD₁.iso_mem _ hG2Fc) hL2,
      htriD₂ (F₁.obj c) hF1c]
  · -- Triangle 2: `G(ΛE e) = ΛC(G e)`
    have hG2e := hG2_mem e he
    have hG2eD := G₂.obj_mem e (hclE he)
    have hG1G2e := G₁.obj_mem _ hG2e
    have hF1GeD := F₁.obj_mem _ hG1G2e
    have hL1 : ΛD₁.iso (G₂.obj e) • F₁.obj (G₁.obj (G₂.obj e)) = G₂.obj e := ΛD₁.iso_mem _ hG2e
    have hF2L1 : F₂.map _ _ (ΛD₁.iso (G₂.obj e)) • F₂.obj (F₁.obj (G₁.obj (G₂.obj e))) =
        F₂.obj (G₂.obj e) := F₂.map_iso _ hF1GeD _ hG2eD _ hL1
    have hL2 : ΛE₂.iso e • F₂.obj (G₂.obj e) = e := ΛE₂.iso_mem e (hclE he)
    have hnatD2 : ΛD₂.iso (G₂.obj e) *
        G₂.map (F₂.obj (F₁.obj (G₁.obj (G₂.obj e)))) (F₂.obj (G₂.obj e))
          (F₂.map (F₁.obj (G₁.obj (G₂.obj e))) (G₂.obj e) (ΛD₁.iso (G₂.obj e))) =
        ΛD₁.iso (G₂.obj e) * ΛD₂.iso (F₁.obj (G₁.obj (G₂.obj e))) :=
      ΛD₂.naturality _ hF1GeD _ hG2eD _ hL1
    have hG2F1Ge : G₂.obj (F₂.obj (F₁.obj (G₁.obj (G₂.obj e)))) ∈ isoClosure (F₁.obj '' C) :=
      hG2_mem _ (subset_isoClosure _ ⟨_, hG1G2e, rfl⟩)
    change G₁.map (G₂.obj (F₂.obj (F₁.obj (G₁.obj (G₂.obj e))))) (G₂.obj e)
        (G₂.map (F₂.obj (F₁.obj (G₁.obj (G₂.obj e)))) e
          (ΛE₂.iso e * F₂.map (F₁.obj (G₁.obj (G₂.obj e))) (G₂.obj e) (ΛD₁.iso (G₂.obj e)))) =
      ΛC₁.iso (G₁.obj (G₂.obj e)) *
        G₁.map (G₂.obj (F₂.obj (F₁.obj (G₁.obj (G₂.obj e))))) (F₁.obj (G₁.obj (G₂.obj e)))
          (ΛD₂.iso (F₁.obj (G₁.obj (G₂.obj e))))
    rw [G₂.map_comp _ (subset_isoClosure _ ⟨_, hF1GeD, rfl⟩)
        _ (subset_isoClosure _ ⟨_, hG2eD, rfl⟩) _ (hclE he) _ _ hF2L1 hL2,
      htriE₂ e (hclE he), hnatD2,
      G₁.map_comp _ hG2F1Ge
        _ (subset_isoClosure _ ⟨_, hG1G2e, rfl⟩) _ hG2e _ _ (ΛD₂.iso_mem _ hF1GeD) hL1,
      htriD₁ (G₂.obj e) hG2e]

theorem OnTopCBF.of_cbfReducible {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (hC : OnTopCBF C) (hCD : CBFReducible C D) : OnTopCBF D :=
  fun L' _ _ E hinv hmeas => (hC L' E hinv hmeas).trans hCD

theorem OnTopCBF.mono {L : Language.{0, 0}} [L.IsRelational] [Encodable (Σ n, L.Relations n)]
    {C D : Set (RelationalConfiguration L ℕ)} (hC : OnTopCBF C) (hCD : C ⊆ D) : OnTopCBF D :=
  fun L' _ _ E hinv hmeas => (hC L' E hinv hmeas).mono_right hCD

end ComputableFunctors

/-! ### 7. Borel functors, Borel isomorphisms, and BBF-reducibility -/

section BorelFunctors

/-- A **Borel functor** `F : C → D` between classes of countable structures, witnessed by Borel
maps on objects and on triples `(c, f, d)`. -/
structure BorelFunctor {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    (C : Set (RelationalConfiguration L₁ ℕ))
    (D : Set (RelationalConfiguration L₂ ℕ)) where
  /-- Action on objects. -/
  obj : RelationalConfiguration L₁ ℕ → RelationalConfiguration L₂ ℕ
  /-- Action on isomorphisms. -/
  map : RelationalConfiguration L₁ ℕ → RelationalConfiguration L₁ ℕ → Equiv.Perm ℕ → Equiv.Perm ℕ
  /-- `obj` maps `C` into `D`. -/
  obj_mem : ∀ c ∈ C, obj c ∈ D
  /-- `map` carries isomorphisms `f : c ≅ d` to isomorphisms `F(f) : F(c) ≅ F(d)`. -/
  map_iso : ∀ c ∈ C, ∀ d ∈ C, ∀ f : Equiv.Perm ℕ, f • c = d → map c d f • obj c = obj d
  /-- Preserves identity isomorphisms. -/
  map_id : ∀ c ∈ C, map c c 1 = 1
  /-- Preserves composition of isomorphisms. -/
  map_comp : ∀ c ∈ C, ∀ d ∈ C, ∀ e ∈ C, ∀ f g : Equiv.Perm ℕ,
    f • c = d → g • d = e → map c e (g * f) = map d e g * map c d f
  /-- `obj` agrees on `C` with a Borel measurable map. -/
  obj_borel : ∃ Φ : RelationalConfiguration L₁ ℕ → RelationalConfiguration L₂ ℕ,
    Measurable Φ ∧ ∀ c ∈ C, Φ c = obj c
  /-- `map` agrees on isomorphisms in `C` with a Borel measurable map. -/
  map_borel :
    ∃ Φs : RelationalConfiguration L₁ ℕ × (ℕ → ℕ) × RelationalConfiguration L₁ ℕ → (ℕ → ℕ),
      Measurable Φs ∧ ∀ c ∈ C, ∀ d ∈ C, ∀ f : Equiv.Perm ℕ, f • c = d →
        Φs (c, (f : ℕ → ℕ), d) = (map c d f : ℕ → ℕ)

namespace BorelFunctor

variable {L₁ L₂ L₃ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational] [L₃.IsRelational]

/-- Identity Borel functor. -/
@[expose] def id (C : Set (RelationalConfiguration L₁ ℕ)) : BorelFunctor C C where
  obj c := c
  map _ _ f := f
  obj_mem _ hc := hc
  map_iso _ _ _ _ _ hf := hf
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ _ _ _ := rfl
  obj_borel := ⟨_root_.id, measurable_id, fun _ _ => rfl⟩
  map_borel := ⟨fun p => p.2.1, measurable_fst.comp measurable_snd, fun _ _ _ _ _ _ => rfl⟩

/-- Narrow the codomain of `F : C → D` to `isoClosure (F.obj '' C)`. -/
@[expose] def toIsoClosure {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)}
    (F : BorelFunctor C D) : BorelFunctor C (isoClosure (F.obj '' C)) where
  obj := F.obj
  map := F.map
  obj_mem c hc := subset_isoClosure (F.obj '' C) ⟨c, hc, rfl⟩
  map_iso := F.map_iso
  map_id := F.map_id
  map_comp := F.map_comp
  obj_borel := F.obj_borel
  map_borel := F.map_borel

/-- Restrict domain and widen codomain of a Borel functor. -/
@[expose] def restrict {C' C : Set (RelationalConfiguration L₁ ℕ)}
    {D D' : Set (RelationalConfiguration L₂ ℕ)}
    (F : BorelFunctor C D) (hC : C' ⊆ C) (hD : D ⊆ D') : BorelFunctor C' D' where
  obj := F.obj
  map := F.map
  obj_mem c hc := hD (F.obj_mem c (hC hc))
  map_iso c hc d hd f hf := F.map_iso c (hC hc) d (hC hd) f hf
  map_id c hc := F.map_id c (hC hc)
  map_comp c hc d hd e he f g hf hg := F.map_comp c (hC hc) d (hC hd) e (hC he) f g hf hg
  obj_borel :=
    let ⟨Φ, hΦ, heq⟩ := F.obj_borel
    ⟨Φ, hΦ, fun c hc => heq c (hC hc)⟩
  map_borel :=
    let ⟨Φs, hΦs, heq⟩ := F.map_borel
    ⟨Φs, hΦs, fun c hc d hd f hf => heq c (hC hc) d (hC hd) f hf⟩

/-- Composition of Borel functors. -/
@[expose] def comp {C : Set (RelationalConfiguration L₁ ℕ)}
    {D : Set (RelationalConfiguration L₂ ℕ)}
    {E : Set (RelationalConfiguration L₃ ℕ)}
    (G : BorelFunctor D E) (F : BorelFunctor C D) : BorelFunctor C E where
  obj c := G.obj (F.obj c)
  map c d f := G.map (F.obj c) (F.obj d) (F.map c d f)
  obj_mem c hc := G.obj_mem (F.obj c) (F.obj_mem c hc)
  map_iso c hc d hd f hf :=
    G.map_iso (F.obj c) (F.obj_mem c hc) (F.obj d) (F.obj_mem d hd) (F.map c d f)
      (F.map_iso c hc d hd f hf)
  map_id c hc := by rw [F.map_id c hc, G.map_id (F.obj c) (F.obj_mem c hc)]
  map_comp c hc d hd e he f g hf hg := by
    rw [F.map_comp c hc d hd e he f g hf hg,
      G.map_comp (F.obj c) (F.obj_mem c hc) (F.obj d) (F.obj_mem d hd)
        (F.obj e) (F.obj_mem e he) (F.map c d f) (F.map d e g)
        (F.map_iso c hc d hd f hf) (F.map_iso d hd e he g hg)]
  obj_borel :=
    let ⟨Φ, hΦ, hΦeq⟩ := F.obj_borel
    let ⟨Ψ, hΨ, hΨeq⟩ := G.obj_borel
    ⟨Ψ ∘ Φ, hΨ.comp hΦ, fun c hc => by
      dsimp only [Function.comp_apply]
      rw [hΦeq c hc, hΨeq (F.obj c) (F.obj_mem c hc)]⟩
  map_borel :=
    let ⟨Φ, hΦ, hΦeq⟩ := F.obj_borel
    let ⟨Φs, hΦs, hΦseq⟩ := F.map_borel
    let ⟨Ψs, hΨs, hΨseq⟩ := G.map_borel
    ⟨fun p => Ψs (Φ p.1, Φs p, Φ p.2.2),
      hΨs.comp
        ((hΦ.comp measurable_fst).prodMk
          (hΦs.prodMk (hΦ.comp (measurable_snd.comp measurable_snd)))),
      fun c hc d hd f hf => by
        dsimp only
        rw [hΦeq c hc, hΦeq d hd, hΦseq c hc d hd f hf]
        exact hΨseq (F.obj c) (F.obj_mem c hc) (F.obj d) (F.obj_mem d hd) (F.map c d f)
          (F.map_iso c hc d hd f hf)⟩

theorem map_inv {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (F : BorelFunctor C D) {c d : RelationalConfiguration L₁ ℕ} (hc : c ∈ C) (hd : d ∈ C)
    {f : Equiv.Perm ℕ} (hf : f • c = d) :
    F.map d c f⁻¹ = (F.map c d f)⁻¹ := by
  have hfinv : f⁻¹ • d = c := by rw [← hf, inv_smul_smul]
  have h1 : F.map d c f⁻¹ * F.map c d f = 1 := by
    rw [← F.map_comp c hc d hd c hc f f⁻¹ hf hfinv, inv_mul_cancel, F.map_id c hc]
  exact eq_inv_of_mul_eq_one_left h1

end BorelFunctor

/-- A **Borel natural isomorphism** `Λ : F ≅ G` between Borel functors. -/
structure BorelIso {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (F G : BorelFunctor C D) where
  /-- Component isomorphism `Λ^c : F(c) ≅ G(c)`. -/
  iso : RelationalConfiguration L₁ ℕ → Equiv.Perm ℕ
  /-- Each `Λ^c` is an isomorphism from `F(c)` to `G(c)`. -/
  iso_mem : ∀ c ∈ C, iso c • F.obj c = G.obj c
  /-- Naturality: `Λ^d ∘ F(f) = G(f) ∘ Λ^c`. -/
  naturality : ∀ c ∈ C, ∀ d ∈ C, ∀ f : Equiv.Perm ℕ, f • c = d →
    iso d * F.map c d f = G.map c d f * iso c
  /-- `Λ` agrees on `C` with a Borel measurable map. -/
  iso_borel : ∃ Λ : RelationalConfiguration L₁ ℕ → (ℕ → ℕ),
    Measurable Λ ∧ ∀ c ∈ C, Λ c = (iso c : ℕ → ℕ)

/-- **BBF-reducibility** (infinitary bi-interpretability): `C` is BBF-reducible to `D` if there
are Borel functors `F : C → D` and `G : isoClosure (F '' C) → C` that are Borel pseudo-inverses. -/
@[expose] def BBFReducible {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    (C : Set (RelationalConfiguration L₁ ℕ))
    (D : Set (RelationalConfiguration L₂ ℕ)) : Prop :=
  ∃ (F : BorelFunctor C D)
    (G : BorelFunctor (isoClosure (F.obj '' C)) C)
    (ΛC : BorelIso (G.comp F.toIsoClosure) (BorelFunctor.id C))
    (ΛD : BorelIso (F.toIsoClosure.comp G) (BorelFunctor.id (isoClosure (F.obj '' C)))),
    (∀ c ∈ C, F.map (G.obj (F.obj c)) c (ΛC.iso c) = ΛD.iso (F.obj c)) ∧
    (∀ d ∈ isoClosure (F.obj '' C), G.map (F.obj (G.obj d)) d (ΛD.iso d) = ΛC.iso (G.obj d))

/-- A class `D` of countable structures is **on top for infinitary bi-interpretability**
(BBF-reducibility) if every Borel isomorphism-invariant class `C` of countable structures in any
countable relational vocabulary BBF-reduces to `D`. -/
@[expose] def OnTopBBF {L : Language.{0, 0}} [L.IsRelational]
    (D : Set (RelationalConfiguration L ℕ)) : Prop :=
  ∀ (L' : Language.{0, 0}) [L'.IsRelational] [∀ n, Countable (L'.Relations n)]
    (C : Set (RelationalConfiguration L' ℕ)),
    IsomorphismInvariant C → MeasurableSet C → BBFReducible C D

/-- Every computable functor induces a Borel functor. -/
noncomputable def ComputableFunctor.toBorelFunctor {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (F : ComputableFunctor C D) : BorelFunctor C D where
  obj := F.obj
  map := F.map
  obj_mem := F.obj_mem
  map_iso := F.map_iso
  map_id := F.map_id
  map_comp := F.map_comp
  obj_borel := by
    obtain ⟨Φ, hΦ, hΦeq⟩ := F.obj_computable
    obtain ⟨Ψ, hΨm, hΨeq⟩ := hΦ.exists_measurable_eqOn
    refine ⟨fun c => ofAtomicDiag (Ψ (atomicDiag c)),
      measurable_ofAtomicDiag.comp (hΨm.comp measurable_atomicDiag), fun c hc => ?_⟩
    dsimp only
    rw [hΨeq (atomicDiag c) ⟨c, hc, rfl⟩, hΦeq c hc, ofAtomicDiag_atomicDiag]
  map_borel := by
    obtain ⟨Φs, hΦs, hΦseq⟩ := F.map_computable
    obtain ⟨Ψs, hΨsm, hΨseq⟩ := hΦs.exists_measurable_eqOn
    refine ⟨fun p => Ψs (join3 (atomicDiag p.1) p.2.1 (atomicDiag p.2.2)),
      hΨsm.comp (measurable_join3 (measurable_atomicDiag.comp measurable_fst)
        (measurable_fst.comp measurable_snd)
        (measurable_atomicDiag.comp (measurable_snd.comp measurable_snd))),
      fun c hc d hd f hf => ?_⟩
    dsimp only
    rw [hΨseq _ ⟨c, hc, d, hd, f, hf, rfl⟩, hΦseq c hc d hd f hf]

/-- Every effective isomorphism induces a Borel isomorphism. -/
noncomputable def EffectiveIso.toBorelIso {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    {F G : ComputableFunctor C D} (Λ : EffectiveIso F G) :
    BorelIso F.toBorelFunctor G.toBorelFunctor where
  iso := Λ.iso
  iso_mem := Λ.iso_mem
  naturality := Λ.naturality
  iso_borel := by
    obtain ⟨L, hL, hLeq⟩ := Λ.iso_computable
    obtain ⟨Ψ, hΨm, hΨeq⟩ := hL.exists_measurable_eqOn
    refine ⟨fun c => Ψ (atomicDiag c), hΨm.comp measurable_atomicDiag, fun c hc => ?_⟩
    dsimp only
    rw [hΨeq (atomicDiag c) ⟨c, hc, rfl⟩, hLeq c hc]

/-- **CBF-reducibility implies BBF-reducibility**. -/
theorem CBFReducible.toBBFReducible {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Encodable (Σ n, L₁.Relations n)] [Encodable (Σ n, L₂.Relations n)]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (h : CBFReducible C D) : BBFReducible C D := by
  obtain ⟨F, G, ΛC, ΛD, htriC, htriD⟩ := h
  let ΛC' : BorelIso (G.toBorelFunctor.comp F.toBorelFunctor.toIsoClosure) (BorelFunctor.id C) :=
    { iso := ΛC.iso
      iso_mem := ΛC.iso_mem
      naturality := ΛC.naturality
      iso_borel := ΛC.toBorelIso.iso_borel }
  let ΛD' : BorelIso (F.toBorelFunctor.toIsoClosure.comp G.toBorelFunctor)
      (BorelFunctor.id (isoClosure (F.toBorelFunctor.obj '' C))) :=
    { iso := ΛD.iso
      iso_mem := ΛD.iso_mem
      naturality := ΛD.naturality
      iso_borel := ΛD.toBorelIso.iso_borel }
  exact ⟨F.toBorelFunctor, G.toBorelFunctor, ΛC', ΛD', htriC, htriD⟩

/-- **On top for CBF implies on top for BBF**. -/
theorem OnTopCBF.toOnTopBBF {L : Language.{0, 0}} [L.IsRelational] [Encodable (Σ n, L.Relations n)]
    {D : Set (RelationalConfiguration L ℕ)} (h : OnTopCBF D) : OnTopBBF D := by
  intro L' _ _ C hinv hmeas
  let _ : Encodable (Σ n, L'.Relations n) := Encodable.ofCountable _
  exact (h L' C hinv hmeas).toBBFReducible

/-- **BBF-reducibility implies Borel reducibility**. -/
theorem BBFReducible.toBorelReducibleClass {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (h : BBFReducible C D) : BorelReducibleClass C D := by
  obtain ⟨F, G, ΛC, _, _, _⟩ := h
  obtain ⟨Φ, hΦm, hΦeq⟩ := F.obj_borel
  refine BorelReducibleClass.of_ambient Φ hΦm
    (fun c hc => by rw [hΦeq c hc]; exact F.obj_mem c hc) fun c hc d hd => ?_
  rw [hΦeq c hc, hΦeq d hd]
  constructor
  · intro hcd
    obtain ⟨f, hf⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
    exact isoSetoid_iff_exists_perm_smul_eq.mpr ⟨F.map c d f, F.map_iso c hc d hd f hf⟩
  · intro hFd
    obtain ⟨g, hg⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hFd
    have hFc : F.obj c ∈ isoClosure (F.obj '' C) := subset_isoClosure _ ⟨c, hc, rfl⟩
    have hFd' : F.obj d ∈ isoClosure (F.obj '' C) := subset_isoClosure _ ⟨d, hd, rfl⟩
    have h1 := G.map_iso (F.obj c) hFc (F.obj d) hFd' g hg
    have h2 : ΛC.iso c • G.obj (F.obj c) = c := ΛC.iso_mem c hc
    have h3 : ΛC.iso d • G.obj (F.obj d) = d := ΛC.iso_mem d hd
    have h2inv : (ΛC.iso c)⁻¹ • c = G.obj (F.obj c) := inv_smul_eq_iff.mpr h2.symm
    refine isoSetoid_iff_exists_perm_smul_eq.mpr
      ⟨ΛC.iso d * G.map (F.obj c) (F.obj d) g * (ΛC.iso c)⁻¹, ?_⟩
    rw [mul_smul, mul_smul, h2inv, h1, h3]

/-- **On top for BBF implies on top for Borel reducibility**. -/
theorem OnTopBBF.toOnTopBorel {L : Language.{0, 0}} [L.IsRelational]
    {D : Set (RelationalConfiguration L ℕ)} (h : OnTopBBF D) : OnTopBorel D :=
  OnTopBorel.mk fun L' _ _ C hinv hmeas => (h L' C hinv hmeas).toBorelReducibleClass

theorem BBFReducible.mono_right {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D D' : Set (RelationalConfiguration L₂ ℕ)}
    (h : BBFReducible C D) (hDD' : D ⊆ D') : BBFReducible C D' := by
  obtain ⟨F, G, ΛC, ΛD, htriC, htriD⟩ := h
  exact ⟨F.restrict subset_rfl hDD', G, ΛC, ΛD, htriC, htriD⟩

theorem OnTopBBF.mono {L : Language.{0, 0}} [L.IsRelational]
    {C D : Set (RelationalConfiguration L ℕ)} (hC : OnTopBBF C) (hCD : C ⊆ D) : OnTopBBF D :=
  fun L' _ _ E hinv hmeas => (hC L' E hinv hmeas).mono_right hCD

/-- **Automorphism group preservation under BBF-reducibility**: if `C` is BBF-reducible to `D`,
then for every `c ∈ C` there exists `d ∈ D` such that `AutConfig c ≃* AutConfig d`. -/
theorem BBFReducible.exists_autGroup_iso {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (h : BBFReducible C D) {c : RelationalConfiguration L₁ ℕ} (hc : c ∈ C) :
    ∃ d ∈ D, Nonempty (AutConfig c ≃* AutConfig d) := by
  obtain ⟨F, G, ΛC, ΛD, htriC, _⟩ := h
  have hFc : F.obj c ∈ isoClosure (F.obj '' C) := subset_isoClosure _ ⟨c, hc, rfl⟩
  have hGFc : G.obj (F.obj c) ∈ C := G.obj_mem _ hFc
  have hLC : ΛC.iso c • G.obj (F.obj c) = c := ΛC.iso_mem c hc
  have hLD : ΛD.iso (F.obj c) • F.obj (G.obj (F.obj c)) = F.obj c := ΛD.iso_mem _ hFc
  have hLCinv : (ΛC.iso c)⁻¹ • c = G.obj (F.obj c) := inv_smul_eq_iff.mpr hLC.symm
  refine ⟨F.obj c, F.obj_mem c hc, ⟨{
    toFun := fun f =>
      ⟨F.map c c f.1, mem_autConfig_iff.mpr (F.map_iso c hc c hc f.1 (mem_autConfig_iff.mp f.2))⟩
    invFun := fun g =>
      ⟨ΛC.iso c * G.map (F.obj c) (F.obj c) g.1 * (ΛC.iso c)⁻¹, by
        rw [mem_autConfig_iff, mul_smul, mul_smul, hLCinv,
          G.map_iso _ hFc _ hFc g.1 (mem_autConfig_iff.mp g.2), hLC]⟩
    left_inv := fun f => by
      ext x
      have hnat := ΛC.naturality c hc c hc f.1 (mem_autConfig_iff.mp f.2)
      change (ΛC.iso c * G.map (F.obj c) (F.obj c) (F.map c c f.1) * (ΛC.iso c)⁻¹) x = f.1 x
      have hnat' : ΛC.iso c * G.map (F.obj c) (F.obj c) (F.map c c f.1) = f.1 * ΛC.iso c := hnat
      rw [hnat', mul_inv_cancel_right]
    right_inv := fun g => by
      ext x
      have hg : g.1 • F.obj c = F.obj c := mem_autConfig_iff.mp g.2
      have hGmap : G.map (F.obj c) (F.obj c) g.1 • G.obj (F.obj c) = G.obj (F.obj c) :=
        G.map_iso _ hFc _ hFc g.1 hg
      have hstep1 : F.map c c (ΛC.iso c * G.map (F.obj c) (F.obj c) g.1 * (ΛC.iso c)⁻¹) =
          F.map (G.obj (F.obj c)) c (ΛC.iso c) *
            F.map (G.obj (F.obj c)) (G.obj (F.obj c)) (G.map (F.obj c) (F.obj c) g.1) *
            F.map c (G.obj (F.obj c)) (ΛC.iso c)⁻¹ := by
        rw [F.map_comp c hc (G.obj (F.obj c)) hGFc c hc (ΛC.iso c)⁻¹
              (ΛC.iso c * G.map (F.obj c) (F.obj c) g.1) hLCinv (by rw [mul_smul, hGmap, hLC]),
          F.map_comp (G.obj (F.obj c)) hGFc (G.obj (F.obj c)) hGFc c hc
              (G.map (F.obj c) (F.obj c) g.1) (ΛC.iso c) hGmap hLC]
      have hinv := F.map_inv hGFc hc hLC
      have hnatD := ΛD.naturality (F.obj c) hFc (F.obj c) hFc g.1 hg
      have hnatD' : ΛD.iso (F.obj c) *
          F.map (G.obj (F.obj c)) (G.obj (F.obj c)) (G.map (F.obj c) (F.obj c) g.1) =
          g.1 * ΛD.iso (F.obj c) := hnatD
      change (F.map c c (ΛC.iso c * G.map (F.obj c) (F.obj c) g.1 * (ΛC.iso c)⁻¹)) x = g.1 x
      rw [hstep1, hinv, htriC c hc, hnatD', mul_inv_cancel_right]
    map_mul' := fun f₁ f₂ => by
      ext x
      change (F.map c c (f₁.1 * f₂.1)) x = (F.map c c f₁.1 * F.map c c f₂.1) x
      rw [F.map_comp c hc c hc c hc f₂.1 f₁.1
        (mem_autConfig_iff.mp f₂.2) (mem_autConfig_iff.mp f₁.2)] }⟩⟩

end BorelFunctors

/-! ### 8. Fact (b): Complementing graphs gives a CBF-reduction `Free(G) ≤_CBF Free(Gᶜ)` -/

section FactB

/-- Graph complement on `RelationalConfiguration Language.graph ℕ`: flips every off-diagonal
edge and keeps diagonal entries `false`. -/
noncomputable def complGraphConfig (c : RelationalConfiguration Language.graph ℕ) :
    RelationalConfiguration Language.graph ℕ :=
  let _ : Language.graph.Structure ℕ :=
    { funMap := fun f _ => (IsEmpty.false f).elim
      RelMap := fun {n} _ x =>
        match n, x with
        | 2, x => x 0 ≠ x 1 ∧ c.eval (atom Language.adj ![x 0, x 1]) = false
        | _, _ => False }
  ofStructure Language.graph ℕ

@[simp]
theorem eval_complGraphConfig_atom (c : RelationalConfiguration Language.graph ℕ) (u v : ℕ) :
    (complGraphConfig c).eval (atom Language.adj ![u, v]) =
      (decide (u ≠ v) && !c.eval (atom Language.adj ![u, v])) := by
  unfold complGraphConfig
  rw [@eval_ofStructure Language.graph ℕ
    { funMap := fun f _ => (IsEmpty.false f).elim
      RelMap := fun {n} _ x =>
        match n, x with
        | 2, x => x 0 ≠ x 1 ∧ c.eval (atom Language.adj ![x 0, x 1]) = false
        | _, _ => False }
    _ Language.adj ![u, v] ]
  by_cases huv : u = v <;> cases h : c.eval (atom Language.adj ![u, v]) <;> simp [huv, h]

theorem complGraphConfig_eq_toRelationalConfiguration_compl
    {c : RelationalConfiguration Language.graph ℕ} (hc : IsSimpleGraph c) :
    complGraphConfig c = (c.toSimpleGraph hc)ᶜ.toRelationalConfiguration := by
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    cases R
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx, eval_complGraphConfig_atom, eval_atom_adj_eq_adjAtom_of_isSimpleGraph hc,
      eval_atom_adj_eq_adjAtom_of_isSimpleGraph
        (SimpleGraph.isSimpleGraph_toRelationalConfiguration _),
      SimpleGraph.eval_toRelationalConfiguration_adjAtom]
    rw [SimpleGraph.compl_adj, toSimpleGraph_adj]
    by_cases hne : x 0 = x 1 <;> cases c.eval (adjAtom (x 0) (x 1)) <;> simp [hne]

theorem isSimpleGraph_complGraphConfig {c : RelationalConfiguration Language.graph ℕ}
    (hc : IsSimpleGraph c) : IsSimpleGraph (complGraphConfig c) := by
  rw [complGraphConfig_eq_toRelationalConfiguration_compl hc]
  exact SimpleGraph.isSimpleGraph_toRelationalConfiguration _

theorem toSimpleGraph_complGraphConfig {c : RelationalConfiguration Language.graph ℕ}
    (hc : IsSimpleGraph c) :
    (complGraphConfig c).toSimpleGraph (isSimpleGraph_complGraphConfig hc) =
      (c.toSimpleGraph hc)ᶜ := by
  ext u v
  simp only [toSimpleGraph_adj, complGraphConfig_eq_toRelationalConfiguration_compl hc,
    SimpleGraph.eval_toRelationalConfiguration_adjAtom, decide_eq_true_eq]

theorem complGraphConfig_involutive {c : RelationalConfiguration Language.graph ℕ}
    (hc : IsSimpleGraph c) : complGraphConfig (complGraphConfig c) = c := by
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    cases R
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx, eval_complGraphConfig_atom, eval_complGraphConfig_atom]
    by_cases hne : x 0 = x 1
    · rw [eval_atom_adj_eq_adjAtom_of_isSimpleGraph hc, hne, (isSimpleGraph_iff.mp hc).2 (x 1)]
      simp
    · simp [hne]

theorem perm_smul_complGraphConfig (f : Equiv.Perm ℕ)
    (c : RelationalConfiguration Language.graph ℕ) :
    f • complGraphConfig c = complGraphConfig (f • c) := by
  ext a
  induction a using Atom.induction_atom with
  | h R x =>
    cases R
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have hfx : (⇑(Equiv.symm f) ∘ ![x 0, x 1]) = ![f⁻¹ (x 0), f⁻¹ (x 1)] := by
      ext i; fin_cases i <;> rfl
    rw [hx]
    change (f • complGraphConfig c).eval (atom Language.adj ![x 0, x 1]) =
      (complGraphConfig (f • c)).eval (atom Language.adj ![x 0, x 1])
    rw [eval_perm_smul, Atom.map_atom, hfx, eval_complGraphConfig_atom,
      eval_complGraphConfig_atom, eval_perm_smul, Atom.map_atom, hfx]
    simp

/-- Computing `atomicDiag (complGraphConfig c)` from `atomicDiag c` is a total Turing operator. -/
theorem isTuringOp_atomicDiag_complGraphConfig :
    IsTuringOp (fun O =>
      atomicDiag (complGraphConfig (ofAtomicDiag (L := Language.graph) O))) := by
  let B : ℕ → ℕ := fun k => k + 1
  let g : ℕ × List ℕ → ℕ := fun p =>
    if p.1.unpair.1 = graphAdjRelCode then
      match Denumerable.ofNat (List ℕ) p.1.unpair.2 with
      | [u, v] =>
        if u ≠ v then
          if p.2.getD p.1 0 = 0 then 1 else 0
        else 0
      | _ => 0
    else 0
  have hB : Computable B := Primrec.succ.to_comp
  have hg : Computable g := by
    have hunpL : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
    have hunpR : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair
    have hr0 : PrimrecPred (fun p : ℕ × List ℕ => p.1.unpair.1 = graphAdjRelCode) :=
      Primrec.eq.comp (hunpL.comp Primrec.fst) (Primrec.const graphAdjRelCode)
    have hl : Primrec (fun p : ℕ × List ℕ => Denumerable.ofNat (List ℕ) p.1.unpair.2) :=
      (Primrec.ofNat (List ℕ)).comp (hunpR.comp Primrec.fst)
    have hget0 : Primrec (fun l : List ℕ => l.getD 0 0) :=
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const 0))
        (Primrec.const 0)).of_eq fun l => by simp [List.getD_eq_getElem?_getD]
    have hget1 : Primrec (fun l : List ℕ => l.getD 1 0) :=
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const 1))
        (Primrec.const 0)).of_eq fun l => by simp [List.getD_eq_getElem?_getD]
    have hval : Primrec (fun p : ℕ × List ℕ => p.2.getD p.1 0) :=
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd Primrec.fst)
        (Primrec.const 0)).of_eq fun p => by simp [List.getD_eq_getElem?_getD]
    have hlen2 : PrimrecPred (fun p : ℕ × List ℕ =>
        (Denumerable.ofNat (List ℕ) p.1.unpair.2).length = 2) :=
      Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.const 2)
    have hne : PrimrecPred (fun p : ℕ × List ℕ =>
        (Denumerable.ofNat (List ℕ) p.1.unpair.2).getD 0 0 ≠
          (Denumerable.ofNat (List ℕ) p.1.unpair.2).getD 1 0) :=
      (Primrec.eq.comp (hget0.comp hl) (hget1.comp hl)).not
    have hv0 : PrimrecPred (fun p : ℕ × List ℕ => p.2.getD p.1 0 = 0) :=
      Primrec.eq.comp hval (Primrec.const 0)
    have hmain := Primrec.ite hr0
      (Primrec.ite hlen2
        (Primrec.ite hne (Primrec.ite hv0 (Primrec.const 1) (Primrec.const 0)) (Primrec.const 0))
        (Primrec.const 0))
      (Primrec.const 0)
    refine (hmain.of_eq fun p => ?_).to_comp
    dsimp only [g]
    by_cases h0 : p.1.unpair.1 = graphAdjRelCode
    · simp only [h0, ↓reduceIte]
      cases Denumerable.ofNat (List ℕ) p.1.unpair.2 with
      | nil => simp
      | cons u rest =>
        cases rest with
        | nil => simp
        | cons v rest' =>
          cases rest' with
          | nil => simp
          | cons _ _ => simp
    · simp [h0]
  refine (IsTuringOp.of_prefix hB hg).congr fun O k => ?_
  rw [atomicDiag_graph_eq]
  dsimp only [B, g]
  by_cases h0 : k.unpair.1 = graphAdjRelCode
  · simp only [h0, ↓reduceIte]
    cases hl : Denumerable.ofNat (List ℕ) k.unpair.2 with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil => rfl
      | cons v rest' =>
        cases rest' with
        | nil =>
          have hl_enc : Encodable.encode ([u, v] : List ℕ) = k.unpair.2 := by
            rw [← hl, Denumerable.encode_ofNat]
          have hk_eq : atomCodeOf (L := Language.graph) Language.adj ![u, v] = k := by
            rw [atomCodeOf_adj, hl_enc, ← h0, Nat.pair_unpair]
          have hget : ((List.range (k + 1)).map O).getD k 0 = O k := by
            simp [List.getD_eq_getElem?_getD]
          dsimp only
          rw [eval_complGraphConfig_atom, eval_ofAtomicDiag, hk_eq, hget]
          by_cases huv : u ≠ v
          · by_cases hOk : O k = 0 <;> simp [huv, hOk]
          · simp [huv]
        | cons _ _ => rfl
  · simp [h0]

/-- **Fact (b) (Section 4)**: For every graph `G`, `FreeClass G` is CBF-reducible to
`FreeClass Gᶜ` via edge complementation. -/
theorem cbfReducible_freeClass_compl {V : Type*} (G : SimpleGraph V) :
    CBFReducible (FreeClass G) (FreeClass Gᶜ) := by
  have hmem : ∀ c ∈ FreeClass G, complGraphConfig c ∈ FreeClass Gᶜ := by
    intro c hc
    obtain ⟨hsg, hne⟩ := mem_freeClass_iff.mp hc
    refine mem_freeClass_iff.mpr ⟨isSimpleGraph_complGraphConfig hsg, ?_⟩
    rw [toSimpleGraph_complGraphConfig hsg]
    exact mem_freeGraphClass_iff.mp
      ((compl_mem_freeGraphClass_iff (G := G) (H := c.toSimpleGraph hsg)).mpr
        (mem_freeGraphClass_iff.mpr hne))
  have hmem' : ∀ c ∈ FreeClass Gᶜ, complGraphConfig c ∈ FreeClass G := by
    intro c hc
    obtain ⟨hsg, hne⟩ := mem_freeClass_iff.mp hc
    refine mem_freeClass_iff.mpr ⟨isSimpleGraph_complGraphConfig hsg, ?_⟩
    rw [toSimpleGraph_complGraphConfig hsg]
    have h1 := (compl_mem_freeGraphClass_iff (G := Gᶜ) (H := c.toSimpleGraph hsg)).mpr
      (mem_freeGraphClass_iff.mpr hne)
    rw [compl_compl] at h1
    exact mem_freeGraphClass_iff.mp h1
  let F : ComputableFunctor (FreeClass G) (FreeClass Gᶜ) :=
    { obj := complGraphConfig
      map := fun _ _ f => f
      obj_mem := hmem
      map_iso := fun _ _ _ _ f hf => by rw [perm_smul_complGraphConfig, hf]
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ _ _ _ _ _ _ _ => rfl
      obj_computable :=
        ⟨fun O => atomicDiag (complGraphConfig (ofAtomicDiag (L := Language.graph) O)),
          isTuringOp_atomicDiag_complGraphConfig.toOn,
          fun c _ => by dsimp only; rw [ofAtomicDiag_atomicDiag]⟩
      map_computable :=
        ⟨fun O n => O (2 * (2 * n) + 1), IsTuringOp.proj2_join3.toOn,
          fun _ _ _ _ _ _ => funext fun n => join3_proj2 _ _ _ n⟩ }
  have hcl : isoClosure (F.obj '' FreeClass G) ⊆ FreeClass Gᶜ :=
    isoClosure_subset_of_isomorphismInvariant (by rintro _ ⟨c, hc, rfl⟩; exact hmem c hc)
      (isomorphismInvariant_freeClass Gᶜ)
  let Gfun : ComputableFunctor (isoClosure (F.obj '' FreeClass G)) (FreeClass G) :=
    { obj := complGraphConfig
      map := fun _ _ f => f
      obj_mem := fun d hd => hmem' d (hcl hd)
      map_iso := fun _ _ _ _ f hf => by rw [perm_smul_complGraphConfig, hf]
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ _ _ _ _ _ _ _ => rfl
      obj_computable :=
        ⟨fun O => atomicDiag (complGraphConfig (ofAtomicDiag (L := Language.graph) O)),
          isTuringOp_atomicDiag_complGraphConfig.toOn,
          fun d _ => by dsimp only; rw [ofAtomicDiag_atomicDiag]⟩
      map_computable :=
        ⟨fun O n => O (2 * (2 * n) + 1), IsTuringOp.proj2_join3.toOn,
          fun _ _ _ _ _ _ => funext fun n => join3_proj2 _ _ _ n⟩ }
  let ΛC : EffectiveIso (Gfun.comp F.toIsoClosure) (ComputableFunctor.id (FreeClass G)) :=
    { iso := fun _ => 1
      iso_mem := fun c hc => by
        change (1 : Equiv.Perm ℕ) • complGraphConfig (complGraphConfig c) = c
        rw [one_smul, complGraphConfig_involutive (mem_freeClass_iff.mp hc).1]
      naturality := fun _ _ _ _ _ _ => by
        simp [F, Gfun, ComputableFunctor.comp, ComputableFunctor.toIsoClosure, ComputableFunctor.id]
      iso_computable := ⟨fun _ n => n, (IsTuringOp.const_of_computable Computable.id).toOn,
        fun _ _ => rfl⟩ }
  let ΛD : EffectiveIso (F.toIsoClosure.comp Gfun)
      (ComputableFunctor.id (isoClosure (F.obj '' FreeClass G))) :=
    { iso := fun _ => 1
      iso_mem := fun d hd => by
        change (1 : Equiv.Perm ℕ) • complGraphConfig (complGraphConfig d) = d
        rw [one_smul, complGraphConfig_involutive (mem_freeClass_iff.mp (hcl hd)).1]
      naturality := fun _ _ _ _ _ _ => by
        simp [F, Gfun, ComputableFunctor.comp, ComputableFunctor.toIsoClosure, ComputableFunctor.id]
      iso_computable := ⟨fun _ n => n, (IsTuringOp.const_of_computable Computable.id).toOn,
        fun _ _ => rfl⟩ }
  exact ⟨F, Gfun, ΛC, ΛD, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Borel-reducibility corollary of Fact (b): `FreeClass G` Borel reduces to `FreeClass Gᶜ`. -/
theorem borelReducibleClass_freeClass_compl {V : Type*} (G : SimpleGraph V) :
    BorelReducibleClass (FreeClass G) (FreeClass Gᶜ) :=
  (cbfReducible_freeClass_compl G).toBBFReducible.toBorelReducibleClass

end FactB

end Papers.arxiv_2512_09832

