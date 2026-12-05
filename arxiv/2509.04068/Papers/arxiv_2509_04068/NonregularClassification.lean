module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Muzychuk, Christian Pech, Andrew
   Woldar, "Classification of thin Jordan schemes", arXiv:2509.04068,
   https://arxiv.org/abs/2509.04068, DOI: https://doi.org/10.5802/alco.489. Original paper
   copyright (c) 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.JordanBipartition
public import PaperLib.Combinatorics.AssociationScheme.JordanConfig
public import PaperLib.Combinatorics.AssociationScheme.Rainbow
public import PaperLib.Combinatorics.AssociationScheme.RainbowFusion
public import PaperLib.Combinatorics.AssociationScheme.RelCoherentConfig
public import Papers.arxiv_2509_04068.NonregularThin

import Mathlib.Data.Fintype.BigOperators

/-!
# Section 3.1 (cont.): Classification of Nonregular Thin Jordan Schemes (`Prop L347`, `Thm L482`)

Formalizes Proposition (L347) (`clm2`) and Theorem (L482) of Muzychuk–Pech–Woldar (*Classification
of thin Jordan schemes*, arXiv:2509.04068):

* `prop_L347_clm2`, `prop_L347_clm2_alg`: Every finite nonregular thin Jordan scheme $(\Omega, S)$
  is combinatorially isomorphic to `jGroupRelSet G` for a finite abelian group $G$ (and its coherent
  Jordan algebra is permutation-conjugate to `jGroupAlg F G`).
* `twoFiberGroupRelSet`, `isRelCoherentConfig_twoFiberGroupRelSet`, and
  `relCoherentClosure_jGroupRelSet_eq`: Explicit two-fiber coherent closure $\mathcal{W}$ of
  `jGroupRelSet G`.
* `thm_L482`: Complete classification `(a)`, `(b)`, and `(c)` (`RelRainbowIso (jGroupRelSet G)
  (jGroupRelSet H) ↔ G ≃* H`).
-/

public section

open scoped Matrix
open AssociationScheme

namespace Papers.arxiv_2509_04068

universe u v w

/-! ### Block Decomposition and Proof of Proposition (L347) (`clm2`) -/

section ClassificationProof

private def diagBlockRel {X : Type*} (α β : Equiv.Perm X) : Set ((X ⊕ X) × (X ⊕ X)) :=
  {p : (X ⊕ X) × (X ⊕ X) | Sum.map α β p.1 = p.2}

private def off01BlockRel {X : Type*} (γ : Equiv.Perm X) : Set ((X ⊕ X) × (X ⊕ X)) :=
  {p : (X ⊕ X) × (X ⊕ X) | ∃ x : X, p = (Sum.inl x, Sum.inr (γ x))}

private def off10BlockRel {X : Type*} (δ : Equiv.Perm X) : Set ((X ⊕ X) × (X ⊕ X)) :=
  {p : (X ⊕ X) × (X ⊕ X) | ∃ x : X, p = (Sum.inr x, Sum.inl (δ x))}

private lemma mem_diagBlockRel_inl_inl {X : Type*} {α β : Equiv.Perm X} {x y : X} :
    (Sum.inl x, Sum.inl y) ∈ diagBlockRel α β ↔ α x = y := by
  simp [diagBlockRel]

private lemma mem_diagBlockRel_inr_inr {X : Type*} {α β : Equiv.Perm X} {x y : X} :
    (Sum.inr x, Sum.inr y) ∈ diagBlockRel α β ↔ β x = y := by
  simp [diagBlockRel]

private lemma notMem_diagBlockRel_inl_inr {X : Type*} {α β : Equiv.Perm X} {x y : X} :
    (Sum.inl x, Sum.inr y) ∉ diagBlockRel α β := by
  simp [diagBlockRel]

private lemma notMem_diagBlockRel_inr_inl {X : Type*} {α β : Equiv.Perm X} {x y : X} :
    (Sum.inr x, Sum.inl y) ∉ diagBlockRel α β := by
  simp [diagBlockRel]

private lemma mem_off01BlockRel_inl_inr {X : Type*} {γ : Equiv.Perm X} {x y : X} :
    (Sum.inl x, Sum.inr y) ∈ off01BlockRel γ ↔ γ x = y := by
  simp [off01BlockRel, eq_comm]

private lemma notMem_off01BlockRel_inl_inl {X : Type*} {γ : Equiv.Perm X} {x y : X} :
    (Sum.inl x, Sum.inl y) ∉ off01BlockRel γ := by
  simp [off01BlockRel]

private lemma notMem_off01BlockRel_inr_inl {X : Type*} {γ : Equiv.Perm X} {x y : X} :
    (Sum.inr x, Sum.inl y) ∉ off01BlockRel γ := by
  simp [off01BlockRel]

private lemma notMem_off01BlockRel_inr_inr {X : Type*} {γ : Equiv.Perm X} {x y : X} :
    (Sum.inr x, Sum.inr y) ∉ off01BlockRel γ := by
  simp [off01BlockRel]

private lemma mem_off10BlockRel_inr_inl {X : Type*} {δ : Equiv.Perm X} {x y : X} :
    (Sum.inr x, Sum.inl y) ∈ off10BlockRel δ ↔ δ x = y := by
  simp [off10BlockRel, eq_comm]

private lemma notMem_off10BlockRel_inl_inl {X : Type*} {δ : Equiv.Perm X} {x y : X} :
    (Sum.inl x, Sum.inl y) ∉ off10BlockRel δ := by
  simp [off10BlockRel]

private lemma notMem_off10BlockRel_inl_inr {X : Type*} {δ : Equiv.Perm X} {x y : X} :
    (Sum.inl x, Sum.inr y) ∉ off10BlockRel δ := by
  simp [off10BlockRel]

private lemma notMem_off10BlockRel_inr_inr {X : Type*} {δ : Equiv.Perm X} {x y : X} :
    (Sum.inr x, Sum.inr y) ∉ off10BlockRel δ := by
  simp [off10BlockRel]

private lemma relTranspose_off01BlockRel {X : Type*} (γ : Equiv.Perm X) :
    relTranspose (off01BlockRel γ) = off10BlockRel γ⁻¹ := by
  ext ⟨a | a, b | b⟩
  · simp [mem_relTranspose_iff, notMem_off01BlockRel_inl_inl, notMem_off10BlockRel_inl_inl]
  · simp [mem_relTranspose_iff, notMem_off01BlockRel_inr_inl, notMem_off10BlockRel_inl_inr]
  · simp [mem_relTranspose_iff, mem_off01BlockRel_inl_inr, mem_off10BlockRel_inr_inl,
      γ.symm_apply_eq, eq_comm]
  · simp [mem_relTranspose_iff, notMem_off01BlockRel_inr_inr, notMem_off10BlockRel_inr_inr]

lemma mem_image_prodMap_iff {A B : Type*} (f : A ≃ B) (s : Set (A × A)) (p : B × B) :
    p ∈ Prod.map f f '' s ↔ (f.symm p.1, f.symm p.2) ∈ s := by
  constructor
  · rintro ⟨⟨u, v⟩, huv, heq⟩
    have hu : f u = p.1 := congrArg Prod.fst heq
    have hv : f v = p.2 := congrArg Prod.snd heq
    rw [← hu, ← hv, f.symm_apply_apply, f.symm_apply_apply]
    exact huv
  · intro hp
    exact ⟨(f.symm p.1, f.symm p.2), hp,
      Prod.ext (f.apply_symm_apply p.1) (f.apply_symm_apply p.2)⟩

lemma isRegularRel_image_equiv {X Y : Type*} {s : Set (X × X)} (e : X ≃ Y) :
    IsRegularRel (Prod.map e e '' s) ↔ IsRegularRel s := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun x ↦ ?_⟩
    have hbij : relNbhd (Prod.map e e '' s) (e x) = e '' relNbhd s x := by
      ext y
      simp only [mem_relNbhd_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        have ha : e a = e x := congrArg Prod.fst heq
        have hb : e b = y := congrArg Prod.snd heq
        exact ⟨b, (e.injective ha) ▸ hab, hb⟩
      · rintro ⟨b, hxb, rfl⟩
        exact ⟨(x, b), hxb, rfl⟩
    rw [← hk (e x), hbij, Set.ncard_image_of_injective _ e.injective]
  · rintro ⟨k, hk⟩
    refine ⟨k, fun y ↦ ?_⟩
    have hbij : relNbhd (Prod.map e e '' s) y = e '' relNbhd s (e.symm y) := by
      ext z
      simp only [mem_relNbhd_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨a, b⟩, hab, heq⟩
        have ha : e a = y := congrArg Prod.fst heq
        have hb : e b = z := congrArg Prod.snd heq
        exact ⟨b, by rw [← ha, e.symm_apply_apply]; exact hab, hb⟩
      · rintro ⟨b, hxb, rfl⟩
        exact ⟨(e.symm y, b), hxb, Prod.ext (e.apply_symm_apply y) rfl⟩
    rw [hbij, Set.ncard_image_of_injective _ e.injective, hk (e.symm y)]

private lemma exists_diagBlockRel_of_isRegularRel {X : Type*} [Finite X]
    {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))} (hJ₀ : IsThinRelJordanScheme S₀)
    {s : Set ((X ⊕ X) × (X ⊕ X))} (hs : s ∈ S₀) (hreg : IsRegularRel s)
    (hsub : s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr)) :
    ∃ α β : Equiv.Perm X, s = diagBlockRel α β := by
  classical
  obtain ⟨π, hπ, _⟩ := IsThinRel.existsUnique_perm_of_isRegularRel hreg (hJ₀.2 s hs)
    ((IsRelJordanConfig.isRelRainbow hJ₀.1.1).nonempty hs)
  have hL : ∀ x : X, ∃ y : X, π (Sum.inl x) = Sum.inl y := by
    intro x
    have hm : (Sum.inl x, π (Sum.inl x)) ∈ s := by rw [hπ]; rfl
    rcases hsub hm with ⟨_, ⟨y, hy⟩⟩ | ⟨⟨z, hz⟩, _⟩
    · exact ⟨y, hy.symm⟩
    · exact absurd hz (by simp)
  have hR : ∀ x : X, ∃ y : X, π (Sum.inr x) = Sum.inr y := by
    intro x
    have hm : (Sum.inr x, π (Sum.inr x)) ∈ s := by rw [hπ]; rfl
    rcases hsub hm with ⟨⟨z, hz⟩, _⟩ | ⟨_, ⟨y, hy⟩⟩
    · exact absurd hz (by simp)
    · exact ⟨y, hy.symm⟩
  let f : X → X := fun x ↦ Classical.choose (hL x)
  let g : X → X := fun x ↦ Classical.choose (hR x)
  have hf : ∀ x : X, π (Sum.inl x) = Sum.inl (f x) := fun x ↦ Classical.choose_spec (hL x)
  have hg : ∀ x : X, π (Sum.inr x) = Sum.inr (g x) := fun x ↦ Classical.choose_spec (hR x)
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    have h1 : π (Sum.inl x₁) = π (Sum.inl x₂) := by rw [hf, hf, h]
    exact Sum.inl.inj (π.injective h1)
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ by
    have h1 : π (Sum.inr x₁) = π (Sum.inr x₂) := by rw [hg, hg, h]
    exact Sum.inr.inj (π.injective h1)
  let α : Equiv.Perm X := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let β : Equiv.Perm X := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨α, β, ?_⟩
  rw [hπ]
  ext ⟨a | a, b | b⟩
  · simp [diagBlockRel, α, hf]
  · simp [diagBlockRel, hf]
  · simp [diagBlockRel, hg]
  · simp [diagBlockRel, β, hg]

private lemma exists_off01BlockRel_of_subset {X : Type*} [Finite X]
    {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))} (hJ₀ : IsThinRelJordanScheme S₀)
    {s : Set ((X ⊕ X) × (X ⊕ X))} (hs : s ∈ S₀)
    (hsub : s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr) :
    ∃ γ : Equiv.Perm X, s = off01BlockRel γ := by
  have hdisj : Disjoint (Set.range (Sum.inl : X → X ⊕ X)) (Set.range (Sum.inr : X → X ⊕ X)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact absurd hy (by simp)
  have hnb := fun x : X ↦
    hJ₀.1.ncard_relNbhd_of_subset_bipartite hs hdisj hsub (Sum.inl x)
  obtain ⟨⟨p, q⟩, hpq⟩ := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).nonempty hs
  obtain ⟨x₀, hx₀⟩ := (hsub hpq).1
  have hpos : 0 < (relNbhd s (Sum.inl x₀)).ncard := by
    have hne : (relNbhd s (Sum.inl x₀)).Nonempty := ⟨q, by simpa [hx₀] using hpq⟩
    exact hne.ncard_pos
  have hle : (relNbhd s (Sum.inl x₀)).ncard ≤ 1 :=
    (isThinRel_iff_ncard_le_one.mp (hJ₀.2 s hs) (Sum.inl x₀)).1
  have hnum : jordanIntersectionNumber s (relTranspose s) (fullDiagRel (X ⊕ X)) = 1 := by
    have h0 := hnb x₀
    have hmem : Sum.inl x₀ ∈ Set.range (Sum.inl : X → X ⊕ X) := ⟨x₀, rfl⟩
    simp only [hmem, ↓reduceIte] at h0
    omega
  have hall_one : ∀ x : X, (relNbhd s (Sum.inl x)).ncard = 1 := fun x ↦ by
    have h0 := hnb x
    have hmem : Sum.inl x ∈ Set.range (Sum.inl : X → X ⊕ X) := ⟨x, rfl⟩
    simp only [hmem, ↓reduceIte] at h0
    rw [h0, hnum]
  have hex : ∀ x : X, ∃ y : X, (Sum.inl x, Sum.inr y) ∈ s := fun x ↦ by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hall_one x)
    have hwin : w ∈ relNbhd s (Sum.inl x) := by rw [hw]; exact Set.mem_singleton w
    obtain ⟨y, hy⟩ := (hsub hwin).2
    exact ⟨y, by simpa [hy] using hwin⟩
  let f : X → X := fun x ↦ Classical.choose (hex x)
  have hf : ∀ x : X, (Sum.inl x, Sum.inr (f x)) ∈ s := fun x ↦ Classical.choose_spec (hex x)
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    have h1 : Sum.inl x₁ ∈ relNbhd (relTranspose s) (Sum.inr (f x₁)) := hf x₁
    have h2 : Sum.inl x₂ ∈ relNbhd (relTranspose s) (Sum.inr (f x₁)) := by
      rw [h]; exact hf x₂
    have hsub_one : (relNbhd (relTranspose s) (Sum.inr (f x₁))).Subsingleton :=
      (isThinRel_iff.mp (hJ₀.2 s hs) (Sum.inr (f x₁))).2
    exact Sum.inl.inj (hsub_one h1 h2)
  let γ : Equiv.Perm X := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨γ, ?_⟩
  ext ⟨a | a, b | b⟩
  · exact ⟨fun h ↦ absurd (hsub h).2 (by simp), fun h ↦ absurd h notMem_off01BlockRel_inl_inl⟩
  · constructor
    · intro hab
      rw [mem_off01BlockRel_inl_inr]
      have hsub_one : (relNbhd s (Sum.inl a)).Subsingleton :=
        (isThinRel_iff.mp (hJ₀.2 s hs) (Sum.inl a)).1
      exact Sum.inr.inj (hsub_one (hf a) hab)
    · intro h
      rw [mem_off01BlockRel_inl_inr] at h
      have h' : f a = b := h
      rw [← h']
      exact hf a
  · exact ⟨fun h ↦ absurd (hsub h).1 (by simp), fun h ↦ absurd h notMem_off01BlockRel_inr_inl⟩
  · exact ⟨fun h ↦ absurd (hsub h).1 (by simp), fun h ↦ absurd h notMem_off01BlockRel_inr_inr⟩

private lemma exists_off10BlockRel_of_subset {X : Type*} [Finite X]
    {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))} (hJ₀ : IsThinRelJordanScheme S₀)
    {s : Set ((X ⊕ X) × (X ⊕ X))} (hs : s ∈ S₀)
    (hsub : s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl) :
    ∃ δ : Equiv.Perm X, s = off10BlockRel δ := by
  have hst : relTranspose s ∈ S₀ := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).relTranspose_mem hs
  have hsub_t : relTranspose s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr := fun ⟨a, b⟩ hab ↦
    ⟨(hsub hab).2, (hsub hab).1⟩
  obtain ⟨γ, hγ⟩ := exists_off01BlockRel_of_subset hJ₀ hst hsub_t
  refine ⟨γ⁻¹, ?_⟩
  have h := congrArg relTranspose hγ
  rw [relTranspose_relTranspose, relTranspose_off01BlockRel] at h
  exact h

private lemma relAt_inl_inl {X : Type*} [Finite X] {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))}
    (hJ₀ : IsThinRelJordanScheme S₀)
    (hreg₀ : ∀ s ∈ S₀, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr))
    (hnreg₀ : ∀ s ∈ S₀, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl)
    (x y : X) :
    ∃ α β : Equiv.Perm X, diagBlockRel α β ∈ S₀ ∧ α x = y := by
  let s := relAt S₀ (Sum.inl x) (Sum.inl y)
  have hs : s ∈ S₀ := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).relAt_mem _ _
  have hm : (Sum.inl x, Sum.inl y) ∈ s := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).mem_relAt _ _
  have hs_reg : IsRegularRel s := by
    by_contra hns
    rcases hnreg₀ s hs hns with h01 | h10
    · exact absurd (h01 hm).2 (by simp)
    · exact absurd (h10 hm).1 (by simp)
  obtain ⟨α, β, hαβ⟩ := exists_diagBlockRel_of_isRegularRel hJ₀ hs hs_reg ((hreg₀ s hs).mp hs_reg)
  refine ⟨α, β, hαβ ▸ hs, ?_⟩
  rw [hαβ] at hm
  exact mem_diagBlockRel_inl_inl.mp hm

private lemma relAt_inl_inr {X : Type*} [Finite X] {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))}
    (hJ₀ : IsThinRelJordanScheme S₀)
    (hreg₀ : ∀ s ∈ S₀, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr))
    (hnreg₀ : ∀ s ∈ S₀, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl)
    (x y : X) :
    ∃ γ : Equiv.Perm X, off01BlockRel γ ∈ S₀ ∧ γ x = y := by
  let s := relAt S₀ (Sum.inl x) (Sum.inr y)
  have hs : s ∈ S₀ := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).relAt_mem _ _
  have hm : (Sum.inl x, Sum.inr y) ∈ s := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).mem_relAt _ _
  have hns : ¬ IsRegularRel s := fun hr ↦ by
    rcases (hreg₀ s hs).mp hr hm with ⟨_, ⟨z, hz⟩⟩ | ⟨⟨z, hz⟩, _⟩ <;> exact absurd hz (by simp)
  have h01 : s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr := by
    rcases hnreg₀ s hs hns with h | h
    · exact h
    · exact absurd (h hm).1 (by simp)
  obtain ⟨γ, hγ⟩ := exists_off01BlockRel_of_subset hJ₀ hs h01
  refine ⟨γ, hγ ▸ hs, ?_⟩
  rw [hγ] at hm
  exact mem_off01BlockRel_inl_inr.mp hm

private lemma relAt_inr_inl {X : Type*} [Finite X] {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))}
    (hJ₀ : IsThinRelJordanScheme S₀)
    (hreg₀ : ∀ s ∈ S₀, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr))
    (hnreg₀ : ∀ s ∈ S₀, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl)
    (x y : X) :
    ∃ δ : Equiv.Perm X, off10BlockRel δ ∈ S₀ ∧ δ x = y := by
  let s := relAt S₀ (Sum.inr x) (Sum.inl y)
  have hs : s ∈ S₀ := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).relAt_mem _ _
  have hm : (Sum.inr x, Sum.inl y) ∈ s := (IsRelJordanConfig.isRelRainbow hJ₀.1.1).mem_relAt _ _
  have hns : ¬ IsRegularRel s := fun hr ↦ by
    rcases (hreg₀ s hs).mp hr hm with ⟨⟨z, hz⟩, _⟩ | ⟨_, ⟨z, hz⟩⟩ <;> exact absurd hz (by simp)
  have h10 : s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl := by
    rcases hnreg₀ s hs hns with h | h
    · exact absurd (h hm).1 (by simp)
    · exact h
  obtain ⟨δ, hδ⟩ := exists_off10BlockRel_of_subset hJ₀ hs h10
  refine ⟨δ, hδ ▸ hs, ?_⟩
  rw [hδ] at hm
  exact mem_off10BlockRel_inr_inl.mp hm

private lemma diagBlockRel_eq_of_apply_eq {X : Type*} {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))}
    (hR : IsRelRainbow S₀) {α₁ β₁ α₂ β₂ : Equiv.Perm X}
    (h₁ : diagBlockRel α₁ β₁ ∈ S₀) (h₂ : diagBlockRel α₂ β₂ ∈ S₀)
    {x₀ : X} (hx : α₁ x₀ = α₂ x₀) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have hm₁ : (Sum.inl x₀, Sum.inl (α₁ x₀)) ∈ diagBlockRel α₁ β₁ :=
    mem_diagBlockRel_inl_inl.mpr rfl
  have hm₂ : (Sum.inl x₀, Sum.inl (α₁ x₀)) ∈ diagBlockRel α₂ β₂ :=
    mem_diagBlockRel_inl_inl.mpr hx.symm
  have heq := hR.eq_of_mem h₁ h₂ hm₁ hm₂
  refine ⟨Equiv.ext fun x ↦ ?_, Equiv.ext fun x ↦ ?_⟩
  · have hm : (Sum.inl x, Sum.inl (α₁ x)) ∈ diagBlockRel α₂ β₂ := by
      rw [← heq]; exact mem_diagBlockRel_inl_inl.mpr rfl
    exact (mem_diagBlockRel_inl_inl.mp hm).symm
  · have hm : (Sum.inr x, Sum.inr (β₁ x)) ∈ diagBlockRel α₂ β₂ := by
      rw [← heq]; exact mem_diagBlockRel_inr_inr.mpr rfl
    exact (mem_diagBlockRel_inr_inr.mp hm).symm

private lemma jordanInterCount_off10_off01 {X : Type*} (δ γ : Equiv.Perm X) :
    (∀ x y : X, jordanInterCount (off10BlockRel δ) (off01BlockRel γ) (Sum.inl x) (Sum.inl y) =
      @ite ℕ (δ (γ x) = y) (Classical.propDecidable _) 1 0) ∧
    (∀ x y : X, jordanInterCount (off10BlockRel δ) (off01BlockRel γ) (Sum.inr x) (Sum.inr y) =
      @ite ℕ (γ (δ x) = y) (Classical.propDecidable _) 1 0) := by
  classical
  constructor
  · intro x y
    have hs1 : relNbhd (off10BlockRel δ) (Sum.inl x) = ∅ := by
      ext (z | z)
      · simp [mem_relNbhd_iff, notMem_off10BlockRel_inl_inl]
      · simp [mem_relNbhd_iff, notMem_off10BlockRel_inl_inr]
    have hs2 : relNbhd (off01BlockRel γ) (Sum.inl x) ∩
        relNbhd (relTranspose (off10BlockRel δ)) (Sum.inl y) =
        if δ (γ x) = y then {Sum.inr (γ x)} else ∅ := by
      ext (z | z)
      · simp [mem_relNbhd_iff, mem_relTranspose_iff, notMem_off01BlockRel_inl_inl]
      · simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
          mem_off01BlockRel_inl_inr, mem_off10BlockRel_inr_inl]
        split_ifs with h
        · simp only [Set.mem_singleton_iff, Sum.inr.injEq]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.symm, fun h1 ↦ ⟨h1.symm, h1 ▸ h⟩⟩
        · simp only [Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl heq
          exact h heq
    rw [jordanInterCount_def, hs1, Set.empty_inter, Set.ncard_empty, zero_add, hs2]
    split_ifs <;> simp
  · intro x y
    have hs1 : relNbhd (off10BlockRel δ) (Sum.inr x) ∩
        relNbhd (relTranspose (off01BlockRel γ)) (Sum.inr y) =
        if γ (δ x) = y then {Sum.inl (δ x)} else ∅ := by
      ext (z | z)
      · simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
          mem_off10BlockRel_inr_inl, mem_off01BlockRel_inl_inr]
        split_ifs with h
        · simp only [Set.mem_singleton_iff, Sum.inl.injEq]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.symm, fun h1 ↦ ⟨h1.symm, h1 ▸ h⟩⟩
        · simp only [Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl heq
          exact h heq
      · simp [mem_relNbhd_iff, mem_relTranspose_iff, notMem_off10BlockRel_inr_inr]
    have hs2 : relNbhd (off01BlockRel γ) (Sum.inr x) = ∅ := by
      ext (z | z)
      · simp [mem_relNbhd_iff, notMem_off01BlockRel_inr_inl]
      · simp [mem_relNbhd_iff, notMem_off01BlockRel_inr_inr]
    rw [jordanInterCount_def, hs1, hs2, Set.empty_inter, Set.ncard_empty, add_zero]
    split_ifs <;> simp

private lemma diagBlockRel_mul_off10_off01 {X : Type*} [Finite X] [Nonempty X]
    {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))} (hJ₀ : IsThinRelJordanScheme S₀)
    (hreg₀ : ∀ s ∈ S₀, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr))
    (hnreg₀ : ∀ s ∈ S₀, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl)
    {δ γ : Equiv.Perm X} (hδ : off10BlockRel δ ∈ S₀) (hγ : off01BlockRel γ ∈ S₀) :
    diagBlockRel (δ * γ) (γ * δ) ∈ S₀ := by
  classical
  let x₀ := Classical.arbitrary X
  obtain ⟨α, β, hαβ, hα_eq⟩ :=
    relAt_inl_inl hJ₀ hreg₀ hnreg₀ x₀ (δ (γ x₀))
  have h1 := (jordanInterCount_off10_off01 δ γ).1 x₀ (α x₀)
  have hcnt_x₀ : jordanInterCount (off10BlockRel δ) (off01BlockRel γ)
      (Sum.inl x₀) (Sum.inl (α x₀)) = 1 := by
    rw [h1]
    split_ifs with h
    · rfl
    · exact absurd hα_eq.symm h
  have hconst : ∀ p ∈ diagBlockRel α β,
      jordanInterCount (off10BlockRel δ) (off01BlockRel γ) p.1 p.2 = 1 := fun p hp ↦ by
    have hp0 := hJ₀.1.1.jordanInterCount_eq hδ hγ hαβ (x := Sum.inl x₀) (y := Sum.inl (α x₀))
      (mem_diagBlockRel_inl_inl.mpr rfl)
    have hp1 := hJ₀.1.1.jordanInterCount_eq hδ hγ hαβ hp
    omega
  have hα_mul : δ * γ = α := Equiv.ext fun x ↦ by
    have hc := hconst (Sum.inl x, Sum.inl (α x)) (mem_diagBlockRel_inl_inl.mpr rfl)
    rw [(jordanInterCount_off10_off01 δ γ).1] at hc
    by_contra hne
    change δ (γ x) ≠ α x at hne
    simp [hne] at hc
  have hβ_mul : γ * δ = β := Equiv.ext fun x ↦ by
    have hc := hconst (Sum.inr x, Sum.inr (β x)) (mem_diagBlockRel_inr_inr.mpr rfl)
    rw [(jordanInterCount_off10_off01 δ γ).2] at hc
    by_contra hne
    change γ (δ x) ≠ β x at hne
    simp [hne] at hc
  rw [hα_mul, hβ_mul]
  exact hαβ

private lemma diagBlockRel_conj_of_off01 {X : Type*} [Finite X] [Nonempty X]
    {S₀ : Set (Set ((X ⊕ X) × (X ⊕ X)))} (hJ₀ : IsThinRelJordanScheme S₀)
    (hreg₀ : ∀ s ∈ S₀, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr))
    (hnreg₀ : ∀ s ∈ S₀, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl)
    {α β γ : Equiv.Perm X} (hαβ : diagBlockRel α β ∈ S₀) (hγ : off01BlockRel γ ∈ S₀) :
    β = γ * α * γ⁻¹ := by
  let x₀ := Classical.arbitrary X
  obtain ⟨δ, hδ, hδ_eq⟩ := relAt_inr_inl hJ₀ hreg₀ hnreg₀ (γ x₀) (α x₀)
  have hprod := diagBlockRel_mul_off10_off01 hJ₀ hreg₀ hnreg₀ hδ hγ
  have heq := diagBlockRel_eq_of_apply_eq (IsRelJordanConfig.isRelRainbow hJ₀.1.1) hprod hαβ
    (x₀ := x₀) (by simp [Equiv.Perm.mul_apply, hδ_eq])
  rw [← heq.2, ← heq.1]
  group

private lemma jordanInterCount_diag_off01 {X : Type*} (α γ : Equiv.Perm X) (x y : X) :
    jordanInterCount (diagBlockRel α α) (off01BlockRel γ) (Sum.inl x) (Sum.inr y) =
      @ite ℕ (γ (α x) = y) (Classical.propDecidable _) 1 0 +
      @ite ℕ (α (γ x) = y) (Classical.propDecidable _) 1 0 := by
  classical
  have hs1 : relNbhd (diagBlockRel α α) (Sum.inl x) ∩
      relNbhd (relTranspose (off01BlockRel γ)) (Sum.inr y) =
      if γ (α x) = y then {Sum.inl (α x)} else ∅ := by
    ext (z | z)
    · simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
        mem_diagBlockRel_inl_inl, mem_off01BlockRel_inl_inr]
      split_ifs with h
      · simp only [Set.mem_singleton_iff, Sum.inl.injEq]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.symm, fun h1 ↦ ⟨h1.symm, h1 ▸ h⟩⟩
      · simp only [Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl heq
        exact h heq
    · simp [mem_relNbhd_iff, notMem_diagBlockRel_inl_inr]
  have hs2 : relNbhd (off01BlockRel γ) (Sum.inl x) ∩
      relNbhd (relTranspose (diagBlockRel α α)) (Sum.inr y) =
      if α (γ x) = y then {Sum.inr (γ x)} else ∅ := by
    ext (z | z)
    · simp [mem_relNbhd_iff, notMem_off01BlockRel_inl_inl]
    · simp only [Set.mem_inter_iff, mem_relNbhd_iff, mem_relTranspose_iff,
        mem_off01BlockRel_inl_inr, mem_diagBlockRel_inr_inr]
      split_ifs with h
      · simp only [Set.mem_singleton_iff, Sum.inr.injEq]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.symm, fun h1 ↦ ⟨h1.symm, h1 ▸ h⟩⟩
      · simp only [Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl heq
        exact h heq
  rw [jordanInterCount_def, hs1, hs2]
  split_ifs <;> simp

private lemma off01BlockRel_mul_diag {X : Type*} [Finite X] [Nonempty X]
    {S₁ : Set (Set ((X ⊕ X) × (X ⊕ X)))} (hJ₁ : IsThinRelJordanScheme S₁)
    (hreg₁ : ∀ s ∈ S₁, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr))
    (hnreg₁ : ∀ s ∈ S₁, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl)
    (_hdiag_eq : ∀ α β : Equiv.Perm X, diagBlockRel α β ∈ S₁ → α = β)
    {α γ : Equiv.Perm X} (hα : diagBlockRel α α ∈ S₁) (hγ : off01BlockRel γ ∈ S₁) :
    α * γ = γ * α ∧ off01BlockRel (α * γ) ∈ S₁ := by
  classical
  have hconj := diagBlockRel_conj_of_off01 hJ₁ hreg₁ hnreg₁ hα hγ
  have hcomm : α * γ = γ * α := by
    have := congrArg (· * γ) hconj
    simpa [mul_assoc] using this
  refine ⟨hcomm, ?_⟩
  let x₀ := Classical.arbitrary X
  obtain ⟨γ', hγ', hγ'_eq⟩ := relAt_inl_inr hJ₁ hreg₁ hnreg₁ x₀ ((α * γ) x₀)
  have hcnt0 : jordanInterCount (diagBlockRel α α) (off01BlockRel γ)
      (Sum.inl x₀) (Sum.inr (γ' x₀)) = 2 := by
    rw [jordanInterCount_diag_off01]
    have h1 : γ (α x₀) = γ' x₀ := by
      have : (γ * α) x₀ = (α * γ) x₀ := by rw [← hcomm]
      exact (this.trans hγ'_eq.symm).symm ▸ rfl
    have h2 : α (γ x₀) = γ' x₀ := hγ'_eq.symm
    simp [h1, h2]
  have heq : γ' = α * γ := Equiv.ext fun x ↦ by
    have hp0 := hJ₁.1.1.jordanInterCount_eq hα hγ hγ' (x := Sum.inl x₀) (y := Sum.inr (γ' x₀))
      (mem_off01BlockRel_inl_inr.mpr rfl)
    have hp1 := hJ₁.1.1.jordanInterCount_eq hα hγ hγ' (x := Sum.inl x) (y := Sum.inr (γ' x))
      (mem_off01BlockRel_inl_inr.mpr rfl)
    rw [hcnt0] at hp0
    have hcntx : jordanInterCount (diagBlockRel α α) (off01BlockRel γ)
        (Sum.inl x) (Sum.inr (γ' x)) = 2 := hp1.trans hp0.symm
    rw [jordanInterCount_diag_off01] at hcntx
    by_contra hne
    have hne' : α (γ x) ≠ γ' x := fun h ↦ hne (h.symm)
    have hne'' : γ (α x) ≠ γ' x := by
      have : (γ * α) x = (α * γ) x := by rw [← hcomm]
      intro h; exact hne' (by simpa [Equiv.Perm.mul_apply, ← h] using this.symm)
    simp [hne', hne''] at hcntx
  rwa [← heq]

/-- **Proposition (L347)** (`clm2`) & **Theorem (L482b)**: Every finite nonregular thin Jordan
scheme $(\Omega, S)$ is combinatorially isomorphic to $\mathcal{J}(G)$ for some finite abelian
group $G$. -/
theorem prop_L347_clm2 {Ω : Type u} [Finite Ω] {S : Set (Set (Ω × Ω))}
    (hJ : IsThinRelJordanScheme S) (hnreg : ¬ IsRegularRelRainbow S) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
      Nonempty (RelRainbowIso S (jGroupRelSet G)) := by
  classical
  have hne_Ω : Nonempty Ω := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hnreg fun _ _ ↦ ⟨0, fun x ↦ hemp.elim x⟩
  cases nonempty_fintype Ω
  obtain ⟨Ω₀, Ω₁, h0ne, _, huniv, hdisj, hcard_eq, hreg_iff, hnreg_sub⟩ :=
    hJ.1.exists_bipartition_of_not_isRegular hnreg
  have hcard_ft : Fintype.card Ω₀ = Fintype.card Ω₁ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact hcard_eq
  let e₀₁ : Ω₀ ≃ Ω₁ := Fintype.equivOfCardEq hcard_ft
  let X : Type u := Ω₀
  have hne_X : Nonempty X := ⟨⟨h0ne.some, h0ne.some_mem⟩⟩
  let eSum : Ω ≃ X ⊕ X :=
    { toFun := fun ω ↦
        if h : ω ∈ Ω₀ then Sum.inl ⟨ω, h⟩
        else Sum.inr (e₀₁.symm ⟨ω, by
          have hu : ω ∈ Ω₀ ∪ Ω₁ := by rw [huniv]; trivial
          exact hu.resolve_left h⟩)
      invFun := Sum.elim Subtype.val (fun x ↦ (e₀₁ x).1)
      left_inv := fun ω ↦ by
        by_cases h : ω ∈ Ω₀
        · simp [h]
        · simp [h]
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hmem : (e₀₁ ⟨x, hx⟩).1 ∈ Ω₁ := (e₀₁ ⟨x, hx⟩).2
          have hnot : (e₀₁ ⟨x, hx⟩).1 ∉ Ω₀ := Set.disjoint_right.mp hdisj hmem
          simp [hnot] }
  let S₀ : Set (Set ((X ⊕ X) × (X ⊕ X))) := (fun s ↦ Prod.map eSum eSum '' s) '' S
  let φSum : RelRainbowIso S S₀ := ⟨eSum, rfl⟩
  have hJ₀ : IsThinRelJordanScheme S₀ := φSum.isThinRelJordanScheme_iff.mp hJ
  have heSum_mem_inl : ∀ ω : Ω, (eSum ω) ∈ Set.range (Sum.inl : X → X ⊕ X) ↔ ω ∈ Ω₀ := fun ω ↦ by
    constructor
    · rintro ⟨x, hx⟩
      have := congrArg eSum.symm hx
      rw [eSum.symm_apply_apply] at this
      rw [← this]
      exact x.2
    · intro hω
      exact ⟨⟨ω, hω⟩, by simp [eSum, hω]⟩
  have heSum_mem_inr : ∀ ω : Ω, (eSum ω) ∈ Set.range (Sum.inr : X → X ⊕ X) ↔ ω ∈ Ω₁ := fun ω ↦ by
    constructor
    · rintro ⟨x, hx⟩
      have := congrArg eSum.symm hx
      rw [eSum.symm_apply_apply] at this
      rw [← this]
      exact (e₀₁ x).2
    · intro hω
      have hnot : ω ∉ Ω₀ := Set.disjoint_right.mp hdisj hω
      exact ⟨e₀₁.symm ⟨ω, hω⟩, by simp [eSum, hnot]⟩
  have hreg₀ : ∀ s ∈ S₀, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr) := by
    rintro _ ⟨s, hs, rfl⟩
    rw [isRegularRel_image_equiv, hreg_iff s hs]
    constructor <;> intro hsub ⟨a, b⟩ hab
    · rcases hab with ⟨⟨u, v⟩, huv, rfl, rfl⟩
      rcases hsub huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨(heSum_mem_inl u).mpr hu, (heSum_mem_inl v).mpr hv⟩
      · exact Or.inr ⟨(heSum_mem_inr u).mpr hu, (heSum_mem_inr v).mpr hv⟩
    · have hmem : Prod.map eSum eSum (a, b) ∈ Prod.map eSum eSum '' s := ⟨(a, b), hab, rfl⟩
      rcases hsub hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨(heSum_mem_inl a).mp ha, (heSum_mem_inl b).mp hb⟩
      · exact Or.inr ⟨(heSum_mem_inr a).mp ha, (heSum_mem_inr b).mp hb⟩
  have hnreg₀ : ∀ s ∈ S₀, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl := by
    rintro _ ⟨s, hs, rfl⟩ hns
    rw [isRegularRel_image_equiv] at hns
    rcases hnreg_sub s hs hns with h01 | h10
    · left
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      exact ⟨(heSum_mem_inl u).mpr (h01 huv).1, (heSum_mem_inr v).mpr (h01 huv).2⟩
    · right
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      exact ⟨(heSum_mem_inr u).mpr (h10 huv).1, (heSum_mem_inl v).mpr (h10 huv).2⟩
  let x₀ : X := Classical.choice hne_X
  obtain ⟨γ₀, hγ₀, _⟩ := relAt_inl_inr hJ₀ hreg₀ hnreg₀ x₀ x₀
  let σ : Equiv.Perm (X ⊕ X) := Equiv.sumCongr (Equiv.refl X) γ₀⁻¹
  let S₁ : Set (Set ((X ⊕ X) × (X ⊕ X))) := (fun s ↦ Prod.map σ σ '' s) '' S₀
  let φ₁ : RelRainbowIso S₀ S₁ := ⟨σ, rfl⟩
  have hJ₁ : IsThinRelJordanScheme S₁ := φ₁.isThinRelJordanScheme_iff.mp hJ₀
  have hσ_inl : ∀ p : X ⊕ X, σ p ∈ Set.range (Sum.inl : X → X ⊕ X) ↔
      p ∈ Set.range (Sum.inl : X → X ⊕ X) := by
    rintro (a | a) <;> simp [σ]
  have hσ_inr : ∀ p : X ⊕ X, σ p ∈ Set.range (Sum.inr : X → X ⊕ X) ↔
      p ∈ Set.range (Sum.inr : X → X ⊕ X) := by
    rintro (a | a) <;> simp [σ]
  have hreg₁ : ∀ s ∈ S₁, IsRegularRel s ↔ s ⊆ (Set.range Sum.inl ×ˢ Set.range Sum.inl) ∪
      (Set.range Sum.inr ×ˢ Set.range Sum.inr) := by
    rintro _ ⟨s, hs, rfl⟩
    rw [isRegularRel_image_equiv, hreg₀ s hs]
    constructor <;> intro hsub ⟨a, b⟩ hab
    · rcases hab with ⟨⟨u, v⟩, huv, rfl, rfl⟩
      rcases hsub huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨(hσ_inl u).mpr hu, (hσ_inl v).mpr hv⟩
      · exact Or.inr ⟨(hσ_inr u).mpr hu, (hσ_inr v).mpr hv⟩
    · have hmem : Prod.map σ σ (a, b) ∈ Prod.map σ σ '' s := ⟨(a, b), hab, rfl⟩
      rcases hsub hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨(hσ_inl a).mp ha, (hσ_inl b).mp hb⟩
      · exact Or.inr ⟨(hσ_inr a).mp ha, (hσ_inr b).mp hb⟩
  have hnreg₁ : ∀ s ∈ S₁, ¬ IsRegularRel s →
      s ⊆ Set.range Sum.inl ×ˢ Set.range Sum.inr ∨
      s ⊆ Set.range Sum.inr ×ˢ Set.range Sum.inl := by
    rintro _ ⟨s, hs, rfl⟩ hns
    rw [isRegularRel_image_equiv] at hns
    rcases hnreg₀ s hs hns with h01 | h10
    · left
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      exact ⟨(hσ_inl u).mpr (h01 huv).1, (hσ_inr v).mpr (h01 huv).2⟩
    · right
      rintro _ ⟨⟨u, v⟩, huv, rfl⟩
      exact ⟨(hσ_inr u).mpr (h10 huv).1, (hσ_inl v).mpr (h10 huv).2⟩
  have hσ_symm_inl : ∀ z : X, σ.symm (Sum.inl z) = Sum.inl z := fun _ ↦ rfl
  have hσ_symm_inr : ∀ z : X, σ.symm (Sum.inr z) = Sum.inr (γ₀ z) := fun _ ↦ rfl
  have himg_diag : ∀ α β : Equiv.Perm X,
      Prod.map σ σ '' diagBlockRel α β = diagBlockRel α (γ₀⁻¹ * β * γ₀) := by
    intro α β
    ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff]
    · simp [hσ_symm_inl, diagBlockRel, eq_comm]
    · simp [hσ_symm_inl, hσ_symm_inr, diagBlockRel]
    · simp [hσ_symm_inl, hσ_symm_inr, diagBlockRel]
    · simp only [hσ_symm_inr, mem_diagBlockRel_inr_inr, Equiv.Perm.mul_apply]
      constructor <;> intro h
      · simpa using congrArg (fun x ↦ γ₀⁻¹ x) h
      · simpa using congrArg (fun x ↦ γ₀ x) h
  have himg_off01 : ∀ γ : Equiv.Perm X,
      Prod.map σ σ '' off01BlockRel γ = off01BlockRel (γ₀⁻¹ * γ) := by
    intro γ
    ext ⟨a | a, b | b⟩ <;> rw [mem_image_prodMap_iff]
    · simp [hσ_symm_inl, notMem_off01BlockRel_inl_inl]
    · simp only [hσ_symm_inl, hσ_symm_inr, mem_off01BlockRel_inl_inr, Equiv.Perm.mul_apply]
      constructor <;> intro h
      · simpa using congrArg (fun x ↦ γ₀⁻¹ x) h
      · simpa using congrArg (fun x ↦ γ₀ x) h
    · simp [hσ_symm_inl, hσ_symm_inr, notMem_off01BlockRel_inr_inl]
    · simp [hσ_symm_inr, notMem_off01BlockRel_inr_inr]
  have hdiag_eq : ∀ α β : Equiv.Perm X, diagBlockRel α β ∈ S₁ → α = β := by
    rintro α β ⟨s, hs, himg⟩
    have hm : diagBlockRel α β ∈ S₁ := ⟨s, hs, himg⟩
    have hreg_diag : IsRegularRel (diagBlockRel α β) := by
      rw [hreg₁ _ hm]
      rintro ⟨u | u, v | v⟩ huv
      · exact Or.inl ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
      · exact absurd huv notMem_diagBlockRel_inl_inr
      · exact absurd huv notMem_diagBlockRel_inr_inl
      · exact Or.inr ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    have himg' : Prod.map σ σ '' s = diagBlockRel α β := himg
    have hs_reg : IsRegularRel s := (isRegularRel_image_equiv σ).mp (himg' ▸ hreg_diag)
    obtain ⟨α', β', rfl⟩ :=
      exists_diagBlockRel_of_isRegularRel hJ₀ hs hs_reg ((hreg₀ s hs).mp hs_reg)
    have hconj := diagBlockRel_conj_of_off01 hJ₀ hreg₀ hnreg₀ hs hγ₀
    dsimp only at himg
    rw [himg_diag] at himg
    have hα : α' = α := Equiv.ext fun x ↦ by
      have hm : (Sum.inl x, Sum.inl (α' x)) ∈ diagBlockRel α β := by
        rw [← himg]; exact mem_diagBlockRel_inl_inl.mpr rfl
      exact (mem_diagBlockRel_inl_inl.mp hm).symm
    have hβ : γ₀⁻¹ * β' * γ₀ = β := Equiv.ext fun x ↦ by
      have hm : (Sum.inr x, Sum.inr ((γ₀⁻¹ * β' * γ₀) x)) ∈ diagBlockRel α β := by
        rw [← himg]; exact mem_diagBlockRel_inr_inr.mpr rfl
      exact (mem_diagBlockRel_inr_inr.mp hm).symm
    rw [← hα, ← hβ, hconj]
    group
  have hoff1 : off01BlockRel (1 : Equiv.Perm X) ∈ S₁ := by
    refine ⟨off01BlockRel γ₀, hγ₀, ?_⟩
    dsimp only
    rw [himg_off01]
    simp
  have hmem_off_iff : ∀ α : Equiv.Perm X, diagBlockRel α α ∈ S₁ ↔ off01BlockRel α ∈ S₁ := by
    intro α
    constructor
    · intro hα
      simpa using (off01BlockRel_mul_diag hJ₁ hreg₁ hnreg₁ hdiag_eq hα hoff1).2
    · intro hα01
      obtain ⟨α', β', hα'β', hα'_eq⟩ := relAt_inl_inl hJ₁ hreg₁ hnreg₁ x₀ (α x₀)
      obtain rfl := hdiag_eq α' β' hα'β'
      have hα'01 := (off01BlockRel_mul_diag hJ₁ hreg₁ hnreg₁ hdiag_eq hα'β' hoff1).2
      have hm1 : (Sum.inl x₀, Sum.inr (α x₀)) ∈ off01BlockRel α' :=
        mem_off01BlockRel_inl_inr.mpr (by simpa using hα'_eq)
      have hm2 : (Sum.inl x₀, Sum.inr (α x₀)) ∈ off01BlockRel α :=
        mem_off01BlockRel_inl_inr.mpr rfl
      have heq := (IsRelJordanConfig.isRelRainbow hJ₁.1.1).eq_of_mem (by simpa using hα'01) hα01
        hm1 hm2
      have hα_eq : α' = α := Equiv.ext fun x ↦ by
        have hm : (Sum.inl x, Sum.inr (α' x)) ∈ off01BlockRel α' :=
          mem_off01BlockRel_inl_inr.mpr rfl
        rw [heq] at hm
        exact (mem_off01BlockRel_inl_inr.mp hm).symm
      rwa [← hα_eq]
  let 𝒢 : Subgroup (Equiv.Perm X) :=
    { carrier := {α : Equiv.Perm X | diagBlockRel α α ∈ S₁}
      one_mem' := by
        have hdiag1 : diagBlockRel (1 : Equiv.Perm X) 1 = fullDiagRel (X ⊕ X) := by
          ext ⟨a | a, b | b⟩ <;> simp [diagBlockRel, mem_fullDiagRel_iff]
        change diagBlockRel (1 : Equiv.Perm X) 1 ∈ S₁
        rw [hdiag1]
        exact isHomogeneousRelRainbow_iff.mp hJ₁.1.2
      mul_mem' := by
        intro a b ha hb
        change diagBlockRel (a * b) (a * b) ∈ S₁
        rw [hmem_off_iff]
        exact (off01BlockRel_mul_diag hJ₁ hreg₁ hnreg₁ hdiag_eq ha
          ((hmem_off_iff b).mp hb)).2
      inv_mem' := by
        intro a ha
        have ha01 : off01BlockRel a ∈ S₁ := (hmem_off_iff a).mp ha
        have ha10 : off10BlockRel a⁻¹ ∈ S₁ := by
          rw [← relTranspose_off01BlockRel]
          exact (IsRelJordanConfig.isRelRainbow hJ₁.1.1).relTranspose_mem ha01
        simpa using diagBlockRel_mul_off10_off01 hJ₁ hreg₁ hnreg₁ ha10 hoff1 }
  let _ : CommGroup 𝒢 :=
    { (inferInstance : Group 𝒢) with
      mul_comm := fun a b ↦ Subtype.ext <|
        (off01BlockRel_mul_diag hJ₁ hreg₁ hnreg₁ hdiag_eq a.2 ((hmem_off_iff b.1).mp b.2)).1 }
  have hex_uniq : ∀ y : X, ∃! g : 𝒢, g.1 x₀ = y := fun y ↦ by
    obtain ⟨α, β, hαβ, hxy⟩ := relAt_inl_inl hJ₁ hreg₁ hnreg₁ x₀ y
    obtain rfl := hdiag_eq α β hαβ
    refine ⟨⟨α, hαβ⟩, hxy, fun g hg ↦ Subtype.ext ?_⟩
    exact (diagBlockRel_eq_of_apply_eq (IsRelJordanConfig.isRelRainbow hJ₁.1.1)
      g.2 hαβ (hg.trans hxy.symm)).1
  let eGX : 𝒢 ≃ X := Equiv.ofBijective (fun g : 𝒢 ↦ g.1 x₀)
    ⟨fun g₁ g₂ h ↦ (hex_uniq (g₁.1 x₀)).unique rfl h.symm,
     fun y ↦ ⟨(hex_uniq y).choose, (hex_uniq y).choose_spec.1⟩⟩
  have heGX_mul : ∀ (g h : 𝒢), h.1 (eGX g) = eGX (g * h) := fun g h ↦ by
    change h.1 (g.1 x₀) = (g * h).1 x₀
    have hc : g * h = h * g := mul_comm g h
    rw [hc]
    rfl
  let eSumGX : X ⊕ X ≃ 𝒢 ⊕ 𝒢 := eGX.symm.sumCongr eGX.symm
  have hfin_G : Finite 𝒢 := Finite.of_equiv X eGX.symm
  have himg_g_diag : ∀ g : 𝒢,
      Prod.map eSumGX eSumGX '' diagBlockRel g.1 g.1 = jDiagRel g := fun g ↦ by
    ext ⟨a | a, b | b⟩ <;>
      rw [mem_image_prodMap_iff] <;>
      simp [eSumGX, diagBlockRel, heGX_mul a g, eGX.injective.eq_iff]
  have himg_g_01 : ∀ g : 𝒢,
      Prod.map eSumGX eSumGX '' off01BlockRel g.1 = jOff01Rel g := fun g ↦ by
    ext ⟨a | a, b | b⟩ <;>
      rw [mem_image_prodMap_iff] <;>
      simp [eSumGX, mem_off01BlockRel_inl_inr, notMem_off01BlockRel_inl_inl,
        notMem_off01BlockRel_inr_inl, notMem_off01BlockRel_inr_inr, heGX_mul a g,
        eGX.injective.eq_iff]
  have himg_g_10 : ∀ g : 𝒢,
      Prod.map eSumGX eSumGX '' off10BlockRel g.1 = jOff10Rel g := fun g ↦ by
    ext ⟨a | a, b | b⟩ <;>
      rw [mem_image_prodMap_iff] <;>
      simp [eSumGX, mem_off10BlockRel_inr_inl, notMem_off10BlockRel_inl_inl,
        notMem_off10BlockRel_inl_inr, notMem_off10BlockRel_inr_inr, heGX_mul a g,
        eGX.injective.eq_iff]
  have himg_S₁ : (fun s ↦ Prod.map eSumGX eSumGX '' s) '' S₁ = jGroupRelSet 𝒢 := by
    ext t
    rw [mem_jGroupRelSet_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases hrs : IsRegularRel s
      · obtain ⟨α, β, rfl⟩ := exists_diagBlockRel_of_isRegularRel hJ₁ hs hrs ((hreg₁ s hs).mp hrs)
        obtain rfl := hdiag_eq α β hs
        exact Or.inl (Or.inl ⟨⟨α, hs⟩, (himg_g_diag ⟨α, hs⟩).symm⟩)
      · rcases hnreg₁ s hs hrs with h01 | h10
        · obtain ⟨γ, rfl⟩ := exists_off01BlockRel_of_subset hJ₁ hs h01
          exact Or.inl (Or.inr ⟨⟨γ, (hmem_off_iff γ).mpr hs⟩,
            (himg_g_01 ⟨γ, (hmem_off_iff γ).mpr hs⟩).symm⟩)
        · obtain ⟨δ, rfl⟩ := exists_off10BlockRel_of_subset hJ₁ hs h10
          have hδ01 : off01BlockRel δ⁻¹ ∈ S₁ := by
            have hst := (IsRelJordanConfig.isRelRainbow hJ₁.1.1).relTranspose_mem hs
            have htr : relTranspose (off10BlockRel δ) = off01BlockRel δ⁻¹ := by
              have h := congrArg relTranspose (relTranspose_off01BlockRel δ⁻¹)
              simpa [relTranspose_relTranspose] using h.symm
            rwa [htr] at hst
          have hδ_mem : δ ∈ 𝒢 := by
            have hinv : δ⁻¹ ∈ 𝒢 := (hmem_off_iff δ⁻¹).mpr hδ01
            simpa using 𝒢.inv_mem hinv
          exact Or.inr ⟨⟨δ, hδ_mem⟩, (himg_g_10 ⟨δ, hδ_mem⟩).symm⟩
    · rintro ((⟨g, rfl⟩ | ⟨g, rfl⟩) | ⟨g, rfl⟩)
      · exact ⟨diagBlockRel g.1 g.1, g.2, himg_g_diag g⟩
      · exact ⟨off01BlockRel g.1, (hmem_off_iff g.1).mp g.2, himg_g_01 g⟩
      · have hg10 : off10BlockRel g.1 ∈ S₁ := by
          have hg' : off01BlockRel g⁻¹.1 ∈ S₁ := (hmem_off_iff g⁻¹.1).mp g⁻¹.2
          have ht := (IsRelJordanConfig.isRelRainbow hJ₁.1.1).relTranspose_mem hg'
          simpa [relTranspose_off01BlockRel] using ht
        exact ⟨off10BlockRel g.1, hg10, himg_g_10 g⟩
  let φGX : RelRainbowIso S₁ (jGroupRelSet 𝒢) := ⟨eSumGX, himg_S₁⟩
  exact ⟨𝒢, inferInstance, hfin_G, ⟨φSum.trans (φ₁.trans φGX)⟩⟩

/-- Algebraic form of Proposition (L347) (`clm2`): the coherent Jordan algebra of any finite
nonregular thin Jordan scheme is permutation-conjugate (`CoherentJordanAlgebra.map`) to
$\mathcal{J}(G)$ for a finite abelian group $G$. -/
theorem prop_L347_clm2_alg {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    {F : Type v} [Field F] [NeZero (2 : F)] {S : Set (Set (Ω × Ω))}
    (hJ : IsThinRelJordanScheme S) (hnreg : ¬ IsRegularRelRainbow S) :
    ∃ (G : Type u) (_ : CommGroup G) (_ : Fintype G) (_ : DecidableEq G) (φ : Ω ≃ G ⊕ G),
      (coherentJordanAlgebra F hJ.1.1).map φ = jGroupAlg F G := by
  classical
  obtain ⟨G, hG, hfinG, ⟨φ⟩⟩ := prop_L347_clm2 hJ hnreg
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  refine ⟨G, hG, inferInstance, inferInstance, φ.toEquiv, ?_⟩
  have hrain : ((coherentJordanAlgebra F hJ.1.1).map φ.toEquiv).toRainbowAlgebra =
      (jGroupAlg F G).toRainbowAlgebra := by
    rw [CoherentJordanAlgebra.toRainbowAlgebra_map, toRainbowAlgebra_coherentJordanAlgebra,
      toRainbowAlgebra_jGroupAlg,
      map_rainbowAlgebra F (IsRelJordanConfig.isRelRainbow hJ.1.1) isRelRainbow_jGroupRelSet φ]
  have hEq : ∀ A B : CoherentJordanAlgebra (G ⊕ G) F,
      A.toRainbowAlgebra = B.toRainbowAlgebra → A = B := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; congr!
  exact hEq _ _ hrain

end ClassificationProof

end Papers.arxiv_2509_04068
