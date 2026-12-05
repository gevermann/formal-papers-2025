module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09451.ComponentCounting
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Tactic.FinCases

/-!
# Elementary Extensions of Almost Bounded Structures

Formalization of Section 2.3 (Theorem 2.7) of Zalán Molnár, *"Notes on ultrafilter extensions of
almost bounded structures"* (`arXiv:2502.09451`):
1. Automorphism-lifting and intermediate-extension criteria for elementary embeddings
   (`isElementaryEmbedding_of_exists_equiv`, `isElementaryEmbedding_of_comp`).
2. Component-swapping automorphisms (`swapOmegaComponentEquiv`) of decomposed structures
   `mkDecomposedStructure S P d` that exchange two disjoint non-constant $\omega$-balls
   isomorphically while fixing all other points.
3. Construction of an elementary embedding $\mathcal{A}^\flat \preceq \mathcal{A}^\sharp$
   extending $w \mapsto [c_w]_{\mathcal{D}}$ (`exists_flatToSharpElementary`) and Theorem 2.7
   (`thm_almost_bounded`, `thm:almost_bounded`): if $\mathcal{A}$ is almost bounded and
   $\mathcal{A}^*$ is a $2^{|A|}$-regular ultrapower, then
   $\mathcal{A} \preceq \mathcal{A}^{\mathrm{ue}} \preceq \mathcal{A}^*$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open Cardinal Filter FirstOrder FirstOrder.Language

/-! ### Elementary Embedding Criteria -/

section ElementaryCriteria

/-- If `f : M ↪[L] N` is an embedding and for every finite tuple `a : Fin n → M` and `b : N`
there exists an automorphism `σ : N ≃[L] N` fixing `f ∘ a` pointwise with `σ b ∈ Set.range f`,
then `f` is an elementary embedding. -/
noncomputable def isElementaryEmbedding_of_exists_equiv {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N)
    (hswap : ∀ (n : ℕ) (a : Fin n → M) (b : N),
      ∃ σ : N ≃[L] N, (∀ i : Fin n, σ (f (a i)) = f (a i)) ∧ σ b ∈ Set.range f) :
    M ↪ₑ[L] N := by
  have hbound : ∀ {α : Type} [Fintype α] {n : ℕ} (φ : L.BoundedFormula α n)
      (v : α → M) (xs : Fin n → M),
      BoundedFormula.Realize φ (f ∘ v) (f ∘ xs) ↔ BoundedFormula.Realize φ v xs := by
    intro α _ n φ
    induction φ with
    | falsum => intro _ _; rfl
    | equal t₁ t₂ =>
      intro v xs
      simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term,
        EmbeddingLike.apply_eq_iff_eq f]
    | rel r ts =>
      intro v xs
      simp only [BoundedFormula.Realize, ← Sum.comp_elim, HomClass.realize_term]
      exact StrongHomClass.map_rel f _ _
    | imp φ ψ ih₁ ih₂ =>
      intro v xs
      simp only [BoundedFormula.Realize, ih₁ v xs, ih₂ v xs]
    | @all k ψ ih =>
      intro v xs
      simp only [BoundedFormula.realize_all]
      refine ⟨fun hall a ↦ ?_, fun hall b ↦ ?_⟩
      · have hsnoc : Fin.snoc (f ∘ xs) (f a) = f ∘ Fin.snoc xs a := by
          ext i
          induction i using Fin.lastCases with
          | last => simp
          | cast j => simp
        exact (ih v (Fin.snoc xs a)).mp (hsnoc ▸ hall (f a))
      · let e := Fintype.equivFin (α ⊕ Fin k)
        let tup : Fin (Fintype.card (α ⊕ Fin k)) → M := fun j ↦ Sum.elim v xs (e.symm j)
        obtain ⟨σ, hσ_fix, ⟨a, ha⟩⟩ := hswap _ tup b
        have hσ_v : σ ∘ (f ∘ v) = f ∘ v := by
          ext x
          have h := hσ_fix (e (Sum.inl x))
          simpa [tup] using h
        have hσ_xs : σ ∘ (f ∘ xs) = f ∘ xs := by
          ext i
          have h := hσ_fix (e (Sum.inr i))
          simpa [tup] using h
        have hsnoc_σ : σ ∘ Fin.snoc (f ∘ xs) b = f ∘ Fin.snoc xs a := by
          ext i
          induction i using Fin.lastCases with
          | last => simp [ha]
          | cast j =>
            have hj := congrFun hσ_xs j
            simpa using hj
        rw [← StrongHomClass.realize_boundedFormula σ ψ, hσ_v, hsnoc_σ]
        exact (ih v (Fin.snoc xs a)).mpr (hall a)
  exact
  { toFun := f
    map_formula' := fun {k} φ x ↦ by
      have h0 : (f ∘ (default : Fin 0 → M)) = default := funext fun i ↦ Fin.elim0 i
      have hb := hbound φ x default
      rw [h0] at hb
      exact hb }

/-- If `f : M → N` and `g : N ↪ₑ[L] P` are maps such that `g ∘ f` agrees with an elementary
embedding `hgf : M ↪ₑ[L] P`, then `f` defines an elementary embedding `M ↪ₑ[L] N`. -/
def isElementaryEmbedding_of_comp {L : Language} {M N P : Type*}
    [L.Structure M] [L.Structure N] [L.Structure P]
    (f : M → N) (g : N ↪ₑ[L] P) (hgf : M ↪ₑ[L] P)
    (hcomp : ∀ a : M, g (f a) = hgf a) :
    M ↪ₑ[L] N where
  toFun := f
  map_formula' := fun {k} φ x ↦ by
    have h1 : Formula.Realize φ (g ∘ (f ∘ x)) ↔ Formula.Realize φ (f ∘ x) := g.map_formula φ (f ∘ x)
    have h2 : Formula.Realize φ (hgf ∘ x) ↔ Formula.Realize φ x := hgf.map_formula φ x
    have hfun : g ∘ (f ∘ x) = hgf ∘ x := funext fun i ↦ hcomp (x i)
    rw [hfun] at h1
    exact h1.symm.trans h2

end ElementaryCriteria

/-! ### Component-Swapping Automorphisms -/

section ComponentSwap

lemma notMem_reachOmega_of_isolated {M : Type*} {S : SetRel M M} {x d : M}
    (hxd : x ≠ d) (hiso : ∀ y : M, (d, y) ∉ S ∧ (y, d) ∉ S) :
    d ∉ reachOmega S x := by
  intro hmem
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
  induction n with
  | zero => exact hxd hn
  | succ n ih =>
    rcases hn with hn' | ⟨z, _, hzd⟩
    · exact ih hn'
    · rcases hzd with h1 | h2
      · exact (hiso z).2 h1
      · exact (hiso z).1 h2

lemma reachOmega_eq_of_mem_symmRel {M : Type*} {S : SetRel M M} {x u v : M}
    (huv : (u, v) ∈ SymmRel S) :
    u ∈ reachOmega S x ↔ v ∈ reachOmega S x := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨u, hn, huv⟩⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨v, hn, symmRel_symm huv⟩⟩

lemma reachOmega_subset_of_mem {M : Type*} (S : SetRel M M) {w v : M}
    (hv : v ∈ reachOmega S w) : reachOmega S v ⊆ reachOmega S w := by
  intro z hz
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hv
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨m + n, reachIn_trans hm hn⟩

lemma reachOmega_eq_of_mem {M : Type*} (S : SetRel M M) {w v : M}
    (hv : v ∈ reachOmega S w) : reachOmega S v = reachOmega S w := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
  exact Set.Subset.antisymm (reachOmega_subset_of_mem S hv)
    (reachOmega_subset_of_mem S (Set.mem_iUnion.mpr ⟨n, reachIn_symm hn⟩))

lemma reachOmega_disjoint_of_ne {M : Type*} {S : SetRel M M} {x₁ x₂ : M}
    (hne : reachOmega S x₁ ≠ reachOmega S x₂) :
    Disjoint (reachOmega S x₁) (reachOmega S x₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  exact hne ((reachOmega_eq_of_mem S hy₁).symm.trans (reachOmega_eq_of_mem S hy₂))

/-- Swapping two disjoint non-constant $\omega$-balls `reachOmega S x₁` and `reachOmega S x₂`
along a `PointedPOmegaIso` while fixing all other elements pointwise defines an automorphism
of `mkDecomposedStructure S P d`. -/
noncomputable def swapOmegaComponentEquiv {M : Type*} {IInf : Type u}
    {S P : SetRel M M} {d : IInf → M}
    (hd_iso : ∀ (t : IInf) (y : M), (d t, y) ∉ S ∧ (y, d t) ∉ S)
    (hP_end : ∀ u v : M, (u, v) ∈ P → (∃ t : IInf, u = d t) ∨ (∃ t : IInf, v = d t))
    {x₁ x₂ : M} (hx₁ : ∀ t : IInf, x₁ ≠ d t) (hx₂ : ∀ t : IInf, x₂ ≠ d t)
    (hne : reachOmega S x₁ ≠ reachOmega S x₂)
    (η : PointedPOmegaIso S P d S P d x₁ x₂) :
    @Language.Equiv (decomposedLang IInf) M M
      (mkDecomposedStructure S P d) (mkDecomposedStructure S P d) := by
  classical
  have hdisj : Disjoint (reachOmega S x₁) (reachOmega S x₂) := reachOmega_disjoint_of_ne hne
  let f : M → M := fun u ↦
    if h1 : u ∈ reachOmega S x₁ then (η.toOmegaIso ⟨u, h1⟩ : M)
    else if h2 : u ∈ reachOmega S x₂ then (η.toOmegaIso.symm ⟨u, h2⟩ : M)
    else u
  have hf_mem₁ : ∀ {u : M} (h1 : u ∈ reachOmega S x₁),
      f u = (η.toOmegaIso ⟨u, h1⟩ : M) := fun h1 ↦ dite_eq_left h1
  have hf_mem₂ : ∀ {u : M} (h2 : u ∈ reachOmega S x₂),
      f u = (η.toOmegaIso.symm ⟨u, h2⟩ : M) := by
    intro u h2
    have hnot1 : u ∉ reachOmega S x₁ := Set.disjoint_right.mp hdisj h2
    dsimp only [f]
    rw [dite_eq_right hnot1, dite_eq_left h2]
  have hf_other : ∀ {u : M}, u ∉ reachOmega S x₁ → u ∉ reachOmega S x₂ → f u = u := by
    intro u hnot1 hnot2
    dsimp only [f]
    rw [dite_eq_right hnot1, dite_eq_right hnot2]
  have hf_invol : ∀ u : M, f (f u) = u := by
    intro u
    by_cases h1 : u ∈ reachOmega S x₁
    · rw [hf_mem₁ h1, hf_mem₂ (η.toOmegaIso ⟨u, h1⟩).2]
      exact congrArg Subtype.val (η.toOmegaIso.toEquiv.symm_apply_apply ⟨u, h1⟩)
    · by_cases h2 : u ∈ reachOmega S x₂
      · rw [hf_mem₂ h2, hf_mem₁ (η.toOmegaIso.symm ⟨u, h2⟩).2]
        exact congrArg Subtype.val (η.toOmegaIso.toEquiv.apply_symm_apply ⟨u, h2⟩)
      · rw [hf_other h1 h2, hf_other h1 h2]
  have hf_d : ∀ t : IInf, f (d t) = d t := by
    intro t
    exact hf_other
      (notMem_reachOmega_of_isolated (hx₁ t) (hd_iso t))
      (notMem_reachOmega_of_isolated (hx₂ t) (hd_iso t))
  have hf_in₁_iff : ∀ u : M, f u ∈ reachOmega S x₁ ↔ u ∈ reachOmega S x₂ := by
    intro u
    by_cases h1 : u ∈ reachOmega S x₁
    · rw [hf_mem₁ h1]
      exact ⟨fun h ↦ False.elim (Set.disjoint_left.mp hdisj h (η.toOmegaIso ⟨u, h1⟩).2),
        fun h2 ↦ False.elim (Set.disjoint_left.mp hdisj h1 h2)⟩
    · by_cases h2 : u ∈ reachOmega S x₂
      · rw [hf_mem₂ h2]
        exact ⟨fun _ ↦ h2, fun _ ↦ (η.toOmegaIso.symm ⟨u, h2⟩).2⟩
      · rw [hf_other h1 h2]
        exact ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩
  have hf_in₂_iff : ∀ u : M, f u ∈ reachOmega S x₂ ↔ u ∈ reachOmega S x₁ := by
    intro u
    have h := hf_in₁_iff (f u)
    rw [hf_invol u] at h
    exact h.symm
  have hf_S : ∀ u v : M, (f u, f v) ∈ S ↔ (u, v) ∈ S := by
    intro u v
    by_cases hu1 : u ∈ reachOmega S x₁
    · by_cases hv1 : v ∈ reachOmega S x₁
      · rw [hf_mem₁ hu1, hf_mem₁ hv1]
        exact η.map_rel_iff ⟨u, hu1⟩ ⟨v, hv1⟩
      · have hfu2 : f u ∈ reachOmega S x₂ := (hf_in₂_iff u).mpr hu1
        have hfv2 : f v ∉ reachOmega S x₂ := fun h ↦ hv1 ((hf_in₂_iff v).mp h)
        refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
        · exact False.elim (hfv2 ((reachOmega_eq_of_mem_symmRel (Or.inl hS)).mp hfu2))
        · exact False.elim (hv1 ((reachOmega_eq_of_mem_symmRel (Or.inl hS)).mp hu1))
    · by_cases hu2 : u ∈ reachOmega S x₂
      · by_cases hv2 : v ∈ reachOmega S x₂
        · rw [hf_mem₂ hu2, hf_mem₂ hv2]
          exact η.symm.map_rel_iff ⟨u, hu2⟩ ⟨v, hv2⟩
        · have hfu1 : f u ∈ reachOmega S x₁ := (hf_in₁_iff u).mpr hu2
          have hfv1 : f v ∉ reachOmega S x₁ := fun h ↦ hv2 ((hf_in₁_iff v).mp h)
          refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
          · exact False.elim (hfv1 ((reachOmega_eq_of_mem_symmRel (Or.inl hS)).mp hfu1))
          · exact False.elim (hv2 ((reachOmega_eq_of_mem_symmRel (Or.inl hS)).mp hu2))
      · by_cases hv1 : v ∈ reachOmega S x₁
        · have hfu2 : f u ∉ reachOmega S x₂ := fun h ↦ hu1 ((hf_in₂_iff u).mp h)
          have hfv2 : f v ∈ reachOmega S x₂ := (hf_in₂_iff v).mpr hv1
          refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
          · exact False.elim (hfu2 ((reachOmega_eq_of_mem_symmRel (Or.inl hS)).mpr hfv2))
          · exact False.elim (hu1 (reachOmega_subset_of_mem S hv1
              (Set.mem_iUnion.mpr ⟨1, reachIn_one_iff.mpr (Or.inr (Or.inr hS))⟩)))
        · by_cases hv2 : v ∈ reachOmega S x₂
          · have hfu1 : f u ∉ reachOmega S x₁ := fun h ↦ hu2 ((hf_in₁_iff u).mp h)
            have hfv1 : f v ∈ reachOmega S x₁ := (hf_in₁_iff v).mpr hv2
            refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
            · exact False.elim (hfu1 ((reachOmega_eq_of_mem_symmRel (Or.inl hS)).mpr hfv1))
            · exact False.elim (hu2 ((reachOmega_eq_of_mem_symmRel (Or.inl hS)).mpr hv2))
          · rw [hf_other hu1 hu2, hf_other hv1 hv2]
  have hf_P_left : ∀ (t : IInf) (v : M), (d t, f v) ∈ P ↔ (d t, v) ∈ P := by
    intro t v
    by_cases hv1 : v ∈ reachOmega S x₁
    · rw [hf_mem₁ hv1]
      exact η.map_right_rel_iff t ⟨v, hv1⟩
    · by_cases hv2 : v ∈ reachOmega S x₂
      · rw [hf_mem₂ hv2]
        exact η.symm.map_right_rel_iff t ⟨v, hv2⟩
      · rw [hf_other hv1 hv2]
  have hf_P_right : ∀ (u : M) (t : IInf), (f u, d t) ∈ P ↔ (u, d t) ∈ P := by
    intro u t
    by_cases hu1 : u ∈ reachOmega S x₁
    · rw [hf_mem₁ hu1]
      exact η.map_left_rel_iff ⟨u, hu1⟩ t
    · by_cases hu2 : u ∈ reachOmega S x₂
      · rw [hf_mem₂ hu2]
        exact η.symm.map_left_rel_iff ⟨u, hu2⟩ t
      · rw [hf_other hu1 hu2]
  have hf_P : ∀ u v : M, (f u, f v) ∈ P ↔ (u, v) ∈ P := by
    intro u v
    refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
    · rcases hP_end (f u) (f v) hP with ⟨t, hft⟩ | ⟨t, hft⟩
      · have hut : u = d t := by rw [← hf_invol u, hft, hf_d t]
        subst hut; rw [hf_d t] at hP; exact (hf_P_left t v).mp hP
      · have hvt : v = d t := by rw [← hf_invol v, hft, hf_d t]
        subst hvt; rw [hf_d t] at hP; exact (hf_P_right u t).mp hP
    · rcases hP_end u v hP with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [hf_d t]; exact (hf_P_left t v).mpr hP
      · rw [hf_d t]; exact (hf_P_right u t).mpr hP
  let _ : (decomposedLang IInf).Structure M := mkDecomposedStructure S P d
  exact
  { toFun := f
    invFun := f
    left_inv := hf_invol
    right_inv := hf_invol
    map_fun' := fun {n} fn x ↦ by
      cases n with
      | zero => exact hf_d fn
      | succ _ => exact PEmpty.elim fn
    map_rel' := fun {n} r x ↦ by
      cases n with
      | zero => exact PEmpty.elim r
      | succ m =>
        cases m with
        | zero => exact PEmpty.elim r
        | succ l =>
          cases l with
          | zero =>
            cases r with
            | S_rel => exact hf_S (x 0) (x 1)
            | P_rel => exact hf_P (x 0) (x 1)
          | succ _ => exact PEmpty.elim r }

end ComponentSwap

/-! ### Helper Properties for `structFlat` and `structSharp` -/

section DecomposedHelpers

lemma eq_const_of_finite_mem_ultrapower {A I : Type*} {D : Ultrafilter I} {S : Set A}
    (hS : S.Finite) {a : I → A} (ha : {i : I | a i ∈ S} ∈ D) :
    ∃ w ∈ S, (a : Language.Ultrapower D A) = Language.Ultrapower.const D w := by
  have huniv : (⋃ w ∈ S, {i : I | a i = w}) ∈ D :=
    Filter.mem_of_superset ha fun _ hi ↦ Set.mem_biUnion hi rfl
  obtain ⟨w, hwS, hweq⟩ := (Ultrafilter.finite_biUnion_mem_iff hS).mp huniv
  refine ⟨w, hwS, ?_⟩
  rw [Language.Ultrapower.const_def]
  exact Quotient.sound' hweq

lemma structFlat_P_endpoints {A : Type*} {R : SetRel A A}
    [Finite (infDegreeNodes R)] (u v : Ultrafilter A)
    (huv : (u, v) ∈ (infEdges R).ultrafilterExtension) :
    (∃ t : infDegreeNodes R, u = pure t.1) ∨ (∃ t : infDegreeNodes R, v = pure t.1) := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨hu, hv⟩ := hnot
  have hcomp_v : (infDegreeNodes R)ᶜ ∈ v := by
    by_contra hmem
    have hinf_mem : infDegreeNodes R ∈ v := by
      simpa using Ultrafilter.compl_mem_iff_notMem.mpr hmem
    obtain ⟨w, hw, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.toFinite _) hinf_mem
    exact hv ⟨w, hw⟩ rfl
  rw [SetRel.mem_ultrafilterExtension_iff] at huv
  have hpred : (infEdges R).pred (infDegreeNodes R)ᶜ ∈ u := huv (infDegreeNodes R)ᶜ hcomp_v
  have hpred_sub : (infEdges R).pred (infDegreeNodes R)ᶜ ⊆ infDegreeNodes R := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hx
    rcases hxy.2 with hx_inf | hy_inf
    · exact hx_inf
    · exact False.elim (hy hy_inf)
  have hinf_u : infDegreeNodes R ∈ u := Filter.mem_of_superset hpred hpred_sub
  obtain ⟨w, hw, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.toFinite _) hinf_u
  exact hu ⟨w, hw⟩ rfl

lemma structSharp_P_endpoints {A I : Type*} {R : SetRel A A}
    [Finite (infDegreeNodes R)] (D : Ultrafilter I) (x y : Language.Ultrapower D A)
    (hxy : (x, y) ∈ ultrapowerRel (infEdges R) D) :
    (∃ t : infDegreeNodes R, x = Language.Ultrapower.const D t.1) ∨
      (∃ t : infDegreeNodes R, y = Language.Ultrapower.const D t.1) := by
  classical
  refine Quotient.inductionOn' x (fun a hxy ↦ ?_) hxy
  refine Quotient.inductionOn' y (fun b hxy ↦ ?_) hxy
  change (((a : Language.Ultrapower D A), (b : Language.Ultrapower D A)) ∈
    ultrapowerRel (infEdges R) D) at hxy
  rw [mem_ultrapowerRel_iff] at hxy
  have hunion : {i : I | a i ∈ infDegreeNodes R} ∪ {i : I | b i ∈ infDegreeNodes R} ∈ D :=
    Filter.mem_of_superset hxy fun i hi ↦ hi.2
  rw [Ultrafilter.union_mem_iff] at hunion
  rcases hunion with ha | hb
  · obtain ⟨w, hw, heq⟩ := eq_const_of_finite_mem_ultrapower (Set.toFinite _) ha
    exact Or.inl ⟨⟨w, hw⟩, heq⟩
  · obtain ⟨w, hw, heq⟩ := eq_const_of_finite_mem_ultrapower (Set.toFinite _) hb
    exact Or.inr ⟨⟨w, hw⟩, heq⟩

private lemma notMem_ultrapowerRel_const_of_finite {A I : Type*} {S : SetRel A A}
    (D : Ultrafilter I) {a : A} (hfin_pred : (S.pred {a}).Finite) (hfin_succ : (S.succ a).Finite)
    {x : Language.Ultrapower D A} (hx : ∀ c : A, x ≠ Language.Ultrapower.const D c) :
    (Language.Ultrapower.const D a, x) ∉ ultrapowerRel S D ∧
      (x, Language.Ultrapower.const D a) ∉ ultrapowerRel S D := by
  refine Quotient.inductionOn' x (fun b hx ↦ ?_) hx
  change (Language.Ultrapower.const D a, (b : Language.Ultrapower D A)) ∉ ultrapowerRel S D ∧
    ((b : Language.Ultrapower D A), Language.Ultrapower.const D a) ∉ ultrapowerRel S D
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [const_left_mem_ultrapowerRel_iff] at h1
    obtain ⟨c, _, heq⟩ := eq_const_of_finite_mem_ultrapower hfin_succ h1
    exact hx c heq
  · rw [const_right_mem_ultrapowerRel_iff] at h2
    obtain ⟨c, _, heq⟩ := eq_const_of_finite_mem_ultrapower hfin_pred h2
    exact hx c heq

lemma pure_reachOmega_unpack {A : Type*} {S_orig : SetRel A A} {d : ℕ}
    (hS : IsBoundedWith S_orig d) {a : A}
    {x : Ultrafilter A} (hx : x ∈ reachOmega S_orig.ultrafilterExtension (pure a)) :
    ∃ b : A, x = pure b ∧ b ∈ reachOmega S_orig a := by
  classical
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  clear hx
  rw [reachBall_def, Set.mem_ofPred_eq] at hn
  induction n generalizing x with
  | zero => exact ⟨a, hn.symm, mem_reachOmega_self S_orig a⟩
  | succ n ih =>
    rcases hn with hn' | ⟨z, hz, hzx⟩
    · exact ih hn'
    · obtain ⟨b, rfl, hb⟩ := ih hz
      rcases hzx with h1 | h2
      · have hsucc := SetRel.mem_ultrafilterExtension_pure_left.mp h1
        obtain ⟨c, hc, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (hS b).2.2.1 hsucc
        exact ⟨c, rfl, reachOmega_subset_of_mem S_orig hb
          (Set.mem_iUnion.mpr ⟨1, reachIn_one_iff.mpr (Or.inr (Or.inl hc))⟩)⟩
      · have hpred := SetRel.mem_ultrafilterExtension_pure_right.mp h2
        obtain ⟨c, hc, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (hS b).1 hpred
        obtain ⟨y, hy, hcb⟩ := hc
        rw [Set.mem_singleton_iff] at hy; subst hy
        exact ⟨c, rfl, reachOmega_subset_of_mem S_orig hb
          (Set.mem_iUnion.mpr ⟨1, reachIn_one_iff.mpr (Or.inr (Or.inr hcb))⟩)⟩

/-- Diagonal-element transfer map from the $S^{\mathrm{ue}}$-component of `pure a` into the
ultrapower `Language.Ultrapower D A`. -/
noncomputable def pureReachToConst {A I : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (D : Ultrafilter I) (a : A)
    (x : reachOmega (boundedPart R).ultrafilterExtension (pure a)) :
    Language.Ultrapower D A :=
  Language.Ultrapower.const D
    (Classical.choose (pure_reachOmega_unpack (isBoundedWith_boundedPart hR) x.2))

/-- Canonical pointed $P$-isomorphism between the $(S^{\mathrm{ue}}, \omega)$-component of `pure a`
and the $(S^*, \omega)$-component of `Language.Ultrapower.const D a`. -/
noncomputable def purePointedPOmegaIsoConst {A I : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (D : Ultrafilter I) (a : A) :
    PointedPOmegaIso
      (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
      (fun t : infDegreeNodes R ↦ pure t.1)
      (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
      (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1)
      (pure a) (Language.Ultrapower.const D a) := by
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let S_ue := S_orig.ultrafilterExtension
  let P_ue := P_orig.ultrafilterExtension
  let S_star := ultrapowerRel S_orig D
  let P_star := ultrapowerRel P_orig D
  have hpure_mem : ∀ {x : Ultrafilter A}, x ∈ reachOmega S_ue (pure a) →
      ∃ b : A, x = pure b ∧ b ∈ reachOmega S_orig a :=
    pure_reachOmega_unpack (isBoundedWith_boundedPart hR)
  have hconst_mem : ∀ {y : Language.Ultrapower D A},
      y ∈ reachOmega S_star (Language.Ultrapower.const D a) →
      ∃ b : A, y = Language.Ultrapower.const D b ∧ b ∈ reachOmega S_orig a := by
    intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    clear hy
    rw [reachBall_def, Set.mem_ofPred_eq] at hn
    induction n generalizing y with
    | zero => exact ⟨a, hn.symm, mem_reachOmega_self S_orig a⟩
    | succ n ih =>
      rcases hn with hn' | ⟨z, hz, hzy⟩
      · exact ih hn'
      · obtain ⟨b, rfl, hb⟩ := ih hz
        obtain ⟨f, rfl⟩ := Quotient.exists_rep y
        rcases hzy with h1 | h2
        · change (Language.Ultrapower.const D b, (f : Language.Ultrapower D A)) ∈ S_star at h1
          rw [const_left_mem_ultrapowerRel_iff] at h1
          obtain ⟨c, hc, heq⟩ := eq_const_of_finite_mem_ultrapower
            ((isBoundedWith_boundedPart hR) b).2.2.1 h1
          exact ⟨c, heq, reachOmega_subset_of_mem S_orig hb
            (Set.mem_iUnion.mpr ⟨1, reachIn_one_iff.mpr (Or.inr (Or.inl hc))⟩)⟩
        · change ((f : Language.Ultrapower D A), Language.Ultrapower.const D b) ∈ S_star at h2
          rw [const_right_mem_ultrapowerRel_iff] at h2
          obtain ⟨c, hc, heq⟩ := eq_const_of_finite_mem_ultrapower
            ((isBoundedWith_boundedPart hR) b).1 h2
          obtain ⟨w, hw, hcb⟩ := hc
          rw [Set.mem_singleton_iff] at hw; subst hw
          exact ⟨c, heq, reachOmega_subset_of_mem S_orig hb
            (Set.mem_iUnion.mpr ⟨1, reachIn_one_iff.mpr (Or.inr (Or.inr hcb))⟩)⟩
  have hmem_ue : ∀ {b : A}, b ∈ reachOmega S_orig a → pure b ∈ reachOmega S_ue (pure a) := by
    intro b hb
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    clear hb
    rw [reachBall_def, Set.mem_ofPred_eq] at hn
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [reachBall_def, Set.mem_ofPred_eq]
    induction n generalizing b with
    | zero => exact congrArg pure hn
    | succ n ih =>
      rcases hn with hn' | ⟨c, hc, hcb⟩
      · exact Or.inl (ih hn')
      · refine Or.inr ⟨pure c, ih hc, ?_⟩
        rcases hcb with h1 | h2
        · exact Or.inl (SetRel.pure_mem_ultrafilterExtension_iff.mpr h1)
        · exact Or.inr (SetRel.pure_mem_ultrafilterExtension_iff.mpr h2)
  have hmem_star : ∀ {b : A}, b ∈ reachOmega S_orig a →
      Language.Ultrapower.const D b ∈ reachOmega S_star (Language.Ultrapower.const D a) := by
    intro b hb
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    clear hb
    rw [reachBall_def, Set.mem_ofPred_eq] at hn
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [reachBall_def, Set.mem_ofPred_eq]
    induction n generalizing b with
    | zero => exact congrArg (Language.Ultrapower.const D) hn
    | succ n ih =>
      rcases hn with hn' | ⟨c, hc, hcb⟩
      · exact Or.inl (ih hn')
      · refine Or.inr ⟨Language.Ultrapower.const D c, ih hc, ?_⟩
        rcases hcb with h1 | h2
        · exact Or.inl ((const_mem_ultrapowerRel_iff S_orig D c b).mpr h1)
        · exact Or.inr ((const_mem_ultrapowerRel_iff S_orig D b c).mpr h2)
  let toFun : reachOmega S_ue (pure a) → reachOmega S_star (Language.Ultrapower.const D a) :=
    fun x ↦
      ⟨pureReachToConst hR D a x,
        hmem_star
          (Classical.choose_spec (pure_reachOmega_unpack (isBoundedWith_boundedPart hR) x.2)).2⟩
  have htoFun_pure : ∀ {b : A} (hb : b ∈ reachOmega S_orig a),
      (toFun ⟨pure b, hmem_ue hb⟩ : Language.Ultrapower D A) = Language.Ultrapower.const D b := by
    intro b hb
    dsimp only [toFun, pureReachToConst]
    have hspec := Classical.choose_spec
      (pure_reachOmega_unpack (isBoundedWith_boundedPart hR) (hmem_ue hb))
    exact congrArg (Language.Ultrapower.const D) (Ultrafilter.pure_injective hspec.1.symm)
  let invFun : reachOmega S_star (Language.Ultrapower.const D a) → reachOmega S_ue (pure a) :=
    fun y ↦
      let b := Classical.choose (hconst_mem y.2)
      let hb := Classical.choose_spec (hconst_mem y.2)
      ⟨pure b, hmem_ue hb.2⟩
  have hinvFun_const : ∀ {b : A} (hb : b ∈ reachOmega S_orig a),
      (invFun ⟨Language.Ultrapower.const D b, hmem_star hb⟩ : Ultrafilter A) = pure b := by
    intro b hb
    dsimp only [invFun]
    have hspec := Classical.choose_spec (hconst_mem (hmem_star hb))
    exact congrArg pure (Language.Ultrapower.const_injective D hspec.1.symm)
  exact
  { toOmegaIso :=
    { toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun x ↦ by
          obtain ⟨b, hb_eq, hb⟩ := hpure_mem x.2
          have hx_eq : x = ⟨pure b, hmem_ue hb⟩ := Subtype.ext hb_eq
          have hto_sub : toFun ⟨pure b, hmem_ue hb⟩ =
              ⟨Language.Ultrapower.const D b, hmem_star hb⟩ := Subtype.ext (htoFun_pure hb)
          subst hx_eq
          exact Subtype.ext (by rw [hto_sub, hinvFun_const hb])
        right_inv := fun y ↦ by
          obtain ⟨b, hy_eq, hb⟩ := hconst_mem y.2
          have hy_sub : y = ⟨Language.Ultrapower.const D b, hmem_star hb⟩ := Subtype.ext hy_eq
          have hinv_sub : invFun ⟨Language.Ultrapower.const D b, hmem_star hb⟩ =
              ⟨pure b, hmem_ue hb⟩ := Subtype.ext (hinvFun_const hb)
          subst hy_sub
          exact Subtype.ext (by rw [hinv_sub, htoFun_pure hb]) }
      map_root := Subtype.ext (htoFun_pure (mem_reachOmega_self S_orig a))
      map_rel_iff' := fun x₁ x₂ ↦ by
        obtain ⟨b₁, hb₁_eq, hb₁⟩ := hpure_mem x₁.2
        obtain ⟨b₂, hb₂_eq, hb₂⟩ := hpure_mem x₂.2
        have hx₁ : x₁ = ⟨pure b₁, hmem_ue hb₁⟩ := Subtype.ext hb₁_eq
        have hx₂ : x₂ = ⟨pure b₂, hmem_ue hb₂⟩ := Subtype.ext hb₂_eq
        subst hx₁; subst hx₂
        change ((toFun ⟨pure b₁, hmem_ue hb₁⟩ : Language.Ultrapower D A),
            (toFun ⟨pure b₂, hmem_ue hb₂⟩ : Language.Ultrapower D A)) ∈ S_star ↔
          (pure b₁, pure b₂) ∈ S_ue
        rw [htoFun_pure hb₁, htoFun_pure hb₂,
          const_mem_ultrapowerRel_iff, SetRel.pure_mem_ultrafilterExtension_iff] }
    map_left_rel_iff' := fun x t ↦ by
      obtain ⟨b, hb_eq, hb⟩ := hpure_mem x.2
      have hx : x = ⟨pure b, hmem_ue hb⟩ := Subtype.ext hb_eq
      subst hx
      change ((toFun ⟨pure b, hmem_ue hb⟩ : Language.Ultrapower D A),
          Language.Ultrapower.const D t.1) ∈ P_star ↔ (pure b, pure t.1) ∈ P_ue
      rw [htoFun_pure hb, const_mem_ultrapowerRel_iff, SetRel.pure_mem_ultrafilterExtension_iff]
    map_right_rel_iff' := fun t x ↦ by
      obtain ⟨b, hb_eq, hb⟩ := hpure_mem x.2
      have hx : x = ⟨pure b, hmem_ue hb⟩ := Subtype.ext hb_eq
      subst hx
      change (Language.Ultrapower.const D t.1,
          (toFun ⟨pure b, hmem_ue hb⟩ : Language.Ultrapower D A)) ∈ P_star ↔
        (pure t.1, pure b) ∈ P_ue
      rw [htoFun_pure hb, const_mem_ultrapowerRel_iff, SetRel.pure_mem_ultrafilterExtension_iff] }

lemma purePointedPOmegaIsoConst_apply {A I : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d)
    (D : Ultrafilter I) (a : A)
    (x : reachOmega (boundedPart R).ultrafilterExtension (pure a)) :
    ∃ b : A, x.1 = pure b ∧
      ((purePointedPOmegaIsoConst hR D a).toOmegaIso x : Language.Ultrapower D A) =
        Language.Ultrapower.const D b := by
  classical
  dsimp only [purePointedPOmegaIsoConst, pureReachToConst]
  have hspec := Classical.choose_spec (pure_reachOmega_unpack (isBoundedWith_boundedPart hR) x.2)
  exact ⟨Classical.choose (pure_reachOmega_unpack (isBoundedWith_boundedPart hR) x.2),
    hspec.1, rfl⟩

private lemma structSharp_realize_iff {A I : Type*} (hA : Nonempty A)
    (R : SetRel A A) (D : Ultrafilter I)
    {n : ℕ} (φ : (decomposedLang (infDegreeNodes R)).Formula (Fin n)) (v : Fin n → I → A) :
    @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
      (structSharp R D) (Fin n) φ (fun j ↦ (v j : Language.Ultrapower D A)) ↔
      ∀ᶠ i : I in D,
        @Formula.Realize (decomposedLang (infDegreeNodes R)) A
          (structCirc R) (Fin n) φ (fun j ↦ v j i) := by
  let _ : (decomposedLang (infDegreeNodes R)).Structure A := structCirc R
  have _ : ∀ i : I, Nonempty A := fun _ ↦ hA
  have hstr : structSharp R D =
      (inferInstance :
        (decomposedLang (infDegreeNodes R)).Structure
          ((D : Filter I).Product (fun _ ↦ A))) := structSharp_eq_ultrapower_structCirc R D
  rw [hstr]
  exact Ultraproduct.realize_formula_cast φ v

lemma exists_nondiag_pointedPOmegaIso_of_nonprincipal {A I : Type*}
    {R : SetRel A A} {d : ℕ} (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    {D : Ultrafilter I} (hD : IsAlephOneIncomplete D)
    (u : Ultrafilter A) (hu_nonp : ∀ a : A, u ≠ pure a) :
    ∃ x : Language.Ultrapower D A, (∀ a : A, x ≠ Language.Ultrapower.const D a) ∧
      Nonempty (PointedPOmegaIso
        (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
        (fun t : infDegreeNodes R ↦ pure t.1)
        (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
        (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) u x) := by
  classical
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let S_ue := S_orig.ultrafilterExtension
  let P_ue := P_orig.ultrafilterExtension
  let d_ue : infDegreeNodes R → Ultrafilter A := fun t ↦ pure t.1
  let S_star := ultrapowerRel S_orig D
  let P_star := ultrapowerRel P_orig D
  let d_star : infDegreeNodes R → Language.Ultrapower D A :=
    fun t ↦ Language.Ultrapower.const D t.1
  let V : ℕ → Set A := fun n ↦
    {w : A | Nonempty (PointedPBallIso S_ue P_ue d_ue S_orig P_orig Subtype.val n u w) ∧
      ∀ t : infDegreeNodes R, w ≠ t.1}
  have hV_mem : ∀ n : ℕ, V n ∈ u := by
    intro n
    have hB_fin : (reachBall S_ue n u).Finite :=
      (isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall n u
    obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite hB_fin
    have hball_mem := lemma_local_los_almost_bounded hR u n D_n hD_n
    have hcomp_mem : (infDegreeNodes R)ᶜ ∈ u := by
      by_contra hmem
      have hinf_mem : infDegreeNodes R ∈ u := by
        simpa using Ultrafilter.compl_mem_iff_notMem.mpr hmem
      obtain ⟨w, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.toFinite _) hinf_mem
      exact hu_nonp w rfl
    refine Filter.mem_of_superset (Filter.inter_mem hball_mem hcomp_mem) fun w ⟨⟨f, _⟩, hw⟩ ↦ ?_
    exact ⟨⟨f⟩, fun t heq ↦ hw (heq ▸ t.2)⟩
  have hV_anti : ∀ n : ℕ, V (n + 1) ⊆ V n :=
    fun n _ hw ↦ ⟨⟨(Classical.choice hw.1).restrict (Nat.le_succ n)⟩, hw.2⟩
  have hV_anti_le : ∀ {m n : ℕ}, m ≤ n → V n ⊆ V m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hV_anti k).trans ih
  have hV_inf : ∀ n : ℕ, (V n).Infinite := by
    intro n hfin
    obtain ⟨w, _, heq⟩ := Ultrafilter.eq_pure_of_finite_mem hfin (hV_mem n)
    exact hu_nonp w heq
  have hA : Nonempty A := ⟨Classical.choose (hV_inf 0).nonempty⟩
  let Pick (n : ℕ) := {g : Fin (n + 1) → A // Function.Injective g ∧ ∀ k : Fin (n + 1), g k ∈ V k.1}
  let hpick0 : Pick 0 :=
    ⟨![Classical.choose (hV_inf 0).nonempty],
     fun i j _ ↦ by fin_cases i; fin_cases j; rfl,
     fun k ↦ by fin_cases k; exact Classical.choose_spec (hV_inf 0).nonempty⟩
  let hstep : ∀ n : ℕ, Pick n → Pick (n + 1) := fun n g ↦
    let hdiff_inf : (V (n + 1) \ Set.range g.1).Infinite :=
      (hV_inf (n + 1)).sdiff (Set.finite_range g.1)
    let y := Classical.choose hdiff_inf.nonempty
    let hy := Classical.choose_spec hdiff_inf.nonempty
    ⟨Fin.snoc g.1 y,
     by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact False.elim (hy.2 ⟨j', hij.symm⟩)
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim (hy.2 ⟨i', hij⟩)
        | cast j' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (g.2.1 hij),
     by
      intro k
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hy.1
      | cast k' => rw [Fin.snoc_castSucc]; exact g.2.2 k'⟩
  let pickSeq : (n : ℕ) → Pick n := Nat.rec hpick0 hstep
  have hpick_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin (m + 1)),
      (pickSeq n).1 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩ = (pickSeq m).1 k := by
    intro m n hmn
    induction hmn with
    | refl => intro k; rfl
    | @step r hr ih =>
      intro k
      let kr : Fin (r + 1) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hr)⟩
      have hstep_eq : (pickSeq (r + 1)).1 kr.castSucc = (pickSeq r).1 kr := by
        dsimp [pickSeq, hstep]
        exact Fin.snoc_castSucc _ _ kr
      exact hstep_eq.trans (ih k)
  let fseq : ℕ → A := fun n ↦ (pickSeq n).1 (Fin.last n)
  have hfseq_inj : Function.Injective fseq := by
    intro m n heq
    wlog hmn : m ≤ n generalizing m n
    · exact (this heq.symm (le_of_not_ge hmn)).symm
    have h1 := hpick_agree hmn (Fin.last m)
    have h2 : (pickSeq n).1 ⟨m, Nat.lt_of_lt_of_le (Fin.last m).2 (Nat.succ_le_succ hmn)⟩ =
        (pickSeq n).1 (Fin.last n) := h1.trans heq
    exact congrArg (Fin.val : Fin (n + 1) → ℕ) ((pickSeq n).2.1 h2)
  have hfseq_mem : ∀ n : ℕ, fseq n ∈ V n := fun n ↦ (pickSeq n).2.2 (Fin.last n)
  obtain ⟨I', hI'_anti, hI'_mem, hI'_inter⟩ := hD
  have hI'_anti_le : ∀ {m n : ℕ}, m ≤ n → I' n ⊆ I' m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hI'_anti k).trans ih
  have hex_max : ∀ i : I, i ∈ I' 0 → ∃ n : ℕ, i ∈ I' n ∧ i ∉ I' (n + 1) := by
    intro i hi0
    by_contra hnot
    push Not at hnot
    have hi_inter : i ∈ ⋂ n : ℕ, I' n := Set.mem_iInter.mpr fun n ↦ Nat.rec hi0 hnot n
    rw [hI'_inter] at hi_inter
    exact hi_inter
  let b : I → A := fun i ↦
    if h0 : i ∈ I' 0 then fseq (Classical.choose (hex_max i h0)) else fseq 0
  let x : Language.Ultrapower D A := (b : Language.Ultrapower D A)
  refine ⟨x, ?_, ?_⟩
  · intro c heq
    have hconst_mem : {i : I | b i = c} ∈ D := Quotient.exact' heq
    obtain ⟨i₀, hi₀_eq, hi₀_I⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst_mem (hI'_mem 0))
    let m₀ := Classical.choose (hex_max i₀ hi₀_I)
    have hc_eq₀ : fseq m₀ = c := by
      have h0' : b i₀ = c := hi₀_eq
      dsimp only [b] at h0'
      rwa [dite_eq_left hi₀_I] at h0'
    obtain ⟨i₁, hi₁_eq, hi₁_I⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst_mem (hI'_mem (m₀ + 1)))
    have hi₁_I0 : i₁ ∈ I' 0 := hI'_anti_le (Nat.zero_le (m₀ + 1)) hi₁_I
    have hc_eq₁ : fseq (Classical.choose (hex_max i₁ hi₁_I0)) = c := by
      have h1' : b i₁ = c := hi₁_eq
      dsimp only [b] at h1'
      rwa [dite_eq_left hi₁_I0] at h1'
    have hm_eq := hfseq_inj (hc_eq₁.trans hc_eq₀.symm)
    have hnot_mem := (Classical.choose_spec (hex_max i₁ hi₁_I0)).2
    rw [hm_eq] at hnot_mem
    exact hnot_mem hi₁_I
  · have hb_V : ∀ n : ℕ, {i : I | b i ∈ V n} ∈ D := by
      intro n
      refine Filter.mem_of_superset (f := (D : Filter I)) (hI'_mem n) fun i hin ↦ ?_
      have hi0 : i ∈ I' 0 := hI'_anti_le (Nat.zero_le n) hin
      have hbi : b i = fseq (Classical.choose (hex_max i hi0)) := dite_eq_left hi0
      have hle : n ≤ Classical.choose (hex_max i hi0) := by
        by_contra hlt
        push Not at hlt
        exact (Classical.choose_spec (hex_max i hi0)).2 (hI'_anti_le hlt hin)
      change b i ∈ V n
      rw [hbi]
      exact hV_anti_le hle (hfseq_mem _)
    have hx_ne_d : ∀ t : infDegreeNodes R, x ≠ d_star t := by
      intro t heq
      have hconst_mem : {i : I | b i = t.1} ∈ D := Quotient.exact' heq
      obtain ⟨i, hi_eq, hi_V⟩ :=
        Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst_mem (hb_V 0))
      exact hi_V.2 t hi_eq
    refine (realize_ballType_iff_nonempty_pointedPOmegaIso hR S_star P_star d_star
      (structSharp_hd_iso R D) u x hx_ne_d).mp ?_
    rintro _ ⟨n, rfl⟩
    have hvec_b : (fun _ : Fin 1 ↦ (b : Language.Ultrapower D A)) =
        ![(b : Language.Ultrapower D A)] := by
      ext j; fin_cases j; rfl
    have hcast :=
      (structSharp_realize_iff hA R D (ballTypeFormula hR u n) (fun _ : Fin 1 ↦ b)).mpr
        (Filter.mem_of_superset (f := (D : Filter I)) (hb_V n) fun i hi ↦ by
          rw [Set.mem_ofPred_eq]
          have hveci : (fun _ : Fin 1 ↦ b i) = ![b i] := by ext j; fin_cases j; rfl
          rw [hveci]
          exact (realize_ballTypeFormula_iff hR n S_orig P_orig Subtype.val
            (fun t y ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩)
            u (b i) hi.2).mpr hi.1)
    rwa [hvec_b] at hcast

end DecomposedHelpers

/-! ### Theorem 2.7 (`thm:almost_bounded`) -/

section Theorem27

/-- Construction of an elementary embedding $\mathcal{A}^\flat \preceq \mathcal{A}^\sharp$
extending $w \mapsto [c_w]_{\mathcal{D}}$ and preserving $\omega$-neighborhoods up to
$P$-isomorphism. -/
theorem exists_flatToSharpElementary {A I : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] [Infinite A]
    {D : Ultrafilter I} (hD : IsRegularUltrafilter D ((2 : Cardinal.{u}) ^ #A)) :
    ∃ f : @Language.ElementaryEmbedding (decomposedLang (infDegreeNodes R))
        (Ultrafilter A) (Language.Ultrapower D A) (structFlat R) (structSharp R D),
      (∀ a : A, f (pure a) = Language.Ultrapower.const D a) ∧
      (∀ u : Ultrafilter A, Nonempty (PointedPOmegaIso
        (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
        (fun t : infDegreeNodes R ↦ pure t.1)
        (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
        (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) u (f u))) := by
  classical
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let S_ue := S_orig.ultrafilterExtension
  let P_ue := P_orig.ultrafilterExtension
  let d_ue : infDegreeNodes R → Ultrafilter A := fun t ↦ pure t.1
  let S_star := ultrapowerRel S_orig D
  let P_star := ultrapowerRel P_orig D
  let d_star : infDegreeNodes R → Language.Ultrapower D A :=
    fun t ↦ Language.Ultrapower.const D t.1
  have hkappa_ge : ℵ₀ ≤ (2 : Cardinal.{u}) ^ #A :=
    le_trans (Cardinal.aleph0_le_mk A) (le_of_lt (Cardinal.cantor #A))
  let CompUE := {S : Set (Ultrafilter A) |
    ∃ u : Ultrafilter A, (∀ a : A, u ≠ pure a) ∧ reachOmega S_ue u = S}
  let μ : Cardinal.{u} := #CompUE
  have hμ_le : μ ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #A) := by
    have h1 : μ ≤ #(Ultrafilter A) := by
      refine Cardinal.mk_le_of_injective (f := fun S : CompUE ↦ Classical.choose S.2) ?_
      intro S₁ S₂ h
      dsimp only at h
      have h1' := (Classical.choose_spec S₁.2).2
      have h2' := (Classical.choose_spec S₂.2).2
      rw [h] at h1'
      exact Subtype.ext (h1'.symm.trans h2')
    rwa [Cardinal.mk_ultrafilter_of_infinite] at h1
  let OrdIdx := μ.ord.ToType
  have hOrd_card : #OrdIdx = μ := (Cardinal.mk_toType μ.ord).trans (Cardinal.card_ord μ)
  obtain ⟨eOrd⟩ := Cardinal.eq.mp hOrd_card
  let TargetComp (α : OrdIdx) := {T : Set (Language.Ultrapower D A) |
    ∃ y : Language.Ultrapower D A, (∀ a : A, y ≠ Language.Ultrapower.const D a) ∧
      Nonempty (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star
        (Classical.choose (eOrd α).2) y) ∧
      reachOmega S_star y = T}
  have hTarget_card : ∀ α : OrdIdx,
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #A) ≤ #(TargetComp α) := by
    intro α
    let u₀ := Classical.choose (eOrd α).2
    obtain ⟨hu₀_nonp, _⟩ := Classical.choose_spec (eOrd α).2
    obtain ⟨x₀, hx₀_nondiag, ⟨η₀⟩⟩ :=
      exists_nondiag_pointedPOmegaIso_of_nonprincipal hR (hD.isAlephOneIncomplete hkappa_ge)
        u₀ hu₀_nonp
    have hcount := lemma_26_iii hR hkappa_ge hD x₀ hx₀_nondiag
    rw [Cardinal.lift_id] at hcount
    refine hcount.trans (Cardinal.mk_le_of_injective
      (f := fun T : {T : Set (Language.Ultrapower D A) |
          ∃ y : Language.Ultrapower D A, (∀ a : A, y ≠ Language.Ultrapower.const D a) ∧
            Nonempty (PointedPOmegaIso S_star P_star d_star S_star P_star d_star y x₀) ∧
            reachOmega S_star y = T} ↦
        (⟨T.1, by
          obtain ⟨y, hy_nd, ⟨ηy⟩, hyT⟩ := T.2
          exact ⟨y, hy_nd, ⟨η₀.trans ηy.symm⟩, hyT⟩⟩ : TargetComp α))
      fun T₁ T₂ h ↦ (Subtype.ext (congrArg (Subtype.val : TargetComp α → Set _) h) : T₁ = T₂))
  have hex_unused : ∀ (α : OrdIdx) (used : Set (Set (Language.Ultrapower D A))),
      #used < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #A) → ∃ T : TargetComp α, T.1 ∉ used := by
    intro α used hused_lt
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun T : TargetComp α ↦ (⟨T.1, hall T⟩ : used)) :=
      fun T₁ T₂ h ↦ (Subtype.ext (congrArg (Subtype.val : used → Set _) h) : T₁ = T₂)
    exact not_lt_of_ge ((hTarget_card α).trans (Cardinal.mk_le_of_injective hinj)) hused_lt
  let stepFn : (α : OrdIdx) → (∀ β : OrdIdx, β < α → Set (Language.Ultrapower D A)) →
      Set (Language.Ultrapower D A) := fun α rec ↦
    let used : Set (Set (Language.Ultrapower D A)) :=
      Set.range fun β : {β : OrdIdx // β < α} ↦ rec β.1 β.2
    have hused_lt : #used < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #A) := by
      have hlt_ord : #{β : OrdIdx // β < α} < μ :=
        lt_of_lt_of_eq (Cardinal.mk_Iio_lt α (by simp [OrdIdx])) hOrd_card
      exact lt_of_le_of_lt Cardinal.mk_range_le (lt_of_lt_of_le hlt_ord hμ_le)
    (Classical.choose (hex_unused α used hused_lt)).1
  have hstep_mem : ∀ α rec, stepFn α rec ∈ TargetComp α := by
    intro α rec
    dsimp only [stepFn]
    exact (Classical.choose (hex_unused α
      (Set.range fun β : {β : OrdIdx // β < α} ↦ rec β.1 β.2)
      (lt_of_le_of_lt Cardinal.mk_range_le (lt_of_lt_of_le
        (lt_of_lt_of_eq (Cardinal.mk_Iio_lt α (by simp [OrdIdx])) hOrd_card) hμ_le)))).2
  have hstep_not_used : ∀ α rec (β : {β : OrdIdx // β < α}), stepFn α rec ≠ rec β.1 β.2 := by
    intro α rec β heq
    dsimp only [stepFn] at heq
    exact (Classical.choose_spec (hex_unused α
      (Set.range fun β : {β : OrdIdx // β < α} ↦ rec β.1 β.2)
      (lt_of_le_of_lt Cardinal.mk_range_le (lt_of_lt_of_le
        (lt_of_lt_of_eq (Cardinal.mk_Iio_lt α (by simp [OrdIdx])) hOrd_card) hμ_le))))
      ⟨β, heq.symm⟩
  let chooseComp : OrdIdx → Set (Language.Ultrapower D A) :=
    WellFounded.fix wellFounded_lt stepFn
  have hchoose_mem : ∀ α : OrdIdx, chooseComp α ∈ TargetComp α := by
    intro α
    dsimp only [chooseComp]
    rw [WellFounded.fix_eq]
    exact hstep_mem α (fun y _ ↦ chooseComp y)
  have hchoose_inj : Function.Injective chooseComp := by
    intro α₁ α₂ heq
    rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
    · have h2 : chooseComp α₂ = stepFn α₂ (fun y _ ↦ chooseComp y) :=
        WellFounded.fix_eq wellFounded_lt stepFn α₂
      have hne := hstep_not_used α₂ (fun y _ ↦ chooseComp y) ⟨α₁, hlt⟩
      exact False.elim (hne (h2.symm.trans heq.symm))
    · rfl
    · have h1 : chooseComp α₁ = stepFn α₁ (fun y _ ↦ chooseComp y) :=
        WellFounded.fix_eq wellFounded_lt stepFn α₁
      have hne := hstep_not_used α₁ (fun y _ ↦ chooseComp y) ⟨α₂, hgt⟩
      exact False.elim (hne (h1.symm.trans heq))
  let compIso (S : CompUE) : PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star
      (Classical.choose S.2) (Classical.choose (hchoose_mem (eOrd.symm S))) :=
    have hchoose_eq : Classical.choose (eOrd (eOrd.symm S)).2 = Classical.choose S.2 := by
      rw [eOrd.apply_symm_apply S]
    Eq.mp (congrArg (fun u ↦ PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u
        (Classical.choose (hchoose_mem (eOrd.symm S)))) hchoose_eq)
      (Classical.choice (Classical.choose_spec (hchoose_mem (eOrd.symm S))).2.1)
  let mapFn : Ultrafilter A → Language.Ultrapower D A := fun u ↦
    if hp : ∃ a : A, u = pure a then Language.Ultrapower.const D (Classical.choose hp)
    else
      let S : CompUE := ⟨reachOmega S_ue u, ⟨u, fun a h ↦ hp ⟨a, h⟩, rfl⟩⟩
      have hu_in : u ∈ reachOmega S_ue (Classical.choose S.2) := by
        rw [(Classical.choose_spec S.2).2]
        exact mem_reachOmega_self S_ue u
      ((compIso S).toOmegaIso ⟨u, hu_in⟩ : Language.Ultrapower D A)
  have hmap_pure : ∀ a : A, mapFn (pure a) = Language.Ultrapower.const D a := by
    intro a
    have hp : ∃ c : A, (pure a : Ultrafilter A) = pure c := ⟨a, rfl⟩
    dsimp only [mapFn]
    rw [dite_eq_left hp]
    exact congrArg (Language.Ultrapower.const D)
      (Ultrafilter.pure_injective (Classical.choose_spec hp).symm)
  have hmap_nonp : ∀ {u : Ultrafilter A} (hu : ∀ a : A, u ≠ pure a),
      let S : CompUE := ⟨reachOmega S_ue u, ⟨u, hu, rfl⟩⟩
      have hu_in : u ∈ reachOmega S_ue (Classical.choose S.2) := by
        rw [(Classical.choose_spec S.2).2]
        exact mem_reachOmega_self S_ue u
      mapFn u = ((compIso S).toOmegaIso ⟨u, hu_in⟩ : Language.Ultrapower D A) := by
    intro u hu
    have hnot : ¬ ∃ a : A, u = pure a := fun ⟨a, h⟩ ↦ hu a h
    dsimp only [mapFn]
    rw [dite_eq_right (fun hp ↦ False.elim (hnot hp))]
  have hmap_nonp_nondiag : ∀ {u : Ultrafilter A} (hu : ∀ a : A, u ≠ pure a) (c : A),
      mapFn u ≠ Language.Ultrapower.const D c := by
    intro u hu c heq
    let S : CompUE := ⟨reachOmega S_ue u, ⟨u, hu, rfl⟩⟩
    have hu_in : u ∈ reachOmega S_ue (Classical.choose S.2) := by
      rw [(Classical.choose_spec S.2).2]
      exact mem_reachOmega_self S_ue u
    have hspec := Classical.choose_spec (hchoose_mem (eOrd.symm S))
    have hmem_T : mapFn u ∈ reachOmega S_star (Classical.choose (hchoose_mem (eOrd.symm S))) := by
      rw [hmap_nonp hu]
      exact ((compIso S).toOmegaIso ⟨u, hu_in⟩).2
    have hconst_in : Language.Ultrapower.const D c ∈
        reachOmega S_star (Classical.choose (hchoose_mem (eOrd.symm S))) := by
      rwa [← heq]
    have hy_in := reachOmega_subset_of_mem S_star hconst_in (mem_reachOmega_self S_star _)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy_in
    have hall_const : ∀ (k : ℕ) {z : Language.Ultrapower D A},
        z ∈ reachBall S_star k (Language.Ultrapower.const D c) →
        ∃ w : A, z = Language.Ultrapower.const D w := by
      intro k
      induction k with
      | zero => intro z hz; exact ⟨c, hz.symm⟩
      | succ k ih =>
        intro z hz
        rcases hz with hz' | ⟨w, hw, hwz⟩
        · exact ih hz'
        · obtain ⟨w₀, rfl⟩ := ih hw
          obtain ⟨g, rfl⟩ := Quotient.exists_rep z
          change (Language.Ultrapower.const D w₀, (g : Language.Ultrapower D A)) ∈ SymmRel S_star
            at hwz
          rcases hwz with h1 | h2
          · change (Language.Ultrapower.const D w₀, (g : Language.Ultrapower D A)) ∈ S_star at h1
            rw [const_left_mem_ultrapowerRel_iff] at h1
            obtain ⟨w₁, _, heq'⟩ :=
              eq_const_of_finite_mem_ultrapower ((isBoundedWith_boundedPart hR) w₀).2.2.1 h1
            exact ⟨w₁, heq'⟩
          · change ((g : Language.Ultrapower D A), Language.Ultrapower.const D w₀) ∈ S_star at h2
            rw [const_right_mem_ultrapowerRel_iff] at h2
            obtain ⟨w₁, _, heq'⟩ :=
              eq_const_of_finite_mem_ultrapower ((isBoundedWith_boundedPart hR) w₀).1 h2
            exact ⟨w₁, heq'⟩
    obtain ⟨w, hw⟩ := hall_const n (reachIn_symm hn)
    exact hspec.1 w hw
  have hmap_nonp_comp : ∀ {u : Ultrafilter A} (hu : ∀ a : A, u ≠ pure a),
      reachOmega S_star (mapFn u) =
        chooseComp (eOrd.symm ⟨reachOmega S_ue u, ⟨u, hu, rfl⟩⟩) := by
    intro u hu
    let S : CompUE := ⟨reachOmega S_ue u, ⟨u, hu, rfl⟩⟩
    have hu_in : u ∈ reachOmega S_ue (Classical.choose S.2) := by
      rw [(Classical.choose_spec S.2).2]
      exact mem_reachOmega_self S_ue u
    have hspec := Classical.choose_spec (hchoose_mem (eOrd.symm S))
    have hmem : mapFn u ∈ reachOmega S_star (Classical.choose (hchoose_mem (eOrd.symm S))) := by
      rw [hmap_nonp hu]
      exact ((compIso S).toOmegaIso ⟨u, hu_in⟩).2
    rw [← hspec.2.2]
    exact reachOmega_eq_of_mem S_star hmem
  have hmap_eq_of_comp_eq : ∀ {u₁ u₂ : Ultrafilter A} (hu₁ : ∀ a : A, u₁ ≠ pure a)
      (hu₂ : ∀ a : A, u₂ ≠ pure a) (hcomp : reachOmega S_ue u₁ = reachOmega S_ue u₂),
      let S : CompUE := ⟨reachOmega S_ue u₁, ⟨u₁, hu₁, rfl⟩⟩
      have hu₂_in : u₂ ∈ reachOmega S_ue (Classical.choose S.2) := by
        rw [(Classical.choose_spec S.2).2]
        change u₂ ∈ reachOmega S_ue u₁
        rw [hcomp]
        exact mem_reachOmega_self S_ue u₂
      mapFn u₂ = ((compIso S).toOmegaIso ⟨u₂, hu₂_in⟩ : Language.Ultrapower D A) := by
    intro u₁ u₂ hu₁ hu₂ hcomp
    let S₁ : CompUE := ⟨reachOmega S_ue u₁, ⟨u₁, hu₁, rfl⟩⟩
    let S₂ : CompUE := ⟨reachOmega S_ue u₂, ⟨u₂, hu₂, rfl⟩⟩
    have hSeq : S₂ = S₁ := Subtype.ext hcomp.symm
    have hgen : ∀ (X Y : CompUE) (hXY : X = Y) (hx : u₂ ∈ reachOmega S_ue (Classical.choose X.2))
        (hy : u₂ ∈ reachOmega S_ue (Classical.choose Y.2)),
        ((compIso X).toOmegaIso ⟨u₂, hx⟩ : Language.Ultrapower D A) =
          ((compIso Y).toOmegaIso ⟨u₂, hy⟩ : Language.Ultrapower D A) := by
      rintro X _ rfl _ _; rfl
    exact (hmap_nonp hu₂).trans (hgen S₂ S₁ hSeq _ _)
  have hmap_inj : Function.Injective mapFn := by
    intro u₁ u₂ heq
    by_cases hp₁ : ∃ a : A, u₁ = pure a
    · obtain ⟨a₁, rfl⟩ := hp₁
      by_cases hp₂ : ∃ a : A, u₂ = pure a
      · obtain ⟨a₂, rfl⟩ := hp₂
        rw [hmap_pure a₁, hmap_pure a₂] at heq
        exact congrArg pure (Language.Ultrapower.const_injective D heq)
      · exact False.elim (hmap_nonp_nondiag (fun a h ↦ hp₂ ⟨a, h⟩) a₁
          (heq.symm.trans (hmap_pure a₁)))
    · have hu₁ : ∀ a : A, u₁ ≠ pure a := fun a h ↦ hp₁ ⟨a, h⟩
      by_cases hp₂ : ∃ a : A, u₂ = pure a
      · obtain ⟨a₂, rfl⟩ := hp₂
        exact False.elim (hmap_nonp_nondiag hu₁ a₂ (heq.trans (hmap_pure a₂)))
      · have hu₂ : ∀ a : A, u₂ ≠ pure a := fun a h ↦ hp₂ ⟨a, h⟩
        let S₁ : CompUE := ⟨reachOmega S_ue u₁, ⟨u₁, hu₁, rfl⟩⟩
        let S₂ : CompUE := ⟨reachOmega S_ue u₂, ⟨u₂, hu₂, rfl⟩⟩
        have hcomp_eq : chooseComp (eOrd.symm S₁) = chooseComp (eOrd.symm S₂) := by
          rw [← hmap_nonp_comp hu₁, ← hmap_nonp_comp hu₂, heq]
        have hS_eq : S₁ = S₂ := eOrd.symm.injective (hchoose_inj hcomp_eq)
        have hcomp : reachOmega S_ue u₁ = reachOmega S_ue u₂ := congrArg Subtype.val hS_eq
        have hu₁_in : u₁ ∈ reachOmega S_ue (Classical.choose S₁.2) := by
          rw [(Classical.choose_spec S₁.2).2]; exact mem_reachOmega_self S_ue u₁
        have hu₂_in : u₂ ∈ reachOmega S_ue (Classical.choose S₁.2) := by
          rw [(Classical.choose_spec S₁.2).2]
          change u₂ ∈ reachOmega S_ue u₁
          rw [hcomp]
          exact mem_reachOmega_self S_ue u₂
        rw [hmap_nonp hu₁, hmap_eq_of_comp_eq hu₁ hu₂ hcomp] at heq
        exact congrArg Subtype.val ((compIso S₁).toOmegaIso.toEquiv.injective (Subtype.ext heq))
  have hmap_S : ∀ u₁ u₂ : Ultrafilter A, (mapFn u₁, mapFn u₂) ∈ S_star ↔ (u₁, u₂) ∈ S_ue := by
    intro u₁ u₂
    by_cases hp₁ : ∃ a : A, u₁ = pure a
    · obtain ⟨a₁, rfl⟩ := hp₁
      by_cases hp₂ : ∃ a : A, u₂ = pure a
      · obtain ⟨a₂, rfl⟩ := hp₂
        rw [hmap_pure a₁, hmap_pure a₂,
          const_mem_ultrapowerRel_iff, SetRel.pure_mem_ultrafilterExtension_iff]
      · have hu₂ : ∀ a : A, u₂ ≠ pure a := fun a h ↦ hp₂ ⟨a, h⟩
        rw [hmap_pure a₁]
        refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
        · exact False.elim ((notMem_ultrapowerRel_const_of_finite D
            ((isBoundedWith_boundedPart hR) a₁).1 ((isBoundedWith_boundedPart hR) a₁).2.2.1
            (hmap_nonp_nondiag hu₂)).1 hS)
        · have hsucc := SetRel.mem_ultrafilterExtension_pure_left.mp hS
          obtain ⟨c, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem
            ((isBoundedWith_boundedPart hR) a₁).2.2.1 hsucc
          exact False.elim (hu₂ c rfl)
    · have hu₁ : ∀ a : A, u₁ ≠ pure a := fun a h ↦ hp₁ ⟨a, h⟩
      by_cases hp₂ : ∃ a : A, u₂ = pure a
      · obtain ⟨a₂, rfl⟩ := hp₂
        rw [hmap_pure a₂]
        refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
        · exact False.elim ((notMem_ultrapowerRel_const_of_finite D
            ((isBoundedWith_boundedPart hR) a₂).1 ((isBoundedWith_boundedPart hR) a₂).2.2.1
            (hmap_nonp_nondiag hu₁)).2 hS)
        · have hpred := SetRel.mem_ultrafilterExtension_pure_right.mp hS
          obtain ⟨c, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem
            ((isBoundedWith_boundedPart hR) a₂).1 hpred
          exact False.elim (hu₁ c rfl)
      · have hu₂ : ∀ a : A, u₂ ≠ pure a := fun a h ↦ hp₂ ⟨a, h⟩
        by_cases hcomp : reachOmega S_ue u₁ = reachOmega S_ue u₂
        · let S : CompUE := ⟨reachOmega S_ue u₁, ⟨u₁, hu₁, rfl⟩⟩
          have hu₁_in : u₁ ∈ reachOmega S_ue (Classical.choose S.2) := by
            rw [(Classical.choose_spec S.2).2]; exact mem_reachOmega_self S_ue u₁
          have hu₂_in : u₂ ∈ reachOmega S_ue (Classical.choose S.2) := by
            rw [(Classical.choose_spec S.2).2]
            change u₂ ∈ reachOmega S_ue u₁
            rw [hcomp]; exact mem_reachOmega_self S_ue u₂
          rw [hmap_nonp hu₁, hmap_eq_of_comp_eq hu₁ hu₂ hcomp]
          exact (compIso S).map_rel_iff ⟨u₁, hu₁_in⟩ ⟨u₂, hu₂_in⟩
        · refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
          · have hcomp_star : reachOmega S_star (mapFn u₁) = reachOmega S_star (mapFn u₂) :=
              reachOmega_eq_of_mem S_star
                (Set.mem_iUnion.mpr ⟨1, reachIn_one_iff.mpr (Or.inr (Or.inr hS))⟩)
            rw [hmap_nonp_comp hu₁, hmap_nonp_comp hu₂] at hcomp_star
            have hSeq := eOrd.symm.injective (hchoose_inj hcomp_star)
            exact False.elim (hcomp (congrArg Subtype.val hSeq))
          · exact False.elim (hcomp (reachOmega_eq_of_mem S_ue
              (Set.mem_iUnion.mpr ⟨1, reachIn_one_iff.mpr (Or.inr (Or.inr hS))⟩)))
  have hmap_P_left : ∀ (t : infDegreeNodes R) (u : Ultrafilter A),
      (Language.Ultrapower.const D t.1, mapFn u) ∈ P_star ↔ (pure t.1, u) ∈ P_ue := by
    intro t u
    by_cases hp : ∃ a : A, u = pure a
    · obtain ⟨a, rfl⟩ := hp
      rw [hmap_pure a, const_mem_ultrapowerRel_iff, SetRel.pure_mem_ultrafilterExtension_iff]
    · have hu : ∀ a : A, u ≠ pure a := fun a h ↦ hp ⟨a, h⟩
      let S : CompUE := ⟨reachOmega S_ue u, ⟨u, hu, rfl⟩⟩
      have hu_in : u ∈ reachOmega S_ue (Classical.choose S.2) := by
        rw [(Classical.choose_spec S.2).2]; exact mem_reachOmega_self S_ue u
      rw [hmap_nonp hu]
      exact (compIso S).map_right_rel_iff t ⟨u, hu_in⟩
  have hmap_P_right : ∀ (u : Ultrafilter A) (t : infDegreeNodes R),
      (mapFn u, Language.Ultrapower.const D t.1) ∈ P_star ↔ (u, pure t.1) ∈ P_ue := by
    intro u t
    by_cases hp : ∃ a : A, u = pure a
    · obtain ⟨a, rfl⟩ := hp
      rw [hmap_pure a, const_mem_ultrapowerRel_iff, SetRel.pure_mem_ultrafilterExtension_iff]
    · have hu : ∀ a : A, u ≠ pure a := fun a h ↦ hp ⟨a, h⟩
      let S : CompUE := ⟨reachOmega S_ue u, ⟨u, hu, rfl⟩⟩
      have hu_in : u ∈ reachOmega S_ue (Classical.choose S.2) := by
        rw [(Classical.choose_spec S.2).2]; exact mem_reachOmega_self S_ue u
      rw [hmap_nonp hu]
      exact (compIso S).map_left_rel_iff ⟨u, hu_in⟩ t
  have hmap_P : ∀ u₁ u₂ : Ultrafilter A, (mapFn u₁, mapFn u₂) ∈ P_star ↔ (u₁, u₂) ∈ P_ue := by
    intro u₁ u₂
    refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
    · rcases structSharp_P_endpoints D (mapFn u₁) (mapFn u₂) hP with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hu₁ : u₁ = pure t.1 := hmap_inj (ht.trans (hmap_pure t.1).symm)
        subst hu₁; rw [hmap_pure t.1] at hP; exact (hmap_P_left t u₂).mp hP
      · have hu₂ : u₂ = pure t.1 := hmap_inj (ht.trans (hmap_pure t.1).symm)
        subst hu₂; rw [hmap_pure t.1] at hP; exact (hmap_P_right u₁ t).mp hP
    · rcases structFlat_P_endpoints u₁ u₂ hP with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [hmap_pure t.1]; exact (hmap_P_left t u₂).mpr hP
      · rw [hmap_pure t.1]; exact (hmap_P_right u₁ t).mpr hP
  let _ : (decomposedLang (infDegreeNodes R)).Structure (Ultrafilter A) := structFlat R
  let _ : (decomposedLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) :=
    structSharp R D
  let f : @Language.Embedding (decomposedLang (infDegreeNodes R))
      (Ultrafilter A) (Language.Ultrapower D A) (structFlat R) (structSharp R D) :=
    { toFun := mapFn
      inj' := hmap_inj
      map_fun' := fun {n} fn x ↦ by
        cases n with
        | zero => exact hmap_pure fn.1
        | succ _ => exact PEmpty.elim fn
      map_rel' := fun {n} r x ↦ by
        cases n with
        | zero => exact PEmpty.elim r
        | succ m =>
          cases m with
          | zero => exact PEmpty.elim r
          | succ l =>
            cases l with
            | zero =>
              cases r with
              | S_rel => exact hmap_S (x 0) (x 1)
              | P_rel => exact hmap_P (x 0) (x 1)
            | succ _ => exact PEmpty.elim r }
  let rerootIso : ∀ {w₁ : Ultrafilter A} {w₂ : Language.Ultrapower D A}
      (η : PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star w₁ w₂)
      (u : reachOmega S_ue w₁),
      PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u.1
        (η.toOmegaIso u : Language.Ultrapower D A) := by
    intro w₁ w₂ η u
    have heq₁ : reachOmega S_ue u.1 = reachOmega S_ue w₁ := reachOmega_eq_of_mem S_ue u.2
    have heq₂ :
        reachOmega S_star (η.toOmegaIso u : Language.Ultrapower D A) = reachOmega S_star w₂ :=
      reachOmega_eq_of_mem S_star (η.toOmegaIso u).2
    let toF (x : reachOmega S_ue u.1) : reachOmega S_ue w₁ :=
      ⟨x.1, Eq.mp (congrArg (x.1 ∈ ·) heq₁) x.2⟩
    let invF (y : reachOmega S_star (η.toOmegaIso u : Language.Ultrapower D A)) :
        reachOmega S_star w₂ :=
      ⟨y.1, Eq.mp (congrArg (y.1 ∈ ·) heq₂) y.2⟩
    exact
    { toOmegaIso :=
      { toEquiv :=
        { toFun := fun x ↦ ⟨(η.toOmegaIso (toF x) : Language.Ultrapower D A),
            Eq.mp (congrArg ((η.toOmegaIso (toF x) : Language.Ultrapower D A) ∈ ·) heq₂.symm)
              (η.toOmegaIso (toF x)).2⟩
          invFun := fun y ↦ ⟨(η.toOmegaIso.symm (invF y) : Ultrafilter A),
            Eq.mp (congrArg ((η.toOmegaIso.symm (invF y) : Ultrafilter A) ∈ ·) heq₁.symm)
              (η.toOmegaIso.symm (invF y)).2⟩
          left_inv := fun x ↦ Subtype.ext (by
            change (η.toOmegaIso.symm.toEquiv (η.toOmegaIso.toEquiv (toF x))).1 = x.1
            exact congrArg Subtype.val (η.toOmegaIso.toEquiv.symm_apply_apply (toF x)))
          right_inv := fun y ↦ Subtype.ext (by
            change (η.toOmegaIso.toEquiv (η.toOmegaIso.symm.toEquiv (invF y))).1 = y.1
            exact congrArg Subtype.val (η.toOmegaIso.toEquiv.apply_symm_apply (invF y))) }
        map_root := Subtype.ext rfl
        map_rel_iff' := fun x₁ x₂ ↦ η.map_rel_iff (toF x₁) (toF x₂) }
      map_left_rel_iff' := fun x t ↦ η.map_left_rel_iff (toF x) t
      map_right_rel_iff' := fun t x ↦ η.map_right_rel_iff t (toF x) }
  have hf_iso_all : ∀ u : Ultrafilter A,
      ∃ η : PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u (f u),
        ∀ (w : Ultrafilter A) (hw : w ∈ reachOmega S_ue u),
          (η.toOmegaIso ⟨w, hw⟩ : Language.Ultrapower D A) = f w := by
    intro u
    by_cases hp : ∃ a : A, u = pure a
    · obtain ⟨a, rfl⟩ := hp
      have hfu : f (pure a) = Language.Ultrapower.const D a := hmap_pure a
      let η : PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star (pure a) (f (pure a)) :=
        Eq.mp (congrArg (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star (pure a))
          hfu.symm) (purePointedPOmegaIsoConst hR D a)
      refine ⟨η, fun w hw ↦ ?_⟩
      have htr : ∀ (y : Language.Ultrapower D A) (hy : Language.Ultrapower.const D a = y),
          ((Eq.mp (congrArg (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star (pure a)) hy)
            (purePointedPOmegaIsoConst hR D a)).toOmegaIso ⟨w, hw⟩ : Language.Ultrapower D A) =
          ((purePointedPOmegaIsoConst hR D a).toOmegaIso ⟨w, hw⟩ : Language.Ultrapower D A) := by
        rintro _ rfl; rfl
      dsimp only [η]
      rw [htr (f (pure a)) hfu.symm]
      obtain ⟨b, hb_eq, hb_val⟩ := purePointedPOmegaIsoConst_apply hR D a ⟨w, hw⟩
      dsimp only at hb_eq
      rw [hb_val, hb_eq]
      exact (hmap_pure b).symm
    · have hu : ∀ a : A, u ≠ pure a := fun a h ↦ hp ⟨a, h⟩
      let S : CompUE := ⟨reachOmega S_ue u, ⟨u, hu, rfl⟩⟩
      have hu_in : u ∈ reachOmega S_ue (Classical.choose S.2) := by
        rw [(Classical.choose_spec S.2).2]; exact mem_reachOmega_self S_ue u
      have hfu_eq : f u = ((compIso S).toOmegaIso ⟨u, hu_in⟩ : Language.Ultrapower D A) :=
        hmap_nonp hu
      let η : PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u (f u) :=
        Eq.mp (congrArg (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u) hfu_eq.symm)
          (rerootIso (compIso S) ⟨u, hu_in⟩)
      refine ⟨η, fun w hw ↦ ?_⟩
      have htr : ∀ (y : Language.Ultrapower D A)
          (hy : ((compIso S).toOmegaIso ⟨u, hu_in⟩ : Language.Ultrapower D A) = y),
          ((Eq.mp (congrArg (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u) hy)
            (rerootIso (compIso S) ⟨u, hu_in⟩)).toOmegaIso ⟨w, hw⟩ : Language.Ultrapower D A) =
          ((rerootIso (compIso S) ⟨u, hu_in⟩).toOmegaIso ⟨w, hw⟩ : Language.Ultrapower D A) := by
        rintro _ rfl; rfl
      dsimp only [η]
      rw [htr (f u) hfu_eq.symm]
      have hw_nonp : ∀ c : A, w ≠ pure c := by
        intro c hwc
        have hcomp_eq : reachOmega S_ue u = reachOmega S_ue (pure c) :=
          hwc ▸ (reachOmega_eq_of_mem S_ue hw).symm
        obtain ⟨b, hb_eq, _⟩ := purePointedPOmegaIsoConst_apply hR D c
          ⟨u, Eq.mp (congrArg (u ∈ ·) hcomp_eq) (mem_reachOmega_self S_ue u)⟩
        exact hu b hb_eq
      have hcomp_uw : reachOmega S_ue u = reachOmega S_ue w := (reachOmega_eq_of_mem S_ue hw).symm
      exact (hmap_eq_of_comp_eq hu hw_nonp hcomp_uw).symm
  let f_elem := isElementaryEmbedding_of_exists_equiv f fun m a b ↦ by
    by_cases hb_in : b ∈ Set.range f
    · exact ⟨Language.Equiv.refl _ _, fun _ ↦ rfl, hb_in⟩
    · have hb_nondiag : ∀ c : A, b ≠ Language.Ultrapower.const D c := by
        intro c heq
        exact hb_in ⟨pure c, (hmap_pure c).trans heq.symm⟩
      have hb_ned : ∀ t : infDegreeNodes R, b ≠ d_star t := fun t ↦ hb_nondiag t.1
      have hcount := lemma_26_ii hR D b hb_nondiag
      rw [Cardinal.lift_id] at hcount
      let Avoid : Set (Set (Language.Ultrapower D A)) :=
        Set.range fun i : Fin m ↦ reachOmega S_star (f (a i))
      have hAvoid_lt : #Avoid < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
        lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _)
          (le_of_lt (lt_trans (Cardinal.cantor ℵ₀) (Cardinal.cantor ((2 : Cardinal.{u}) ^ ℵ₀))))
      let Good := {S : Set (Ultrafilter A) |
        ∃ u : Ultrafilter A, (∀ c : A, u ≠ pure c) ∧
          Nonempty (PointedPOmegaIso
            (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
            (fun t : infDegreeNodes R ↦ pure t.1)
            S_star P_star d_star u b) ∧
          reachOmega (boundedPart R).ultrafilterExtension u = S}
      have hex_good : ∃ S : Good, reachOmega S_star (f (Classical.choose S.2)) ∉ Avoid := by
        by_contra hall
        push Not at hall
        let mapG : Good → Avoid := fun S ↦ ⟨reachOmega S_star (f (Classical.choose S.2)), hall S⟩
        have hmapG_inj : Function.Injective mapG := by
          intro S₁ S₂ h
          have hcomp : reachOmega S_star (f (Classical.choose S₁.2)) =
              reachOmega S_star (f (Classical.choose S₂.2)) := congrArg Subtype.val h
          change reachOmega S_star (mapFn (Classical.choose S₁.2)) =
            reachOmega S_star (mapFn (Classical.choose S₂.2)) at hcomp
          rw [hmap_nonp_comp (Classical.choose_spec S₁.2).1,
            hmap_nonp_comp (Classical.choose_spec S₂.2).1] at hcomp
          have hSeq := eOrd.symm.injective (hchoose_inj hcomp)
          exact Subtype.ext (by
            rw [← (Classical.choose_spec S₁.2).2.2, ← (Classical.choose_spec S₂.2).2.2]
            exact congrArg Subtype.val hSeq)
        exact not_lt_of_ge (hcount.trans (Cardinal.mk_le_of_injective hmapG_inj)) hAvoid_lt
      obtain ⟨S₀, hS₀_avoid⟩ := hex_good
      let u₀ := Classical.choose S₀.2
      obtain ⟨hu₀_nonp, ⟨η_ub⟩, _⟩ := Classical.choose_spec S₀.2
      obtain ⟨η_fu, hη_fu_app⟩ := hf_iso_all u₀
      have hfu_nondiag : ∀ c : A, f u₀ ≠ Language.Ultrapower.const D c := by
        intro c heq
        exact hu₀_nonp c (f.injective (heq.trans (hmap_pure c).symm))
      have hne_comp : reachOmega S_star b ≠ reachOmega S_star (f u₀) := by
        intro heq
        have hb_mem : b ∈ reachOmega S_star (f u₀) := by
          rw [← heq]; exact mem_reachOmega_self S_star b
        obtain ⟨u', hu'⟩ := η_fu.toOmegaIso.toEquiv.surjective ⟨b, hb_mem⟩
        exact hb_in ⟨u'.1, (hη_fu_app u'.1 u'.2).symm.trans (congrArg Subtype.val hu')⟩
      let σ := swapOmegaComponentEquiv (structSharp_hd_iso R D) (structSharp_P_endpoints D)
        hb_ned (fun t ↦ hfu_nondiag t.1) hne_comp (η_ub.symm.trans η_fu)
      refine ⟨σ, fun i ↦ ?_, ⟨u₀, ?_⟩⟩
      · have hdisj_b : Disjoint (reachOmega S_star b) (reachOmega S_star (f (a i))) :=
          reachOmega_disjoint_of_ne fun heq ↦ by
            have hb_mem : b ∈ reachOmega S_star (f (a i)) := by
              rw [← heq]; exact mem_reachOmega_self S_star b
            obtain ⟨η_ai, hη_ai_app⟩ := hf_iso_all (a i)
            obtain ⟨u', hu'⟩ := η_ai.toOmegaIso.toEquiv.surjective ⟨b, hb_mem⟩
            exact hb_in ⟨u'.1, (hη_ai_app u'.1 u'.2).symm.trans (congrArg Subtype.val hu')⟩
        have hnot_b : f (a i) ∉ reachOmega S_star b :=
          Set.disjoint_right.mp hdisj_b (mem_reachOmega_self S_star _)
        have hdisj_u₀ : Disjoint (reachOmega S_star (f u₀)) (reachOmega S_star (f (a i))) :=
          reachOmega_disjoint_of_ne fun heq ↦ hS₀_avoid ⟨i, heq.symm⟩
        have hnot_u₀ : f (a i) ∉ reachOmega S_star (f u₀) :=
          Set.disjoint_right.mp hdisj_u₀ (mem_reachOmega_self S_star _)
        change (if h1 : f (a i) ∈ reachOmega S_star b then _ else
          if h2 : f (a i) ∈ reachOmega S_star (f u₀) then _ else f (a i)) = f (a i)
        rw [dite_eq_right hnot_b, dite_eq_right hnot_u₀]
      · have hb_self : b ∈ reachOmega S_star b := mem_reachOmega_self S_star b
        change f u₀ = (if h1 : b ∈ reachOmega S_star b then
          (((η_ub.symm.trans η_fu).toOmegaIso ⟨b, h1⟩ : Language.Ultrapower D A)) else _)
        rw [dite_eq_left hb_self]
        exact (congrArg Subtype.val (η_ub.symm.trans η_fu).apply_root).symm
  exact ⟨f_elem, hmap_pure, fun u ↦ ⟨(hf_iso_all u).choose⟩⟩

/-- Theorem 2.7 (`thm:almost_bounded`): if $\mathcal{A} = \langle A, R \rangle$ is almost
bounded and $\mathcal{A}^*$ is a $2^{|A|}$-regular ultrapower, then
$\mathcal{A} \preceq \mathcal{A}^{\mathrm{ue}} \preceq \mathcal{A}^*$, i.e., both the canonical
map $a \mapsto \pi_a$ from $\mathcal{A}$ to $\mathcal{A}^{\mathrm{ue}}$ and a map
$\mathcal{A}^{\mathrm{ue}} \to \mathcal{A}^*$ extending $\pi_a \mapsto [c_a]_{\mathcal{D}}$ are
elementary embeddings. -/
theorem thm_almost_bounded {A I : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    {D : Ultrafilter I} (hD : IsRegularUltrafilter D ((2 : Cardinal.{u}) ^ #A)) :
    (∃ f : @Language.ElementaryEmbedding Language.graph A (Ultrafilter A)
        R.toGraphStructure R.ultrafilterExtension.toGraphStructure,
      ∀ a : A, f a = pure a) ∧
    (∃ g : @Language.ElementaryEmbedding Language.graph (Ultrafilter A) (Language.Ultrapower D A)
        R.ultrafilterExtension.toGraphStructure (ultrapowerRel R D).toGraphStructure,
      ∀ a : A, g (pure a) = Language.Ultrapower.const D a) := by
  classical
  let _ : Language.graph.Structure A := R.toGraphStructure
  let _ : Language.graph.Structure (Ultrafilter A) := R.ultrafilterExtension.toGraphStructure
  let _ : Language.graph.Structure (Language.Ultrapower D A) :=
    (ultrapowerRel R D).toGraphStructure
  by_cases hfin : Finite A
  · let _ : Fintype A := Fintype.ofFinite A
    have hpure_surj : Function.Surjective (pure : A → Ultrafilter A) := by
      intro u
      obtain ⟨a, _, heq⟩ :=
        @Ultrafilter.eq_pure_of_finite_mem A u Set.univ Set.finite_univ Filter.univ_mem
      exact ⟨a, heq.symm⟩
    let eq_ue : A ≃[Language.graph] Ultrafilter A :=
      { toFun := pure
        invFun := fun u ↦ Classical.choose (hpure_surj u)
        left_inv := fun a ↦
          Ultrafilter.pure_injective (Classical.choose_spec (hpure_surj (pure a)))
        right_inv := fun u ↦ Classical.choose_spec (hpure_surj u)
        map_fun' := fun {n} fn _ ↦ isEmptyElim fn
        map_rel' := fun {n} r x ↦ by
          match n, r with
          | 2, .adj => exact SetRel.pure_mem_ultrafilterExtension_iff }
    have hconst_surj : Function.Surjective
        (Language.Ultrapower.const D : A → Language.Ultrapower D A) := by
      intro x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep x
      have huniv : (⋃ a : A, {i : I | b i = a}) ∈ D := by
        have heq_u : (⋃ a : A, {i : I | b i = a}) = Set.univ := by
          ext i; simp
        rw [heq_u]; exact Filter.univ_mem
      have hex_a : ∃ a : A, {i : I | b i = a} ∈ D := by
        by_contra hall
        push Not at hall
        have hcomp : (⋂ a : A, {i : I | b i ≠ a}) ∈ D :=
          Filter.iInter_mem.2 fun a ↦ by
            simpa [Set.compl_ofPred] using Ultrafilter.compl_mem_iff_notMem.mpr (hall a)
        obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem huniv hcomp)
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hi1
        exact (Set.mem_iInter.1 hi2 a) ha
      obtain ⟨a, ha⟩ := hex_a
      exact ⟨a, Quotient.sound' (Filter.mem_of_superset ha fun i hi ↦ hi.symm)⟩
    let eq_star : A ≃[Language.graph] Language.Ultrapower D A :=
      { toFun := Language.Ultrapower.const D
        invFun := fun x ↦ Classical.choose (hconst_surj x)
        left_inv := fun a ↦ Language.Ultrapower.const_injective D
          (Classical.choose_spec (hconst_surj (Language.Ultrapower.const D a)))
        right_inv := fun x ↦ Classical.choose_spec (hconst_surj x)
        map_fun' := fun {n} fn _ ↦ isEmptyElim fn
        map_rel' := fun {n} r x ↦ by
          match n, r with
          | 2, .adj => exact const_mem_ultrapowerRel_iff R D (x 0) (x 1) }
    let eq_ue_star : Ultrafilter A ≃[Language.graph] Language.Ultrapower D A :=
      { toEquiv := eq_ue.symm.toEquiv.trans eq_star.toEquiv
        map_fun' := fun {n} fn _ ↦ isEmptyElim fn
        map_rel' := fun {n} r x ↦ by
          have h1 := eq_star.map_rel r (fun i ↦ eq_ue.symm (x i))
          have h2 := eq_ue.symm.map_rel r x
          exact h1.trans h2 }
    refine ⟨⟨eq_ue.toElementaryEmbedding, fun _ ↦ rfl⟩,
      ⟨eq_ue_star.toElementaryEmbedding, fun a ↦ ?_⟩⟩
    change eq_star (eq_ue.symm (eq_ue a)) = Language.Ultrapower.const D a
    rw [eq_ue.symm_apply_apply]
    rfl
  · have _ : Infinite A := not_finite_iff_infinite.mp hfin
    obtain ⟨f, hf_pure, _⟩ := exists_flatToSharpElementary hR hD
    let g_graph := prop_transfer R D f
    have hgraph_str_eq : (ultrapowerRel R D).toGraphStructure =
        (Ultraproduct.structure :
          Language.graph.Structure ((D : Filter I).Product (fun _ ↦ A))) := by
      ext n fn x
      · exact isEmptyElim fn
      · match n, fn with
        | 2, .adj =>
          obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep (x 0)
          obtain ⟨a₁, ha₁⟩ := Quotient.exists_rep (x 1)
          have hvec : x = fun j : Fin 2 ↦
              ((![a₀, a₁] j : I → A) : Language.Ultrapower D A) := by
            ext j
            fin_cases j
            · exact ha₀.symm
            · exact ha₁.symm
          rw [hvec]
          change ((a₀ : Language.Ultrapower D A), (a₁ : Language.Ultrapower D A)) ∈
              ultrapowerRel R D ↔
            {i : I | (a₀ i, a₁ i) ∈ R} ∈ (D : Filter I)
          exact mem_ultrapowerRel_iff R D a₀ a₁
    let hdiag_elem : @Language.ElementaryEmbedding Language.graph A (Language.Ultrapower D A)
        R.toGraphStructure (ultrapowerRel R D).toGraphStructure :=
      Eq.mp (congrArg (@Language.ElementaryEmbedding Language.graph A (Language.Ultrapower D A)
          R.toGraphStructure) hgraph_str_eq.symm)
        (Language.Ultrapower.elementaryEmbedding Language.graph A D)
    have hdiag_apply : ∀ a : A, hdiag_elem a = Language.Ultrapower.const D a := by
      intro a
      have hgen : ∀ (s : Language.graph.Structure ((D : Filter I).Product (fun _ ↦ A)))
          (hs : Ultraproduct.structure = s),
          (Eq.mp (congrArg (@Language.ElementaryEmbedding Language.graph A
              (Language.Ultrapower D A) R.toGraphStructure) hs)
            (Language.Ultrapower.elementaryEmbedding Language.graph A D)) a =
            Language.Ultrapower.const D a := by
        intro s hs; cases hs; rfl
      exact hgen _ hgraph_str_eq.symm
    let f_pure_elem := isElementaryEmbedding_of_comp pure g_graph hdiag_elem fun a ↦
      (hf_pure a).trans (hdiag_apply a).symm
    exact ⟨⟨f_pure_elem, fun _ ↦ rfl⟩, ⟨g_graph, hf_pure⟩⟩

end Theorem27

end Papers.arxiv_2502_09451
