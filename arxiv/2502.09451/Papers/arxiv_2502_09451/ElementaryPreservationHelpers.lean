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

public import Papers.arxiv_2502_09451.ElementaryExtensions
public import Papers.arxiv_2502_09451.DecomposedTranslation

import Mathlib.Tactic.FinCases

/-!
# Helper Lemmas for Preservation of Elementary Extensions Under Ultrafilter Extensions

Supporting lemmas for Section 2.4 (Theorem 2.10) of Zalán Molnár,
*"Notes on ultrafilter extensions of almost bounded structures"* (`arXiv:2502.09451`):
- `ultrafilter_map_injective`, `ultrafilter_image_mem_map`, `ultrafilter_map_eq_pure_iff`:
  injectivity and pure-point behavior of `Ultrafilter.map`.
- `map_reachBall_eq`: preservation of $(S, k)$-balls under `Ultrafilter.map e` for an elementary
  embedding $\mathcal{A}_0 \preceq \mathcal{A}_1$ between almost bounded structures.
- `exists_nonprincipal_pointedPOmegaIso_of_const_image`: if an ultrafilter
  $v \notin \mathrm{ran}(e^{\mathrm{ue}})$ has pointed $\omega$-neighborhood isomorphic to a
  constant ultrapower element $e(c_0)^*$, then some nonprincipal ultrafilter
  $u \in \mathrm{Uf}(A_0)$ has pointed $\omega$-neighborhood isomorphic to $c_0^*$.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open Cardinal Filter FirstOrder FirstOrder.Language

section ElementaryPreservationHelpers

lemma ultrafilter_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Ultrafilter.map f) := by
  intro u₁ u₂ h
  ext s
  have hmem := congrArg (f '' s ∈ ·) h
  exact iff_of_eq (by simpa only [Ultrafilter.mem_map, hf.preimage_image] using hmem)

lemma ultrafilter_image_mem_map {α β : Type*} (f : α → β) {u : Ultrafilter α} {s : Set α}
    (hs : s ∈ u) : f '' s ∈ Ultrafilter.map f u :=
  (Ultrafilter.mem_map).mpr (Filter.mem_of_superset hs (Set.subset_preimage_image f s))

lemma ultrafilter_map_eq_pure_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {u : Ultrafilter α} {b : β} :
    Ultrafilter.map f u = pure b ↔ ∃ a : α, u = pure a ∧ f a = b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmem : f ⁻¹' {b} ∈ u := (Ultrafilter.mem_map).mp (h ▸ Ultrafilter.mem_pure.mpr rfl)
    obtain ⟨a, ha⟩ := Ultrafilter.nonempty_of_mem hmem
    have hsub : f ⁻¹' {b} = {a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha ⊢
      exact ⟨fun hx ↦ hf (hx.trans ha.symm), fun hx ↦ hx ▸ ha⟩
    rw [hsub] at hmem
    exact ⟨a,
      Ultrafilter.coe_injective (Ultrafilter.unique (pure a) (Filter.le_pure_iff.mpr hmem)), ha⟩
  · rintro ⟨a, rfl, rfl⟩
    exact Ultrafilter.map_pure f a

/-- Preservation of $(S, k)$-balls under `Ultrafilter.map e` for an elementary embedding `e`. -/
lemma map_reachBall_eq {A₀ : Type u} {A₁ : Type v}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    [Finite (infDegreeNodes R₀)] [Finite (infDegreeNodes R₁)]
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure)
    (k : ℕ) (u : Ultrafilter A₀) :
    (Ultrafilter.map e) '' (reachBall (boundedPart R₀).ultrafilterExtension k u) =
      reachBall (boundedPart R₁).ultrafilterExtension k (Ultrafilter.map e u) := by
  classical
  let _ : Language.graph.Structure A₀ := R₀.toGraphStructure
  let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
  let eInf := infDegreeNodesEquivOfElementary hR₀ hR₁ e
  let e_circ := circElementaryEmbedding hR₀ hR₁ e
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₁ :=
    reindexDecomposedStructure eInf (structCirc R₁)
  let S₀ := boundedPart R₀
  let P₀ := infEdges R₀
  let S₁ := boundedPart R₁
  let P₁ := infEdges R₁
  let S₀_ue := S₀.ultrafilterExtension
  let S₁_ue := S₁.ultrafilterExtension
  have he_S : ∀ x y : A₀, (e x, e y) ∈ S₁ ↔ (x, y) ∈ S₀ := fun x y ↦
    e_circ.map_rel (decomposedSRel (infDegreeNodes R₀)) ![x, y]
  have himg_sub : (Ultrafilter.map e) '' (reachBall S₀_ue k u) ⊆
      reachBall S₁_ue k (Ultrafilter.map e u) := by
    have hstep : ∀ (n : ℕ) (w : Ultrafilter A₀),
        ReachIn S₀_ue n u w → ReachIn S₁_ue n (Ultrafilter.map e u) (Ultrafilter.map e w) := by
      intro n
      induction n with
      | zero => intro w hw; exact congrArg (Ultrafilter.map e) hw
      | succ r ih =>
        intro w hw
        rcases hw with hr | ⟨z, hz, hzw⟩
        · exact Or.inl (ih w hr)
        · refine Or.inr ⟨Ultrafilter.map e z, ih z hz, ?_⟩
          rcases hzw with h1 | h2
          · exact Or.inl ((SetRel.map_mem_ultrafilterExtension_iff e.injective he_S _ _).mpr h1)
          · exact Or.inr ((SetRel.map_mem_ultrafilterExtension_iff e.injective he_S _ _).mpr h2)
    rintro _ ⟨w, hw, rfl⟩
    exact hstep k w hw
  have hB₀_fin : (reachBall S₀_ue k u).Finite :=
    (isBoundedWith_boundedPart hR₀).ultrafilterExtension.finite_reachBall k u
  have hB₁_fin : (reachBall S₁_ue k (Ultrafilter.map e u)).Finite :=
    (isBoundedWith_boundedPart hR₁).ultrafilterExtension.finite_reachBall k _
  have hcard_eq : (reachBall S₀_ue k u).ncard =
      (reachBall S₁_ue k (Ultrafilter.map e u)).ncard := by
    obtain ⟨D₀, hD₀_dist⟩ := exists_distinguishing_sets_of_finite hB₀_fin
    obtain ⟨D₁, hD₁_dist⟩ := exists_distinguishing_sets_of_finite hB₁_fin
    have hmem₀ := lemma_local_los_almost_bounded hR₀ u k D₀ hD₀_dist
    have hmem₁ := lemma_local_los_almost_bounded hR₁ (Ultrafilter.map e u) k D₁ hD₁_dist
    obtain ⟨w₁, hw₁_img, hw₁_ball⟩ := Ultrafilter.nonempty_of_mem
      (Filter.inter_mem (ultrafilter_image_mem_map e hmem₀) hmem₁)
    obtain ⟨w₀, ⟨η₀⟩, rfl⟩ := hw₁_img
    obtain ⟨η₁⟩ := hw₁_ball
    have hc₀ : (reachBall S₀ k w₀).ncard = (reachBall S₀_ue k u).ncard := by
      simpa using (Set.ncard_congr
        (fun x (hx : x ∈ reachBall S₀_ue k u) ↦ (η₀.toBallIso.toEquiv ⟨x, hx⟩).1)
        (fun x hx ↦ (η₀.toBallIso.toEquiv ⟨x, hx⟩).2)
        (fun x y hx hy h ↦
          congrArg Subtype.val (η₀.toBallIso.toEquiv.injective (Subtype.ext h)))
        (fun y hy ↦ ⟨(η₀.toBallIso.toEquiv.symm ⟨y, hy⟩).1,
          (η₀.toBallIso.toEquiv.symm ⟨y, hy⟩).2,
          congrArg Subtype.val (η₀.toBallIso.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩)).symm
    have hc₁ : (reachBall S₁ k (e w₀)).ncard =
        (reachBall S₁_ue k (Ultrafilter.map e u)).ncard := by
      simpa using (Set.ncard_congr
        (fun x (hx : x ∈ reachBall S₁_ue k (Ultrafilter.map e u)) ↦
          (η₁.toBallIso.toEquiv ⟨x, hx⟩).1)
        (fun x hx ↦ (η₁.toBallIso.toEquiv ⟨x, hx⟩).2)
        (fun x y hx hy h ↦
          congrArg Subtype.val (η₁.toBallIso.toEquiv.injective (Subtype.ext h)))
        (fun y hy ↦ ⟨(η₁.toBallIso.toEquiv.symm ⟨y, hy⟩).1,
          (η₁.toBallIso.toEquiv.symm ⟨y, hy⟩).2,
          congrArg Subtype.val (η₁.toBallIso.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩)).symm
    have hd₀_iso : ∀ (t : infDegreeNodes R₀) (y : A₀),
        (t.1, y) ∉ S₀ ∧ (y, t.1) ∉ S₀ := fun t y ↦
      ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩
    have hd₁_iso : ∀ (t : infDegreeNodes R₀) (y : A₁),
        ((eInf t).1, y) ∉ S₁ ∧ (y, (eInf t).1) ∉ S₁ := fun t y ↦
      ⟨fun h ↦ h.2 ⟨h.1, Or.inl (eInf t).2⟩, fun h ↦ h.2 ⟨h.1, Or.inr (eInf t).2⟩⟩
    have hce : (reachBall S₁ k (e w₀)).ncard = (reachBall S₀ k w₀).ncard := by
      by_cases hw₀_inf : ∃ t : infDegreeNodes R₀, w₀ = t.1
      · obtain ⟨t, rfl⟩ := hw₀_inf
        have hb₀ : reachBall S₀ k t.1 = {t.1} := by
          have hstep₀ : ∀ (n : ℕ) (z : A₀), ReachIn S₀ n t.1 z → z = t.1 := by
            intro n
            induction n with
            | zero => intro z hz; exact hz.symm
            | succ r ih =>
              intro z hz
              rcases hz with hr | ⟨w, hw, hzw⟩
              · exact ih z hr
              · obtain rfl := ih w hw
                rcases hzw with h1 | h2
                · exact absurd h1 (hd₀_iso t _).1
                · exact absurd h2 (hd₀_iso t _).2
          ext z; exact ⟨fun hz ↦ hstep₀ k z hz, fun hz ↦ hz ▸ mem_reachBall_self S₀ k _⟩
        have hb₁ : reachBall S₁ k (e t.1) = {e t.1} := by
          have het : e t.1 = (eInf t).1 := rfl
          rw [het]
          have hstep₁ : ∀ (n : ℕ) (z : A₁), ReachIn S₁ n (eInf t).1 z → z = (eInf t).1 := by
            intro n
            induction n with
            | zero => intro z hz; exact hz.symm
            | succ r ih =>
              intro z hz
              rcases hz with hr | ⟨w, hw, hzw⟩
              · exact ih z hr
              · obtain rfl := ih w hw
                rcases hzw with h1 | h2
                · exact absurd h1 (hd₁_iso t _).1
                · exact absurd h2 (hd₁_iso t _).2
          ext z; exact ⟨fun hz ↦ hstep₁ k z hz, fun hz ↦ hz ▸ mem_reachBall_self S₁ k _⟩
        rw [hb₀, hb₁, Set.ncard_singleton, Set.ncard_singleton]
      · push Not at hw₀_inf
        have hfin_ball₀ : (reachBall S₀ k w₀).Finite :=
          (isBoundedWith_boundedPart hR₀).finite_reachBall k w₀
        have hew₀_ne : ∀ t : infDegreeNodes R₀, e w₀ ≠ (eInf t).1 := fun t heq' ↦
          hw₀_inf t (e.injective heq')
        have hreal₀ : @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₀
            (structCirc R₀) (Fin 1)
            (generalBallFormula S₀ P₀ Subtype.val w₀ k hfin_ball₀) ![w₀] :=
          (realize_generalBallFormula_iff S₀ P₀ Subtype.val w₀ k hfin_ball₀
            S₀ P₀ Subtype.val hd₀_iso w₀ hw₀_inf).mpr
            ⟨PointedPBallIso.refl S₀ P₀ Subtype.val k w₀⟩
        have hreal₁ : @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₁
            (mkDecomposedStructure S₁ P₁ fun t : infDegreeNodes R₀ ↦ (eInf t).1) (Fin 1)
            (generalBallFormula S₀ P₀ Subtype.val w₀ k hfin_ball₀) ![e w₀] := by
          have hvec : (e_circ ∘ (![w₀] : Fin 1 → A₀)) = ![e w₀] := by ext j; fin_cases j; rfl
          have hm := (e_circ.map_formula
            (generalBallFormula S₀ P₀ Subtype.val w₀ k hfin_ball₀) ![w₀]).mpr hreal₀
          rwa [hvec] at hm
        obtain ⟨η_ball⟩ := (realize_generalBallFormula_iff S₀ P₀ Subtype.val w₀ k hfin_ball₀
          S₁ P₁ (fun t : infDegreeNodes R₀ ↦ (eInf t).1) hd₁_iso (e w₀) hew₀_ne).mp hreal₁
        simpa using (Set.ncard_congr
          (fun x (hx : x ∈ reachBall S₀ k w₀) ↦ (η_ball.toBallIso.toEquiv ⟨x, hx⟩).1)
          (fun x hx ↦ (η_ball.toBallIso.toEquiv ⟨x, hx⟩).2)
          (fun x y hx hy h ↦
            congrArg Subtype.val (η_ball.toBallIso.toEquiv.injective (Subtype.ext h)))
          (fun y hy ↦ ⟨(η_ball.toBallIso.toEquiv.symm ⟨y, hy⟩).1,
            (η_ball.toBallIso.toEquiv.symm ⟨y, hy⟩).2,
            congrArg Subtype.val (η_ball.toBallIso.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩)).symm
    omega
  exact Set.eq_of_subset_of_ncard_le himg_sub
    (by rw [Set.ncard_image_of_injective _ (ultrafilter_map_injective e.injective), hcard_eq])
    hB₁_fin

/-- Pointed $P$-isomorphism between the $(S^{\mathrm{ue}}, \omega)$-component of `pure a` and the
$(S, \omega)$-component of `a` for an almost bounded relation `R`. -/
noncomputable def purePointedPOmegaIsoOrig {A : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (a : A) :
    PointedPOmegaIso
      (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
      (fun t : infDegreeNodes R ↦ pure t.1)
      (boundedPart R) (infEdges R) Subtype.val (pure a) a := by
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let S_ue := S_orig.ultrafilterExtension
  let P_ue := P_orig.ultrafilterExtension
  have hpure_mem : ∀ {x : Ultrafilter A}, x ∈ reachOmega S_ue (pure a) →
      ∃ b : A, x = pure b ∧ b ∈ reachOmega S_orig a :=
    pure_reachOmega_unpack (isBoundedWith_boundedPart hR)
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
  let toFun : reachOmega S_ue (pure a) → reachOmega S_orig a := fun x ↦
    ⟨Classical.choose (hpure_mem x.2), (Classical.choose_spec (hpure_mem x.2)).2⟩
  have htoFun_pure : ∀ {b : A} (hb : b ∈ reachOmega S_orig a),
      (toFun ⟨pure b, hmem_ue hb⟩ : A) = b := fun hb ↦
    Ultrafilter.pure_injective (Classical.choose_spec (hpure_mem (hmem_ue hb))).1.symm
  let invFun : reachOmega S_orig a → reachOmega S_ue (pure a) := fun y ↦ ⟨pure y.1, hmem_ue y.2⟩
  exact
  { toOmegaIso :=
    { toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun x ↦ by
          obtain ⟨b, hb_eq, hb⟩ := hpure_mem x.2
          have hx : x = ⟨pure b, hmem_ue hb⟩ := Subtype.ext hb_eq
          subst hx
          exact Subtype.ext (congrArg pure (htoFun_pure hb))
        right_inv := fun y ↦ Subtype.ext (htoFun_pure y.2) }
      map_root := Subtype.ext (htoFun_pure (mem_reachOmega_self S_orig a))
      map_rel_iff' := fun x₁ x₂ ↦ by
        obtain ⟨b₁, hb₁_eq, hb₁⟩ := hpure_mem x₁.2
        obtain ⟨b₂, hb₂_eq, hb₂⟩ := hpure_mem x₂.2
        have hx₁ : x₁ = ⟨pure b₁, hmem_ue hb₁⟩ := Subtype.ext hb₁_eq
        have hx₂ : x₂ = ⟨pure b₂, hmem_ue hb₂⟩ := Subtype.ext hb₂_eq
        subst hx₁; subst hx₂
        change ((toFun ⟨pure b₁, hmem_ue hb₁⟩ : A), (toFun ⟨pure b₂, hmem_ue hb₂⟩ : A)) ∈ S_orig ↔
          (pure b₁, pure b₂) ∈ S_ue
        rw [htoFun_pure hb₁, htoFun_pure hb₂, SetRel.pure_mem_ultrafilterExtension_iff] }
    map_left_rel_iff' := fun x t ↦ by
      obtain ⟨b, hb_eq, hb⟩ := hpure_mem x.2
      have hx : x = ⟨pure b, hmem_ue hb⟩ := Subtype.ext hb_eq
      subst hx
      change ((toFun ⟨pure b, hmem_ue hb⟩ : A), t.1) ∈ P_orig ↔ (pure b, pure t.1) ∈ P_ue
      rw [htoFun_pure hb, SetRel.pure_mem_ultrafilterExtension_iff]
    map_right_rel_iff' := fun t x ↦ by
      obtain ⟨b, hb_eq, hb⟩ := hpure_mem x.2
      have hx : x = ⟨pure b, hmem_ue hb⟩ := Subtype.ext hb_eq
      subst hx
      change (t.1, (toFun ⟨pure b, hmem_ue hb⟩ : A)) ∈ P_orig ↔ (pure t.1, pure b) ∈ P_ue
      rw [htoFun_pure hb, SetRel.pure_mem_ultrafilterExtension_iff] }

/-- If $v \in \mathrm{Uf}(A_1) \setminus \mathrm{ran}(e^{\mathrm{ue}})$ has pointed
$\omega$-neighborhood isomorphic to $e(c_0)^*$ in $\mathcal{A}_1^*$, then some nonprincipal
ultrafilter $u \in \mathrm{Uf}(A_0)$ has pointed $\omega$-neighborhood isomorphic to $c_0^*$. -/
lemma exists_nonprincipal_pointedPOmegaIso_of_const_image {A₀ A₁ : Type u} {I : Type u}
    {R₀ : SetRel A₀ A₀} {R₁ : SetRel A₁ A₁} {d₀ d₁ : ℕ}
    (hR₀ : IsAlmostBoundedWith R₀ d₀) (hR₁ : IsAlmostBoundedWith R₁ d₁)
    [Finite (infDegreeNodes R₀)] [Finite (infDegreeNodes R₁)]
    [Infinite A₀] [Infinite A₁]
    (e : @Language.ElementaryEmbedding Language.graph A₀ A₁
      R₀.toGraphStructure R₁.toGraphStructure)
    (D : Ultrafilter I)
    (f₁ : @Language.ElementaryEmbedding (decomposedLang (infDegreeNodes R₁))
      (Ultrafilter A₁) (Language.Ultrapower D A₁)
      (structFlat R₁) (structSharp R₁ D))
    (hf₁_pure : ∀ a : A₁, f₁ (pure a) = Language.Ultrapower.const D a)
    (v : Ultrafilter A₁) (hv_in : v ∉ Set.range (Ultrafilter.map e))
    (hv_ned₁ : ∀ t₁ : infDegreeNodes R₁, v ≠ pure t₁.1)
    (c₀ : A₀)
    (η_v_const : PointedPOmegaIso
      (boundedPart R₁).ultrafilterExtension (infEdges R₁).ultrafilterExtension
      (fun t : infDegreeNodes R₁ ↦ pure t.1)
      (ultrapowerRel (boundedPart R₁) D) (ultrapowerRel (infEdges R₁) D)
      (fun t : infDegreeNodes R₁ ↦ Language.Ultrapower.const D t.1)
      v (Language.Ultrapower.const D (e c₀))) :
    ∃ u_seed : Ultrafilter A₀, (∀ a₀ : A₀, u_seed ≠ pure a₀) ∧
      Nonempty (PointedPOmegaIso
        (boundedPart R₀).ultrafilterExtension (infEdges R₀).ultrafilterExtension
        (fun t : infDegreeNodes R₀ ↦ pure t.1)
        (ultrapowerRel (boundedPart R₀) D) (ultrapowerRel (infEdges R₀) D)
        (fun t : infDegreeNodes R₀ ↦ Language.Ultrapower.const D t.1)
        u_seed (Language.Ultrapower.const D c₀)) := by
  classical
  let _ : Language.graph.Structure A₀ := R₀.toGraphStructure
  let _ : Language.graph.Structure A₁ := R₁.toGraphStructure
  let eInf := infDegreeNodesEquivOfElementary hR₀ hR₁ e
  let e_circ := circElementaryEmbedding hR₀ hR₁ e
  let S₀ := boundedPart R₀
  let P₀ := infEdges R₀
  let S₁ := boundedPart R₁
  let P₁ := infEdges R₁
  let S₀_ue := S₀.ultrafilterExtension
  let P₀_ue := P₀.ultrafilterExtension
  let S₁_ue := S₁.ultrafilterExtension
  let P₁_ue := P₁.ultrafilterExtension
  let d₀_ue : infDegreeNodes R₀ → Ultrafilter A₀ := fun t ↦ pure t.1
  let d₁_ue : infDegreeNodes R₁ → Ultrafilter A₁ := fun t ↦ pure t.1
  let S₀_star := ultrapowerRel S₀ D
  let P₀_star := ultrapowerRel P₀ D
  let d₀_star : infDegreeNodes R₀ → Language.Ultrapower D A₀ :=
    fun t ↦ Language.Ultrapower.const D t.1
  let S₁_star := ultrapowerRel S₁ D
  let P₁_star := ultrapowerRel P₁ D
  let d₁_star : infDegreeNodes R₁ → Language.Ultrapower D A₁ :=
    fun t ↦ Language.Ultrapower.const D t.1
  have hA₀ : Nonempty A₀ := inferInstance
  have hA₁ : Nonempty A₁ := inferInstance
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₀ := structCirc R₀
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure A₁ :=
    reindexDecomposedStructure eInf (structCirc R₁)
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure (Ultrafilter A₀) := structFlat R₀
  let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Ultrafilter A₁) := structFlat R₁
  let _ : (decomposedLang (infDegreeNodes R₀)).Structure (Language.Ultrapower D A₀) :=
    structSharp R₀ D
  let _ : (decomposedLang (infDegreeNodes R₁)).Structure (Language.Ultrapower D A₁) :=
    structSharp R₁ D
  have he_S : ∀ x y : A₀, (e x, e y) ∈ S₁ ↔ (x, y) ∈ S₀ := fun x y ↦
    e_circ.map_rel (decomposedSRel (infDegreeNodes R₀)) ![x, y]
  have he_P : ∀ x y : A₀, (e x, e y) ∈ P₁ ↔ (x, y) ∈ P₀ := fun x y ↦
    e_circ.map_rel (decomposedPRel (infDegreeNodes R₀)) ![x, y]
  have map_S_ue_iff : ∀ u₁ u₂ : Ultrafilter A₀,
      (Ultrafilter.map e u₁, Ultrafilter.map e u₂) ∈ S₁_ue ↔ (u₁, u₂) ∈ S₀_ue :=
    SetRel.map_mem_ultrafilterExtension_iff e.injective he_S
  have map_P_ue_iff : ∀ u₁ u₂ : Ultrafilter A₀,
      (Ultrafilter.map e u₁, Ultrafilter.map e u₂) ∈ P₁_ue ↔ (u₁, u₂) ∈ P₀_ue :=
    SetRel.map_mem_ultrafilterExtension_iff e.injective he_P
  have hS₀_ue : IsBoundedWith S₀_ue d₀ := (isBoundedWith_boundedPart hR₀).ultrafilterExtension
  have hS₁_ue : IsBoundedWith S₁_ue d₁ := (isBoundedWith_boundedPart hR₁).ultrafilterExtension
  by_contra hnone
  push Not at hnone
  have hno_ue₀ : ∀ u₀ : Ultrafilter A₀, (∀ a₀ : A₀, u₀ ≠ pure a₀) →
      ¬ Nonempty (PointedPOmegaIso S₀_ue P₀_ue d₀_ue S₀_ue P₀_ue d₀_ue (pure c₀) u₀) :=
    fun u₀ hu₀ ⟨η⟩ ↦ (hnone u₀ hu₀).false (η.symm.trans (purePointedPOmegaIsoConst hR₀ D c₀))
  let Diag₀ : Set A₀ := {a₀ : A₀ | (∀ t : infDegreeNodes R₀, a₀ ≠ t.1) ∧
    Nonempty (PointedPOmegaIso S₀_ue P₀_ue d₀_ue S₀_ue P₀_ue d₀_ue (pure c₀) (pure a₀))}
  let BallSet₀ (N : ℕ) : Set A₀ := {a₀ : A₀ | (∀ t : infDegreeNodes R₀, a₀ ≠ t.1) ∧
    Nonempty (PointedPBallIso S₀_ue P₀_ue d₀_ue S₀ P₀ Subtype.val N (pure c₀) a₀)}
  have hDiag₀_sub : ∀ N : ℕ, Diag₀ ⊆ BallSet₀ N := by
    rintro N a₀ ⟨ha₀_ne, ⟨η⟩⟩
    exact ⟨ha₀_ne, ⟨(η.trans (purePointedPOmegaIsoOrig hR₀ a₀)).toBallIso N⟩⟩
  have hball₀_all : ∀ a₀ : A₀, (∀ N : ℕ, a₀ ∈ BallSet₀ N) → a₀ ∈ Diag₀ := by
    intro a₀ hall
    refine ⟨(hall 0).1, ?_⟩
    obtain ⟨η⟩ := nonempty_pointedPOmegaIso_of_forall_ball
      (hS₀_ue.finite_reachBall · (pure c₀)) fun N ↦ (hall N).2
    exact ⟨η.trans (purePointedPOmegaIsoOrig hR₀ a₀).symm⟩
  have hDiag₀_fin : Diag₀.Finite := by
    by_contra hinf
    have hinf' : Diag₀.Infinite := hinf
    let fam : Set (Set A₀) := insert Diag₀ {S : Set A₀ | ∃ F : Set A₀, F.Finite ∧ S = Fᶜ}
    have hgen_ne : (Filter.generate fam).NeBot := by
      refine Filter.generate_neBot_iff.mpr fun G hG_sub hG_fin ↦ ?_
      let F_union : Set A₀ := ⋃₀ {F : Set A₀ | F.Finite ∧ Fᶜ ∈ G}
      have hF_fin : F_union.Finite := by
        refine Set.Finite.sUnion ?_ (fun F hF ↦ hF.1)
        refine (hG_fin.preimage (f := fun F : Set A₀ ↦ Fᶜ)
          (fun _ _ _ _ h ↦ compl_injective h)).subset fun F hF ↦ hF.2
      obtain ⟨z, hz_w, hz_not_F⟩ := (hinf'.sdiff hF_fin).nonempty
      refine ⟨z, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
      rcases hG_sub hS with rfl | ⟨F, hF_fin', rfl⟩
      · exact hz_w
      · exact fun hzF ↦ hz_not_F (Set.mem_sUnion.mpr ⟨F, ⟨hF_fin', hS⟩, hzF⟩)
    let _ : (Filter.generate fam).NeBot := hgen_ne
    let u₀ : Ultrafilter A₀ := Ultrafilter.of (Filter.generate fam)
    have hu_fam : ∀ S ∈ fam, S ∈ u₀ := fun S hS ↦
      Ultrafilter.of_le (Filter.generate fam) (Filter.mem_generate_of_mem hS)
    have hu₀_nonp : ∀ a₀ : A₀, u₀ ≠ pure a₀ := by
      intro a₀ heq
      have hcompl : ({a₀} : Set A₀)ᶜ ∈ u₀ :=
        hu_fam ({a₀}ᶜ) (Set.mem_insert_of_mem _ ⟨{a₀}, Set.finite_singleton a₀, rfl⟩)
      exact Ultrafilter.compl_notMem_iff.mpr (heq ▸ Ultrafilter.mem_pure.mpr rfl) hcompl
    have hball_new : ∀ n : ℕ,
        Nonempty (PointedPBallIso S₀_ue P₀_ue d₀_ue S₀_ue P₀_ue d₀_ue n (pure c₀) u₀) := by
      intro n
      obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite (hS₀_ue.finite_reachBall n u₀)
      have hlos := lemma_local_los_almost_bounded hR₀ u₀ n D_n hD_n
      obtain ⟨w, ⟨f_ball, _⟩, hw_diag⟩ := Ultrafilter.nonempty_of_mem
        (Filter.inter_mem hlos (hu_fam Diag₀ (Set.mem_insert _ _)))
      obtain ⟨η⟩ := hw_diag.2
      let η' := (η.trans (purePointedPOmegaIsoOrig hR₀ w)).toBallIso n
      exact ⟨η'.trans f_ball.symm⟩
    obtain ⟨η_all⟩ := nonempty_pointedPOmegaIso_of_forall_ball
      (hS₀_ue.finite_reachBall · (pure c₀)) hball_new
    exact hno_ue₀ u₀ hu₀_nonp ⟨η_all⟩
  have hex_N₀ : ∃ N₀ : ℕ, BallSet₀ N₀ ⊆ Diag₀ := by
    by_contra hno_N₀
    push Not at hno_N₀
    let Diff (N : ℕ) : Set A₀ := BallSet₀ N \ Diag₀
    have hDiff_ne : ∀ N : ℕ, (Diff N).Nonempty := by
      intro N
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hno_N₀ N hempty
    have hDiff_anti : Antitone Diff := by
      intro m n hmn a ha
      refine ⟨⟨ha.1.1, ?_⟩, ha.2⟩
      obtain ⟨f⟩ := ha.1.2
      exact ⟨f.restrict hmn⟩
    have hDiff_inter : (⋂ N : ℕ, Diff N) = ∅ := by
      ext a
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hall
      exact (hall 0).2 (hball₀_all a fun N ↦ (hall N).1)
    have hDiff_inf : ∀ N : ℕ, (Diff N).Infinite := by
      intro N₁ hfin_diff
      let fam₀ : Set (Set A₀) := Set.range Diff
      have hgen₀ : (Filter.generate fam₀).NeBot := by
        refine Filter.generate_neBot_iff.mpr fun G hG_sub hG_fin ↦ ?_
        have _ : Fintype G := hG_fin.fintype
        let idxOf (S : G) : ℕ := Classical.choose (hG_sub S.2)
        let N_max : ℕ := Finset.univ.sup idxOf
        obtain ⟨z, hz⟩ := hDiff_ne N_max
        refine ⟨z, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
        have hle : idxOf ⟨S, hS⟩ ≤ N_max := Finset.le_sup (Finset.mem_univ _)
        rw [← Classical.choose_spec (hG_sub hS)]
        exact hDiff_anti hle hz
      let _ : (Filter.generate fam₀).NeBot := hgen₀
      let u₀ : Ultrafilter A₀ := Ultrafilter.of (Filter.generate fam₀)
      have hu₀_diff : ∀ N : ℕ, Diff N ∈ u₀ := fun N ↦
        Ultrafilter.of_le (Filter.generate fam₀) (Filter.mem_generate_of_mem ⟨N, rfl⟩)
      obtain ⟨z, hz_mem, hz_pure⟩ := Ultrafilter.eq_pure_of_finite_mem hfin_diff (hu₀_diff N₁)
      have hz_inter : z ∈ ⋂ N : ℕ, Diff N := Set.mem_iInter.mpr fun N ↦ by
        have hmem := hu₀_diff N
        rwa [hz_pure, Ultrafilter.mem_pure] at hmem
      rw [hDiff_inter] at hz_inter
      exact hz_inter
    let fam : Set (Set A₀) := Set.range Diff ∪ {S : Set A₀ | ∃ F : Set A₀, F.Finite ∧ S = Fᶜ}
    have hgen_ne : (Filter.generate fam).NeBot := by
      refine Filter.generate_neBot_iff.mpr fun G hG_sub hG_fin ↦ ?_
      let G_diff : Set (Set A₀) := G ∩ Set.range Diff
      have hGd_fin : G_diff.Finite := hG_fin.inter_of_left _
      have _ : Fintype G_diff := hGd_fin.fintype
      let idxOf (S : G_diff) : ℕ := Classical.choose S.2.2
      let N_max : ℕ := Finset.univ.sup idxOf
      let F_union : Set A₀ := ⋃₀ {F : Set A₀ | F.Finite ∧ Fᶜ ∈ G}
      have hF_fin : F_union.Finite := by
        refine Set.Finite.sUnion ?_ (fun F hF ↦ hF.1)
        refine (hG_fin.preimage (f := fun F : Set A₀ ↦ Fᶜ)
          (fun _ _ _ _ h ↦ compl_injective h)).subset fun F hF ↦ hF.2
      obtain ⟨z, hz_diff, hz_not_F⟩ := ((hDiff_inf N_max).sdiff hF_fin).nonempty
      refine ⟨z, Set.mem_sInter.mpr fun S hS ↦ ?_⟩
      rcases hG_sub hS with hS_diff | ⟨F, hF_fin', rfl⟩
      · have hle : idxOf ⟨S, hS, hS_diff⟩ ≤ N_max := Finset.le_sup (Finset.mem_univ _)
        rw [← Classical.choose_spec hS_diff]
        exact hDiff_anti hle hz_diff
      · exact fun hzF ↦ hz_not_F (Set.mem_sUnion.mpr ⟨F, ⟨hF_fin', hS⟩, hzF⟩)
    let _ : (Filter.generate fam).NeBot := hgen_ne
    let u₀ : Ultrafilter A₀ := Ultrafilter.of (Filter.generate fam)
    have hu_fam : ∀ S ∈ fam, S ∈ u₀ := fun S hS ↦
      Ultrafilter.of_le (Filter.generate fam) (Filter.mem_generate_of_mem hS)
    have hu₀_nonp : ∀ a₀ : A₀, u₀ ≠ pure a₀ := by
      intro a₀ heq
      have hcompl : ({a₀} : Set A₀)ᶜ ∈ u₀ :=
        hu_fam ({a₀}ᶜ) (Set.mem_union_right _ ⟨{a₀}, Set.finite_singleton a₀, rfl⟩)
      exact Ultrafilter.compl_notMem_iff.mpr (heq ▸ Ultrafilter.mem_pure.mpr rfl) hcompl
    have hball_new : ∀ n : ℕ,
        Nonempty (PointedPBallIso S₀_ue P₀_ue d₀_ue S₀_ue P₀_ue d₀_ue n (pure c₀) u₀) := by
      intro n
      obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite (hS₀_ue.finite_reachBall n u₀)
      have hlos := lemma_local_los_almost_bounded hR₀ u₀ n D_n hD_n
      obtain ⟨w, ⟨f_ball, _⟩, hw_diff⟩ := Ultrafilter.nonempty_of_mem
        (Filter.inter_mem hlos (hu_fam (Diff n) (Set.mem_union_left _ ⟨n, rfl⟩)))
      obtain ⟨f_c₀_w⟩ := hw_diff.1.2
      exact ⟨f_c₀_w.trans f_ball.symm⟩
    obtain ⟨η_all⟩ := nonempty_pointedPOmegaIso_of_forall_ball
      (hS₀_ue.finite_reachBall · (pure c₀)) hball_new
    exact hno_ue₀ u₀ hu₀_nonp ⟨η_all⟩
  obtain ⟨N₀, hN₀_sub⟩ := hex_N₀
  have hBall₀_eq : BallSet₀ N₀ = Diag₀ :=
    Set.Subset.antisymm hN₀_sub (hDiag₀_sub N₀)
  have hBall₀_fin : (BallSet₀ N₀).Finite := hBall₀_eq ▸ hDiag₀_fin
  let k := (BallSet₀ N₀).ncard
  let clause (m : ℕ) (idx : Fin m) :
      (decomposedLang (infDegreeNodes R₀)).BoundedFormula Empty m :=
    (∼(BoundedFormula.iSup fun t : infDegreeNodes R₀ ↦
      BoundedFormula.equal (Term.var (Sum.inr idx))
        (Constants.term t))) ⊓
    BoundedFormula.relabel (fun _ : Fin 1 ↦ Sum.inr idx) (ballTypeFormula hR₀ (pure c₀) N₀)
  let body : (decomposedLang (infDegreeNodes R₀)).BoundedFormula Empty (k + 1) :=
    (BoundedFormula.iInf fun idx : Fin (k + 1) ↦ clause (k + 1) idx) ⟹
      (BoundedFormula.iSup fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2} ↦
        BoundedFormula.equal (Term.var (Sum.inr p.1.1)) (Term.var (Sum.inr p.1.2)))
  let sentFin : (decomposedLang (infDegreeNodes R₀)).Sentence :=
    BoundedFormula.alls body
  have hclause₀ : ∀ (m : ℕ) (idx : Fin m) (z : Fin m → A₀),
      @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀)) A₀ (structCirc R₀)
        Empty m (clause m idx) default z ↔ z idx ∈ BallSet₀ N₀ := by
    intro m idx z
    simp only [clause, BoundedFormula.realize_inf, BoundedFormula.realize_iSup,
      BoundedFormula.Realize, Constants.term, BoundedFormula.realize_relabel,
      Function.comp_def, Sum.elim_inr, BallSet₀]
    have hvec : (fun _ : Fin 1 ↦ z idx) = ![z idx] := by ext j; fin_cases j; rfl
    have hcast0 : (fun x : Fin 0 ↦ z (Fin.natAdd m x)) = default := Subsingleton.elim _ _
    rw [Fin.castAdd_zero, hcast0]
    change ((∃ t : infDegreeNodes R₀, z idx = t.1) → False) ∧
      (ballTypeFormula hR₀ (pure c₀) N₀).Realize (fun _ : Fin 1 ↦ z idx) ↔ _
    rw [hvec]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun t ht ↦ h1 ⟨t, ht⟩,
      (realize_ballTypeFormula_iff hR₀ N₀ S₀ P₀ Subtype.val
        (fun t w ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩)
        (pure c₀) (z idx) fun t ht ↦ h1 ⟨t, ht⟩).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun ⟨t, ht⟩ ↦ h1 t ht,
        (realize_ballTypeFormula_iff hR₀ N₀ S₀ P₀ Subtype.val
          (fun t w ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩)
          (pure c₀) (z idx) h1).mpr h2⟩⟩
  have hsentFin₀ : @Sentence.Realize (decomposedLang (infDegreeNodes R₀))
      A₀ (structCirc R₀) sentFin := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro z hall
    have hz_mem : ∀ idx : Fin (k + 1), z idx ∈ BallSet₀ N₀ := fun idx ↦
      (hclause₀ (k + 1) idx z).mp (BoundedFormula.realize_iInf.mp hall idx)
    have _ : Finite (BallSet₀ N₀) := hBall₀_fin.to_subtype
    have _ : Fintype (BallSet₀ N₀) := Fintype.ofFinite _
    have hcard_lt : Fintype.card (BallSet₀ N₀) < Fintype.card (Fin (k + 1)) := by
      rw [Fintype.card_fin]
      have h1 := Set.ncard_eq_toFinset_card (BallSet₀ N₀) hBall₀_fin
      have h2 : hBall₀_fin.toFinset.card = Fintype.card (BallSet₀ N₀) := by
        rw [Set.Finite.card_toFinset]
      omega
    obtain ⟨i, j, hij, heq_sub⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun idx : Fin (k + 1) ↦ (⟨z idx, hz_mem idx⟩ : BallSet₀ N₀)) hcard_lt
    exact BoundedFormula.realize_iSup.mpr ⟨⟨(i, j), hij⟩, congrArg Subtype.val heq_sub⟩
  have himg₀ := map_reachBall_eq hR₀ hR₁ e N₀ (pure c₀)
  rw [Ultrafilter.map_pure] at himg₀
  let bEquiv : reachBall S₀_ue N₀ (pure c₀) ≃ reachBall S₁_ue N₀ (pure (e c₀)) :=
    { toFun := fun x ↦ ⟨Ultrafilter.map e x.1, himg₀ ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        let hy : y.1 ∈ (Ultrafilter.map e) '' (reachBall S₀_ue N₀ (pure c₀)) :=
          himg₀.symm ▸ y.2
        ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
      left_inv := fun x ↦ by
        have hy : Ultrafilter.map e x.1 ∈
            (Ultrafilter.map e) '' (reachBall S₀_ue N₀ (pure c₀)) :=
          ⟨x.1, x.2, rfl⟩
        exact Subtype.ext (ultrafilter_map_injective e.injective
          (Classical.choose_spec hy).2)
      right_inv := fun y ↦ by
        let hy : y.1 ∈ (Ultrafilter.map e) '' (reachBall S₀_ue N₀ (pure c₀)) :=
          himg₀.symm ▸ y.2
        exact Subtype.ext (Classical.choose_spec hy).2 }
  have hbEquiv_root : bEquiv ⟨pure c₀, mem_reachBall_self S₀_ue N₀ (pure c₀)⟩ =
      ⟨pure (e c₀), mem_reachBall_self S₁_ue N₀ (pure (e c₀))⟩ :=
    Subtype.ext (Ultrafilter.map_pure e c₀)
  have hball_bridge : ∀ w : A₁,
      Nonempty (PointedPBallIso S₀_ue P₀_ue d₀_ue S₁ P₁
        (fun t₀ : infDegreeNodes R₀ ↦ (eInf t₀).1) N₀ (pure c₀) w) ↔
      Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₁ P₁ Subtype.val
        N₀ (pure (e c₀)) w) := by
    intro w
    refine ⟨fun ⟨f₀_iso⟩ ↦ ⟨{
      toBallIso :=
        { toEquiv := bEquiv.symm.trans f₀_iso.toBallIso.toEquiv
          map_rel_iff' := fun x y ↦ by
            simp only [Equiv.trans_apply]
            rw [f₀_iso.toBallIso.map_rel_iff']
            have hx' : Ultrafilter.map e (bEquiv.symm x).1 = x.1 :=
              congrArg Subtype.val (bEquiv.apply_symm_apply x)
            have hy' : Ultrafilter.map e (bEquiv.symm y).1 = y.1 :=
              congrArg Subtype.val (bEquiv.apply_symm_apply y)
            rw [← hx', ← hy']
            exact (map_S_ue_iff _ _).symm
          map_root := by
            simp only [Equiv.trans_apply]
            have h1 : bEquiv.symm ⟨pure (e c₀), mem_reachBall_self S₁_ue N₀ (pure (e c₀))⟩ =
                ⟨pure c₀, mem_reachBall_self S₀_ue N₀ (pure c₀)⟩ := by
              rw [← hbEquiv_root]; exact bEquiv.symm_apply_apply _
            rw [h1]; exact f₀_iso.toBallIso.map_root }
      map_left_rel_iff' := fun x t₁ ↦ by
        simp only [Equiv.trans_apply]
        let t₀ := eInf.symm t₁
        have ht₁_eq : eInf t₀ = t₁ := eInf.apply_symm_apply t₁
        have h1 := f₀_iso.map_left_rel_iff' (bEquiv.symm x) t₀
        rw [ht₁_eq] at h1
        rw [h1]
        have hx' : Ultrafilter.map e (bEquiv.symm x).1 = x.1 :=
          congrArg Subtype.val (bEquiv.apply_symm_apply x)
        have ht₀ : (eInf t₀).1 = e t₀.1 :=
          infDegreeNodesEquivOfElementary_apply hR₀ hR₁ e t₀
        dsimp only [d₀_ue, d₁_ue]
        change ((bEquiv.symm x).1, pure t₀.1) ∈ P₀_ue ↔
          (x.1, pure t₁.1) ∈ P₁_ue
        rw [← ht₁_eq, ← hx', ht₀, ← Ultrafilter.map_pure e t₀.1]
        exact (map_P_ue_iff _ _).symm
      map_right_rel_iff' := fun t₁ x ↦ by
        simp only [Equiv.trans_apply]
        let t₀ := eInf.symm t₁
        have ht₁_eq : eInf t₀ = t₁ := eInf.apply_symm_apply t₁
        have h1 := f₀_iso.map_right_rel_iff' t₀ (bEquiv.symm x)
        rw [ht₁_eq] at h1
        rw [h1]
        have hx' : Ultrafilter.map e (bEquiv.symm x).1 = x.1 :=
          congrArg Subtype.val (bEquiv.apply_symm_apply x)
        have ht₀ : (eInf t₀).1 = e t₀.1 :=
          infDegreeNodesEquivOfElementary_apply hR₀ hR₁ e t₀
        dsimp only [d₀_ue, d₁_ue]
        change (pure t₀.1, (bEquiv.symm x).1) ∈ P₀_ue ↔
          (pure t₁.1, x.1) ∈ P₁_ue
        rw [← ht₁_eq, ← hx', ht₀, ← Ultrafilter.map_pure e t₀.1]
        exact (map_P_ue_iff _ _).symm }⟩,
    fun ⟨f₁_iso⟩ ↦ ⟨{
      toBallIso :=
        { toEquiv := bEquiv.trans f₁_iso.toBallIso.toEquiv
          map_rel_iff' := fun x y ↦ by
            simp only [Equiv.trans_apply]
            rw [f₁_iso.toBallIso.map_rel_iff']
            exact map_S_ue_iff x.1 y.1
          map_root := by
            simp only [Equiv.trans_apply, hbEquiv_root]; exact f₁_iso.toBallIso.map_root }
      map_left_rel_iff' := fun x t₀ ↦ by
        simp only [Equiv.trans_apply]
        rw [f₁_iso.map_left_rel_iff' _ (eInf t₀)]
        have ht₀ : (eInf t₀).1 = e t₀.1 :=
          infDegreeNodesEquivOfElementary_apply hR₀ hR₁ e t₀
        dsimp only [d₀_ue, d₁_ue]
        change (Ultrafilter.map e x.1, pure (eInf t₀).1) ∈ P₁_ue ↔
          (x.1, pure t₀.1) ∈ P₀_ue
        rw [ht₀, ← Ultrafilter.map_pure e t₀.1]
        exact map_P_ue_iff x.1 (pure t₀.1)
      map_right_rel_iff' := fun t₀ x ↦ by
        simp only [Equiv.trans_apply]
        rw [f₁_iso.map_right_rel_iff' (eInf t₀) _]
        have ht₀ : (eInf t₀).1 = e t₀.1 :=
          infDegreeNodesEquivOfElementary_apply hR₀ hR₁ e t₀
        dsimp only [d₀_ue, d₁_ue]
        change (pure (eInf t₀).1, Ultrafilter.map e x.1) ∈ P₁_ue ↔
          (pure t₀.1, x.1) ∈ P₀_ue
        rw [ht₀, ← Ultrafilter.map_pure e t₀.1]
        exact map_P_ue_iff (pure t₀.1) x.1 }⟩⟩
  have hreidx_circ₁ : reindexDecomposedStructure eInf (structCirc R₁) =
      mkDecomposedStructure S₁ P₁ (fun t₀ : infDegreeNodes R₀ ↦ (eInf t₀).1) := by
    refine Structure.ext ?_ ?_
    · funext m fn x
      cases m with | zero => rfl | succ _ => exact PEmpty.elim fn
    · funext m r x
      cases m with
      | zero => exact PEmpty.elim r
      | succ l =>
        cases l with
        | zero => exact PEmpty.elim r
        | succ l' => cases l' with | zero => cases r <;> rfl | succ _ => exact PEmpty.elim r
  let BallSet₁ : Set A₁ := {a₁ : A₁ | (∀ t₁ : infDegreeNodes R₁, a₁ ≠ t₁.1) ∧
    Nonempty (PointedPBallIso S₁_ue P₁_ue d₁_ue S₁ P₁ Subtype.val N₀ (pure (e c₀)) a₁)}
  have hnot_k1 : ∀ z : Fin (k + 1) → A₁,
      (∀ idx : Fin (k + 1), z idx ∈ BallSet₁) →
      ∃ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2}, z p.1.1 = z p.1.2 := by
    intro z hz
    have hsent' : @Sentence.Realize (decomposedLang (infDegreeNodes R₀))
        A₁ (reindexDecomposedStructure eInf (structCirc R₁)) sentFin :=
      (e_circ.map_sentence sentFin).mp hsentFin₀
    rw [Sentence.Realize, BoundedFormula.realize_alls] at hsent'
    have hall_z : @BoundedFormula.Realize (decomposedLang (infDegreeNodes R₀))
        A₁ (reindexDecomposedStructure eInf (structCirc R₁)) Empty (k + 1)
        (BoundedFormula.iInf fun idx : Fin (k + 1) ↦ clause (k + 1) idx) default z := by
      refine BoundedFormula.realize_iInf.mpr fun idx ↦ ?_
      simp only [clause, BoundedFormula.realize_inf, BoundedFormula.realize_iSup,
        BoundedFormula.Realize, Constants.term, BoundedFormula.realize_relabel,
        Function.comp_def, Sum.elim_inr]
      refine ⟨fun ⟨t₀, ht₀⟩ ↦ (hz idx).1 (eInf t₀) ht₀, ?_⟩
      have hvec : (fun _ : Fin 1 ↦ z idx) = ![z idx] := by ext j; fin_cases j; rfl
      have hcast0 : (fun x : Fin 0 ↦ z (Fin.natAdd (k + 1) x)) = default := Subsingleton.elim _ _
      rw [Fin.castAdd_zero, hcast0]
      change @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₁
        (reindexDecomposedStructure eInf (structCirc R₁)) (Fin 1)
        (ballTypeFormula hR₀ (pure c₀) N₀) (fun _ : Fin 1 ↦ z idx)
      rw [hvec]
      have hball₀_real : @Formula.Realize (decomposedLang (infDegreeNodes R₀)) A₁
          (mkDecomposedStructure S₁ P₁ (fun t₀ : infDegreeNodes R₀ ↦ (eInf t₀).1))
          (Fin 1) (ballTypeFormula hR₀ (pure c₀) N₀) ![z idx] :=
        (realize_ballTypeFormula_iff hR₀ N₀ S₁ P₁
          (fun t₀ : infDegreeNodes R₀ ↦ (eInf t₀).1)
          (fun t₀ w ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl (eInf t₀).2⟩,
            fun h ↦ h.2 ⟨h.1, Or.inr (eInf t₀).2⟩⟩)
          (pure c₀) (z idx) (fun t₀ ↦ (hz idx).1 (eInf t₀))).mpr
          ((hball_bridge (z idx)).mpr (hz idx).2)
      exact hreidx_circ₁.symm ▸ hball₀_real
    obtain ⟨p, hp⟩ := BoundedFormula.realize_iSup.mp (hsent' z hall_z)
    exact ⟨p, hp⟩
  have hBall₁_fin : BallSet₁.Finite := by
    by_contra hinf
    have hinf' : BallSet₁.Infinite := hinf
    have _ : Infinite BallSet₁ := Set.Infinite.to_subtype hinf'
    let g_inj := Infinite.natEmbedding BallSet₁
    obtain ⟨p, hp⟩ := hnot_k1
      (fun idx : Fin (k + 1) ↦ (g_inj idx.1).1)
      fun idx ↦ (g_inj idx.1).2
    exact p.2 (Fin.ext (g_inj.injective (Subtype.ext hp)))
  have hBall₁_ncard : BallSet₁.ncard ≤ k := by
    by_contra hgt
    push Not at hgt
    have hk1_le : k + 1 ≤ BallSet₁.ncard := Nat.succ_le_of_lt hgt
    have _ : Finite BallSet₁ := hBall₁_fin.to_subtype
    have _ : Fintype BallSet₁ := Fintype.ofFinite _
    have hcard_ge : Fintype.card (Fin (k + 1)) ≤ Fintype.card BallSet₁ := by
      rw [Fintype.card_fin]
      have h1 := Set.ncard_eq_toFinset_card BallSet₁ hBall₁_fin
      have h2 : hBall₁_fin.toFinset.card = Fintype.card BallSet₁ := by
        rw [Set.Finite.card_toFinset]
      omega
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_ge
    obtain ⟨p, hp⟩ := hnot_k1 (fun idx ↦ (emb idx).1) fun idx ↦ (emb idx).2
    exact p.2 (emb.injective (Subtype.ext hp))
  have he_sub : e '' BallSet₀ N₀ ⊆ BallSet₁ := by
    rintro _ ⟨a₀, ha₀, rfl⟩
    refine ⟨fun t₁ heq ↦ ?_, ?_⟩
    · let t₀ := eInf.symm t₁
      have ht₀ : e t₀.1 = t₁.1 := by
        rw [← infDegreeNodesEquivOfElementary_apply hR₀ hR₁ e t₀]
        exact congrArg Subtype.val (eInf.apply_symm_apply t₁)
      exact ha₀.1 t₀ (e.injective (heq.trans ht₀.symm))
    · have hball₀_real := (realize_ballTypeFormula_iff hR₀ N₀ S₀ P₀ Subtype.val
        (fun t w ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩)
        (pure c₀) a₀ ha₀.1).mpr ha₀.2
      have he_real := (e_circ.map_formula (ballTypeFormula hR₀ (pure c₀) N₀) ![a₀]).mpr
        hball₀_real
      have hvec_e : (e_circ ∘ (![a₀] : Fin 1 → A₀)) = ![e a₀] := by
        ext j; fin_cases j; rfl
      rw [hvec_e] at he_real
      have he_real' : @Formula.Realize (decomposedLang (infDegreeNodes R₀))
          A₁ (mkDecomposedStructure S₁ P₁ (fun t₀ : infDegreeNodes R₀ ↦ (eInf t₀).1))
          (Fin 1) (ballTypeFormula hR₀ (pure c₀) N₀) ![e a₀] :=
        hreidx_circ₁ ▸ he_real
      have hvia_e := (realize_ballTypeFormula_iff hR₀ N₀ S₁ P₁
        (fun t₀ : infDegreeNodes R₀ ↦ (eInf t₀).1)
        (fun t₀ w ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl (eInf t₀).2⟩,
          fun h ↦ h.2 ⟨h.1, Or.inr (eInf t₀).2⟩⟩)
        (pure c₀) (e a₀) fun t₀ heq ↦ ha₀.1 t₀ (e.injective (heq.trans
          (infDegreeNodesEquivOfElementary_apply hR₀ hR₁ e t₀)))).mp he_real'
      exact (hball_bridge (e a₀)).mp hvia_e
  have he_img_eq : e '' BallSet₀ N₀ = BallSet₁ := by
    refine Set.eq_of_subset_of_ncard_le he_sub ?_ hBall₁_fin
    rw [Set.ncard_image_of_injective _ e.injective]
    exact hBall₁_ncard
  let η_v_pure : PointedPOmegaIso S₁_ue P₁_ue d₁_ue S₁_ue P₁_ue d₁_ue
      v (pure (e c₀)) :=
    η_v_const.trans (purePointedPOmegaIsoConst hR₁ D (e c₀)).symm
  have hfv_ball : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
      (Language.Ultrapower D A₁) (structSharp R₁ D) (Fin 1)
      (ballTypeFormula hR₁ (pure (e c₀)) N₀) ![f₁ v] := by
    have hv_ball : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
        (Ultrafilter A₁) (structFlat R₁) (Fin 1)
        (ballTypeFormula hR₁ (pure (e c₀)) N₀) ![v] :=
      ((realize_ballType_iff_nonempty_pointedPOmegaIso hR₁ S₁_ue P₁_ue d₁_ue
        (structFlat_hd_iso R₁) (pure (e c₀)) v hv_ned₁).mpr ⟨η_v_pure.symm⟩)
        (ballTypeFormula hR₁ (pure (e c₀)) N₀) ⟨N₀, rfl⟩
    have hvec_fv : (f₁ ∘ (![v] : Fin 1 → Ultrafilter A₁)) = ![f₁ v] := by
      ext j; fin_cases j; rfl
    have hm := (f₁.map_formula (ballTypeFormula hR₁ (pure (e c₀)) N₀) ![v]).mpr hv_ball
    rwa [hvec_fv] at hm
  let rep_fv : I → A₁ := Quotient.out (f₁ v)
  have hfv_rep : (rep_fv : Language.Ultrapower D A₁) = f₁ v := Quotient.out_eq (f₁ v)
  have hlos_fv : ∀ᶠ i : I in D, rep_fv i ∈ BallSet₁ := by
    let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
    have hstr₁ : structSharp R₁ D =
        (Ultraproduct.structure :
          (decomposedLang (infDegreeNodes R₁)).Structure
            ((D : Filter I).Product (fun _ ↦ A₁))) :=
      structSharp_eq_ultrapower_structCirc R₁ D
    have hvec_rep : (fun _ : Fin 1 ↦ (rep_fv : Language.Ultrapower D A₁)) =
        ![(rep_fv : Language.Ultrapower D A₁)] := by ext j; fin_cases j; rfl
    have hfv_ultra : @Formula.Realize (decomposedLang (infDegreeNodes R₁))
        ((D : Filter I).Product (fun _ ↦ A₁)) Ultraproduct.structure (Fin 1)
        (ballTypeFormula hR₁ (pure (e c₀)) N₀)
        (fun _ : Fin 1 ↦ (rep_fv : Language.Ultrapower D A₁)) := by
      rw [← hstr₁, hvec_rep, hfv_rep]
      exact hfv_ball
    have hcast := (Ultraproduct.realize_formula_cast
      (L := decomposedLang (infDegreeNodes R₁)) (M := fun _ : I ↦ A₁) (u := D)
      (ballTypeFormula hR₁ (pure (e c₀)) N₀) (fun _ : Fin 1 ↦ rep_fv)).mp hfv_ultra
    refine hcast.mono fun i hi ↦ ?_
    have hveci : (fun _ : Fin 1 ↦ rep_fv i) = ![rep_fv i] := by ext j; fin_cases j; rfl
    rw [hveci] at hi
    have hne_i : ∀ t₁ : infDegreeNodes R₁, rep_fv i ≠ t₁.1 := by
      intro t₁ heq
      let _ : (decomposedLang (infDegreeNodes R₁)).Structure A₁ := structCirc R₁
      obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp hi
      have h1 := (BoundedFormula.realize_inf.mp hxs).1
      have h2 := (BoundedFormula.realize_inf.mp h1).1
      have h3 := (BoundedFormula.realize_inf.mp h2).2
      have h4 := BoundedFormula.realize_iInf.mp h3 (t₁, ⟨0, Nat.zero_lt_succ _⟩)
      exact (BoundedFormula.realize_not.mp h4) heq.symm
    exact ⟨hne_i, (realize_ballTypeFormula_iff hR₁ N₀ S₁ P₁ Subtype.val
      (fun t w ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩)
      (pure (e c₀)) (rep_fv i) hne_i).mp hi⟩
  have hex_a₁ : ∃ a₁ ∈ BallSet₁, {i : I | rep_fv i = a₁} ∈ D := by
    have hfin_mem : {i : I | rep_fv i ∈ (hBall₁_fin.toFinset : Set A₁)} ∈ D :=
      Filter.mem_of_superset hlos_fv fun i hi ↦ hBall₁_fin.mem_toFinset.mpr hi
    have hgen : ∀ (S : Finset A₁), {i : I | rep_fv i ∈ (S : Set A₁)} ∈ D →
        ∃ a₁ ∈ S, {i : I | rep_fv i = a₁} ∈ D := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro h
        simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.ofPred_false] at h
        exact False.elim (Ultrafilter.empty_notMem h)
      | @insert a₁ S' ha₁ ih =>
        intro h
        rw [Finset.coe_insert] at h
        have hunion : {i : I | rep_fv i = a₁} ∪ {i : I | rep_fv i ∈ (S' : Set A₁)} ∈ D := by
          refine Filter.mem_of_superset h fun i hi ↦ ?_
          rcases Set.mem_insert_iff.mp hi with heq | hmem
          · exact Or.inl heq
          · exact Or.inr hmem
        rcases (Ultrafilter.union_mem_iff.mp hunion) with h1 | h2
        · exact ⟨a₁, Finset.mem_insert_self _ _, h1⟩
        · obtain ⟨b₁, hb₁, hb₁_mem⟩ := ih h2
          exact ⟨b₁, Finset.mem_insert_of_mem hb₁, hb₁_mem⟩
    obtain ⟨a₁, ha₁_fs, ha₁_mem⟩ := hgen hBall₁_fin.toFinset hfin_mem
    exact ⟨a₁, hBall₁_fin.mem_toFinset.mp ha₁_fs, ha₁_mem⟩
  obtain ⟨a₁, ha₁_B, ha₁_D⟩ := hex_a₁
  have hfv_const : f₁ v = Language.Ultrapower.const D a₁ := by
    rw [← hfv_rep]
    exact Quotient.sound' ha₁_D
  have hv_pure : v = pure a₁ := f₁.injective (hfv_const.trans (hf₁_pure a₁).symm)
  obtain ⟨a₀, _, rfl⟩ : a₁ ∈ e '' BallSet₀ N₀ := he_img_eq ▸ ha₁_B
  exact hv_in ⟨pure a₀, by rw [Ultrafilter.map_pure]; exact hv_pure.symm⟩

end ElementaryPreservationHelpers

end Papers.arxiv_2502_09451
