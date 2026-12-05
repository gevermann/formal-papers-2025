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

public import PaperLib.Logic.Modal.UltrafilterExtension
public import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Ordinal Frames $\langle \alpha, \le \rangle$ and Their Ultrafilter Extensions

Formalization of Section 1.2(c) of Zalán Molnár, *"Notes on ultrafilter extensions of almost
bounded structures"* (`arXiv:2502.09451`), unconditionally without Bull's theorem: for any limit
ordinal $\alpha \ge \omega^2$, the Kripke frame $\mathcal{A}_\alpha = \langle \alpha, \le \rangle$
(`ordinalLeRel α`) and its ultrafilter extension $\mathcal{A}_\alpha^{\mathrm{ue}}$ satisfy:
1. Both $\mathcal{A}_\alpha$ and $\mathcal{A}_\alpha^{\mathrm{ue}}$ are reflexive, transitive,
   and total ($\mathbf{S4.3}$ frames).
2. $\mathcal{A}_\alpha \not\equiv \mathcal{A}_\alpha^{\mathrm{ue}}$ as first-order graph
   structures (`not_elementarilyEquivalent_ordinalLeRel_ultrafilterExtension`), witnessed by the
   greatest-element sentence $\exists x\,\forall y\, R(y, x)$ (`existsGreatestGraphSentence`).
3. $\Lambda(\mathcal{A}_\alpha^{\mathrm{ue}}) = \Lambda(\mathcal{A}_\alpha)$
   (`frameLogic_ordinalLeRel_eq_ultrafilterExtension`), proved directly via a finite
   $\mathbf{S4.3}$ subformula filtration of any falsified formula followed by an explicit
   cluster-wise surjective frame bounded morphism from $\langle \alpha, \le \rangle$.

## Main declarations

- `Papers.arxiv_2502_09451.ordinalLeRel`, `ordinalLeRel_def`, `mem_ordinalLeRel_iff`,
  `instIsReflOrdinalLeRel`, `instIsTransOrdinalLeRel`, `ordinalLeRel_total`,
  `isRefl_ultrafilterExtension_ordinalLeRel`, `isTrans_ultrafilterExtension_ordinalLeRel`,
  `ultrafilterExtension_ordinalLeRel_total`.
- `Papers.arxiv_2502_09451.existsGreatestGraphSentence`,
  `existsGreatestGraphSentence_def`, `realize_existsGreatestGraphSentence_iff`,
  `not_realize_existsGreatestGraphSentence_ordinalLeRel`,
  `realize_existsGreatestGraphSentence_ultrafilterExtension`,
  `not_elementarilyEquivalent_ordinalLeRel_ultrafilterExtension`.
- `Papers.arxiv_2502_09451.frameLogic_ordinalLeRel_eq_ultrafilterExtension`,
  `isSuccLimit_omega0_sq`, `not_elementarilyEquivalent_omega0_sq`,
  `frameLogic_omega0_sq_eq_ultrafilterExtension`.

## Source correspondence

- `main.tex` (Section 1.2(c), lines 354–356):
  - $\mathcal{A}_\alpha = \langle \alpha, \le \rangle$: `ordinalLeRel`, `instIsReflOrdinalLeRel`,
    `instIsTransOrdinalLeRel`, `ordinalLeRel_total`, `isRefl_ultrafilterExtension_ordinalLeRel`,
    `isTrans_ultrafilterExtension_ordinalLeRel`, `ultrafilterExtension_ordinalLeRel_total`.
  - $\mathcal{A}_\alpha \not\equiv \mathcal{A}_\alpha^{\mathrm{ue}}$:
    `existsGreatestGraphSentence`, `not_elementarilyEquivalent_ordinalLeRel_ultrafilterExtension`.
  - $\Lambda(\mathcal{A}_\alpha) = \Lambda(\mathcal{A}_\alpha^{\mathrm{ue}})$ for limit ordinals
    $\alpha \ge \omega^2$: `frameLogic_ordinalLeRel_eq_ultrafilterExtension`.
  - Minimal witness $\alpha = \omega^2$: `isSuccLimit_omega0_sq`,
    `not_elementarilyEquivalent_omega0_sq`, `frameLogic_omega0_sq_eq_ultrafilterExtension`.

## Formalization Notes

In `main.tex` (Section 1.2(c), line 356), the separating first-order
sentence is printed as $\exists x\forall y\,(Rxy \to Rxy)$, which is trivially realized in every
nonempty structure; the intended sentence witnessing a final element (or final cluster) is
$\exists x\forall y\, R(y, x)$ (or equivalently $\exists x\forall y\,(R(x, y) \to R(y, x))$),
formalized here as `existsGreatestGraphSentence`.
-/

@[expose] public section

namespace Papers.arxiv_2502_09451

section OrdinalFrameOrder

universe w

/-- The relational frame $\mathcal{A}_\alpha = \langle \alpha, \le \rangle$ on the canonical
order-type carrier `α.ToType` of an ordinal $\alpha$. -/
def ordinalLeRel (α : Ordinal.{w}) : SetRel α.ToType α.ToType := {p | p.1 ≤ p.2}

/-- Definitional expansion of `ordinalLeRel`. -/
lemma ordinalLeRel_def (α : Ordinal.{w}) :
    ordinalLeRel α = {p : α.ToType × α.ToType | p.1 ≤ p.2} := rfl

/-- Membership characterization for `ordinalLeRel`. -/
@[simp, grind =]
theorem mem_ordinalLeRel_iff {α : Ordinal.{w}} {x y : α.ToType} :
    (x, y) ∈ ordinalLeRel α ↔ x ≤ y := Iff.rfl

/-- `ordinalLeRel α` is reflexive for every ordinal $\alpha$. -/
instance instIsReflOrdinalLeRel (α : Ordinal.{w}) : (ordinalLeRel α).IsRefl where
  refl _ := mem_ordinalLeRel_iff.mpr le_rfl

/-- `ordinalLeRel α` is transitive for every ordinal $\alpha$. -/
instance instIsTransOrdinalLeRel (α : Ordinal.{w}) : (ordinalLeRel α).IsTrans where
  trans _ _ _ h₁ h₂ :=
    mem_ordinalLeRel_iff.mpr (le_trans (mem_ordinalLeRel_iff.mp h₁) (mem_ordinalLeRel_iff.mp h₂))

/-- `ordinalLeRel α` is total (connected) for every ordinal $\alpha$. -/
theorem ordinalLeRel_total (α : Ordinal.{w}) :
    ∀ x y : α.ToType, (x, y) ∈ ordinalLeRel α ∨ (y, x) ∈ ordinalLeRel α :=
  le_total

/-- The ultrafilter extension `(ordinalLeRel α).ultrafilterExtension` is reflexive. -/
theorem isRefl_ultrafilterExtension_ordinalLeRel (α : Ordinal.{w}) :
    (ordinalLeRel α).ultrafilterExtension.IsRefl :=
  SetRel.instIsReflUltrafilterExtension (ordinalLeRel α)

/-- The ultrafilter extension `(ordinalLeRel α).ultrafilterExtension` is transitive. -/
theorem isTrans_ultrafilterExtension_ordinalLeRel (α : Ordinal.{w}) :
    (ordinalLeRel α).ultrafilterExtension.IsTrans :=
  SetRel.instIsTransUltrafilterExtension (ordinalLeRel α)

/-- The ultrafilter extension `(ordinalLeRel α).ultrafilterExtension` is total (connected). -/
theorem ultrafilterExtension_ordinalLeRel_total (α : Ordinal.{w}) :
    ∀ u v : Ultrafilter α.ToType,
      (u, v) ∈ (ordinalLeRel α).ultrafilterExtension ∨
        (v, u) ∈ (ordinalLeRel α).ultrafilterExtension :=
  SetRel.ultrafilterExtension_total (ordinalLeRel_total α)

end OrdinalFrameOrder

section FirstOrderNonEquivalence

open FirstOrder FirstOrder.Language

universe w

/-- The first-order `Language.graph` sentence $\exists x\,\forall y\, R(y, x)$ expressing the
existence of a greatest element. -/
def existsGreatestGraphSentence : FirstOrder.Language.graph.Sentence :=
  ∃' ∀' (adj.boundedFormula₂ (&1) (&0))

/-- Definitional expansion of `existsGreatestGraphSentence`. -/
lemma existsGreatestGraphSentence_def :
    existsGreatestGraphSentence = ∃' ∀' (adj.boundedFormula₂ (&1) (&0)) := rfl

/-- Realization characterization of `existsGreatestGraphSentence` on any `SetRel`-induced graph
structure. -/
theorem realize_existsGreatestGraphSentence_iff {W : Type w} (R : SetRel W W) :
    @Sentence.Realize _ W R.toGraphStructure existsGreatestGraphSentence ↔
      ∃ x : W, ∀ y : W, (y, x) ∈ R := by
  let _ := R.toGraphStructure
  change Formula.Realize existsGreatestGraphSentence (default : Empty → W) ↔ _
  simp only [existsGreatestGraphSentence, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_rel₂]
  refine exists_congr fun x ↦ forall_congr' fun y ↦ ?_
  change (y, x) ∈ R ↔ (y, x) ∈ R
  rfl

/-- For any limit ordinal $\alpha$, the frame $\mathcal{A}_\alpha = \langle \alpha, \le \rangle$
has no greatest element, so `existsGreatestGraphSentence` fails in
`(ordinalLeRel α).toGraphStructure`. -/
theorem not_realize_existsGreatestGraphSentence_ordinalLeRel {α : Ordinal.{w}}
    (hα : Order.IsSuccLimit α) :
    ¬ @Sentence.Realize _ α.ToType (ordinalLeRel α).toGraphStructure
        existsGreatestGraphSentence := by
  rw [realize_existsGreatestGraphSentence_iff]
  have hnomax : NoMaxOrder α.ToType := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact hα.isSuccPrelimit
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := exists_gt x
  exact absurd (hx y) hy.not_ge

/-- Any ultrafilter $u$ extending `Filter.atTop` on `α.ToType` is accessible from every ultrafilter
$v$ in `(ordinalLeRel α).ultrafilterExtension`. -/
private lemma atTopUltrafilter_mem_ultrafilterExtension {α : Ordinal.{w}}
    (hα : Order.IsSuccLimit α) (v : Ultrafilter α.ToType) :
    let _ : Nonempty α.ToType := Ordinal.nonempty_toType_iff.mpr hα.ne_bot
    (v, Ultrafilter.of (Filter.atTop : Filter α.ToType)) ∈
      (ordinalLeRel α).ultrafilterExtension := by
  have _ : Nonempty α.ToType := Ordinal.nonempty_toType_iff.mpr hα.ne_bot
  let u : Ultrafilter α.ToType := Ultrafilter.of (Filter.atTop : Filter α.ToType)
  rw [SetRel.mem_ultrafilterExtension_iff]
  intro X hX
  have hpred : (ordinalLeRel α).pred X = Set.univ := by
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    have hIci : Set.Ici y ∈ u := Ultrafilter.of_le _ (Filter.Ici_mem_atTop y)
    obtain ⟨s, hsX, hsy⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hX hIci)
    exact SetRel.mem_pred_iff.mpr ⟨s, hsX, hsy⟩
  rw [hpred]
  exact Filter.univ_mem

/-- For any limit ordinal $\alpha$, `(ordinalLeRel α).ultrafilterExtension.toGraphStructure`
realizes `existsGreatestGraphSentence`, via any ultrafilter extending `Filter.atTop`. -/
theorem realize_existsGreatestGraphSentence_ultrafilterExtension {α : Ordinal.{w}}
    (hα : Order.IsSuccLimit α) :
    @Sentence.Realize _ (Ultrafilter α.ToType)
      (ordinalLeRel α).ultrafilterExtension.toGraphStructure existsGreatestGraphSentence := by
  have _ : Nonempty α.ToType := Ordinal.nonempty_toType_iff.mpr hα.ne_bot
  rw [realize_existsGreatestGraphSentence_iff]
  exact ⟨Ultrafilter.of (Filter.atTop : Filter α.ToType),
    fun v ↦ atTopUltrafilter_mem_ultrafilterExtension hα v⟩

/-- For any limit ordinal $\alpha$, the first-order graph structures
`(ordinalLeRel α).toGraphStructure` and `(ordinalLeRel α).ultrafilterExtension.toGraphStructure`
are not elementarily equivalent. -/
theorem not_elementarilyEquivalent_ordinalLeRel_ultrafilterExtension {α : Ordinal.{w}}
    (hα : Order.IsSuccLimit α) :
    ¬ @FirstOrder.Language.ElementarilyEquivalent FirstOrder.Language.graph
        α.ToType (Ultrafilter α.ToType)
        (ordinalLeRel α).toGraphStructure
        (ordinalLeRel α).ultrafilterExtension.toGraphStructure := by
  intro heqv
  have hiff := (@FirstOrder.Language.elementarilyEquivalent_iff FirstOrder.Language.graph
    α.ToType (Ultrafilter α.ToType) (ordinalLeRel α).toGraphStructure
    (ordinalLeRel α).ultrafilterExtension.toGraphStructure).mp heqv existsGreatestGraphSentence
  exact not_realize_existsGreatestGraphSentence_ordinalLeRel hα
    (hiff.mpr (realize_existsGreatestGraphSentence_ultrafilterExtension hα))

end FirstOrderNonEquivalence

section FrameLogicEquality

universe u w w₁

/-- The canonical $\mathbf{S4.3}$ filtration relation on `R.FiltrationQuotient V S`, requiring
preservation of $\Box$-formulas forward and $\Diamond$-formulas backward. -/
private def s43Filtration {K : Type u} {W : Type w} (R : SetRel W W) (V : K → Set W)
    (S : Set (ModalFormula K)) :
    SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S) :=
  {p | ∀ u v : W, R.filtrationProj V S u = p.1 → R.filtrationProj V S v = p.2 →
    (∀ χ : ModalFormula K, χ.box ∈ S → χ.box.Satisfies R V u → χ.box.Satisfies R V v) ∧
      (∀ χ : ModalFormula K, χ.dia ∈ S → χ.dia.Satisfies R V v → χ.dia.Satisfies R V u)}

private lemma mem_s43Filtration_proj_iff {K : Type u} {W : Type w} {R : SetRel W W}
    {V : K → Set W} {S : Set (ModalFormula K)} {u v : W} :
    (R.filtrationProj V S u, R.filtrationProj V S v) ∈ s43Filtration R V S ↔
      (∀ χ : ModalFormula K, χ.box ∈ S → χ.box.Satisfies R V u → χ.box.Satisfies R V v) ∧
        (∀ χ : ModalFormula K, χ.dia ∈ S → χ.dia.Satisfies R V v → χ.dia.Satisfies R V u) := by
  refine ⟨fun h ↦ h u v rfl rfl, fun ⟨hbox, hdia⟩ u' v' hu' hv' ↦ ?_⟩
  have hu := SetRel.filtrationProj_eq_iff.mp hu'
  have hv := SetRel.filtrationProj_eq_iff.mp hv'
  refine ⟨fun χ hχ hsat ↦ ?_, fun χ hχ hsat ↦ ?_⟩
  · exact (hv χ.box hχ).mpr (hbox χ hχ ((hu χ.box hχ).mp hsat))
  · exact (hu χ.dia hχ).mpr (hdia χ hχ ((hv χ.dia hχ).mp hsat))

private lemma isRefl_s43Filtration {K : Type u} {W : Type w} (R : SetRel W W) (V : K → Set W)
    (S : Set (ModalFormula K)) : (s43Filtration R V S).IsRefl where
  refl q := by
    obtain ⟨u, rfl⟩ := R.filtrationProj_surjective V S q
    exact mem_s43Filtration_proj_iff.mpr ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

private lemma isTrans_s43Filtration {K : Type u} {W : Type w} (R : SetRel W W) (V : K → Set W)
    (S : Set (ModalFormula K)) : (s43Filtration R V S).IsTrans where
  trans q₁ q₂ q₃ h₁₂ h₂₃ := by
    obtain ⟨u, rfl⟩ := R.filtrationProj_surjective V S q₁
    obtain ⟨v, rfl⟩ := R.filtrationProj_surjective V S q₂
    obtain ⟨z, rfl⟩ := R.filtrationProj_surjective V S q₃
    obtain ⟨hb₁, hd₁⟩ := mem_s43Filtration_proj_iff.mp h₁₂
    obtain ⟨hb₂, hd₂⟩ := mem_s43Filtration_proj_iff.mp h₂₃
    exact mem_s43Filtration_proj_iff.mpr
      ⟨fun χ hχ h ↦ hb₂ χ hχ (hb₁ χ hχ h), fun χ hχ h ↦ hd₁ χ hχ (hd₂ χ hχ h)⟩

private lemma s43Filtration_isFiltration {K : Type u} {W : Type w} (R : SetRel W W) [R.IsRefl]
    [R.IsTrans] (V : K → Set W) (S : Set (ModalFormula K)) :
    R.IsFiltration V S (s43Filtration R V S) := by
  rw [SetRel.isFiltration_iff]
  refine ⟨fun u v huv ↦ ?_, fun u v huv χ hbox hsat ↦ ?_, fun u v huv χ hdia hsat ↦ ?_⟩
  · refine mem_s43Filtration_proj_iff.mpr ⟨fun χ _ hbox z hvz ↦ ?_, fun χ _ hdia ↦ ?_⟩
    · exact ModalFormula.satisfies_box.mp hbox z (R.trans huv hvz)
    · obtain ⟨z, hvz, hχz⟩ := ModalFormula.satisfies_dia.mp hdia
      exact ModalFormula.satisfies_dia.mpr ⟨z, R.trans huv hvz, hχz⟩
  · exact ModalFormula.satisfies_box.mp
      ((mem_s43Filtration_proj_iff.mp huv).1 χ hbox hsat) v (R.refl v)
  · exact (mem_s43Filtration_proj_iff.mp huv).2 χ hdia
      (ModalFormula.satisfies_dia.mpr ⟨v, R.refl v, hsat⟩)

private lemma s43Filtration_total {K : Type u} {W : Type w} {R : SetRel W W} [R.IsRefl]
    [R.IsTrans] (hR : ∀ u v : W, (u, v) ∈ R ∨ (v, u) ∈ R) (V : K → Set W)
    (S : Set (ModalFormula K)) :
    ∀ q₁ q₂ : R.FiltrationQuotient V S,
      (q₁, q₂) ∈ s43Filtration R V S ∨ (q₂, q₁) ∈ s43Filtration R V S := by
  intro q₁ q₂
  obtain ⟨u, rfl⟩ := R.filtrationProj_surjective V S q₁
  obtain ⟨v, rfl⟩ := R.filtrationProj_surjective V S q₂
  have hforth := (s43Filtration_isFiltration R V S).1
  exact (hR u v).elim (fun h ↦ Or.inl (hforth u v h)) (fun h ↦ Or.inr (hforth v u h))

/-- Natural number corresponding to an ordinal below $\omega$. -/
private noncomputable def ordToNat (o : Ordinal.{w}) : ℕ :=
  if h : o < (Ordinal.omega0 : Ordinal.{w}) then
    Classical.choose (Ordinal.lt_omega0.mp h)
  else 0

private lemma natCast_ordToNat {o : Ordinal.{w}} (h : o < (Ordinal.omega0 : Ordinal.{w})) :
    (ordToNat o : Ordinal.{w}) = o := by
  dsimp [ordToNat]
  rw [dite_eq_left h]
  exact (Classical.choose_spec (Ordinal.lt_omega0.mp h)).symm

private lemma ordToNat_natCast (n : ℕ) : ordToNat (n : Ordinal.{w}) = n :=
  Nat.cast_injective (natCast_ordToNat (Ordinal.natCast_lt_omega0 n))

private lemma add_natCast_lt_of_isSuccLimit {α β : Ordinal.{w}}
    (hα : Order.IsSuccLimit α) (hβ : β < α) (d : ℕ) : β + (d : Ordinal.{w}) < α := by
  induction d with
  | zero => simpa using hβ
  | succ d ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact hα.succ_lt ih

private lemma add_natCast_div_omega0 (β : Ordinal.{w}) (d : ℕ) :
    (β + (d : Ordinal.{w})) / Ordinal.omega0 = β / Ordinal.omega0 := by
  let r : ℕ := ordToNat (β % Ordinal.omega0)
  have hr : (r : Ordinal.{w}) = β % Ordinal.omega0 :=
    natCast_ordToNat (Ordinal.mod_lt β Ordinal.omega0_ne_zero)
  have hdecomp : β + (d : Ordinal.{w}) = Ordinal.omega0 * (β / Ordinal.omega0) + ↑(r + d) := by
    rw [Nat.cast_add, ← add_assoc, hr, Ordinal.div_add_mod]
  rw [hdecomp, Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 _), add_zero]

private lemma ordToNat_add_natCast_mod_omega0 (β : Ordinal.{w}) (d : ℕ) :
    ordToNat ((β + (d : Ordinal.{w})) % Ordinal.omega0) = ordToNat (β % Ordinal.omega0) + d := by
  let r : ℕ := ordToNat (β % Ordinal.omega0)
  have hr : (r : Ordinal.{w}) = β % Ordinal.omega0 :=
    natCast_ordToNat (Ordinal.mod_lt β Ordinal.omega0_ne_zero)
  have hdecomp : β + (d : Ordinal.{w}) = Ordinal.omega0 * (β / Ordinal.omega0) + ↑(r + d) := by
    rw [Nat.cast_add, ← add_assoc, hr, Ordinal.div_add_mod]
  rw [hdecomp, Ordinal.mul_add_mod_self,
    Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 _), ordToNat_natCast]

private def mutualReachSetoid {Q : Type w₁} (R : SetRel Q Q) [R.IsRefl] [R.IsTrans] :
    Setoid Q where
  r x y := (x, y) ∈ R ∧ (y, x) ∈ R
  iseqv :=
    ⟨fun x ↦ ⟨R.refl x, R.refl x⟩, fun h ↦ ⟨h.2, h.1⟩,
      fun h₁ h₂ ↦ ⟨R.trans h₁.1 h₂.1, R.trans h₂.2 h₁.2⟩⟩

private lemma exists_surjective_isFrameBoundedMorphism_ordinalLeRel_of_finite_total_preorder
    {α : Ordinal.{w}} (hα_lim : Order.IsSuccLimit α) (hα_omega : Ordinal.omega0 ^ 2 ≤ α)
    {Q : Type w₁} [Finite Q] [Nonempty Q] (R₂ : SetRel Q Q) [R₂.IsRefl] [R₂.IsTrans]
    (hR₂ : ∀ x y : Q, (x, y) ∈ R₂ ∨ (y, x) ∈ R₂) :
    ∃ f : α.ToType → Q,
      (ordinalLeRel α).IsFrameBoundedMorphism R₂ f ∧ Function.Surjective f := by
  classical
  let S : Setoid Q := mutualReachSetoid R₂
  let C : Type w₁ := Quotient S
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Nonempty C := ⟨Quotient.mk S (Classical.arbitrary Q)⟩
  let _ : LE C := ⟨Quotient.lift₂ (fun x y ↦ (x, y) ∈ R₂) fun x₁ x₂ y₁ y₂ hx hy ↦
    propext ⟨fun h ↦ R₂.trans hx.2 (R₂.trans h hy.1),
      fun h ↦ R₂.trans hx.1 (R₂.trans h hy.2)⟩⟩
  let _ : LinearOrder C :=
    { le_refl := fun c ↦ Quotient.inductionOn c fun x ↦ R₂.refl x
      le_trans := fun a b c ↦ Quotient.inductionOn₃ a b c fun x y z ↦ R₂.trans
      le_antisymm := fun a b ↦ Quotient.inductionOn₂ a b fun x y hxy hyx ↦
        Quotient.sound ⟨hxy, hyx⟩
      le_total := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ hR₂ x y
      toDecidableLE := Classical.decRel _ }
  let m : ℕ := Fintype.card C
  have hm : 0 < m := Fintype.card_pos
  let eC : Fin m ≃o C := Fintype.orderIsoFinOfCardEq C rfl
  let clus : Q → Fin m := fun q ↦ eC.symm (Quotient.mk S q)
  have hclus_iff : ∀ x y : Q, clus x ≤ clus y ↔ (x, y) ∈ R₂ := fun x y ↦ by
    change eC.symm (Quotient.mk S x) ≤ eC.symm (Quotient.mk S y) ↔ (x, y) ∈ R₂
    rw [eC.symm.le_iff_le]
    rfl
  let Fiber (j : Fin m) : Type w₁ := {q : Q // clus q = j}
  have hFiber_ne (j : Fin m) : Nonempty (Fiber j) := by
    obtain ⟨q, hq⟩ := Quotient.mk_surjective (eC j)
    exact ⟨⟨q, by simp [clus, hq]⟩⟩
  let _ (j : Fin m) : Fintype (Fiber j) := Fintype.ofFinite (Fiber j)
  let k (j : Fin m) : ℕ := Fintype.card (Fiber j)
  have hk (j : Fin m) : 0 < k j := @Fintype.card_pos (Fiber j) _ (hFiber_ne j)
  let eF (j : Fin m) : Fiber j ≃ Fin (k j) := Fintype.equivFin (Fiber j)
  let elem (j : Fin m) (n : ℕ) : Q := ((eF j).symm ⟨n % k j, Nat.mod_lt n (hk j)⟩).1
  have helem_clus (j : Fin m) (n : ℕ) : clus (elem j n) = j :=
    ((eF j).symm ⟨n % k j, Nat.mod_lt n (hk j)⟩).2
  let helem_fin (j : Fin m) (n : ℕ) (i : Fin (k j)) (hn : n % k j = i.1) :
      elem j n = ((eF j).symm i).1 := by
    have hfin : (⟨n % k j, Nat.mod_lt n (hk j)⟩ : Fin (k j)) = i := Fin.ext hn
    dsimp [elem]
    rw [hfin]
  have helem_eq (q : Q) : elem (clus q) (eF (clus q) ⟨q, rfl⟩).1 = q := by
    let i : Fin (k (clus q)) := eF (clus q) ⟨q, rfl⟩
    rw [helem_fin (clus q) i.1 i (Nat.mod_eq_of_lt i.isLt)]
    exact congrArg Subtype.val ((eF (clus q)).symm_apply_apply ⟨q, rfl⟩)
  let clusterIdx (β : Ordinal.{w}) : Fin m :=
    if hq : β / Ordinal.omega0 < ((m - 1 : ℕ) : Ordinal.{w}) then
      ⟨ordToNat (β / Ordinal.omega0), by
        have hlt : ordToNat (β / Ordinal.omega0) < m - 1 := by
          rw [← Nat.cast_lt (α := Ordinal.{w}),
            natCast_ordToNat (hq.trans (Ordinal.natCast_lt_omega0 _))]
          exact hq
        omega⟩
    else
      ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hcluster_mono {β₁ β₂ : Ordinal.{w}} (hle : β₁ ≤ β₂) :
      clusterIdx β₁ ≤ clusterIdx β₂ := by
    have hdiv : β₁ / Ordinal.omega0 ≤ β₂ / Ordinal.omega0 :=
      Ordinal.div_le_left hle Ordinal.omega0
    dsimp [clusterIdx]
    split_ifs with h₁ h₂ h₂
    · simp only [Fin.mk_le_mk, ← Nat.cast_le (α := Ordinal.{w}),
        natCast_ordToNat (h₁.trans (Ordinal.natCast_lt_omega0 _)),
        natCast_ordToNat (h₂.trans (Ordinal.natCast_lt_omega0 _))]
      exact hdiv
    · simp only [Fin.mk_le_mk]
      have hlt : ordToNat (β₁ / Ordinal.omega0) < m - 1 := by
        rw [← Nat.cast_lt (α := Ordinal.{w}),
          natCast_ordToNat (h₁.trans (Ordinal.natCast_lt_omega0 _))]
        exact h₁
      exact Nat.le_of_lt hlt
    · exfalso
      exact h₁ (hdiv.trans_lt h₂)
    · exact le_rfl
  have hcluster_div_lt {β : Ordinal.{w}} {j : Fin m} (hj : clusterIdx β < j) :
      β / Ordinal.omega0 < (j.1 : Ordinal.{w}) := by
    dsimp [clusterIdx] at hj
    split_ifs at hj with hq
    · change ordToNat (β / Ordinal.omega0) < j.1 at hj
      rw [← Nat.cast_lt (α := Ordinal.{w}),
        natCast_ordToNat (hq.trans (Ordinal.natCast_lt_omega0 _))] at hj
      exact hj
    · exfalso
      have hjlt : j.1 < m := j.isLt
      change m - 1 < j.1 at hj
      omega
  have hcluster_mul_add (j : Fin m) (n : ℕ) :
      clusterIdx (Ordinal.omega0 * (j.1 : Ordinal.{w}) + (n : Ordinal.{w})) = j := by
    have hdiv : (Ordinal.omega0 * (j.1 : Ordinal.{w}) + (n : Ordinal.{w})) / Ordinal.omega0 =
        (j.1 : Ordinal.{w}) := by
      rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
        Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero]
    dsimp [clusterIdx]
    split_ifs with hlt
    · apply Fin.ext
      dsimp only
      rw [hdiv, ordToNat_natCast]
    · apply Fin.ext
      dsimp only
      rw [hdiv] at hlt
      have hge : m - 1 ≤ j.1 := by
        rwa [← Nat.cast_le (α := Ordinal.{w}), ← not_lt]
      have hjlt : j.1 < m := j.isLt
      omega
  have hmul_add_lt_alpha (j : Fin m) (n : ℕ) :
      Ordinal.omega0 * (j.1 : Ordinal.{w}) + (n : Ordinal.{w}) < α := by
    have h1 : Ordinal.omega0 * (j.1 : Ordinal.{w}) + (n : Ordinal.{w}) <
        Ordinal.omega0 * (j.1 : Ordinal.{w}) + Ordinal.omega0 :=
      (add_lt_add_iff_left (Ordinal.omega0 * (j.1 : Ordinal.{w}))).mpr (Ordinal.natCast_lt_omega0 n)
    have h2 : Ordinal.omega0 * (j.1 : Ordinal.{w}) + Ordinal.omega0 =
        Ordinal.omega0 * ((j.1 + 1 : ℕ) : Ordinal.{w}) := by
      rw [Nat.cast_add_one, mul_add_one]
    have h3 : Ordinal.omega0 * ((j.1 + 1 : ℕ) : Ordinal.{w}) ≤
        Ordinal.omega0 * (m : Ordinal.{w}) := by
      gcongr
      exact Nat.cast_le.mpr j.isLt
    have h4 : Ordinal.omega0 * (m : Ordinal.{w}) <
        (Ordinal.omega0 : Ordinal.{w}) * Ordinal.omega0 :=
      (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 m)
    rw [← pow_two] at h4
    exact ((h1.trans_eq h2).trans_le h3).trans (h4.trans_le hα_omega)
  let f : α.ToType → Q :=
    fun x ↦ elem (clusterIdx x.toOrd.1) (ordToNat (x.toOrd.1 % Ordinal.omega0))
  refine ⟨f, (SetRel.isFrameBoundedMorphism_iff).mpr ⟨fun x y hxy ↦ ?_, fun x q' hxq' ↦ ?_⟩,
    fun q' ↦ ?_⟩
  · rw [← hclus_iff]
    change clus (elem (clusterIdx x.toOrd.1) _) ≤ clus (elem (clusterIdx y.toOrd.1) _)
    rw [helem_clus, helem_clus]
    exact hcluster_mono ((Ordinal.ToType.mk.symm.le_iff_le).mpr hxy)
  · have hcle : clusterIdx x.toOrd.1 ≤ clus q' := by
      rw [← hclus_iff] at hxq'
      simpa [f, helem_clus] using hxq'
    let j₂ : Fin m := clus q'
    let i : Fin (k j₂) := eF j₂ ⟨q', rfl⟩
    rcases lt_or_eq_of_le hcle with hlt | heq
    · let γ : Ordinal.{w} := Ordinal.omega0 * (j₂.1 : Ordinal.{w}) + (i.1 : Ordinal.{w})
      have hγ_lt : γ < α := hmul_add_lt_alpha j₂ i.1
      have hβ_lt_γ : x.toOrd.1 ≤ γ := by
        have hdiv_lt : x.toOrd.1 / Ordinal.omega0 < (j₂.1 : Ordinal.{w}) := hcluster_div_lt hlt
        have hsucc : Order.succ (x.toOrd.1 / Ordinal.omega0) ≤ (j₂.1 : Ordinal.{w}) :=
          Order.succ_le_of_lt hdiv_lt
        have hmul : Ordinal.omega0 * Order.succ (x.toOrd.1 / Ordinal.omega0) ≤
            Ordinal.omega0 * (j₂.1 : Ordinal.{w}) := by gcongr
        exact ((Ordinal.lt_mul_succ_div x.toOrd.1 Ordinal.omega0_ne_zero).le.trans hmul).trans
          le_self_add
      let y : α.ToType := Ordinal.ToType.mk ⟨γ, hγ_lt⟩
      have hy_ord : y.toOrd.1 = γ := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      refine ⟨y, ?_, ?_⟩
      · rw [mem_ordinalLeRel_iff, ← Ordinal.ToType.mk.symm.le_iff_le]
        change x.toOrd ≤ y.toOrd
        rw [← Subtype.coe_le_coe, hy_ord]
        exact hβ_lt_γ
      · have hmod : γ % Ordinal.omega0 = (i.1 : Ordinal.{w}) := by
          dsimp [γ]
          rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 i.1)]
        dsimp [f]
        rw [hy_ord, hcluster_mul_add j₂ i.1, hmod, ordToNat_natCast]
        exact helem_eq q'
    · let r : ℕ := ordToNat (x.toOrd.1 % Ordinal.omega0)
      let d : ℕ := (i.1 + k j₂ - r % k j₂) % k j₂
      let γ : Ordinal.{w} := x.toOrd.1 + (d : Ordinal.{w})
      have hγ_lt : γ < α := add_natCast_lt_of_isSuccLimit hα_lim x.toOrd.2 d
      let y : α.ToType := Ordinal.ToType.mk ⟨γ, hγ_lt⟩
      have hy_ord : y.toOrd.1 = γ := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      refine ⟨y, ?_, ?_⟩
      · rw [mem_ordinalLeRel_iff, ← Ordinal.ToType.mk.symm.le_iff_le]
        change x.toOrd ≤ y.toOrd
        rw [← Subtype.coe_le_coe, hy_ord]
        exact le_self_add
      · have hclus_y : clusterIdx γ = j₂ := by
          dsimp [clusterIdx]
          simp only [γ, add_natCast_div_omega0]
          simpa [clusterIdx] using heq
        have hmod_y : ordToNat (γ % Ordinal.omega0) = r + d :=
          ordToNat_add_natCast_mod_omega0 x.toOrd.1 d
        have hrem : (r + d) % k j₂ = i.1 := by
          have hr_mod : r % k j₂ < k j₂ := Nat.mod_lt r (hk j₂)
          have hi_lt : i.1 < k j₂ := i.isLt
          dsimp [d]
          rw [Nat.add_mod, Nat.mod_mod]
          nth_rw 1 [← Nat.mod_mod r (k j₂)]
          rw [← Nat.add_mod (r % k j₂) _ (k j₂)]
          have hsum : r % k j₂ + (i.1 + k j₂ - r % k j₂) = i.1 + k j₂ := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        dsimp [f]
        rw [hy_ord, hclus_y, hmod_y, helem_fin j₂ (r + d) i hrem]
        exact congrArg Subtype.val ((eF j₂).symm_apply_apply ⟨q', rfl⟩)
  · let j₂ : Fin m := clus q'
    let i : Fin (k j₂) := eF j₂ ⟨q', rfl⟩
    let γ : Ordinal.{w} := Ordinal.omega0 * (j₂.1 : Ordinal.{w}) + (i.1 : Ordinal.{w})
    have hγ_lt : γ < α := hmul_add_lt_alpha j₂ i.1
    let y : α.ToType := Ordinal.ToType.mk ⟨γ, hγ_lt⟩
    refine ⟨y, ?_⟩
    have hy_ord : y.toOrd.1 = γ := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    have hmod : γ % Ordinal.omega0 = (i.1 : Ordinal.{w}) := by
      dsimp [γ]
      rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 i.1)]
    dsimp [f]
    rw [hy_ord, hcluster_mul_add j₂ i.1, hmod, ordToNat_natCast]
    exact helem_eq q'

/-- Unconditional modal frame-logic equality (without Bull's theorem): for every propositional
variable type $K$ and every limit ordinal $\alpha \ge \omega^2$, the modal frame logic of
`(ordinalLeRel α).ultrafilterExtension` coincides with the modal frame logic of `ordinalLeRel α`.
-/
theorem frameLogic_ordinalLeRel_eq_ultrafilterExtension (K : Type u) {α : Ordinal.{w}}
    (hα_lim : Order.IsSuccLimit α) (hα_omega : Ordinal.omega0 ^ 2 ≤ α) :
    ModalFormula.frameLogic K (ordinalLeRel α).ultrafilterExtension =
      ModalFormula.frameLogic K (ordinalLeRel α) := by
  refine Set.Subset.antisymm (ModalFormula.frameLogic_ultrafilterExtension_subset (ordinalLeRel α))
    fun φ hφ ↦ ?_
  by_contra hnot
  rw [ModalFormula.mem_frameLogic_iff, ModalFormula.validOnFrame_iff] at hnot
  push Not at hnot
  obtain ⟨V, u₀, hunsat⟩ := hnot
  let R_ue := (ordinalLeRel α).ultrafilterExtension
  have _ : R_ue.IsRefl := isRefl_ultrafilterExtension_ordinalLeRel α
  have _ : R_ue.IsTrans := isTrans_ultrafilterExtension_ordinalLeRel α
  let S : Set (ModalFormula K) := {ψ | ψ ∈ φ.subformulaList}
  have hSc : ModalFormula.IsSubformulaClosed S :=
    ModalFormula.isSubformulaClosed_setOf_mem_subformulaList φ
  have hSf : S.Finite := ModalFormula.finite_setOf_mem_subformulaList φ
  let Q := R_ue.FiltrationQuotient V S
  have _ : Finite Q := R_ue.finite_filtrationQuotient_of_finite V hSf
  have _ : Nonempty Q := ⟨R_ue.filtrationProj V S u₀⟩
  let R_F := s43Filtration R_ue V S
  have _ : R_F.IsRefl := isRefl_s43Filtration R_ue V S
  have _ : R_F.IsTrans := isTrans_s43Filtration R_ue V S
  have hR_F_tot : ∀ q₁ q₂ : Q, (q₁, q₂) ∈ R_F ∨ (q₂, q₁) ∈ R_F :=
    s43Filtration_total (ultrafilterExtension_ordinalLeRel_total α) V S
  have hfilt : R_ue.IsFiltration V S R_F := s43Filtration_isFiltration R_ue V S
  have hunsat_F : ¬ φ.Satisfies R_F (R_ue.filtrationVal V S) (R_ue.filtrationProj V S u₀) := by
    rwa [hfilt.satisfies_iff hSc φ.self_mem_subformulaList u₀]
  have hnot_F : φ ∉ ModalFormula.frameLogic K R_F := fun hvalid ↦
    hunsat_F (hvalid (R_ue.filtrationVal V S) (R_ue.filtrationProj V S u₀))
  obtain ⟨f, hbm, hsurj⟩ :=
    exists_surjective_isFrameBoundedMorphism_ordinalLeRel_of_finite_total_preorder
      hα_lim hα_omega R_F hR_F_tot
  exact hnot_F (hbm.frameLogic_subset_of_surjective hsurj hφ)

end FrameLogicEquality

section MinimalWitness

universe u w

/-- The ordinal $\omega^2$ is a limit ordinal in every universe. -/
theorem isSuccLimit_omega0_sq : Order.IsSuccLimit ((Ordinal.omega0 : Ordinal.{w}) ^ 2) := by
  rw [pow_two]
  exact Ordinal.isSuccLimit_mul_right Ordinal.omega0_pos Ordinal.isSuccLimit_omega0

/-- Concrete benchmark instance at $\alpha = \omega^2$: $\mathcal{A}_{\omega^2}$ and
$\mathcal{A}_{\omega^2}^{\mathrm{ue}}$ are not elementarily equivalent. -/
theorem not_elementarilyEquivalent_omega0_sq :
    ¬ @FirstOrder.Language.ElementarilyEquivalent FirstOrder.Language.graph
        ((Ordinal.omega0 : Ordinal.{w}) ^ 2).ToType
        (Ultrafilter ((Ordinal.omega0 : Ordinal.{w}) ^ 2).ToType)
        (ordinalLeRel (Ordinal.omega0 ^ 2)).toGraphStructure
        (ordinalLeRel (Ordinal.omega0 ^ 2)).ultrafilterExtension.toGraphStructure :=
  not_elementarilyEquivalent_ordinalLeRel_ultrafilterExtension isSuccLimit_omega0_sq

/-- Concrete benchmark instance at $\alpha = \omega^2$:
$\Lambda(\mathcal{A}_{\omega^2}^{\mathrm{ue}}) = \Lambda(\mathcal{A}_{\omega^2})$. -/
theorem frameLogic_omega0_sq_eq_ultrafilterExtension (K : Type u) :
    ModalFormula.frameLogic K
        (ordinalLeRel (Ordinal.omega0 ^ 2 : Ordinal.{w})).ultrafilterExtension =
      ModalFormula.frameLogic K (ordinalLeRel (Ordinal.omega0 ^ 2 : Ordinal.{w})) :=
  frameLogic_ordinalLeRel_eq_ultrafilterExtension K isSuccLimit_omega0_sq le_rfl

end MinimalWitness

end Papers.arxiv_2502_09451
