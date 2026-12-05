module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Menchón, Ricardo O. Rodriguez,
   "Twist-structures isomorphic to modal Nelson lattices", arXiv:2504.08109,
   https://arxiv.org/abs/2504.08109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Heyting.Regular

/-!
# Modal Heyting Algebras and Subvarieties

This module formalizes Section 3, the 5-element non-monotone modal Heyting
algebra of Example 1 / Figure 1, and the modal Heyting subvariety predicates of
Section 5 from Paula Menchón and Ricardo O.
Rodriguez, *Twist-structures isomorphic to modal Nelson lattices* (`arXiv:2504.08109`,
`articuloversionfinal__1_.tex`).

## Main declarations

- `Papers.arxiv_2504_08109.ModalHeytingAlgebra`: variety $\mathcal{MH}$ of Heyting algebras
  equipped with unary operators $\square, \Diamond$ satisfying
  $\square a \wedge \Diamond(\neg a \wedge b) = \bot$ (`\label{ModalHeytingAlgebra}`, eq. `(mH)`).
- `Papers.arxiv_2504_08109.modalHeyting_eq_iff_quasiEq`: equivalence between equation `(mH)` and
  quasi-equation `(mH')` ($a \wedge b = \bot \implies \square a \wedge \Diamond b = \bot$).
- `Papers.arxiv_2504_08109.deadEndModalHeyting`: dead-end Kripke modal Heyting algebra with
  $\square a = \top$ and $\Diamond a = \bot$.
- `Papers.arxiv_2504_08109.IsNormalModalHeyting`,
  `Papers.arxiv_2504_08109.IsRelationalModalHeyting`,
  `Papers.arxiv_2504_08109.IsModalDenseCompatible`, and
  `Papers.arxiv_2504_08109.IsCrispWitnessed`: normal, relational, dense-compatible
  `(N1)`/`(N2)`, and crisp-witnessed subvarieties, together with derivations of `(mH')`,
  monotonicity, and binary-meet preservation from `(mH1)`–`(mH3)`.
- `Papers.arxiv_2504_08109.ModalHeytingHom` and `Papers.arxiv_2504_08109.ModalHeytingEquiv`:
  bundled homomorphisms and isomorphisms of modal Heyting algebras.
- `Papers.arxiv_2504_08109.Fig1Heyting`: the concrete 5-element non-Boolean modal Heyting
  algebra of Figure 1 with non-monotone operators `fig1Box` and `fig1Diamond`.

## Axiom profile & errata

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_08109

/-! ### Variety of Modal Heyting Algebras -/

/-- A modal Heyting algebra is a Heyting algebra equipped with unary modal operators `box`
($\square$) and `diamond` ($\Diamond$) satisfying $\square a \wedge \Diamond (a^c \wedge b) =
\bot$ for all $a, b$. -/
class ModalHeytingAlgebra (H : Type*) extends HeytingAlgebra H where
  /-- The unary necessity operator $\square$. -/
  box : H → H
  /-- The unary possibility operator $\Diamond$. -/
  diamond : H → H
  /-- The modal Heyting interaction identity $\square a \wedge \Diamond (a^c \wedge b) = \bot$. -/
  box_inf_diamond_compl_inf_eq_bot : ∀ a b : H, box a ⊓ diamond (aᶜ ⊓ b) = ⊥

/-- Equivalence between the equational axiom $\square a \wedge \Diamond (a^c \wedge b) = \bot$ and
the quasi-equation $a \wedge b = \bot \implies \square a \wedge \Diamond b = \bot$ on any Heyting
algebra equipped with unary operators. -/
theorem modalHeyting_eq_iff_quasiEq {H : Type*} [HeytingAlgebra H] (box diamond : H → H) :
    (∀ a b : H, box a ⊓ diamond (aᶜ ⊓ b) = ⊥) ↔
      (∀ a b : H, a ⊓ b = ⊥ → box a ⊓ diamond b = ⊥) := by
  constructor
  · intro hmH a b hab
    have hb : b ≤ aᶜ := le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hab)
    rw [← inf_eq_right.mpr hb]
    exact hmH a b
  · intro hmH' a b
    apply hmH'
    rw [← inf_assoc, inf_compl_eq_bot, bot_inf_eq]

namespace ModalHeytingAlgebra

section General

variable {H : Type*} [ModalHeytingAlgebra H]

@[simp, grind =] theorem box_inf_diamond_compl_inf (a b : H) : box a ⊓ diamond (aᶜ ⊓ b) = ⊥ :=
  box_inf_diamond_compl_inf_eq_bot a b

/-- Quasi-equational interaction law: disjoint elements map to disjoint modal images. -/
theorem box_inf_diamond_eq_bot {a b : H} (h : a ⊓ b = ⊥) : box a ⊓ diamond b = ⊥ :=
  (modalHeyting_eq_iff_quasiEq (H := H) box diamond).mp box_inf_diamond_compl_inf_eq_bot a b h

theorem disjoint_box_diamond {a b : H} (h : Disjoint a b) : Disjoint (box a) (diamond b) :=
  disjoint_iff.mpr (box_inf_diamond_eq_bot (disjoint_iff.mp h))

@[simp, grind =] theorem box_inf_diamond_compl_eq_bot (a : H) : box a ⊓ diamond aᶜ = ⊥ :=
  box_inf_diamond_eq_bot inf_compl_eq_bot

@[simp, grind =] theorem box_compl_inf_diamond_eq_bot (a : H) : box aᶜ ⊓ diamond a = ⊥ :=
  box_inf_diamond_eq_bot compl_inf_eq_bot

@[simp, grind =] theorem diamond_compl_inf_box_eq_bot (a : H) : diamond aᶜ ⊓ box a = ⊥ := by
  rw [inf_comm, box_inf_diamond_compl_eq_bot]

@[simp, grind =] theorem diamond_inf_box_compl_eq_bot (a : H) : diamond a ⊓ box aᶜ = ⊥ := by
  rw [inf_comm, box_compl_inf_diamond_eq_bot]

theorem diamond_compl_le_compl_box (a : H) : diamond aᶜ ≤ (box a)ᶜ :=
  le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (box_inf_diamond_compl_eq_bot a))

theorem box_compl_le_compl_diamond (a : H) : box aᶜ ≤ (diamond a)ᶜ :=
  le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (box_compl_inf_diamond_eq_bot a))

end General

/-- Construct a `ModalHeytingAlgebra` from unary operators satisfying the quasi-equation
$a \wedge b = \bot \implies \square a \wedge \Diamond b = \bot$. -/
@[instance_reducible]
def ofQuasiEq {H : Type*} [HeytingAlgebra H] (box diamond : H → H)
    (h : ∀ a b : H, a ⊓ b = ⊥ → box a ⊓ diamond b = ⊥) : ModalHeytingAlgebra H where
  toHeytingAlgebra := inferInstance
  box := box
  diamond := diamond
  box_inf_diamond_compl_inf_eq_bot := (modalHeyting_eq_iff_quasiEq box diamond).mpr h

theorem ofQuasiEq_box {H : Type*} [HeytingAlgebra H] (box diamond : H → H)
    (h : ∀ a b : H, a ⊓ b = ⊥ → box a ⊓ diamond b = ⊥) (a : H) :
    @ModalHeytingAlgebra.box H (ofQuasiEq box diamond h) a = box a := by rfl

theorem ofQuasiEq_diamond {H : Type*} [HeytingAlgebra H] (box diamond : H → H)
    (h : ∀ a b : H, a ⊓ b = ⊥ → box a ⊓ diamond b = ⊥) (a : H) :
    @ModalHeytingAlgebra.diamond H (ofQuasiEq box diamond h) a = diamond a := by rfl

end ModalHeytingAlgebra

/-! ### Dead-End Kripke Example and Subvarieties -/

/-- Any Heyting algebra becomes a modal Heyting algebra with constant operators $\square a = \top$
and $\Diamond a = \bot$, corresponding semantically to Kripke worlds without successors. -/
@[instance_reducible]
def deadEndModalHeyting (H : Type*) [HeytingAlgebra H] : ModalHeytingAlgebra H :=
  ModalHeytingAlgebra.ofQuasiEq (fun _ ↦ ⊤) (fun _ ↦ ⊥) (fun _ _ _ ↦ inf_bot_eq ⊤)

theorem deadEndModalHeyting_box {H : Type*} [HeytingAlgebra H] (a : H) :
    @ModalHeytingAlgebra.box H (deadEndModalHeyting H) a = ⊤ := by rfl

theorem deadEndModalHeyting_diamond {H : Type*} [HeytingAlgebra H] (a : H) :
    @ModalHeytingAlgebra.diamond H (deadEndModalHeyting H) a = ⊥ := by rfl

/-- A modal Heyting algebra is *normal* if $\square \top = \top$. -/
def IsNormalModalHeyting (H : Type*) [ModalHeytingAlgebra H] : Prop :=
  ModalHeytingAlgebra.box (⊤ : H) = ⊤

theorem isNormalModalHeyting_def (H : Type*) [ModalHeytingAlgebra H] :
    IsNormalModalHeyting H = (ModalHeytingAlgebra.box (⊤ : H) = ⊤) := by rfl

@[simp, grind =] theorem isNormalModalHeyting_iff {H : Type*} [ModalHeytingAlgebra H] :
    IsNormalModalHeyting H ↔ ModalHeytingAlgebra.box (⊤ : H) = ⊤ := by rfl

theorem IsNormalModalHeyting.box_top {H : Type*} [ModalHeytingAlgebra H]
    (h : IsNormalModalHeyting H) : ModalHeytingAlgebra.box (⊤ : H) = ⊤ := h

/-- In any normal modal Heyting algebra, $\Diamond \bot = \bot$. -/
theorem diamond_bot_eq_bot_of_isNormal {H : Type*} [ModalHeytingAlgebra H]
    (h : IsNormalModalHeyting H) : ModalHeytingAlgebra.diamond (⊥ : H) = ⊥ := by
  have hbot : ModalHeytingAlgebra.box (⊤ : H) ⊓ ModalHeytingAlgebra.diamond (⊥ : H) = ⊥ :=
    ModalHeytingAlgebra.box_inf_diamond_eq_bot (top_inf_eq ⊥)
  rw [h.box_top, top_inf_eq] at hbot
  exact hbot

theorem IsNormalModalHeyting.diamond_bot {H : Type*} [ModalHeytingAlgebra H]
    (h : IsNormalModalHeyting H) : ModalHeytingAlgebra.diamond (⊥ : H) = ⊥ :=
  diamond_bot_eq_bot_of_isNormal h

/-- A modal Heyting algebra is *relational* if $\square \top = \top$,
$(\Diamond a)^c = \square a^c$ for all $a$, and
$\square(a \Rightarrow b) \Rightarrow (\square a \Rightarrow \square b) = \top$ for all $a, b$. -/
def IsRelationalModalHeyting (H : Type*) [ModalHeytingAlgebra H] : Prop :=
  ModalHeytingAlgebra.box (⊤ : H) = ⊤ ∧
    (∀ a : H, (ModalHeytingAlgebra.diamond a)ᶜ = ModalHeytingAlgebra.box aᶜ) ∧
    (∀ a b : H, ModalHeytingAlgebra.box (a ⇨ b) ⇨
      (ModalHeytingAlgebra.box a ⇨ ModalHeytingAlgebra.box b) = ⊤)

theorem isRelationalModalHeyting_def (H : Type*) [ModalHeytingAlgebra H] :
    IsRelationalModalHeyting H =
      (ModalHeytingAlgebra.box (⊤ : H) = ⊤ ∧
        (∀ a : H, (ModalHeytingAlgebra.diamond a)ᶜ = ModalHeytingAlgebra.box aᶜ) ∧
        (∀ a b : H, ModalHeytingAlgebra.box (a ⇨ b) ⇨
          (ModalHeytingAlgebra.box a ⇨ ModalHeytingAlgebra.box b) = ⊤)) := by rfl

@[simp, grind =] theorem isRelationalModalHeyting_iff {H : Type*} [ModalHeytingAlgebra H] :
    IsRelationalModalHeyting H ↔
      ModalHeytingAlgebra.box (⊤ : H) = ⊤ ∧
        (∀ a : H, (ModalHeytingAlgebra.diamond a)ᶜ = ModalHeytingAlgebra.box aᶜ) ∧
        (∀ a b : H, ModalHeytingAlgebra.box (a ⇨ b) ⇨
          (ModalHeytingAlgebra.box a ⇨ ModalHeytingAlgebra.box b) = ⊤) := by rfl

theorem IsRelationalModalHeyting.isNormal {H : Type*} [ModalHeytingAlgebra H]
    (h : IsRelationalModalHeyting H) : IsNormalModalHeyting H := h.1

theorem IsRelationalModalHeyting.box_top {H : Type*} [ModalHeytingAlgebra H]
    (h : IsRelationalModalHeyting H) : ModalHeytingAlgebra.box (⊤ : H) = ⊤ := h.1

theorem IsRelationalModalHeyting.compl_diamond {H : Type*} [ModalHeytingAlgebra H]
    (h : IsRelationalModalHeyting H) (a : H) :
    (ModalHeytingAlgebra.diamond a)ᶜ = ModalHeytingAlgebra.box aᶜ := h.2.1 a

theorem IsRelationalModalHeyting.box_himp_axiom {H : Type*} [ModalHeytingAlgebra H]
    (h : IsRelationalModalHeyting H) (a b : H) :
    ModalHeytingAlgebra.box (a ⇨ b) ⇨
      (ModalHeytingAlgebra.box a ⇨ ModalHeytingAlgebra.box b) = ⊤ := h.2.2 a b

/-- Possibility preserves $\bot$ whenever $\square \top = \top$ and
$(\Diamond a)^c = \square a^c$. -/
theorem diamond_bot_eq_bot_of_box_top_of_compl_diamond {H : Type*} [HeytingAlgebra H]
    (box diamond : H → H) (h1 : box ⊤ = ⊤) (h2 : ∀ a : H, (diamond a)ᶜ = box aᶜ) :
    diamond ⊥ = ⊥ := by
  have hc : (diamond (⊥ : H))ᶜ = ⊤ := by rw [h2 ⊥, compl_bot, h1]
  rw [← himp_bot, himp_eq_top_iff] at hc
  exact le_bot_iff.mp hc

/-- On any Heyting algebra, the three relational identities $\square \top = \top$,
$(\Diamond a)^c = \square a^c$, and $\square(a \Rightarrow b) \Rightarrow (\square a \Rightarrow
\square b) = \top$ imply the modal Heyting quasi-equation $a \wedge b = \bot \implies \square a
\wedge \Diamond b = \bot$. -/
theorem relational_imp_quasiEq {H : Type*} [HeytingAlgebra H] (box diamond : H → H)
    (h1 : box ⊤ = ⊤) (h2 : ∀ a : H, (diamond a)ᶜ = box aᶜ)
    (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) :
    ∀ a b : H, a ⊓ b = ⊥ → box a ⊓ diamond b = ⊥ := by
  intro a b hab
  have himp_top : a ⇨ bᶜ = ⊤ := by rw [← himp_bot, himp_himp, hab, himp_self]
  have hbox_top : box (a ⇨ bᶜ) = ⊤ := by rw [himp_top, h1]
  have hstep : box a ⇨ box bᶜ = ⊤ := by
    have hax := h3 a bᶜ
    rw [hbox_top, top_himp] at hax
    exact hax
  have hle : box a ≤ (diamond b)ᶜ := by
    rw [h2 b]
    exact himp_eq_top_iff.mp hstep
  exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp hle)

/-- Construct a `ModalHeytingAlgebra` directly from the three relational identities. -/
@[instance_reducible]
def ModalHeytingAlgebra.ofRelational {H : Type*} [HeytingAlgebra H] (box diamond : H → H)
    (h1 : box ⊤ = ⊤) (h2 : ∀ a : H, (diamond a)ᶜ = box aᶜ)
    (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) : ModalHeytingAlgebra H :=
  ModalHeytingAlgebra.ofQuasiEq box diamond (relational_imp_quasiEq box diamond h1 h2 h3)

theorem ModalHeytingAlgebra.ofRelational_box {H : Type*} [HeytingAlgebra H] (box diamond : H → H)
    (h1 : box ⊤ = ⊤) (h2 : ∀ a : H, (diamond a)ᶜ = box aᶜ)
    (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) (a : H) :
    @ModalHeytingAlgebra.box H (ModalHeytingAlgebra.ofRelational box diamond h1 h2 h3) a =
      box a := by rfl

theorem ModalHeytingAlgebra.ofRelational_diamond {H : Type*} [HeytingAlgebra H]
    (box diamond : H → H) (h1 : box ⊤ = ⊤) (h2 : ∀ a : H, (diamond a)ᶜ = box aᶜ)
    (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) (a : H) :
    @ModalHeytingAlgebra.diamond H (ModalHeytingAlgebra.ofRelational box diamond h1 h2 h3) a =
      diamond a := by rfl

theorem isRelationalModalHeyting_ofRelational {H : Type*} [HeytingAlgebra H] (box diamond : H → H)
    (h1 : box ⊤ = ⊤) (h2 : ∀ a : H, (diamond a)ᶜ = box aᶜ)
    (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) :
    @IsRelationalModalHeyting H (ModalHeytingAlgebra.ofRelational box diamond h1 h2 h3) :=
  ⟨h1, h2, h3⟩

/-- If $\square \top = \top$ and $\square(a \Rightarrow b) \Rightarrow (\square a \Rightarrow
\square b) = \top$, then $a \Rightarrow b = \top$ implies
$\square a \Rightarrow \square b = \top$. -/
theorem box_himp_eq_top_of_himp_eq_top {H : Type*} [HeytingAlgebra H] (box : H → H)
    (h1 : box ⊤ = ⊤) (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) {a b : H}
    (hab : a ⇨ b = ⊤) : box a ⇨ box b = ⊤ := by
  have hax := h3 a b
  rw [hab, h1, top_himp] at hax
  exact hax

/-- Any unary operator on a Heyting algebra satisfying $\square \top = \top$ and
$\square(a \Rightarrow b) \Rightarrow (\square a \Rightarrow \square b) = \top$ is monotone. -/
theorem monotone_of_box_top_of_box_himp {H : Type*} [HeytingAlgebra H] (box : H → H)
    (h1 : box ⊤ = ⊤) (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) : Monotone box :=
  fun _ _ hab ↦ himp_eq_top_iff.mp
    (box_himp_eq_top_of_himp_eq_top box h1 h3 (himp_eq_top_iff.mpr hab))

/-- Any unary operator on a Heyting algebra satisfying $\square \top = \top$ and
$\square(a \Rightarrow b) \Rightarrow (\square a \Rightarrow \square b) = \top$ preserves binary
meets, using $a \Rightarrow (b \Rightarrow (a \wedge b)) = \top$. -/
theorem map_inf_of_box_top_of_box_himp {H : Type*} [HeytingAlgebra H] (box : H → H)
    (h1 : box ⊤ = ⊤) (h3 : ∀ a b : H, box (a ⇨ b) ⇨ (box a ⇨ box b) = ⊤) (a b : H) :
    box (a ⊓ b) = box a ⊓ box b := by
  have hmono := monotone_of_box_top_of_box_himp box h1 h3
  refine le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right)) ?_
  have hcur : a ⇨ (b ⇨ (a ⊓ b)) = ⊤ := by rw [himp_himp, himp_self]
  have hstep1 : box a ≤ box (b ⇨ (a ⊓ b)) :=
    himp_eq_top_iff.mp (box_himp_eq_top_of_himp_eq_top box h1 h3 hcur)
  exact le_himp_iff.mp (hstep1.trans (himp_eq_top_iff.mp (h3 b (a ⊓ b))))

theorem IsRelationalModalHeyting.box_mono {H : Type*} [ModalHeytingAlgebra H]
    (h : IsRelationalModalHeyting H) : Monotone (ModalHeytingAlgebra.box : H → H) :=
  monotone_of_box_top_of_box_himp ModalHeytingAlgebra.box h.1 h.2.2

theorem IsRelationalModalHeyting.box_inf {H : Type*} [ModalHeytingAlgebra H]
    (h : IsRelationalModalHeyting H) (a b : H) :
    ModalHeytingAlgebra.box (a ⊓ b) =
      ModalHeytingAlgebra.box a ⊓ ModalHeytingAlgebra.box b :=
  map_inf_of_box_top_of_box_himp ModalHeytingAlgebra.box h.1 h.2.2 a b

/-! ### Dense-Compatible and Crisp-Witnessed Modal Heyting Algebras -/

/-- A modal Heyting algebra is *modal dense-compatible* if $(\square a)^{cc} = (\Diamond a^c)^c$
and $(\square a^c)^c = (\Diamond a)^{cc}$ hold for all $a$, characterizing modal normal Nelson
twist representations over the dense filter. -/
def IsModalDenseCompatible (H : Type*) [ModalHeytingAlgebra H] : Prop :=
  (∀ a : H, (ModalHeytingAlgebra.box a)ᶜᶜ = (ModalHeytingAlgebra.diamond aᶜ)ᶜ) ∧
    (∀ a : H, (ModalHeytingAlgebra.box aᶜ)ᶜ = (ModalHeytingAlgebra.diamond a)ᶜᶜ)

theorem isModalDenseCompatible_def (H : Type*) [ModalHeytingAlgebra H] :
    IsModalDenseCompatible H =
      ((∀ a : H, (ModalHeytingAlgebra.box a)ᶜᶜ = (ModalHeytingAlgebra.diamond aᶜ)ᶜ) ∧
        (∀ a : H, (ModalHeytingAlgebra.box aᶜ)ᶜ = (ModalHeytingAlgebra.diamond a)ᶜᶜ)) := by rfl

@[simp, grind =] theorem isModalDenseCompatible_iff {H : Type*} [ModalHeytingAlgebra H] :
    IsModalDenseCompatible H ↔
      (∀ a : H, (ModalHeytingAlgebra.box a)ᶜᶜ = (ModalHeytingAlgebra.diamond aᶜ)ᶜ) ∧
        (∀ a : H, (ModalHeytingAlgebra.box aᶜ)ᶜ = (ModalHeytingAlgebra.diamond a)ᶜᶜ) := by rfl

theorem IsModalDenseCompatible.compl_compl_box {H : Type*} [ModalHeytingAlgebra H]
    (h : IsModalDenseCompatible H) (a : H) :
    (ModalHeytingAlgebra.box a)ᶜᶜ = (ModalHeytingAlgebra.diamond aᶜ)ᶜ := h.1 a

theorem IsModalDenseCompatible.compl_box_compl {H : Type*} [ModalHeytingAlgebra H]
    (h : IsModalDenseCompatible H) (a : H) :
    (ModalHeytingAlgebra.box aᶜ)ᶜ = (ModalHeytingAlgebra.diamond a)ᶜᶜ := h.2 a

theorem IsModalDenseCompatible.compl_box {H : Type*} [ModalHeytingAlgebra H]
    (h : IsModalDenseCompatible H) (a : H) :
    (ModalHeytingAlgebra.box a)ᶜ = (ModalHeytingAlgebra.diamond aᶜ)ᶜᶜ := by
  simpa only [compl_compl_compl] using congr_arg Compl.compl (h.1 a)

theorem IsModalDenseCompatible.compl_diamond {H : Type*} [ModalHeytingAlgebra H]
    (h : IsModalDenseCompatible H) (a : H) :
    (ModalHeytingAlgebra.diamond a)ᶜ = (ModalHeytingAlgebra.box aᶜ)ᶜᶜ := by
  simpa only [compl_compl_compl] using (congr_arg Compl.compl (h.2 a)).symm

/-- A modal Heyting algebra is *crisp-witnessed* if double negation commutes with both modal
operators: $(\square x)^{cc} = \square (x^{cc})$ and $(\Diamond x)^{cc} = \Diamond (x^{cc})$ for
all $x$. -/
def IsCrispWitnessed (H : Type*) [ModalHeytingAlgebra H] : Prop :=
  (∀ x : H, (ModalHeytingAlgebra.box x)ᶜᶜ = ModalHeytingAlgebra.box xᶜᶜ) ∧
    (∀ x : H, (ModalHeytingAlgebra.diamond x)ᶜᶜ = ModalHeytingAlgebra.diamond xᶜᶜ)

theorem isCrispWitnessed_def (H : Type*) [ModalHeytingAlgebra H] :
    IsCrispWitnessed H =
      ((∀ x : H, (ModalHeytingAlgebra.box x)ᶜᶜ = ModalHeytingAlgebra.box xᶜᶜ) ∧
        (∀ x : H, (ModalHeytingAlgebra.diamond x)ᶜᶜ = ModalHeytingAlgebra.diamond xᶜᶜ)) := by rfl

@[simp, grind =] theorem isCrispWitnessed_iff {H : Type*} [ModalHeytingAlgebra H] :
    IsCrispWitnessed H ↔
      (∀ x : H, (ModalHeytingAlgebra.box x)ᶜᶜ = ModalHeytingAlgebra.box xᶜᶜ) ∧
        (∀ x : H, (ModalHeytingAlgebra.diamond x)ᶜᶜ = ModalHeytingAlgebra.diamond xᶜᶜ) := by rfl

theorem IsCrispWitnessed.compl_compl_box {H : Type*} [ModalHeytingAlgebra H]
    (h : IsCrispWitnessed H) (x : H) :
    (ModalHeytingAlgebra.box x)ᶜᶜ = ModalHeytingAlgebra.box xᶜᶜ := h.1 x

theorem IsCrispWitnessed.compl_compl_diamond {H : Type*} [ModalHeytingAlgebra H]
    (h : IsCrispWitnessed H) (x : H) :
    (ModalHeytingAlgebra.diamond x)ᶜᶜ = ModalHeytingAlgebra.diamond xᶜᶜ := h.2 x

/-- In a crisp-witnessed modal Heyting algebra, Heyting-regular elements are closed under
necessity $\square$. -/
theorem IsCrispWitnessed.isRegular_box {H : Type*} [ModalHeytingAlgebra H]
    (h : IsCrispWitnessed H) {x : H} (hx : Heyting.IsRegular x) :
    Heyting.IsRegular (ModalHeytingAlgebra.box x) := by
  rw [Heyting.IsRegular, h.compl_compl_box, hx.eq]

/-- In a crisp-witnessed modal Heyting algebra, Heyting-regular elements are closed under
possibility $\Diamond$. -/
theorem IsCrispWitnessed.isRegular_diamond {H : Type*} [ModalHeytingAlgebra H]
    (h : IsCrispWitnessed H) {x : H} (hx : Heyting.IsRegular x) :
    Heyting.IsRegular (ModalHeytingAlgebra.diamond x) := by
  rw [Heyting.IsRegular, h.compl_compl_diamond, hx.eq]

/-- Every dead-end modal Heyting algebra satisfies relational, dense-compatible, and
crisp-witnessed identities simultaneously. -/
theorem deadEndModalHeyting_subvarieties (H : Type*) [HeytingAlgebra H] :
    let _ := deadEndModalHeyting H
    IsRelationalModalHeyting H ∧ IsModalDenseCompatible H ∧ IsCrispWitnessed H := by
  let _ := deadEndModalHeyting H
  refine ⟨⟨rfl, fun _ ↦ compl_bot, fun _ _ ↦ ?_⟩,
    ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · change (⊤ : H) ⇨ ((⊤ : H) ⇨ ⊤) = ⊤; simp
  · change (⊤ : H)ᶜᶜ = (⊥ : H)ᶜ; simp
  · change (⊤ : H)ᶜ = (⊥ : H)ᶜᶜ; simp
  · change (⊤ : H)ᶜᶜ = ⊤; simp
  · change (⊥ : H)ᶜᶜ = ⊥; simp

/-! ### Homomorphisms and Isomorphisms of Modal Heyting Algebras -/

/-- Bundled homomorphism of modal Heyting algebras: a Heyting algebra homomorphism preserving both
`box` and `diamond`. -/
structure ModalHeytingHom (H₁ H₂ : Type*) [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
    extends HeytingHom H₁ H₂ where
  /-- Preservation of the necessity operator $\square$. -/
  map_box' : ∀ a : H₁, toFun (ModalHeytingAlgebra.box a) = ModalHeytingAlgebra.box (toFun a)
  /-- Preservation of the possibility operator $\Diamond$. -/
  map_diamond' :
    ∀ a : H₁, toFun (ModalHeytingAlgebra.diamond a) = ModalHeytingAlgebra.diamond (toFun a)

namespace ModalHeytingHom

variable {H₁ H₂ H₃ H₄ : Type*} [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
  [ModalHeytingAlgebra H₃] [ModalHeytingAlgebra H₄]

instance instFunLike : FunLike (ModalHeytingHom H₁ H₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩ := g
    congr

instance instHeytingHomClass : HeytingHomClass (ModalHeytingHom H₁ H₂) H₁ H₂ where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_bot f := f.map_bot'
  map_himp f := f.map_himp'

@[simp, grind =] theorem coe_toHeytingHom (f : ModalHeytingHom H₁ H₂) :
    ⇑f.toHeytingHom = f := by rfl
@[simp, grind =] theorem toHeytingHom_apply (f : ModalHeytingHom H₁ H₂) (a : H₁) :
    f.toHeytingHom a = f a := by rfl
@[simp, grind =] theorem coe_mk (f : HeytingHom H₁ H₂) (hb hd) :
    ⇑(ModalHeytingHom.mk f hb hd) = f := by rfl

@[ext] theorem ext {f g : ModalHeytingHom H₁ H₂} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[grind =] protected theorem map_top (f : ModalHeytingHom H₁ H₂) : f ⊤ = ⊤ :=
  TopHomClass.map_top f
@[grind =] protected theorem map_bot (f : ModalHeytingHom H₁ H₂) : f ⊥ = ⊥ :=
  BotHomClass.map_bot f
@[grind =] protected theorem map_sup (f : ModalHeytingHom H₁ H₂) (a b : H₁) :
    f (a ⊔ b) = f a ⊔ f b := SupHomClass.map_sup f a b
@[grind =] protected theorem map_inf (f : ModalHeytingHom H₁ H₂) (a b : H₁) :
    f (a ⊓ b) = f a ⊓ f b := InfHomClass.map_inf f a b
@[grind =] protected theorem map_himp (f : ModalHeytingHom H₁ H₂) (a b : H₁) :
    f (a ⇨ b) = f a ⇨ f b := HeytingHomClass.map_himp f a b
@[grind =] protected theorem map_compl (f : ModalHeytingHom H₁ H₂) (a : H₁) :
    f aᶜ = (f a)ᶜ := _root_.map_compl f a

@[simp, grind =] theorem map_box (f : ModalHeytingHom H₁ H₂) (a : H₁) :
    f (ModalHeytingAlgebra.box a) = ModalHeytingAlgebra.box (f a) := f.map_box' a

@[simp, grind =] theorem map_diamond (f : ModalHeytingHom H₁ H₂) (a : H₁) :
    f (ModalHeytingAlgebra.diamond a) = ModalHeytingAlgebra.diamond (f a) := f.map_diamond' a

variable (H₁) in
/-- Identity homomorphism on a modal Heyting algebra. -/
protected def id : ModalHeytingHom H₁ H₁ where
  toHeytingHom := HeytingHom.id H₁
  map_box' _ := rfl
  map_diamond' _ := rfl

instance instInhabited : Inhabited (ModalHeytingHom H₁ H₁) := ⟨ModalHeytingHom.id H₁⟩

@[simp, norm_cast, grind =] theorem coe_id : ⇑(ModalHeytingHom.id H₁) = _root_.id := by rfl
@[simp, grind =] theorem id_apply (a : H₁) : ModalHeytingHom.id H₁ a = a := by rfl

/-- Composition of modal Heyting homomorphisms. -/
def comp (g : ModalHeytingHom H₂ H₃) (f : ModalHeytingHom H₁ H₂) : ModalHeytingHom H₁ H₃ where
  toHeytingHom := g.toHeytingHom.comp f.toHeytingHom
  map_box' a := by simp
  map_diamond' a := by simp

@[simp, grind =] theorem coe_comp (g : ModalHeytingHom H₂ H₃) (f : ModalHeytingHom H₁ H₂) :
    ⇑(g.comp f) = g ∘ f := by rfl
@[simp, grind =] theorem comp_apply (g : ModalHeytingHom H₂ H₃) (f : ModalHeytingHom H₁ H₂)
    (a : H₁) : g.comp f a = g (f a) := by rfl
@[simp, grind =] theorem comp_assoc (h : ModalHeytingHom H₃ H₄) (g : ModalHeytingHom H₂ H₃)
    (f : ModalHeytingHom H₁ H₂) : (h.comp g).comp f = h.comp (g.comp f) := by rfl
@[simp, grind =] theorem comp_id (f : ModalHeytingHom H₁ H₂) :
    f.comp (ModalHeytingHom.id H₁) = f := by rfl
@[simp, grind =] theorem id_comp (f : ModalHeytingHom H₁ H₂) :
    (ModalHeytingHom.id H₂).comp f = f := by rfl

end ModalHeytingHom

/-- Bundled isomorphism of modal Heyting algebras: an order isomorphism preserving both `box` and
`diamond`. -/
structure ModalHeytingEquiv (H₁ H₂ : Type*) [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
    extends H₁ ≃o H₂ where
  /-- Preservation of the necessity operator $\square$. -/
  map_box' : ∀ a : H₁, toFun (ModalHeytingAlgebra.box a) = ModalHeytingAlgebra.box (toFun a)
  /-- Preservation of the possibility operator $\Diamond$. -/
  map_diamond' :
    ∀ a : H₁, toFun (ModalHeytingAlgebra.diamond a) = ModalHeytingAlgebra.diamond (toFun a)

namespace ModalHeytingEquiv

variable {H₁ H₂ H₃ : Type*} [ModalHeytingAlgebra H₁] [ModalHeytingAlgebra H₂]
  [ModalHeytingAlgebra H₃]

theorem toRelIso_injective : Function.Injective (toRelIso : ModalHeytingEquiv H₁ H₂ → (H₁ ≃o H₂))
  | ⟨e₁, _, _⟩, ⟨e₂, _, _⟩, h => by congr

instance instFunLike : FunLike (ModalHeytingEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

instance instEquivLike : EquivLike (ModalHeytingEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

instance instOrderIsoClass : OrderIsoClass (ModalHeytingEquiv H₁ H₂) H₁ H₂ where
  map_le_map_iff e := e.map_rel_iff'

@[simp, grind =] theorem coe_toRelIso (e : ModalHeytingEquiv H₁ H₂) : ⇑e.toRelIso = e := by rfl
@[simp, grind =] theorem coe_mk (e : H₁ ≃o H₂) (hb hd) :
    ⇑(ModalHeytingEquiv.mk e hb hd) = e := by rfl

@[ext] theorem ext {e₁ e₂ : ModalHeytingEquiv H₁ H₂} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[grind =] protected theorem map_top (e : ModalHeytingEquiv H₁ H₂) : e ⊤ = ⊤ :=
  TopHomClass.map_top e
@[grind =] protected theorem map_bot (e : ModalHeytingEquiv H₁ H₂) : e ⊥ = ⊥ :=
  BotHomClass.map_bot e
@[grind =] protected theorem map_sup (e : ModalHeytingEquiv H₁ H₂) (a b : H₁) :
    e (a ⊔ b) = e a ⊔ e b := SupHomClass.map_sup e a b
@[grind =] protected theorem map_inf (e : ModalHeytingEquiv H₁ H₂) (a b : H₁) :
    e (a ⊓ b) = e a ⊓ e b := InfHomClass.map_inf e a b
@[grind =] protected theorem map_himp (e : ModalHeytingEquiv H₁ H₂) (a b : H₁) :
    e (a ⇨ b) = e a ⇨ e b := HeytingHomClass.map_himp e a b
@[grind =] protected theorem map_compl (e : ModalHeytingEquiv H₁ H₂) (a : H₁) :
    e aᶜ = (e a)ᶜ := _root_.map_compl e a

@[simp, grind =] theorem map_box (e : ModalHeytingEquiv H₁ H₂) (a : H₁) :
    e (ModalHeytingAlgebra.box a) = ModalHeytingAlgebra.box (e a) := e.map_box' a

@[simp, grind =] theorem map_diamond (e : ModalHeytingEquiv H₁ H₂) (a : H₁) :
    e (ModalHeytingAlgebra.diamond a) = ModalHeytingAlgebra.diamond (e a) := e.map_diamond' a

/-- Reinterpret a modal Heyting isomorphism as a bundled `ModalHeytingHom`. -/
def toModalHeytingHom (e : ModalHeytingEquiv H₁ H₂) : ModalHeytingHom H₁ H₂ where
  toFun := e
  map_sup' := SupHomClass.map_sup e
  map_inf' := InfHomClass.map_inf e
  map_bot' := BotHomClass.map_bot e
  map_himp' := HeytingHomClass.map_himp e
  map_box' := e.map_box
  map_diamond' := e.map_diamond

@[simp, grind =] theorem coe_toModalHeytingHom (e : ModalHeytingEquiv H₁ H₂) :
    ⇑e.toModalHeytingHom = e := by rfl
theorem toModalHeytingHom_apply (e : ModalHeytingEquiv H₁ H₂) (a : H₁) :
    e.toModalHeytingHom a = e a := by rfl

variable (H₁) in
/-- Identity isomorphism on a modal Heyting algebra. -/
protected def refl : ModalHeytingEquiv H₁ H₁ where
  toRelIso := OrderIso.refl H₁
  map_box' _ := rfl
  map_diamond' _ := rfl

@[simp, norm_cast, grind =] theorem coe_refl : ⇑(ModalHeytingEquiv.refl H₁) = _root_.id := by rfl
@[simp, grind =] theorem refl_apply (a : H₁) : ModalHeytingEquiv.refl H₁ a = a := by rfl

/-- Inverse of a modal Heyting isomorphism. -/
protected def symm (e : ModalHeytingEquiv H₁ H₂) : ModalHeytingEquiv H₂ H₁ where
  toRelIso := e.toRelIso.symm
  map_box' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (ModalHeytingAlgebra.box b)) =
      e.toFun (ModalHeytingAlgebra.box (e.invFun b))
    rw [e.map_box', e.right_inv, e.right_inv]
  map_diamond' b := e.toRelIso.injective <| by
    change e.toFun (e.invFun (ModalHeytingAlgebra.diamond b)) =
      e.toFun (ModalHeytingAlgebra.diamond (e.invFun b))
    rw [e.map_diamond', e.right_inv, e.right_inv]

@[simp, grind =] theorem coe_toRelIso_symm (e : ModalHeytingEquiv H₁ H₂) :
    ⇑e.toRelIso.symm = e.symm := by rfl
@[simp, grind =] theorem symm_apply_apply (e : ModalHeytingEquiv H₁ H₂) (a : H₁) :
    e.symm (e a) = a := e.toRelIso.symm_apply_apply a
@[simp, grind =] theorem apply_symm_apply (e : ModalHeytingEquiv H₁ H₂) (b : H₂) :
    e (e.symm b) = b := e.toRelIso.apply_symm_apply b
@[simp, grind =] theorem symm_symm (e : ModalHeytingEquiv H₁ H₂) : e.symm.symm = e := by rfl

/-- Transitive composition of modal Heyting isomorphisms. -/
protected def trans (e₁ : ModalHeytingEquiv H₁ H₂) (e₂ : ModalHeytingEquiv H₂ H₃) :
    ModalHeytingEquiv H₁ H₃ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_box' a := by
    change e₂ (e₁ (ModalHeytingAlgebra.box a)) = ModalHeytingAlgebra.box (e₂ (e₁ a))
    rw [e₁.map_box, e₂.map_box]
  map_diamond' a := by
    change e₂ (e₁ (ModalHeytingAlgebra.diamond a)) = ModalHeytingAlgebra.diamond (e₂ (e₁ a))
    rw [e₁.map_diamond, e₂.map_diamond]

@[simp, grind =] theorem coe_trans (e₁ : ModalHeytingEquiv H₁ H₂) (e₂ : ModalHeytingEquiv H₂ H₃) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := by rfl
@[simp, grind =] theorem trans_apply (e₁ : ModalHeytingEquiv H₁ H₂)
    (e₂ : ModalHeytingEquiv H₂ H₃) (a : H₁) : e₁.trans e₂ a = e₂ (e₁ a) := by rfl
@[simp, grind =] theorem symm_trans_apply (e₁ : ModalHeytingEquiv H₁ H₂)
    (e₂ : ModalHeytingEquiv H₂ H₃) (c : H₃) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := by rfl

/-- Upgrade any bijective modal Heyting homomorphism to a modal Heyting isomorphism. -/
noncomputable def ofBijective (f : ModalHeytingHom H₁ H₂) (hf : Function.Bijective f) :
    ModalHeytingEquiv H₁ H₂ where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← InfHomClass.map_inf f a b, hf.injective.eq_iff]
  map_box' := f.map_box
  map_diamond' := f.map_diamond

@[simp, grind =] theorem coe_ofBijective (f : ModalHeytingHom H₁ H₂) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := by rfl
theorem ofBijective_apply (f : ModalHeytingHom H₁ H₂) (hf : Function.Bijective f) (a : H₁) :
    ofBijective f hf a = f a := by rfl

end ModalHeytingEquiv

/-! ### Five-Element Non-Monotone Modal Heyting Algebra -/

/-- Five-element non-Boolean Heyting algebra with Hasse diagram $\bot < b < \{a, c\} < \top$,
$a \wedge c = b$, and $a \vee c = \top$. -/
inductive Fig1Heyting : Type
  | bot | b | a | c | top
  deriving DecidableEq

namespace Fig1Heyting

instance instFintype : Fintype Fig1Heyting where
  elems := {.bot, .b, .a, .c, .top}
  complete x := by cases x <;> simp

/-- Boolean decision procedure for the Hasse order $\bot < b < \{a, c\} < \top$. -/
@[expose] def leBool : Fig1Heyting → Fig1Heyting → Bool
  | .bot, _ | _, .top => true
  | .b, .bot => false
  | .b, _ => true
  | .a, .a | .c, .c => true
  | _, _ => false

/-- Binary join operation on `Fig1Heyting`. -/
@[expose] def supOp : Fig1Heyting → Fig1Heyting → Fig1Heyting
  | .bot, y | y, .bot => y
  | .top, _ | _, .top => .top
  | .b, y | y, .b => y
  | .a, .a => .a
  | .c, .c => .c
  | .a, .c | .c, .a => .top

/-- Binary meet operation on `Fig1Heyting`. -/
@[expose] def infOp : Fig1Heyting → Fig1Heyting → Fig1Heyting
  | .bot, _ | _, .bot => .bot
  | .top, y | y, .top => y
  | .b, _ | _, .b => .b
  | .a, .a => .a
  | .c, .c => .c
  | .a, .c | .c, .a => .b

/-- Heyting implication operation on `Fig1Heyting`. -/
@[expose] def himpOp (x y : Fig1Heyting) : Fig1Heyting :=
  if leBool x y then .top
  else match x, y with
    | _, .bot => .bot
    | .top, y => y
    | .a, .b | .a, .c => .c
    | .c, .b | .c, .a => .a
    | _, _ => .top

/-- Pseudocomplement operation on `Fig1Heyting`. -/
@[expose] def complOp : Fig1Heyting → Fig1Heyting
  | .bot => .top
  | _ => .bot

instance instHeytingAlgebra : HeytingAlgebra Fig1Heyting where
  le x y := leBool x y = true
  sup := supOp
  inf := infOp
  top := .top
  bot := .bot
  himp := himpOp
  compl := complOp
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl
  le_himp_iff x y z := by cases x <;> cases y <;> cases z <;> decide
  himp_bot x := by cases x <;> rfl

instance instDecidableLE : DecidableRel ((· ≤ ·) : Fig1Heyting → Fig1Heyting → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

instance instNontrivial : Nontrivial Fig1Heyting := ⟨⟨.bot, .top, by decide⟩⟩

@[simp, grind =] theorem bot_eq : (⊥ : Fig1Heyting) = .bot := rfl
@[simp, grind =] theorem top_eq : (⊤ : Fig1Heyting) = .top := rfl
theorem card_eq : Fintype.card Fig1Heyting = 5 := by decide

end Fig1Heyting

/-- Necessity operator $\square$ on `Fig1Heyting`: $\bot \mapsto \bot$, $b \mapsto c$,
$a \mapsto a$, $c \mapsto a$, $\top \mapsto c$. -/
@[expose] def fig1Box : Fig1Heyting → Fig1Heyting
  | .bot => .bot | .b => .c | .a => .a | .c => .a | .top => .c

theorem fig1Box_def :
    fig1Box = fun | .bot => .bot | .b => .c | .a => .a | .c => .a | .top => .c := rfl

@[simp, grind =] theorem fig1Box_bot : fig1Box .bot = .bot := rfl
@[simp, grind =] theorem fig1Box_b : fig1Box .b = .c := rfl
@[simp, grind =] theorem fig1Box_a : fig1Box .a = .a := rfl
@[simp, grind =] theorem fig1Box_c : fig1Box .c = .a := rfl
@[simp, grind =] theorem fig1Box_top : fig1Box .top = .c := rfl

/-- Possibility operator $\Diamond$ on `Fig1Heyting`: $\bot \mapsto \bot$, $b \mapsto c$,
$a \mapsto b$, $c \mapsto a$, $\top \mapsto \top$. -/
@[expose] def fig1Diamond : Fig1Heyting → Fig1Heyting
  | .bot => .bot | .b => .c | .a => .b | .c => .a | .top => .top

theorem fig1Diamond_def :
    fig1Diamond = fun | .bot => .bot | .b => .c | .a => .b | .c => .a | .top => .top := rfl

@[simp, grind =] theorem fig1Diamond_bot : fig1Diamond .bot = .bot := rfl
@[simp, grind =] theorem fig1Diamond_b : fig1Diamond .b = .c := rfl
@[simp, grind =] theorem fig1Diamond_a : fig1Diamond .a = .b := rfl
@[simp, grind =] theorem fig1Diamond_c : fig1Diamond .c = .a := rfl
@[simp, grind =] theorem fig1Diamond_top : fig1Diamond .top = .top := rfl

instance Fig1Heyting.instModalHeytingAlgebra : ModalHeytingAlgebra Fig1Heyting where
  toHeytingAlgebra := Fig1Heyting.instHeytingAlgebra
  box := fig1Box
  diamond := fig1Diamond
  box_inf_diamond_compl_inf_eq_bot x y := by cases x <;> cases y <;> rfl

@[simp, grind =] theorem Fig1Heyting.box_eq_fig1Box (x : Fig1Heyting) :
    ModalHeytingAlgebra.box x = fig1Box x := rfl

@[simp, grind =] theorem Fig1Heyting.diamond_eq_fig1Diamond (x : Fig1Heyting) :
    ModalHeytingAlgebra.diamond x = fig1Diamond x := rfl

/-- `Fig1Heyting` is non-Boolean: excluded middle fails at $b$ ($b \vee b^c = b \ne \top$). -/
theorem fig1Heyting_not_boolean :
    Fig1Heyting.b ⊔ Fig1Heyting.bᶜ = Fig1Heyting.b ∧ Fig1Heyting.b ⊔ Fig1Heyting.bᶜ ≠ ⊤ := by
  decide

/-- Explicit pairs where `fig1Box` fails to preserve order ($b \le c$ and $a \le \top$). -/
theorem fig1Box_nonmonotone_pairs :
    (Fig1Heyting.b ≤ Fig1Heyting.c ∧ ¬ fig1Box .b ≤ fig1Box .c) ∧
      (Fig1Heyting.a ≤ ⊤ ∧ ¬ fig1Box .a ≤ fig1Box ⊤) := by
  decide

/-- The necessity operator `fig1Box` on `Fig1Heyting` is not monotone. -/
theorem fig1Box_not_monotone : ¬ Monotone fig1Box :=
  fun hm ↦ fig1Box_nonmonotone_pairs.1.2 (hm fig1Box_nonmonotone_pairs.1.1)

/-- Explicit pairs where `fig1Diamond` fails to preserve order ($b \le a$ and $b \le c$). -/
theorem fig1Diamond_nonmonotone_pairs :
    (Fig1Heyting.b ≤ Fig1Heyting.a ∧ ¬ fig1Diamond .b ≤ fig1Diamond .a) ∧
      (Fig1Heyting.b ≤ Fig1Heyting.c ∧ ¬ fig1Diamond .b ≤ fig1Diamond .c) := by
  decide

/-- The possibility operator `fig1Diamond` on `Fig1Heyting` is not monotone. -/
theorem fig1Diamond_not_monotone : ¬ Monotone fig1Diamond :=
  fun hm ↦ fig1Diamond_nonmonotone_pairs.1.2 (hm fig1Diamond_nonmonotone_pairs.1.1)

/-- `Fig1Heyting` is not a normal modal Heyting algebra since $\square \top = c \ne \top$. -/
theorem fig1Heyting_not_isNormal : ¬ IsNormalModalHeyting Fig1Heyting := by
  rw [isNormalModalHeyting_iff, Fig1Heyting.top_eq, Fig1Heyting.box_eq_fig1Box, fig1Box_top]
  decide

end Papers.arxiv_2504_08109
