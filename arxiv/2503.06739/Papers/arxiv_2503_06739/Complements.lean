module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, Luca
   Mesiti, "$\mu$-elements: An extension of essential elements", arXiv:2503.06739 (v1),
   https://arxiv.org/abs/2503.06739v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MultiplicativeLattice.Noether
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sets.Closeds
public import Papers.arxiv_2503_06739.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $\mu$-Complements and $\mu$-Closedness

This module formalizes Section 4 (`\label{mucc}`, lines 415--525) of Caviglia, Goswami, and
Mesiti, *$\mu$-elements: An extension of essential elements* (`arXiv:2503.06739v1`), under standard
Lean axioms.

## Main declarations and source correspondence

- Line 429 & Remark 4.1 (lines 431--433): `IsCompl.isMuComplement`, `IsMuComplement.symm`,
  `exists_two_isMuComplement_ideal_zmod12`.
- Proposition 4.2 (lines 435--465): `IsMuComplement.inf_isMuComplement_Iic`.
- Theorem 4.3 (`\label{mcm}`, lines 469--478) & Corollary 4.4 (`\label{emms}`, lines 480--499):
  `exists_isEssentialElement_sup_of_inf_eq_bot`, `exists_isMuComplement_ge`,
  `exists_isMuComplement`, `complementedLattice_of_forall_isProper_not_isMuElement`,
  `complementedLattice_of_forall_ne_bot_isProper_not_isMuElement`,
  `IsPseudocomplement.isEssentialElement_sup`, `IsPseudocomplement.isMuComplement`,
  `not_exists_isMuComplement_closeds_real`.
- Proposition 4.5 (`\label{proppseudocompl}`, lines 503--509):
  `IsMuClosed.exists_maximal_inf_eq_bot`, `IsMuClosed.isPseudocomplement_compl`,
  `IsMuClosed.exists_isPseudocomplement_frame`, `coordHyperplaneF2`,
  `isMuClosed_and_not_exists_isPseudocomplement_finite_modular`.
- Remark 4.6 (`\label{remexmuclosed}`, lines 511--513), Proposition 4.7 (`\label{theormuclosed}`,
  lines 515--521), & Remark 4.8 (lines 523--525):
  `isPseudocomplement_and_not_isMuClosed_fin3`, `IsMuClosed.isMuElementUp_of_isMuElement`,
  `IsMuClosed.isEssentialUp_of_isMuElement`, `forall_isMuElementUp_and_not_isMuClosed_fin3`.

## Formalization Notes

Existence of $\mu$-complements (`\label{mcm}`, `\label{emms}`(1)) requires upper continuity
(`IsUpperContinuousLattice`), as shown by `not_exists_isMuComplement_closeds_real`;
`\label{proppseudocompl}` holds for maximal-disjoint elements in upper continuous modular lattices
and greatest-disjoint pseudo-complements in frames, whereas
`isMuClosed_and_not_exists_isPseudocomplement_finite_modular` gives a finite modular quantale
counterexample for `IsPseudocomplement`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_06739

/-! ### Basic Properties of $\mu$-Complements and Non-Uniqueness in $\mathbb{Z}_{12}$ -/

/-- Every lattice complement is a $\mu$-complement, since the top element is a $\mu$-element. -/
theorem IsCompl.isMuComplement {L : Type*} [Lattice L] [BoundedOrder L] {x y : L}
    (h : IsCompl x y) : IsMuComplement x y :=
  isMuComplement_iff.mpr ⟨h.inf_eq_bot, h.sup_eq_top.symm ▸ isEssentialElement_top.isMuElement⟩

/-- The $\mu$-complement relation is symmetric. -/
theorem IsMuComplement.symm {L : Type*} [Lattice L] [BoundedOrder L] {x y : L}
    (h : IsMuComplement x y) : IsMuComplement y x :=
  let ⟨h1, h2⟩ := isMuComplement_iff.mp h
  isMuComplement_iff.mpr ⟨inf_comm x y ▸ h1, sup_comm x y ▸ h2⟩

private lemma isCompl_span_four_three_zmod12 :
    IsCompl (Ideal.span {(4 : ZMod 12)}) (Ideal.span {(3 : ZMod 12)}) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Ideal.mem_span_singleton'.mp hx.1 with ⟨a, ha⟩
    rcases Ideal.mem_span_singleton'.mp hx.2 with ⟨b, hb⟩
    have h1 : ((-2 : ZMod 12) * 4 + 3 * 3) = 1 := by decide
    have h24 : (3 * (-2 : ZMod 12) * 4) = 0 := by decide
    have h36 : ((4 : ZMod 12) * (3 * 3)) = 0 := by decide
    calc
      x = x * ((-2 : ZMod 12) * 4 + 3 * 3) := by rw [h1, mul_one]
      _ = x * ((-2 : ZMod 12) * 4) + x * (3 * 3) := mul_add _ _ _
      _ = (b * 3) * ((-2 : ZMod 12) * 4) + (a * 4) * (3 * 3) :=
        congrArg₂ (· + ·) (by rw [hb]) (by rw [ha])
      _ = b * (3 * (-2 : ZMod 12) * 4) + a * (4 * (3 * 3)) := by ring
      _ = 0 := by rw [h24, h36, mul_zero, mul_zero, add_zero]
  · rw [Ideal.eq_top_iff_one]
    have hsum := Submodule.add_mem_sup
      (Ideal.mem_span_singleton'.mpr ⟨(-2 : ZMod 12), rfl⟩ :
        (-2 : ZMod 12) * 4 ∈ Ideal.span {(4 : ZMod 12)})
      (Ideal.mem_span_singleton'.mpr ⟨(3 : ZMod 12), rfl⟩ :
        (3 : ZMod 12) * 3 ∈ Ideal.span {(3 : ZMod 12)})
    have h1 : (-2 : ZMod 12) * 4 + 3 * 3 = 1 := by decide
    rwa [h1] at hsum

private lemma isEssentialElement_span_two_zmod12 :
    IsEssentialElement (Ideal.span {(2 : ZMod 12)}) := by
  rw [isEssentialElement_iff]
  intro J hJ hbot
  obtain ⟨z, hzJ, hz0⟩ : ∃ z ∈ J, z ≠ 0 := by
    by_contra! hall; exact hJ ((Submodule.eq_bot_iff J).mpr hall)
  have hall : ∀ w : ZMod 12, w = 0 ∨ w = 6 ∨ 2 * w ≠ 0 := by decide
  rcases hall z with rfl | rfl | h2z
  · exact hz0 rfl
  · have hmem : (6 : ZMod 12) ∈ Ideal.span {(2 : ZMod 12)} ⊓ J :=
      ⟨Ideal.mem_span_singleton'.mpr ⟨3, by decide⟩, hzJ⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact absurd hmem (by decide)
  · have hmem : 2 * z ∈ Ideal.span {(2 : ZMod 12)} ⊓ J :=
      ⟨Ideal.mem_span_singleton'.mpr ⟨z, mul_comm z 2⟩, J.mul_mem_left 2 hzJ⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact h2z hmem

/-- In the quantale of ideals of $\mathbb{Z}_{12}$, the ideals $(3)$ and $(6)$ are distinct
$\mu$-complements of $(4)$, with $(3)$ a lattice complement of $(4)$ and $(4) \vee (6) = (2)$ a
proper $\mu$-element; hence $\mu$-complements are not unique in general. -/
theorem exists_two_isMuComplement_ideal_zmod12 :
    let I4 : Ideal (ZMod 12) := Ideal.span {(4 : ZMod 12)}
    let I3 : Ideal (ZMod 12) := Ideal.span {(3 : ZMod 12)}
    let I6 : Ideal (ZMod 12) := Ideal.span {(6 : ZMod 12)}
    let I2 : Ideal (ZMod 12) := Ideal.span {(2 : ZMod 12)}
    I3 ≠ I6 ∧ IsCompl I4 I3 ∧ IsMuElement I2 ∧ I4 ⊔ I6 = I2 ∧
      IsMuComplement I4 I3 ∧ IsMuComplement I4 I6 := by
  dsimp only
  have hne : Ideal.span {(3 : ZMod 12)} ≠ Ideal.span {(6 : ZMod 12)} := fun h ↦ by
    rcases Ideal.mem_span_singleton'.mp (h ▸ Ideal.subset_span rfl) with ⟨k, hk⟩
    revert hk; fin_cases k <;> decide
  have hmu2 : IsMuElement (Ideal.span {(2 : ZMod 12)}) :=
    isEssentialElement_span_two_zmod12.isMuElement
  have hinf46 : Ideal.span {(4 : ZMod 12)} ⊓ Ideal.span {(6 : ZMod 12)} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Ideal.mem_span_singleton'.mp hx.1 with ⟨a, ha⟩
    rcases Ideal.mem_span_singleton'.mp hx.2 with ⟨b, hb⟩
    have h18 : (3 : ZMod 12) * 6 = 6 := by decide
    have h12 : (3 : ZMod 12) * 4 = 0 := by decide
    calc
      x = b * 6 := hb.symm
      _ = b * (3 * 6) := by rw [h18]
      _ = 3 * (b * 6) := by ring
      _ = 3 * (a * 4) := by rw [hb, ha]
      _ = a * (3 * 4) := by ring
      _ = 0 := by rw [h12, mul_zero]
  have hsup46 : Ideal.span {(4 : ZMod 12)} ⊔ Ideal.span {(6 : ZMod 12)} =
      Ideal.span {(2 : ZMod 12)} := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_span_singleton'.mpr ⟨2, by decide⟩
      · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.mem_span_singleton'.mpr ⟨3, by decide⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have hsum := Submodule.add_mem_sup
        (Ideal.mem_span_singleton'.mpr ⟨(-1 : ZMod 12), rfl⟩ :
          (-1 : ZMod 12) * 4 ∈ Ideal.span {(4 : ZMod 12)})
        (Ideal.mem_span_singleton'.mpr ⟨(1 : ZMod 12), rfl⟩ :
          (1 : ZMod 12) * 6 ∈ Ideal.span {(6 : ZMod 12)})
      have h2 : (-1 : ZMod 12) * 4 + 1 * 6 = 2 := by decide
      rwa [h2] at hsum
  exact ⟨hne, isCompl_span_four_three_zmod12, hmu2, hsup46,
    IsCompl.isMuComplement isCompl_span_four_three_zmod12,
    isMuComplement_iff.mpr ⟨hinf46, hsup46.symm ▸ hmu2⟩⟩

/-! ### Restriction of $\mu$-Complements to Downsets -/

/-- In a bounded modular lattice (in particular, in any distributive quantale), if $a \le n$ and
$b$ is a $\mu$-complement of $a$ in $L$, then $b \wedge n$ is a $\mu$-complement of $a$ in the
downset $n^\downarrow = \mathrm{Set.Iic}\ n$. -/
theorem IsMuComplement.inf_isMuComplement_Iic {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] {a b n : L} (han : a ≤ n) (hb : IsMuComplement a b) :
    IsMuComplement (⟨a, han⟩ : Set.Iic n) ⟨b ⊓ n, inf_le_right⟩ := by
  rw [isMuComplement_iff] at hb ⊢
  rcases hb with ⟨hab_bot, hab_mu⟩
  refine ⟨Subtype.ext (by change a ⊓ (b ⊓ n) = ⊥; rw [← inf_assoc, hab_bot, bot_inf_eq]), ?_⟩
  rw [isMuElement_iff_forall_two] at hab_mu ⊢
  intro k₁ k₂ hk₁₂ hk₁ hk₂ hbot
  have heq : ∀ w : Set.Iic n,
      (((⟨a, han⟩ : Set.Iic n) ⊔ ⟨b ⊓ n, inf_le_right⟩) ⊓ w : Set.Iic n).1 = (a ⊔ b) ⊓ w.1 := by
    intro w; change (a ⊔ b ⊓ n) ⊓ w.1 = (a ⊔ b) ⊓ w.1
    rw [← sup_inf_assoc_of_le b han, inf_assoc, inf_eq_right.mpr w.2]
  apply hab_mu k₁.1 k₂.1 (fun h ↦ hk₁₂ (Subtype.ext h))
    (fun h ↦ hk₁ <| Subtype.ext (by rw [heq k₁, h]; rfl))
    (fun h ↦ hk₂ <| Subtype.ext (by rw [heq k₂, h]; rfl))
  have hbot' := congrArg Subtype.val hbot
  rwa [heq (k₁ ⊓ k₂)] at hbot'

/-! ### Existence of $\mu$-Complements in Upper Continuous Modular Lattices -/

private lemma inf_sup_eq_bot_of_inf_eq_bot {L : Type*} [Lattice L] [OrderBot L]
    [IsModularLattice L] {y y' w : L} (hy : y ⊓ y' = ⊥) (hw : (y ⊔ y') ⊓ w = ⊥) :
    y ⊓ (y' ⊔ w) = ⊥ := by
  have hmod : (y' ⊔ w) ⊓ (y ⊔ y') = y' := by
    rw [sup_inf_assoc_of_le w (le_sup_right : y' ≤ y ⊔ y'), inf_comm w (y ⊔ y'), hw, sup_bot_eq]
  have hy_abs : y ⊓ (y ⊔ y') = y := inf_eq_left.mpr le_sup_left
  calc
    y ⊓ (y' ⊔ w) = (y ⊓ (y ⊔ y')) ⊓ (y' ⊔ w) := by rw [hy_abs]
    _ = y ⊓ ((y' ⊔ w) ⊓ (y ⊔ y')) := by rw [inf_assoc, inf_comm (y ⊔ y') (y' ⊔ w)]
    _ = y ⊓ y' := by rw [hmod]
    _ = ⊥ := hy

private lemma exists_le_and_maximal_inf_eq_bot {L : Type*} [CompleteLattice L]
    [IsUpperContinuousLattice L] {x y : L} (hxy : x ⊓ y = ⊥) :
    ∃ y' : L, x ≤ y' ∧ Maximal (fun z : L ↦ y ⊓ z = ⊥) y' := by
  let S : Set L := {z : L | y ⊓ z = ⊥}
  refine zorn_le_nonempty₀ S ?_ x (by dsimp [S]; rw [inf_comm, hxy])
  intro c hcS hc_chain z₀ hz₀
  exact ⟨sSup c, disjoint_sSup_of_directedOn ⟨z₀, hz₀⟩ hc_chain.directedOn fun d hd ↦ hcS hd,
    fun _ hz ↦ le_sSup hz⟩

/-- In an upper continuous modular complete lattice, for any $x, y \in L$ with $x \wedge y = \bot$,
there exists $y' \ge x$ with $y \wedge y' = \bot$ such that $y \vee y'$ is an essential element. -/
theorem exists_isEssentialElement_sup_of_inf_eq_bot {L : Type*} [CompleteLattice L]
    [IsModularLattice L] [IsUpperContinuousLattice L] {x y : L} (hxy : x ⊓ y = ⊥) :
    ∃ y' : L, x ≤ y' ∧ y ⊓ y' = ⊥ ∧ IsEssentialElement (y ⊔ y') := by
  obtain ⟨y', hxy', hy'⟩ := exists_le_and_maximal_inf_eq_bot hxy
  refine ⟨y', hxy', hy'.prop, isEssentialElement_iff_eq_bot.mpr fun w hw ↦ ?_⟩
  have hle : y' ⊔ w ≤ y' := hy'.le_of_ge (inf_sup_eq_bot_of_inf_eq_bot hy'.prop hw) le_sup_left
  have hw_le : w ≤ y ⊔ y' := le_trans (le_sup_right.trans hle) le_sup_right
  rw [← inf_eq_right.mpr hw_le, hw]

/-- In an upper continuous modular complete lattice (covering all compactly generated modular
quantales, ideal lattices `Ideal R`, and frames), if $x \wedge y = \bot$, then $y$ admits a
$\mu$-complement containing $x$. -/
theorem exists_isMuComplement_ge {L : Type*} [CompleteLattice L] [IsModularLattice L]
    [IsUpperContinuousLattice L] {x y : L} (hxy : x ⊓ y = ⊥) :
    ∃ y' : L, x ≤ y' ∧ IsMuComplement y y' := by
  obtain ⟨y', hxy', hy', hess⟩ := exists_isEssentialElement_sup_of_inf_eq_bot hxy
  exact ⟨y', hxy', isMuComplement_iff.mpr ⟨hy', hess.isMuElement⟩⟩

/-- Every element of an upper continuous modular complete lattice admits a $\mu$-complement. -/
theorem exists_isMuComplement {L : Type*} [CompleteLattice L] [IsModularLattice L]
    [IsUpperContinuousLattice L] (y : L) : ∃ y' : L, IsMuComplement y y' :=
  let ⟨y', _, hy'⟩ := exists_isMuComplement_ge (bot_inf_eq y); ⟨y', hy'⟩

/-- If a complete lattice $L$ has no proper $\mu$-elements (`∀ x, IsProper x → ¬ IsMuElement x`),
then $L$ is complemented (in fact `⊥ = ⊤`, since `⊥` is always a $\mu$-element). -/
theorem complementedLattice_of_forall_isProper_not_isMuElement {L : Type*} [CompleteLattice L]
    (h : ∀ x : L, MultiplicativeLattice.IsProper x → ¬ IsMuElement x) :
    ComplementedLattice L := by
  have hbot_mu : IsMuElement (⊥ : L) :=
    isMuElement_iff_forall_two.mpr fun y _ _ hbot ↦ False.elim (hbot (bot_inf_eq y))
  have hbot_top : (⊥ : L) = ⊤ := by
    by_contra hne
    exact h ⊥ (MultiplicativeLattice.isProper_iff.mpr (bot_lt_iff_ne_bot.mpr (Ne.symm hne)))
      hbot_mu
  refine ⟨fun x ↦ ⟨⊤, IsCompl.of_eq ?_ (sup_top_eq x)⟩⟩
  rw [inf_top_eq]; exact le_antisymm (le_top.trans hbot_top.symm.le) bot_le

/-- In an upper continuous modular complete lattice, if $L$ has no nonzero proper $\mu$-elements,
then $L$ is a complemented lattice. -/
theorem complementedLattice_of_forall_ne_bot_isProper_not_isMuElement {L : Type*}
    [CompleteLattice L] [IsModularLattice L] [IsUpperContinuousLattice L]
    (h : ∀ x : L, x ≠ ⊥ → MultiplicativeLattice.IsProper x → ¬ IsMuElement x) :
    ComplementedLattice L := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hx : x = ⊥
  · exact hx ▸ ⟨⊤, isCompl_bot_top⟩
  · obtain ⟨y, hxy⟩ := exists_isMuComplement x
    rcases isMuComplement_iff.mp hxy with ⟨hinf, hmu⟩
    have hne_bot : x ⊔ y ≠ ⊥ := fun hsup ↦ hx (le_bot_iff.mp (le_sup_left.trans hsup.le))
    have hsup_top : x ⊔ y = ⊤ := by
      by_contra hne_top
      exact h (x ⊔ y) hne_bot
        (MultiplicativeLattice.isProper_iff.mpr (lt_top_iff_ne_top.mpr hne_top)) hmu
    exact ⟨y, IsCompl.of_eq hinf hsup_top⟩

/-- If $x$ is a pseudo-complement of $y$ in a bounded modular lattice, then $y \vee x$ is an
essential element (without completeness or upper continuity hypotheses). -/
theorem IsPseudocomplement.isEssentialElement_sup {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] {y x : L} (h : IsPseudocomplement y x) :
    IsEssentialElement (y ⊔ x) := by
  rw [isEssentialElement_iff_eq_bot]
  intro w hw
  have hw_le : w ≤ y ⊔ x := le_trans
    (le_sup_right.trans (h.le_of_inf_eq_bot (inf_sup_eq_bot_of_inf_eq_bot h.inf_eq_bot hw)))
    le_sup_right
  rw [← inf_eq_right.mpr hw_le, hw]

/-- Every pseudo-complement in a bounded modular lattice (in particular, in every modular quantale)
is unconditionally a $\mu$-complement. -/
theorem IsPseudocomplement.isMuComplement {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] {y x : L} (h : IsPseudocomplement y x) : IsMuComplement y x :=
  isMuComplement_iff.mpr ⟨h.inf_eq_bot, h.isEssentialElement_sup.isMuElement⟩

/-! ### Counterexample to Unrestricted $\mu$-Complement Existence Without Upper Continuity -/

private def pairClosedReal (p q : ℝ) : TopologicalSpace.Closeds ℝ :=
  ⟨{p, q}, isClosed_singleton.union isClosed_singleton⟩

@[simp] private lemma mem_pairClosedReal {p q t : ℝ} :
    t ∈ pairClosedReal p q ↔ t = p ∨ t = q := by
  change t ∈ ({p, q} : Set ℝ) ↔ t = p ∨ t = q; simp

private lemma closed_ne_bot_of_mem {K : TopologicalSpace.Closeds ℝ} {t : ℝ} (ht : t ∈ K) :
    K ≠ ⊥ := fun h ↦ by rw [h] at ht; exact ht

/-- In the distributive (hence modular) integral commutative quantale
`AdjoinTopQuantale (TopologicalSpace.Closeds ℝ)`, the element corresponding to `{0, 1} ⊆ ℝ`
satisfies `⊥ ⊓ y = ⊥` yet admits no $\mu$-complement, demonstrating that upper continuity cannot
be omitted in general modular quantales. -/
theorem not_exists_isMuComplement_closeds_real :
    let y : AdjoinTopQuantale (TopologicalSpace.Closeds ℝ) :=
      AdjoinTopQuantale.of ⟨{0, 1}, isClosed_singleton.union isClosed_singleton⟩
    ⊥ ⊓ y = ⊥ ∧ ¬ ∃ y' : AdjoinTopQuantale (TopologicalSpace.Closeds ℝ), IsMuComplement y y' := by
  dsimp only
  set K₀ : TopologicalSpace.Closeds ℝ := pairClosedReal 0 1
  change ⊥ ⊓ AdjoinTopQuantale.of K₀ = ⊥ ∧
    ¬ ∃ y' : AdjoinTopQuantale (TopologicalSpace.Closeds ℝ),
        IsMuComplement (AdjoinTopQuantale.of K₀) y'
  refine ⟨bot_inf_eq _, fun ⟨y', hy'⟩ ↦ ?_⟩
  rcases isMuComplement_iff.mp hy' with ⟨hdisj, hmu⟩
  rcases AdjoinTopQuantale.eq_top_or_exists_of y' with rfl | ⟨F, rfl⟩
  · rw [inf_top_eq, AdjoinTopQuantale.of_eq_bot_iff] at hdisj
    exact closed_ne_bot_of_mem (t := 0) (by simp [K₀]) hdisj
  · rw [← AdjoinTopQuantale.of_inf, AdjoinTopQuantale.of_eq_bot_iff] at hdisj
    have hnF (i : ℝ) (hi : i ∈ K₀) : i ∉ F := fun hiF ↦
      closed_ne_bot_of_mem (K := K₀ ⊓ F) (t := i) ⟨hi, hiF⟩ hdisj
    have hcover : ∀ p : ℝ, p = 0 ∨ p = 1 ∨ p ∈ F := by
      intro p; by_contra! hp; rcases hp with ⟨hp0, hp1, hpF⟩
      have hky (i : ℝ) (hi : i ∈ K₀) :
          (AdjoinTopQuantale.of K₀ ⊔ AdjoinTopQuantale.of F) ⊓
            AdjoinTopQuantale.of (pairClosedReal i p) ≠ ⊥ := by
        rw [← AdjoinTopQuantale.of_sup, ← AdjoinTopQuantale.of_inf, ne_eq,
          AdjoinTopQuantale.of_eq_bot_iff]
        exact closed_ne_bot_of_mem (t := i)
          ⟨TopologicalSpace.Closeds.coe_sup K₀ F ▸ Or.inl hi, by simp⟩
      have hy₁₂ : AdjoinTopQuantale.of (pairClosedReal 0 p) ⊓
          AdjoinTopQuantale.of (pairClosedReal 1 p) ≠ ⊥ := by
        rw [← AdjoinTopQuantale.of_inf, ne_eq, AdjoinTopQuantale.of_eq_bot_iff]
        exact closed_ne_bot_of_mem (t := p) ⟨by simp, by simp⟩
      apply isMuElement_iff_forall_two.mp hmu _ _ hy₁₂
        (hky 0 (by simp [K₀])) (hky 1 (by simp [K₀]))
      rw [← AdjoinTopQuantale.of_sup, ← AdjoinTopQuantale.of_inf, ← AdjoinTopQuantale.of_inf,
        AdjoinTopQuantale.of_eq_bot_iff]
      ext t
      simp only [TopologicalSpace.Closeds.coe_inf, TopologicalSpace.Closeds.coe_sup,
        TopologicalSpace.Closeds.coe_bot, Set.mem_inter_iff, Set.mem_union, SetLike.mem_coe,
        mem_pairClosedReal, Set.mem_empty_iff_false, iff_false]
      rintro ⟨htKF, (ht0 | htp), (ht1 | htp')⟩
      · linarith
      · exact hp0 (htp'.symm.trans ht0)
      · exact hp1 (htp.symm.trans ht1)
      · subst htp
        rcases htKF with htK | htF
        · simp only [K₀, mem_pairClosedReal] at htK; exact htK.elim hp0 hp1
        · exact hpF htF
    have hcompl : (F : Set ℝ)ᶜ = ({0, 1} : Set ℝ) := by
      ext t
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun htF ↦ (hcover t).elim Or.inl (fun h ↦ h.elim Or.inr fun ht ↦ absurd ht htF),
        fun h ↦ h.elim (fun h0 ↦ h0 ▸ hnF 0 (by simp [K₀]))
          (fun h1 ↦ h1 ▸ hnF 1 (by simp [K₀]))⟩
    have hopen : IsOpen ({0, 1} : Set ℝ) := hcompl ▸ F.isClosed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
    let r : ℝ := min (ε / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hε) (by linarith)
    have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hr_mem : r ∈ ({0, 1} : Set ℝ) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrε)
    rcases Set.mem_insert_iff.mp hr_mem with hr_eq0 | hr_mem1
    · linarith
    · have hr_eq1 : r = 1 := Set.mem_singleton_iff.mp hr_mem1; linarith

/-! ### $\mu$-Closed Elements and Pseudo-Complements -/

/-- In an upper continuous modular complete lattice, every $\mu$-closed element $a$ is maximal
among elements disjoint from some $b \in L$ (`Maximal (fun z ↦ b ⊓ z = ⊥) a`). -/
theorem IsMuClosed.exists_maximal_inf_eq_bot {L : Type*} [CompleteLattice L]
    [IsModularLattice L] [IsUpperContinuousLattice L] {a : L} (ha : IsMuClosed a) :
    ∃ b : L, Maximal (fun z : L ↦ b ⊓ z = ⊥) a := by
  obtain ⟨b, _, hb⟩ := exists_le_and_maximal_inf_eq_bot (bot_inf_eq a)
  refine ⟨b, by dsimp; rw [inf_comm, hb.prop], fun c hbc hac ↦ ?_⟩
  have hess : IsEssentialDown a c := by
    rw [isEssentialDown_iff]
    refine ⟨hac, fun u huc hu0 hau ↦ hu0 ?_⟩
    have haub : (a ⊔ u) ⊓ b = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_right b (sup_le hac huc)).trans (inf_comm c b ▸ hbc.le))
    have hub_le : u ⊔ b ≤ b := hb.le_of_ge (inf_sup_eq_bot_of_inf_eq_bot hau haub) le_sup_right
    exact le_bot_iff.mp ((le_inf (le_sup_left.trans hub_le) huc).trans hbc.le)
  exact ((isEssentiallyClosed_iff.mp ha.isEssentiallyClosed) c hess).symm.le

/-- In any frame, every $\mu$-closed element $a$ is regular (`aᶜᶜ = a`) and is the
greatest-disjoint pseudo-complement of $a^{\mathrm{compl}}$. -/
theorem IsMuClosed.isPseudocomplement_compl {L : Type*} [Order.Frame L] {a : L}
    (ha : IsMuClosed a) : IsPseudocomplement aᶜ a := by
  have h1 : IsPseudocomplement a aᶜ := isPseudocomplement_iff_eq_compl.mpr rfl
  have h2 : IsPseudocomplement aᶜ aᶜᶜ := isPseudocomplement_iff_eq_compl.mpr rfl
  have hale : a ≤ aᶜᶜ := h2.le_of_inf_eq_bot (inf_comm a aᶜ ▸ h1.inf_eq_bot)
  have hess : IsEssentialDown a aᶜᶜ := isEssentialDown_iff.mpr ⟨hale, fun y hy hy0 hay ↦
    hy0 (le_bot_iff.mp ((le_inf (h1.le_of_inf_eq_bot hay) hy).trans h2.inf_eq_bot.le))⟩
  have heq : a = aᶜᶜ := (isEssentiallyClosed_iff.mp ha.isEssentiallyClosed) aᶜᶜ hess
  rwa [← heq] at h2

/-- In any frame, every $\mu$-closed element is a greatest-disjoint pseudo-complement of some
element of the frame. -/
theorem IsMuClosed.exists_isPseudocomplement_frame {L : Type*} [Order.Frame L] {a : L}
    (ha : IsMuClosed a) : ∃ b : L, IsPseudocomplement b a :=
  ⟨aᶜ, ha.isPseudocomplement_compl⟩

/-- Coordinate hyperplane $\{v \in \mathbb{F}_2^3 \mid v_i = 0\}$ over `ZMod 2`. -/
def coordHyperplaneF2 (i : Fin 3) : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {v | v i = 0}
  add_mem' {u v} hu hv := by change u i + v i = 0; rw [hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by change c * v i = 0; rw [hv, mul_zero]

@[simp] lemma mem_coordHyperplaneF2 {i : Fin 3} {v : Fin 3 → ZMod 2} :
    v ∈ coordHyperplaneF2 i ↔ v i = 0 := by rfl

/-- The hyperplane $v_2 = 0$ in $\mathbb{F}_2^3$ equals the span of $(1, 0, 0)$ and $(0, 1, 0)$. -/
lemma coordHyperplaneF2_two_eq_span :
    coordHyperplaneF2 2 =
      Submodule.span (ZMod 2) {(![1, 0, 0] : Fin 3 → ZMod 2), ![0, 1, 0]} := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hv2 : v 2 = 0 := hv
    have hv_eq : v = v 0 • (![1, 0, 0] : Fin 3 → ZMod 2) + v 1 • ![0, 1, 0] := by
      ext j; fin_cases j <;> simp [hv2]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro v (rfl | rfl) <;> simp

/-- Finiteness of `AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2))`. -/
instance instFiniteAdjoinTopSubmoduleF2 :
    Finite (AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  have : Finite (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  inferInstance

/-- Compact generation of `AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2))`. -/
instance instIsCompactlyGeneratedAdjoinTopSubmoduleF2 :
    IsCompactlyGenerated (AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  have : Finite (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  inferInstance

private lemma submodule_ne_bot_of_mem {S : Submodule (ZMod 2) (Fin 3 → ZMod 2)}
    {v : Fin 3 → ZMod 2} (hv : v ∈ S) (hv0 : v ≠ 0) : S ≠ ⊥ :=
  fun h ↦ hv0 (by rwa [h, Submodule.mem_bot] at hv)

/-- In the finite (hence compactly generated and upper continuous) modular integral commutative
quantale `AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2))`, the plane $v_2 = 0$ is
$\mu$-closed yet is not the greatest-disjoint pseudo-complement (`IsPseudocomplement`) of any
element. -/
theorem isMuClosed_and_not_exists_isPseudocomplement_finite_modular :
    let a : AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
      AdjoinTopQuantale.of (coordHyperplaneF2 2)
    IsMuClosed a ∧
      ¬ ∃ c : AdjoinTopQuantale (Submodule (ZMod 2) (Fin 3 → ZMod 2)),
          IsPseudocomplement c a := by
  dsimp only
  set W := coordHyperplaneF2 2
  let e₀ : Fin 3 → ZMod 2 := ![1, 0, 0]
  let e₁ : Fin 3 → ZMod 2 := ![0, 1, 0]
  let e₂ : Fin 3 → ZMod 2 := ![0, 0, 1]
  have he₀ : e₀ ≠ 0 := fun h ↦ absurd (congrFun h 0) (by decide)
  have he₁ : e₁ ≠ 0 := fun h ↦ absurd (congrFun h 1) (by decide)
  have he₂ : e₂ ≠ 0 := fun h ↦ absurd (congrFun h 2) (by decide)
  have hof_inf {A B : Submodule (ZMod 2) (Fin 3 → ZMod 2)} {v : Fin 3 → ZMod 2}
      (hv : v ∈ A ⊓ B) (hv0 : v ≠ 0) : AdjoinTopQuantale.of A ⊓ AdjoinTopQuantale.of B ≠ ⊥ := by
    rw [← AdjoinTopQuantale.of_inf, ne_eq, AdjoinTopQuantale.of_eq_bot_iff]
    exact submodule_ne_bot_of_mem hv hv0
  refine ⟨isMuClosed_iff.mpr fun b hb ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · by_contra hne
    rcases isMuElementDown_iff_forall_two.mp hb with ⟨hab, hmu⟩
    have htop_le : AdjoinTopQuantale.of (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ≤ b := by
      rcases AdjoinTopQuantale.eq_top_or_exists_of b with rfl | ⟨B, rfl⟩
      · exact le_top
      · rw [AdjoinTopQuantale.of_le_of] at hab ⊢
        obtain ⟨u, huB, huW⟩ : ∃ u ∈ B, u ∉ W := by
          by_contra! hall; exact hne (congrArg AdjoinTopQuantale.of (le_antisymm hab hall))
        have hu2 : u 2 = 1 := (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) (u 2) huW
        intro v _
        have hwW : v - v 2 • u ∈ W := by simp [W, hu2]
        simpa using B.add_mem (hab hwW) (B.smul_mem (v 2) huB)
    apply hmu (AdjoinTopQuantale.of (coordHyperplaneF2 1))
      (AdjoinTopQuantale.of (coordHyperplaneF2 0))
      ((AdjoinTopQuantale.of_le_of.mpr le_top).trans htop_le)
      ((AdjoinTopQuantale.of_le_of.mpr le_top).trans htop_le)
      (hof_inf ⟨rfl, rfl⟩ he₂) (hof_inf ⟨rfl, rfl⟩ he₀) (hof_inf ⟨rfl, rfl⟩ he₁)
    rw [← AdjoinTopQuantale.of_inf, ← AdjoinTopQuantale.of_inf, AdjoinTopQuantale.of_eq_bot_iff,
      Submodule.eq_bot_iff]
    rintro v ⟨hv2, hv1, hv0⟩; ext j; fin_cases j <;> assumption
  · rcases AdjoinTopQuantale.eq_top_or_exists_of c with rfl | ⟨C, rfl⟩
    · have hW0 : W = ⊥ := AdjoinTopQuantale.of_eq_bot_iff.mp (by simpa using hc.inf_eq_bot)
      exact submodule_ne_bot_of_mem (S := W) (v := e₀) rfl he₀ hW0
    · have hCW : C ⊓ W = ⊥ :=
        AdjoinTopQuantale.of_eq_bot_iff.mp (AdjoinTopQuantale.of_inf C W ▸ hc.inf_eq_bot)
      by_cases hC : C = ⊥
      · subst hC
        have hle := hc.le_of_inf_eq_bot (z := AdjoinTopQuantale.of (Submodule.span (ZMod 2) {e₂}))
          (by rw [AdjoinTopQuantale.of_bot, bot_inf_eq])
        rw [AdjoinTopQuantale.of_le_of, Submodule.span_singleton_le_iff_mem,
          mem_coordHyperplaneF2] at hle
        exact absurd hle (by decide)
      · obtain ⟨u, huC, hu0⟩ : ∃ u ∈ C, u ≠ 0 := by
          by_contra! hall; exact hC ((Submodule.eq_bot_iff C).mpr hall)
        have hu2 : u 2 ≠ 0 := fun h0 ↦
          submodule_ne_bot_of_mem (S := C ⊓ W) (v := u) ⟨huC, h0⟩ hu0 hCW
        let v₀ : Fin 3 → ZMod 2 := u + e₀
        have hdisj : AdjoinTopQuantale.of C ⊓
            AdjoinTopQuantale.of (Submodule.span (ZMod 2) {v₀}) = ⊥ := by
          rw [← AdjoinTopQuantale.of_inf, AdjoinTopQuantale.of_eq_bot_iff, Submodule.eq_bot_iff]
          intro w hw
          rcases Submodule.mem_span_singleton.mp hw.2 with ⟨r, rfl⟩
          fin_cases r
          · change (0 : ZMod 2) • v₀ = 0; simp
          · exfalso
            have hvC : u + e₀ ∈ C := by
              have h1 := hw.1; change (1 : ZMod 2) • v₀ ∈ C at h1; simpa [v₀] using h1
            have he₀C : e₀ ∈ C := by simpa using C.sub_mem hvC huC
            exact submodule_ne_bot_of_mem (S := C ⊓ W) (v := e₀) ⟨he₀C, rfl⟩ he₀ hCW
        have hle := hc.le_of_inf_eq_bot hdisj
        rw [AdjoinTopQuantale.of_le_of, Submodule.span_singleton_le_iff_mem,
          mem_coordHyperplaneF2] at hle
        have he₀2 : e₀ 2 = 0 := rfl
        simp only [v₀, Pi.add_apply, he₀2, add_zero] at hle
        exact hu2 hle

/-! ### Non-Equivalence of Pseudo-Complements, Upward $\mu$-Transfer, and $\mu$-Closedness -/

private lemma isMuElementDown_singleton_zero_fin3 :
    IsMuElementDown ({0} : Set (Fin 3)) {0, 1} := by
  rw [isMuElementDown_iff_forall_two]
  refine ⟨by intro t ht; simp at ht; simp [ht], fun y z _ _ _ hy hz hbot ↦ ?_⟩
  obtain ⟨t₁, ht₁0, ht₁y⟩ := Set.nonempty_iff_ne_empty.mpr hy
  obtain ⟨t₂, ht₂0, ht₂z⟩ := Set.nonempty_iff_ne_empty.mpr hz
  rw [Set.mem_singleton_iff.mp ht₁0] at ht₁y
  rw [Set.mem_singleton_iff.mp ht₂0] at ht₂z
  have hmem : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) ∩ (y ∩ z) := ⟨rfl, ht₁y, ht₂z⟩
  rw [show ({0} : Set (Fin 3)) ∩ (y ∩ z) = ∅ from hbot] at hmem; exact hmem

private lemma not_isMuClosed_singleton_zero_fin3 :
    ¬ IsMuClosed ({0} : Set (Fin 3)) := fun hclosed ↦ by
  have heq := (isMuClosed_iff.mp hclosed) {0, 1} isMuElementDown_singleton_zero_fin3
  have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  rw [← heq] at h1; simp at h1

/-- In the power-set frame `Set (Fin 3)`, `{0}` is the pseudo-complement (and complement) of
`{1, 2}`, yet `{0}` is not $\mu$-closed since `{0}` is a $\mu$-element in `{0, 1}↓`. -/
theorem isPseudocomplement_and_not_isMuClosed_fin3 :
    IsPseudocomplement ({1, 2} : Set (Fin 3)) {0} ∧
      IsMuElementDown ({0} : Set (Fin 3)) {0, 1} ∧
      ¬ IsMuClosed ({0} : Set (Fin 3)) := by
  refine ⟨isPseudocomplement_iff_eq_compl.mpr ?_, isMuElementDown_singleton_zero_fin3,
    not_isMuClosed_singleton_zero_fin3⟩
  ext i; fin_cases i <;> simp

/-- If $a$ is $\mu$-closed in a bounded meet-semilattice $L$ (in particular, in any frame), then
for every $\mu$-element $b \ge a$, $b$ is a $\mu$-element in the upset
$a^\uparrow = \mathrm{Set.Ici}\ a$. -/
theorem IsMuClosed.isMuElementUp_of_isMuElement {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    {a b : L} (ha : IsMuClosed a) (hab : a ≤ b) (hb : IsMuElement b) : IsMuElementUp b a :=
  isMuElementUp_iff_forall_two.mpr ⟨hab, fun x₁ x₂ _ _ hx₁₂ _ _ hba ↦
    hx₁₂ ((isMuClosed_iff.mp ha) (x₁ ⊓ x₂) (hba ▸ hb.isMuElementDown_inf (x₁ ⊓ x₂))).symm⟩

/-- Strengthening of upward transfer: if $a$ is $\mu$-closed and $b \ge a$ is a $\mu$-element,
then $b$ is even essential in $a^\uparrow = \mathrm{Set.Ici}\ a$. -/
theorem IsMuClosed.isEssentialUp_of_isMuElement {L : Type*} [SemilatticeInf L] [BoundedOrder L]
    {a b : L} (ha : IsMuClosed a) (hab : a ≤ b) (hb : IsMuElement b) : IsEssentialUp b a :=
  isEssentialUp_iff.mpr ⟨hab, fun y _ hya hba ↦
    hya ((isMuClosed_iff.mp ha) y (hba ▸ hb.isMuElementDown_inf y)).symm⟩

/-- In the power-set frame `Set (Fin 3)`, `{0}` satisfies upward $\mu$-element transfer
(`∀ b, {0} ≤ b → IsMuElement b → IsMuElementUp b {0}`), yet `{0}` is not $\mu$-closed. -/
theorem forall_isMuElementUp_and_not_isMuClosed_fin3 :
    (∀ b : Set (Fin 3), ({0} : Set (Fin 3)) ≤ b → IsMuElement b → IsMuElementUp b {0}) ∧
      ¬ IsMuClosed ({0} : Set (Fin 3)) := by
  refine ⟨fun b h0b hb ↦ ?_, not_isMuClosed_singleton_zero_fin3⟩
  have h0_mem : (0 : Fin 3) ∈ b := h0b rfl
  by_cases h1 : (1 : Fin 3) ∈ b
  · by_cases h2 : (2 : Fin 3) ∈ b
    · have hb_top : b = ⊤ := by ext i; fin_cases i <;> simp [h0_mem, h1, h2]
      subst hb_top
      exact (isEssentialUp_iff.mpr
        ⟨le_top, fun y _ hy htop ↦ hy (top_inf_eq y ▸ htop)⟩).isMuElementUp
    · exfalso
      apply isMuElement_iff_forall_two.mp hb {0, 2} {1, 2}
        (Set.nonempty_iff_ne_empty.mp ⟨2, by simp, by simp⟩)
        (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem, by simp⟩)
        (Set.nonempty_iff_ne_empty.mp ⟨1, h1, by simp⟩)
      ext i; fin_cases i <;> simp [h2]
  · by_cases h2 : (2 : Fin 3) ∈ b
    · exfalso
      apply isMuElement_iff_forall_two.mp hb {0, 1} {1, 2}
        (Set.nonempty_iff_ne_empty.mp ⟨1, by simp, by simp⟩)
        (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem, by simp⟩)
        (Set.nonempty_iff_ne_empty.mp ⟨2, h2, by simp⟩)
      ext i; fin_cases i <;> simp [h1]
    · have hb_eq : b = {0} := by ext i; fin_cases i <;> simp [h0_mem, h1, h2]
      subst hb_eq
      exact isMuElementUp_iff_forall_two.mpr
        ⟨le_rfl, fun y _ h0y _ _ h0y_ne _ ↦ False.elim (h0y_ne (inf_eq_left.mpr h0y))⟩

end Papers.arxiv_2503_06739
