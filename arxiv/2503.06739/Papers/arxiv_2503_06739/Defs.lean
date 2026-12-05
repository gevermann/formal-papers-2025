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

public import PaperLib.Order.Frame.Subframe
public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Heyting.Regular
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Basic Equivalence for $\mu$-Elements

This module formalizes the foundational definitions and basic equivalences of Caviglia, Goswami,
and Mesiti, *$\mu$-elements: An extension of essential elements* (`arXiv:2503.06739v1`), built on
canonical `Mathlib` and `PaperLib` order and quantale carriers (`CompleteLattice`, `IsQuantale`,
`MultiplicativeLattice.IsIntegral`, `Order.Frame`, `Heyting.IsRegular`, `Set.Iic`, and
`Set.Ici`).

## Main declarations

- `Papers.arxiv_2503_06739.QuantaleHom`: quantale homomorphisms preserving arbitrary joins,
  multiplication, and `1`, together with right-adjoint contraction `QuantaleHom.contraction`.
- `Papers.arxiv_2503_06739.IsPseudocomplement`: pseudo-complements (greatest disjoint
  elements).
- `Papers.arxiv_2503_06739.IsRegularQuantaleElement`, `Papers.arxiv_2503_06739.socle`:
  annihilator-regular elements and the socle (join of all atoms).
- `Papers.arxiv_2503_06739.IsEssentialElement`, `Papers.arxiv_2503_06739.IsEssentialDown`,
  `Papers.arxiv_2503_06739.IsEssentialUp`, `Papers.arxiv_2503_06739.IsEssentiallyClosed`:
  essential elements, relative essentiality in downsets/upsets, and essential closedness.
- `Papers.arxiv_2503_06739.IsMuElement`, `Papers.arxiv_2503_06739.IsMuElementDown`,
  `Papers.arxiv_2503_06739.IsMuElementUp`, `Papers.arxiv_2503_06739.kappaUp`:
  $\mu$-elements, relative $\mu$-elements in $b^\downarrow$ and $b^\uparrow$, and the upset join
  map $\kappa_a(x) = x \vee a$.
- `Papers.arxiv_2503_06739.IsMuComplement`, `Papers.arxiv_2503_06739.IsMuClosed`:
  $\mu$-complements and $\mu$-closed elements.
- `Papers.arxiv_2503_06739.IsIrreducibleLattice`,
  `Papers.arxiv_2503_06739.IsIrreducibleElement`: irreducible quantales/lattices and
  irreducible elements.
- `Papers.arxiv_2503_06739.IsUpperContinuousLattice`: upper continuous complete lattices
  (directed joins commute with binary meets), satisfied by all compactly generated lattices and
  all frames.
- `Papers.arxiv_2503_06739.IsEssentialElement.isMuElement`,
  `Papers.arxiv_2503_06739.IsAtom.isMuElement`: essential elements and atoms are $\mu$-elements.
- `Papers.arxiv_2503_06739.isMuElement_iff_forall_two`: binary ($n = 2$) characterization of
  $\mu$-elements.
- `Papers.arxiv_2503_06739.IsMuElement.isMuElementDown_inf`: if $a$ is a $\mu$-element, then
  $(a \wedge b) \leadsto_\mu b^\downarrow$ for every $b$.
- `Papers.arxiv_2503_06739.OrderIso.isEssentialElement_iff`,
  `Papers.arxiv_2503_06739.OrderIso.isMuElement_iff`: order isomorphism invariance.
- `Papers.arxiv_2503_06739.AdjoinTopQuantale`: integral commutative quantale formed by
  adjoining an isolated multiplicative identity $\top$ above a complete lattice $L$.

## Source correspondence

Corresponds to `muel.tex` (`arXiv:2503.06739v1`):
- Section 2 (`\label{bck}`, lines 93--127): `QuantaleHom`, `IsPseudocomplement`,
  `IsRegularQuantaleElement`, `socle`, `IsEssentialElement`, `IsEssentialDown`, `IsEssentialUp`,
  `IsEssentiallyClosed` (with `Heyting.IsRegular` from `Mathlib.Order.Heyting.Regular`).
- Definition `\label{mid}` (lines 133--139): `IsMuElement`, `IsMuElementDown`, `IsMuElementUp`.
- Proposition `\label{eim}` (lines 150--156): `IsEssentialElement.isMuElement`.
- Proposition `\label{net}` (lines 181--193): `isMuElement_iff_forall_two`.
- Proposition `\label{bpmi}` (`\label{atmu}`, line 209): `IsAtom.isMuElement`.
- Section 3 (line 292): `kappaUp`.
- Proposition `\label{kp1}` (`\label{pp1}`, lines 325, 362--363): `IsMuElement.isMuElementDown_inf`.
- Section 4 Definition (lines 422--425): `IsMuComplement`, `IsMuClosed`.
- Definition `\label{defirreducible}` (lines 608--610): `IsIrreducibleLattice`,
  `IsIrreducibleElement`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream section notes.
-/

public section

namespace Papers.arxiv_2503_06739

/-! ### Quantale Homomorphisms and Contractions -/

/-- A homomorphism of unital quantales preserving arbitrary suprema, multiplication, and `1`. -/
structure QuantaleHom (L L' : Type*) [SupSet L] [MulOneClass L] [SupSet L'] [MulOneClass L']
    extends sSupHom L L', L →* L'

/-- Underlying `sSupHom` of a `QuantaleHom`. -/
add_decl_doc QuantaleHom.tosSupHom

/-- Underlying `MonoidHom` of a `QuantaleHom`. -/
add_decl_doc QuantaleHom.toMonoidHom

namespace QuantaleHom

section Basic

variable {L L' L'' : Type*} [CompleteLattice L] [MulOneClass L]
  [CompleteLattice L'] [MulOneClass L'] [CompleteLattice L''] [MulOneClass L'']

/-- `FunLike` instance for `QuantaleHom`. -/
instance instFunLike : FunLike (QuantaleHom L L') L L' where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- `sSupHomClass` instance for `QuantaleHom`. -/
instance instsSupHomClass : sSupHomClass (QuantaleHom L L') L L' where
  map_sSup f := f.map_sSup'

/-- `MonoidHomClass` instance for `QuantaleHom`. -/
instance instMonoidHomClass : MonoidHomClass (QuantaleHom L L') L L' where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

@[ext]
lemma ext {f g : QuantaleHom L L'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
lemma coe_tosSupHom (f : QuantaleHom L L') : ⇑f.tosSupHom = ⇑f := by rfl

lemma coe_toMonoidHom (f : QuantaleHom L L') : ⇑f.toMonoidHom = ⇑f := by rfl

/-- A `QuantaleHom` is monotone. -/
lemma monotone (f : QuantaleHom L L') : Monotone f :=
  OrderHomClass.mono f.tosSupHom

lemma map_bot (f : QuantaleHom L L') : f ⊥ = ⊥ :=
  BotHomClass.map_bot f.tosSupHom

lemma map_sup (f : QuantaleHom L L') (x y : L) : f (x ⊔ y) = f x ⊔ f y :=
  SupHomClass.map_sup f.tosSupHom x y

lemma map_le_inf (f : QuantaleHom L L') (x y : L) : f (x ⊓ y) ≤ f x ⊓ f y :=
  le_inf (f.monotone inf_le_left) (f.monotone inf_le_right)

@[simp]
lemma map_top [MultiplicativeLattice.IsIntegral L] [MultiplicativeLattice.IsIntegral L']
    (f : QuantaleHom L L') : f ⊤ = ⊤ := by
  rw [← MultiplicativeLattice.one_eq_top (M := L), map_one,
    MultiplicativeLattice.one_eq_top (M := L')]

/-- Identity quantale homomorphism. -/
def id (K : Type*) [CompleteLattice K] [MulOneClass K] : QuantaleHom K K where
  tosSupHom := sSupHom.id K
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma id_apply (x : L) : QuantaleHom.id L x = x := by rfl

/-- Composition of quantale homomorphisms. -/
def comp (g : QuantaleHom L' L'') (f : QuantaleHom L L') : QuantaleHom L L'' where
  tosSupHom := g.tosSupHom.comp f.tosSupHom
  map_one' := by simp
  map_mul' x y := by simp

@[simp]
lemma comp_apply (g : QuantaleHom L' L'') (f : QuantaleHom L L') (x : L) :
    g.comp f x = g (f x) := by rfl

/-- Right Galois adjoint (contraction $\varphi^{-1}$) of a quantale homomorphism $\varphi$,
mapping $y \in L'$ to $\bigvee \{x \in L \mid \varphi(x) \le y\}$. -/
noncomputable def contraction (f : QuantaleHom L L') : sInfHom L' L :=
  f.tosSupHom.rightAdjoint

lemma contraction_def (f : QuantaleHom L L') :
    f.contraction = f.tosSupHom.rightAdjoint := by rfl

lemma contraction_apply (f : QuantaleHom L L') (y : L') :
    f.contraction y = sSup {x : L | f x ≤ y} := by
  rw [contraction_def, sSupHom.rightAdjoint_apply, coe_tosSupHom]

/-- Galois connection between a quantale homomorphism and its contraction. -/
lemma gc_contraction (f : QuantaleHom L L') : GaloisConnection f f.contraction := by
  simpa only [contraction_def, coe_tosSupHom] using sSupHom.gc f.tosSupHom

@[simp]
lemma le_contraction_iff (f : QuantaleHom L L') {x : L} {y : L'} :
    x ≤ f.contraction y ↔ f x ≤ y := by
  simpa only [contraction_def, coe_tosSupHom] using sSupHom.le_rightAdjoint_iff f.tosSupHom

lemma le_contraction_apply (f : QuantaleHom L L') (x : L) :
    x ≤ f.contraction (f x) :=
  (f.le_contraction_iff).mpr le_rfl

lemma apply_contraction_le (f : QuantaleHom L L') (y : L') :
    f (f.contraction y) ≤ y :=
  (f.le_contraction_iff).mp le_rfl

lemma contraction_inf (f : QuantaleHom L L') (y z : L') :
    f.contraction (y ⊓ z) = f.contraction y ⊓ f.contraction z :=
  InfHomClass.map_inf f.contraction y z

lemma contraction_top (f : QuantaleHom L L') : f.contraction ⊤ = ⊤ :=
  TopHomClass.map_top f.contraction

/-- For an injective quantale homomorphism $\varphi$, the contraction satisfies
$\varphi^{-1}(\varphi(x)) = x$ for every $x \in L$. -/
lemma contraction_apply_eq_self {f : QuantaleHom L L'} (hf : Function.Injective f) (x : L) :
    f.contraction (f x) = x := by
  apply hf
  exact le_antisymm (f.apply_contraction_le (f x)) (f.monotone (f.le_contraction_apply x))

/-- An injective quantale homomorphism reflects the partial order. -/
lemma le_iff_map_le {f : QuantaleHom L L'} (hf : Function.Injective f) {x y : L} :
    f x ≤ f y ↔ x ≤ y := by
  rw [← f.le_contraction_iff, f.contraction_apply_eq_self hf]

@[simp]
lemma map_eq_bot_iff {f : QuantaleHom L L'} (hf : Function.Injective f) {x : L} :
    f x = ⊥ ↔ x = ⊥ := by
  rw [← f.map_bot, hf.eq_iff]

end Basic

end QuantaleHom

/-! ### Background Lattice and Quantale Predicates -/

/-- An element $b$ is a *pseudo-complement* of $a$ if $b$ is the greatest element satisfying
$a \wedge b = \bot$. -/
def IsPseudocomplement {L : Type*} [SemilatticeInf L] [OrderBot L] (a b : L) : Prop :=
  a ⊓ b = ⊥ ∧ ∀ z : L, a ⊓ z = ⊥ → z ≤ b

lemma isPseudocomplement_def {L : Type*} [SemilatticeInf L] [OrderBot L] (a b : L) :
    IsPseudocomplement a b = (a ⊓ b = ⊥ ∧ ∀ z : L, a ⊓ z = ⊥ → z ≤ b) := by rfl

@[simp, grind =]
lemma isPseudocomplement_iff {L : Type*} [SemilatticeInf L] [OrderBot L] {a b : L} :
    IsPseudocomplement a b ↔ a ⊓ b = ⊥ ∧ ∀ z : L, a ⊓ z = ⊥ → z ≤ b := by rfl

lemma IsPseudocomplement.inf_eq_bot {L : Type*} [SemilatticeInf L] [OrderBot L] {a b : L}
    (h : IsPseudocomplement a b) : a ⊓ b = ⊥ := h.1

lemma IsPseudocomplement.le_of_inf_eq_bot {L : Type*} [SemilatticeInf L] [OrderBot L] {a b z : L}
    (h : IsPseudocomplement a b) (hz : a ⊓ z = ⊥) : z ≤ b := h.2 z hz

lemma IsPseudocomplement.inf_eq_bot_iff_le {L : Type*} [SemilatticeInf L] [OrderBot L] {a b z : L}
    (h : IsPseudocomplement a b) : a ⊓ z = ⊥ ↔ z ≤ b :=
  ⟨h.le_of_inf_eq_bot, fun hzb ↦ eq_bot_iff.mpr ((inf_le_inf_left a hzb).trans h.1.le)⟩

/-- Pseudo-complements of a given element are unique when they exist. -/
lemma IsPseudocomplement.unique {L : Type*} [SemilatticeInf L] [OrderBot L] {a b₁ b₂ : L}
    (h₁ : IsPseudocomplement a b₁) (h₂ : IsPseudocomplement a b₂) : b₁ = b₂ :=
  le_antisymm (h₂.le_of_inf_eq_bot h₁.inf_eq_bot) (h₁.le_of_inf_eq_bot h₂.inf_eq_bot)

/-- In a Heyting algebra (in particular, in any frame), $b$ is a pseudo-complement of $a$ if and
only if $b = a^{\mathrm{compl}}$. -/
lemma isPseudocomplement_iff_eq_compl {L : Type*} [HeytingAlgebra L] {a b : L} :
    IsPseudocomplement a b ↔ b = aᶜ := by
  constructor
  · intro h
    refine le_antisymm ?_ (h.le_of_inf_eq_bot inf_compl_eq_bot)
    exact le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr h.inf_eq_bot)
  · rintro rfl
    refine ⟨inf_compl_eq_bot, fun z hz ↦ ?_⟩
    exact le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (inf_comm a z ▸ hz))

/-- An element $a$ of a quantale is *regular* if $a^{\perp\perp} = a$. -/
def IsRegularQuantaleElement {L : Type*} [Semigroup L] [CompleteLattice L] (a : L) : Prop :=
  MultiplicativeLattice.ann (MultiplicativeLattice.ann a) = a

lemma isRegularQuantaleElement_def {L : Type*} [Semigroup L] [CompleteLattice L] (a : L) :
    IsRegularQuantaleElement a =
      (MultiplicativeLattice.ann (MultiplicativeLattice.ann a) = a) := by rfl

@[simp]
lemma isRegularQuantaleElement_iff {L : Type*} [Semigroup L] [CompleteLattice L] {a : L} :
    IsRegularQuantaleElement a ↔
      MultiplicativeLattice.ann (MultiplicativeLattice.ann a) = a := by rfl

/-- Under `MultiplicativeLattice.OfFrame`, frame regularity (`Heyting.IsRegular`) coincides with
quantale regularity. -/
lemma isRegularQuantaleElement_ofFrame_iff {L : Type*} [Order.Frame L]
    (x : MultiplicativeLattice.OfFrame L) :
    IsRegularQuantaleElement x ↔ Heyting.IsRegular x.of := by
  simp [IsRegularQuantaleElement, Heyting.IsRegular, MultiplicativeLattice.OfFrame.ext_iff,
    MultiplicativeLattice.OfFrame.of_ann]

/-- The *socle* $\mathrm{Soc}(L)$ of a complete lattice $L$ is the supremum of all atoms of $L$. -/
def socle (L : Type*) [CompleteLattice L] : L :=
  sSup {a : L | IsAtom a}

lemma socle_def (L : Type*) [CompleteLattice L] :
    socle L = sSup {a : L | IsAtom a} := by rfl

lemma IsAtom.le_socle {L : Type*} [CompleteLattice L] {a : L} (ha : IsAtom a) :
    a ≤ socle L :=
  le_sSup ha

/-! ### Upper Continuous Lattices -/

/-- A complete lattice $L$ is *upper continuous* if binary meets distribute over nonempty directed
suprema: $a \wedge \bigvee D = \bigvee_{d \in D} (a \wedge d)$. -/
class IsUpperContinuousLattice (L : Type*) [CompleteLattice L] : Prop where
  /-- Binary meets commute with suprema of directed subsets. -/
  inf_sSup_directed :
    ∀ (a : L) ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → a ⊓ sSup D = ⨆ d ∈ D, a ⊓ d

/-- Every compactly generated complete lattice is upper continuous. -/
instance instIsUpperContinuousLatticeOfIsCompactlyGenerated (L : Type*) [CompleteLattice L]
    [IsCompactlyGenerated L] : IsUpperContinuousLattice L where
  inf_sSup_directed _ _ _ hdir := hdir.inf_sSup_eq

/-- Every frame is upper continuous. -/
instance instIsUpperContinuousLatticeOfFrame (L : Type*) [Order.Frame L] :
    IsUpperContinuousLattice L where
  inf_sSup_directed _ _ _ _ := inf_sSup_eq

lemma disjoint_sSup_of_directedOn {L : Type*} [CompleteLattice L] [IsUpperContinuousLattice L]
    {a : L} {D : Set L} (hD : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    (h : ∀ d ∈ D, a ⊓ d = ⊥) : a ⊓ sSup D = ⊥ := by
  rw [IsUpperContinuousLattice.inf_sSup_directed a hD hdir, iSup₂_eq_bot]
  exact h

/-! ### Essential Elements and Essential Closedness -/

/-- An element $x$ of a meet-semilattice with bottom is *essential* if $x \wedge y \neq \bot$ for
every $y \neq \bot$. -/
def IsEssentialElement {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) : Prop :=
  ∀ y : L, y ≠ ⊥ → x ⊓ y ≠ ⊥

lemma isEssentialElement_def {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) :
    IsEssentialElement x = ∀ y : L, y ≠ ⊥ → x ⊓ y ≠ ⊥ := by rfl

@[simp, grind =]
lemma isEssentialElement_iff {L : Type*} [SemilatticeInf L] [OrderBot L] {x : L} :
    IsEssentialElement x ↔ ∀ y : L, y ≠ ⊥ → x ⊓ y ≠ ⊥ := by rfl

lemma isEssentialElement_iff_eq_bot {L : Type*} [SemilatticeInf L] [OrderBot L] {x : L} :
    IsEssentialElement x ↔ ∀ y : L, x ⊓ y = ⊥ → y = ⊥ :=
  forall_congr' fun _ ↦ not_imp_not

lemma isEssentialElement_top {L : Type*} [SemilatticeInf L] [BoundedOrder L] :
    IsEssentialElement (⊤ : L) := by
  intro y hy
  simpa using hy

lemma IsEssentialElement.mono {L : Type*} [SemilatticeInf L] [OrderBot L] {x y : L}
    (hx : IsEssentialElement x) (hxy : x ≤ y) : IsEssentialElement y := by
  intro z hz hbot
  exact hx z hz (eq_bot_iff.mpr ((inf_le_inf_right z hxy).trans hbot.le))

lemma IsEssentialElement.ne_bot {L : Type*} [SemilatticeInf L] [BoundedOrder L] [Nontrivial L]
    {x : L} (hx : IsEssentialElement x) : x ≠ ⊥ := by
  rintro rfl
  exact hx ⊤ top_ne_bot (bot_inf_eq ⊤)

/-- Relative essentiality $x \le_e b$ in the downset $b^\downarrow = \mathrm{Set.Iic}\ b$. -/
def IsEssentialDown {L : Type*} [SemilatticeInf L] [OrderBot L] (x b : L) : Prop :=
  ∃ h : x ≤ b, IsEssentialElement (⟨x, h⟩ : Set.Iic b)

lemma isEssentialDown_def {L : Type*} [SemilatticeInf L] [OrderBot L] (x b : L) :
    IsEssentialDown x b = ∃ h : x ≤ b, IsEssentialElement (⟨x, h⟩ : Set.Iic b) := by rfl

@[simp]
lemma isEssentialDown_iff {L : Type*} [SemilatticeInf L] [OrderBot L] {x b : L} :
    IsEssentialDown x b ↔ x ≤ b ∧ ∀ y : L, y ≤ b → y ≠ ⊥ → x ⊓ y ≠ ⊥ := by
  constructor
  · rintro ⟨hxb, hx⟩
    refine ⟨hxb, fun y hyb hy0 hxy ↦ ?_⟩
    apply hx ⟨y, hyb⟩
    · intro h
      exact hy0 (congrArg Subtype.val h)
    · exact Subtype.ext hxy
  · rintro ⟨hxb, hx⟩
    refine ⟨hxb, fun y hy0 hxy ↦ ?_⟩
    exact hx y.1 y.2 (fun h ↦ hy0 (Subtype.ext h)) (congrArg Subtype.val hxy)

/-- Relative essentiality of $x$ in the upset $b^\uparrow = \mathrm{Set.Ici}\ b$. -/
def IsEssentialUp {L : Type*} [SemilatticeInf L] (x b : L) : Prop :=
  ∃ h : b ≤ x, IsEssentialElement (⟨x, h⟩ : Set.Ici b)

lemma isEssentialUp_def {L : Type*} [SemilatticeInf L] (x b : L) :
    IsEssentialUp x b = ∃ h : b ≤ x, IsEssentialElement (⟨x, h⟩ : Set.Ici b) := by rfl

@[simp]
lemma isEssentialUp_iff {L : Type*} [SemilatticeInf L] {x b : L} :
    IsEssentialUp x b ↔ b ≤ x ∧ ∀ y : L, b ≤ y → y ≠ b → x ⊓ y ≠ b := by
  constructor
  · rintro ⟨hbx, hx⟩
    refine ⟨hbx, fun y hby hyb hxy ↦ ?_⟩
    apply hx ⟨y, hby⟩
    · intro h
      exact hyb (congrArg Subtype.val h)
    · exact Subtype.ext hxy
  · rintro ⟨hbx, hx⟩
    refine ⟨hbx, fun y hyb hxy ↦ ?_⟩
    exact hx y.1 y.2 (fun h ↦ hyb (Subtype.ext h)) (congrArg Subtype.val hxy)

/-- An element $x$ is *essentially closed* if $x \le_e b$ implies $x = b$. -/
def IsEssentiallyClosed {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) : Prop :=
  ∀ b : L, IsEssentialDown x b → x = b

lemma isEssentiallyClosed_def {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) :
    IsEssentiallyClosed x = ∀ b : L, IsEssentialDown x b → x = b := by rfl

@[simp]
lemma isEssentiallyClosed_iff {L : Type*} [SemilatticeInf L] [OrderBot L] {x : L} :
    IsEssentiallyClosed x ↔ ∀ b : L, IsEssentialDown x b → x = b := by rfl

/-! ### $\mu$-Elements, Relative $\mu$-Elements, and Binary Characterization -/

/-- An element $x$ in a bounded meet-semilattice $L$ is a *$\mu$-element* if for every $n \ge 2$
and every $n$-tuple $y_1, \dots, y_n \in L$ with $\bigwedge_{k=1}^n y_k \neq \bot$, having
$x \wedge y_k \neq \bot$ for all $k$ implies $x \wedge (\bigwedge_{k=1}^n y_k) \neq \bot$. -/
def IsMuElement {L : Type*} [SemilatticeInf L] [BoundedOrder L] (x : L) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ y : Fin n → L,
    Finset.univ.inf y ≠ ⊥ → (∀ k : Fin n, x ⊓ y k ≠ ⊥) → x ⊓ Finset.univ.inf y ≠ ⊥

lemma isMuElement_def {L : Type*} [SemilatticeInf L] [BoundedOrder L] (x : L) :
    IsMuElement x = ∀ (n : ℕ), 2 ≤ n → ∀ y : Fin n → L,
      Finset.univ.inf y ≠ ⊥ → (∀ k : Fin n, x ⊓ y k ≠ ⊥) → x ⊓ Finset.univ.inf y ≠ ⊥ := by rfl

private lemma finset_inf_univ_eq_iInf {L : Type*} [CompleteLattice L] {n : ℕ} (y : Fin n → L) :
    (Finset.univ : Finset (Fin n)).inf y = ⨅ k, y k := by
  apply le_antisymm
  · exact le_iInf fun k ↦ Finset.inf_le (Finset.mem_univ k)
  · exact Finset.le_inf fun k _ ↦ iInf_le y k

private lemma finset_inf_univ_castSucc {L : Type*} [SemilatticeInf L] [OrderTop L] {m : ℕ}
    (y : Fin (m + 1) → L) :
    (Finset.univ : Finset (Fin (m + 1))).inf y =
      (Finset.univ : Finset (Fin m)).inf (fun i ↦ y i.castSucc) ⊓ y (Fin.last m) := by
  rw [Fin.univ_castSuccEmb, Finset.inf_cons, Finset.inf_map, inf_comm]
  rfl

/-- Characterization of `IsMuElement` in a `CompleteLattice` via indexed infima `⨅ k, y k`. -/
lemma isMuElement_iff_iInf {L : Type*} [CompleteLattice L] {x : L} :
    IsMuElement x ↔ ∀ (n : ℕ), 2 ≤ n → ∀ y : Fin n → L,
      (⨅ k, y k) ≠ ⊥ → (∀ k : Fin n, x ⊓ y k ≠ ⊥) → x ⊓ (⨅ k, y k) ≠ ⊥ := by
  simp only [IsMuElement, finset_inf_univ_eq_iInf]

/-- Every essential element is a $\mu$-element. -/
theorem IsEssentialElement.isMuElement {L : Type*} [SemilatticeInf L] [BoundedOrder L] {x : L}
    (hx : IsEssentialElement x) : IsMuElement x := by
  intro n _ y hy _
  exact hx (Finset.univ.inf y) hy

/-- Binary ($n = 2$) characterization of $\mu$-elements: $a$ is a $\mu$-element if and only if for
all $y, z \in L$ with $y \wedge z \neq \bot$, $a \wedge y \neq \bot$ and $a \wedge z \neq \bot$
imply $a \wedge (y \wedge z) \neq \bot$. -/
theorem isMuElement_iff_forall_two {L : Type*} [SemilatticeInf L] [BoundedOrder L] {a : L} :
    IsMuElement a ↔
      ∀ y z : L, y ⊓ z ≠ ⊥ → a ⊓ y ≠ ⊥ → a ⊓ z ≠ ⊥ → a ⊓ (y ⊓ z) ≠ ⊥ := by
  constructor
  · intro ha y z hyz hay haz
    have hinf : (Finset.univ : Finset (Fin 2)).inf ![y, z] = y ⊓ z := by
      simp [Fin.univ_succ]
    have h := ha 2 le_rfl ![y, z] (hinf ▸ hyz) (by
      intro k
      fin_cases k <;> simpa using ‹_›)
    rwa [hinf] at h
  · intro h2 n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero =>
      intro y hy hay
      have hinf : (Finset.univ : Finset (Fin 2)).inf y = y 0 ⊓ y 1 := by
        simp [Fin.univ_succ]
      rw [hinf] at hy ⊢
      exact h2 (y 0) (y 1) hy (hay 0) (hay 1)
    | succ m ih =>
      intro y hy hay
      have hsplit :
          (Finset.univ : Finset (Fin (2 + (m + 1)))).inf y =
            (Finset.univ : Finset (Fin (2 + m))).inf (fun i ↦ y i.castSucc) ⊓
              y (Fin.last (2 + m)) :=
        finset_inf_univ_castSucc y
      rw [hsplit] at hy ⊢
      have hinit_ne : (Finset.univ : Finset (Fin (2 + m))).inf (fun i ↦ y i.castSucc) ≠ ⊥ := by
        intro hbot
        apply hy
        rw [hbot, bot_inf_eq]
      have hainit : a ⊓ (Finset.univ : Finset (Fin (2 + m))).inf (fun i ↦ y i.castSucc) ≠ ⊥ :=
        ih (Nat.le_add_right 2 m) (fun i ↦ y i.castSucc) hinit_ne (fun i ↦ hay i.castSucc)
      exact h2 _ (y (Fin.last (2 + m))) hy hainit (hay (Fin.last (2 + m)))

/-- Relative $\mu$-element relation $x \leadsto_\mu b^\downarrow$: $x \le b$ and $x$ is a
$\mu$-element in the downset $b^\downarrow = \mathrm{Set.Iic}\ b$. -/
def IsMuElementDown {L : Type*} [SemilatticeInf L] [OrderBot L] (x b : L) : Prop :=
  ∃ h : x ≤ b, IsMuElement (⟨x, h⟩ : Set.Iic b)

lemma isMuElementDown_def {L : Type*} [SemilatticeInf L] [OrderBot L] (x b : L) :
    IsMuElementDown x b = ∃ h : x ≤ b, IsMuElement (⟨x, h⟩ : Set.Iic b) := by rfl

/-- Binary characterization of $x \leadsto_\mu b^\downarrow$ in terms of ambient elements below
$b$. -/
lemma isMuElementDown_iff_forall_two {L : Type*} [SemilatticeInf L] [OrderBot L] {x b : L} :
    IsMuElementDown x b ↔
      x ≤ b ∧ ∀ y z : L, y ≤ b → z ≤ b → y ⊓ z ≠ ⊥ → x ⊓ y ≠ ⊥ → x ⊓ z ≠ ⊥ →
        x ⊓ (y ⊓ z) ≠ ⊥ := by
  constructor
  · rintro ⟨hxb, hx⟩
    rw [isMuElement_iff_forall_two] at hx
    refine ⟨hxb, fun y z hyb hzb hyz hxy hxz hbot ↦ ?_⟩
    apply hx ⟨y, hyb⟩ ⟨z, hzb⟩
    · exact fun h ↦ hyz (congrArg Subtype.val h)
    · exact fun h ↦ hxy (congrArg Subtype.val h)
    · exact fun h ↦ hxz (congrArg Subtype.val h)
    · exact Subtype.ext hbot
  · rintro ⟨hxb, hx⟩
    refine ⟨hxb, isMuElement_iff_forall_two.mpr fun y z hyz hxy hxz hbot ↦ ?_⟩
    exact hx y.1 z.1 y.2 z.2
      (fun h ↦ hyz (Subtype.ext h))
      (fun h ↦ hxy (Subtype.ext h))
      (fun h ↦ hxz (Subtype.ext h))
      (congrArg Subtype.val hbot)

/-- Relative $\mu$-element relation $x \leadsto_\mu b^\uparrow$: $b \le x$ and $x$ is a
$\mu$-element in the upset $b^\uparrow = \mathrm{Set.Ici}\ b$. -/
def IsMuElementUp {L : Type*} [SemilatticeInf L] [OrderTop L] (x b : L) : Prop :=
  ∃ h : b ≤ x, IsMuElement (⟨x, h⟩ : Set.Ici b)

lemma isMuElementUp_def {L : Type*} [SemilatticeInf L] [OrderTop L] (x b : L) :
    IsMuElementUp x b = ∃ h : b ≤ x, IsMuElement (⟨x, h⟩ : Set.Ici b) := by rfl

/-- Binary characterization of $x \leadsto_\mu b^\uparrow$ in terms of ambient elements above
$b$ (where $b$ is the bottom element of $b^\uparrow$). -/
lemma isMuElementUp_iff_forall_two {L : Type*} [SemilatticeInf L] [OrderTop L] {x b : L} :
    IsMuElementUp x b ↔
      b ≤ x ∧ ∀ y z : L, b ≤ y → b ≤ z → y ⊓ z ≠ b → x ⊓ y ≠ b → x ⊓ z ≠ b →
        x ⊓ (y ⊓ z) ≠ b := by
  constructor
  · rintro ⟨hbx, hx⟩
    rw [isMuElement_iff_forall_two] at hx
    refine ⟨hbx, fun y z hby hbz hyz hxy hxz hbot ↦ ?_⟩
    apply hx ⟨y, hby⟩ ⟨z, hbz⟩
    · exact fun h ↦ hyz (congrArg Subtype.val h)
    · exact fun h ↦ hxy (congrArg Subtype.val h)
    · exact fun h ↦ hxz (congrArg Subtype.val h)
    · exact Subtype.ext hbot
  · rintro ⟨hbx, hx⟩
    refine ⟨hbx, isMuElement_iff_forall_two.mpr fun y z hyz hxy hxz hbot ↦ ?_⟩
    exact hx y.1 z.1 y.2 z.2
      (fun h ↦ hyz (Subtype.ext h))
      (fun h ↦ hxy (Subtype.ext h))
      (fun h ↦ hxz (Subtype.ext h))
      (congrArg Subtype.val hbot)

lemma IsEssentialDown.isMuElementDown {L : Type*} [SemilatticeInf L] [OrderBot L] {x b : L}
    (h : IsEssentialDown x b) : IsMuElementDown x b := by
  rcases h with ⟨hxb, hx⟩
  exact ⟨hxb, hx.isMuElement⟩

lemma IsEssentialUp.isMuElementUp {L : Type*} [SemilatticeInf L] [OrderTop L] {x b : L}
    (h : IsEssentialUp x b) : IsMuElementUp x b := by
  rcases h with ⟨hbx, hx⟩
  exact ⟨hbx, hx.isMuElement⟩

/-- If $a$ is a $\mu$-element in $L$, then $(a \wedge b) \leadsto_\mu b^\downarrow$ for every
$b \in L$. -/
theorem IsMuElement.isMuElementDown_inf {L : Type*} [SemilatticeInf L] [BoundedOrder L] {a : L}
    (ha : IsMuElement a) (b : L) : IsMuElementDown (a ⊓ b) b := by
  rw [isMuElementDown_iff_forall_two]
  refine ⟨inf_le_right, fun y z hyb hzb hyz hay haz ↦ ?_⟩
  have hay' : a ⊓ y ≠ ⊥ := by rwa [inf_assoc, inf_eq_right.mpr hyb] at hay
  have haz' : a ⊓ z ≠ ⊥ := by rwa [inf_assoc, inf_eq_right.mpr hzb] at haz
  rw [inf_assoc, inf_eq_right.mpr (le_trans inf_le_left hyb)]
  exact isMuElement_iff_forall_two.mp ha y z hyz hay' haz'

/-- The upset join map $\kappa_a : L \to a^\uparrow$ given by $\kappa_a(x) := x \vee a$. -/
def kappaUp {L : Type*} [SemilatticeSup L] (a x : L) : Set.Ici a :=
  ⟨x ⊔ a, le_sup_right⟩

lemma kappaUp_def {L : Type*} [SemilatticeSup L] (a x : L) :
    kappaUp a x = ⟨x ⊔ a, le_sup_right⟩ := by rfl

@[simp]
lemma coe_kappaUp {L : Type*} [SemilatticeSup L] (a x : L) :
    (kappaUp a x : L) = x ⊔ a := by rfl

/-! ### $\mu$-Complements, $\mu$-Closedness, and Irreducible Elements -/

/-- An element $y$ is a *$\mu$-complement* of $x$ in $L$ if $x \wedge y = \bot$ and $x \vee y$ is
a $\mu$-element in $L$. -/
def IsMuComplement {L : Type*} [Lattice L] [BoundedOrder L] (x y : L) : Prop :=
  x ⊓ y = ⊥ ∧ IsMuElement (x ⊔ y)

lemma isMuComplement_def {L : Type*} [Lattice L] [BoundedOrder L] (x y : L) :
    IsMuComplement x y = (x ⊓ y = ⊥ ∧ IsMuElement (x ⊔ y)) := by rfl

@[simp, grind =]
lemma isMuComplement_iff {L : Type*} [Lattice L] [BoundedOrder L] {x y : L} :
    IsMuComplement x y ↔ x ⊓ y = ⊥ ∧ IsMuElement (x ⊔ y) := by rfl

/-- An element $x$ in $L$ is *$\mu$-closed* if $x \leadsto_\mu b^\downarrow$ implies $x = b$ for
every $b \in L$. -/
def IsMuClosed {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) : Prop :=
  ∀ b : L, IsMuElementDown x b → x = b

lemma isMuClosed_def {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) :
    IsMuClosed x = ∀ b : L, IsMuElementDown x b → x = b := by rfl

@[simp]
lemma isMuClosed_iff {L : Type*} [SemilatticeInf L] [OrderBot L] {x : L} :
    IsMuClosed x ↔ ∀ b : L, IsMuElementDown x b → x = b := by rfl

/-- Every $\mu$-closed element is essentially closed. -/
lemma IsMuClosed.isEssentiallyClosed {L : Type*} [SemilatticeInf L] [OrderBot L] {x : L}
    (hx : IsMuClosed x) : IsEssentiallyClosed x :=
  fun b hb ↦ hx b hb.isMuElementDown

/-- A meet-semilattice with bottom (in particular, a quantale) is *irreducible* if $y \wedge z =
\bot$ implies $y = \bot$ or $z = \bot$. -/
def IsIrreducibleLattice (L : Type*) [SemilatticeInf L] [OrderBot L] : Prop :=
  ∀ y z : L, y ⊓ z = ⊥ → y = ⊥ ∨ z = ⊥

lemma isIrreducibleLattice_def (L : Type*) [SemilatticeInf L] [OrderBot L] :
    IsIrreducibleLattice L = ∀ y z : L, y ⊓ z = ⊥ → y = ⊥ ∨ z = ⊥ := by rfl

@[simp]
lemma isIrreducibleLattice_iff {L : Type*} [SemilatticeInf L] [OrderBot L] :
    IsIrreducibleLattice L ↔ ∀ y z : L, y ⊓ z = ⊥ → y = ⊥ ∨ z = ⊥ := by rfl

/-- An element $x \in L$ is *irreducible* if its downset $x^\downarrow = \mathrm{Set.Iic}\ x$ is
irreducible, equivalently $y \wedge z = \bot \implies y = \bot \lor z = \bot$ for all
$y, z \le x$. -/
def IsIrreducibleElement {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) : Prop :=
  IsIrreducibleLattice (Set.Iic x)

lemma isIrreducibleElement_def {L : Type*} [SemilatticeInf L] [OrderBot L] (x : L) :
    IsIrreducibleElement x = IsIrreducibleLattice (Set.Iic x) := by rfl

@[simp]
lemma isIrreducibleElement_iff {L : Type*} [SemilatticeInf L] [OrderBot L] {x : L} :
    IsIrreducibleElement x ↔
      ∀ y z : L, y ≤ x → z ≤ x → y ⊓ z = ⊥ → y = ⊥ ∨ z = ⊥ := by
  constructor
  · intro hx y z hyx hzx hyz
    rcases hx ⟨y, hyx⟩ ⟨z, hzx⟩ (Subtype.ext hyz) with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  · intro hx y z hyz
    rcases hx y.1 z.1 y.2 z.2 (congrArg Subtype.val hyz) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- Order isomorphisms preserve and reflect essential elements. -/
theorem OrderIso.isEssentialElement_iff {L M : Type*} [SemilatticeInf L] [OrderBot L]
    [SemilatticeInf M] [OrderBot M] (e : L ≃o M) {x : L} :
    IsEssentialElement (e x) ↔ IsEssentialElement x := by
  rw [Papers.arxiv_2503_06739.isEssentialElement_iff,
    Papers.arxiv_2503_06739.isEssentialElement_iff]
  refine ⟨fun hx y hy hbot ↦ hx (e y) (by rwa [← e.map_bot, Ne, e.eq_iff_eq])
    (by rw [← e.map_inf, hbot, e.map_bot]), fun hx y hy hbot ↦ ?_⟩
  refine hx (e.symm y) (fun hey ↦ hy (by simpa [hey] using (e.apply_symm_apply y).symm)) ?_
  exact e.injective (by rw [e.map_inf, e.apply_symm_apply, hbot, e.map_bot])

/-- Order isomorphisms preserve and reflect $\mu$-elements. -/
theorem OrderIso.isMuElement_iff {L M : Type*} [SemilatticeInf L] [BoundedOrder L]
    [SemilatticeInf M] [BoundedOrder M] (e : L ≃o M) {x : L} :
    IsMuElement (e x) ↔ IsMuElement x := by
  rw [isMuElement_iff_forall_two, isMuElement_iff_forall_two]
  have hne : ∀ a : L, e a ≠ ⊥ ↔ a ≠ ⊥ := fun a ↦ by rw [ne_eq, ← e.map_bot, e.injective.eq_iff]
  refine ⟨fun hx y z hyz hxy hxz ↦ ?_, fun hx y z hyz hxy hxz ↦ ?_⟩
  · rw [← hne, e.map_inf, e.map_inf]
    exact hx (e y) (e z) (by rwa [← e.map_inf, hne]) (by rwa [← e.map_inf, hne])
      (by rwa [← e.map_inf, hne])
  · have h := hx (e.symm y) (e.symm z)
      (by rwa [← hne, e.map_inf, e.apply_symm_apply, e.apply_symm_apply])
      (by rwa [← hne, e.map_inf, e.apply_symm_apply])
      (by rwa [← hne, e.map_inf, e.apply_symm_apply])
    rwa [← hne, e.map_inf, e.map_inf, e.apply_symm_apply, e.apply_symm_apply] at h

/-- Every atom in a bounded meet-semilattice is a $\mu$-element. -/
theorem IsAtom.isMuElement {L : Type*} [SemilatticeInf L] [BoundedOrder L] {a : L}
    (ha : IsAtom a) : IsMuElement a := by
  rw [isMuElement_iff_forall_two]
  intro y z _ hay haz
  have hay_le : a ≤ y := ((ha.le_iff.mp inf_le_left).resolve_left hay) ▸ inf_le_right
  have haz_le : a ≤ z := ((ha.le_iff.mp inf_le_left).resolve_left haz) ▸ inf_le_right
  rw [inf_eq_left.mpr (le_inf hay_le haz_le)]
  exact ha.1

/-! ### Adjoined-Top Integral Quantale Carrier for Counterexamples -/

/-- Integral commutative quantale obtained by adjoining an isolated top element `⊤` as the
multiplicative identity above a complete lattice $L$, with `⊤ * z = z`, `z * ⊤ = z`, and
`u * v = ⊥` whenever $u, v < \top$. -/
structure AdjoinTopQuantale (L : Type*) where
  /-- Underlying `WithTop L` element. -/
  toWithTop : WithTop L

namespace AdjoinTopQuantale

variable {L : Type*}

/-- Embed an element of $L$ into `AdjoinTopQuantale L` below the adjoined top element. -/
def of (a : L) : AdjoinTopQuantale L := ⟨(a : WithTop L)⟩

/-- Unfolding equation for `AdjoinTopQuantale.of`. -/
lemma of_def (a : L) : (of a).toWithTop = (a : WithTop L) := by rfl

@[ext] lemma ext {x y : AdjoinTopQuantale L} (h : x.toWithTop = y.toWithTop) : x = y := by
  cases x; cases y; congr

/-- Equivalence between `AdjoinTopQuantale L` and `WithTop L`. -/
def equiv (K : Type*) : AdjoinTopQuantale K ≃ WithTop K :=
  ⟨toWithTop, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Complete lattice structure on `AdjoinTopQuantale L` transported from `WithTop L`. -/
noncomputable instance instCompleteLattice [CompleteLattice L] :
    CompleteLattice (AdjoinTopQuantale L) := (equiv L).completeLattice

/-- Finiteness of `AdjoinTopQuantale L` when $L$ is finite. -/
instance instFinite [Finite L] : Finite (AdjoinTopQuantale L) :=
  Finite.of_equiv (Option L) ⟨fun o ↦ ⟨o⟩, fun x ↦ x.toWithTop, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] lemma of_le_of [CompleteLattice L] {a b : L} : of a ≤ of b ↔ a ≤ b :=
  WithTop.coe_le_coe

@[simp] lemma of_inj {a b : L} : of a = of b ↔ a = b :=
  ⟨fun h ↦ WithTop.coe_inj.mp (congrArg toWithTop h), fun h ↦ h ▸ rfl⟩

@[simp] lemma of_bot [CompleteLattice L] : of (⊥ : L) = ⊥ := by rfl

@[simp] lemma of_eq_bot_iff [CompleteLattice L] {a : L} : of a = ⊥ ↔ a = ⊥ := by
  rw [← of_bot, of_inj]

@[simp] lemma of_ne_top [CompleteLattice L] (a : L) : of a ≠ ⊤ := fun h ↦
  WithTop.coe_ne_top (congrArg toWithTop h)

@[simp] lemma of_sup [CompleteLattice L] (a b : L) : of (a ⊔ b) = of a ⊔ of b :=
  ext (WithTop.coe_sup a b).symm

@[simp] lemma of_inf [CompleteLattice L] (a b : L) : of (a ⊓ b) = of a ⊓ of b :=
  ext (WithTop.coe_inf a b).symm

/-- Every element of `AdjoinTopQuantale L` is either `⊤` or `of a` for some $a \in L$. -/
lemma eq_top_or_exists_of [CompleteLattice L] :
    ∀ x : AdjoinTopQuantale L, x = ⊤ ∨ ∃ a : L, x = of a
  | ⟨none⟩ => Or.inl rfl
  | ⟨some a⟩ => Or.inr ⟨a, rfl⟩

/-- Order isomorphism between `AdjoinTopQuantale L` and `WithTop L`. -/
def orderIso (K : Type*) [CompleteLattice K] : AdjoinTopQuantale K ≃o WithTop K :=
  ⟨equiv K, Iff.rfl⟩

private lemma sSup_eq_top_iff [CompleteLattice L] {s : Set (AdjoinTopQuantale L)} :
    sSup s = ⊤ ↔ ⊤ ∈ s := by
  have hs : (sSup s).toWithTop = sSup (toWithTop '' s) := by
    change orderIso L (sSup s) = sSup (toWithTop '' s)
    rw [(orderIso L).map_sSup s, sSup_image]; rfl
  refine ⟨fun htop ↦ ?_, fun hmem ↦ ext (hs.trans (WithTop.sSup_of_top_mem ⟨⊤, hmem, rfl⟩))⟩
  have htop' : sSup (toWithTop '' s) = ⊤ := hs ▸ congrArg toWithTop htop
  by_contra hnot
  have hnot' : (⊤ : WithTop L) ∉ toWithTop '' s := by
    rintro ⟨z, hz, hzt⟩; exact hnot ((ext hzt : z = ⊤) ▸ hz)
  rw [WithTop.sSup_eq hnot' ⟨⊤, fun _ _ ↦ le_top⟩] at htop'
  exact WithTop.coe_ne_top htop'

/-- Distributive lattice structure on `AdjoinTopQuantale L` when $L$ is a coframe. -/
noncomputable instance instDistribLatticeOfCoframe [Order.Coframe L] :
    DistribLattice (AdjoinTopQuantale L) :=
  DistribLattice.ofInfSupLe fun x y z ↦ by
    rcases eq_top_or_exists_of x with rfl | ⟨a, rfl⟩; · simp
    rcases eq_top_or_exists_of y with rfl | ⟨b, rfl⟩; · simp
    rcases eq_top_or_exists_of z with rfl | ⟨c, rfl⟩; · simp
    rw [← of_sup, ← of_inf, ← of_inf, ← of_inf, ← of_sup, of_le_of, inf_sup_left]

/-- Modular lattice instance on `AdjoinTopQuantale L` whenever $L$ is a modular complete lattice. -/
instance instIsModularLattice [CompleteLattice L] [IsModularLattice L] :
    IsModularLattice (AdjoinTopQuantale L) where
  sup_inf_le_assoc_of_le x {y z} hxz := by
    rcases eq_top_or_exists_of z with rfl | ⟨z₀, rfl⟩; · simp
    rcases eq_top_or_exists_of x with rfl | ⟨x₀, rfl⟩
    · exact absurd (top_le_iff.mp hxz) (of_ne_top z₀)
    · rcases eq_top_or_exists_of y with rfl | ⟨y₀, rfl⟩
      · simp [sup_eq_right.mpr hxz]
      · rw [← of_sup, ← of_inf, ← of_inf, ← of_sup, of_le_of]
        exact sup_inf_le_assoc_of_le y₀ (of_le_of.mp hxz)

/-- Compact generation of `AdjoinTopQuantale L` when $L$ is a finite complete lattice. -/
instance instIsCompactlyGeneratedOfFinite [CompleteLattice L] [Finite L] :
    IsCompactlyGenerated (AdjoinTopQuantale L) where
  exists_isLUB a := by
    refine ⟨{a}, fun x hx s u hs hdir hlub hau ↦ ?_, isLUB_singleton⟩
    rw [Set.mem_singleton_iff.mp hx] at hau ⊢
    obtain ⟨b, hbs, hmax⟩ := s.toFinite.exists_maximal hs
    refine ⟨b, hbs, hau.trans (hlub.2 fun c hcs ↦ ?_)⟩
    rcases hdir b hbs c hcs with ⟨d, hds, hbd, hcd⟩
    exact hcd.trans (hmax hds hbd)

/-- Multiplicative identity `1 := ⊤` on `AdjoinTopQuantale L`. -/
noncomputable instance instOne [CompleteLattice L] : One (AdjoinTopQuantale L) := ⟨⊤⟩

/-- Multiplication on `AdjoinTopQuantale L` with `⊤` as identity and zero product below `⊤`. -/
noncomputable instance instMul [CompleteLattice L] : Mul (AdjoinTopQuantale L) where
  mul
    | ⟨none⟩, y => y
    | x, ⟨none⟩ => x
    | ⟨some _⟩, ⟨some _⟩ => ⊥

/-- Commutative monoid structure on `AdjoinTopQuantale L` with identity `⊤` and zero product on
proper elements. -/
noncomputable instance instCommMonoid [CompleteLattice L] :
    CommMonoid (AdjoinTopQuantale L) where
  one_mul x := by rcases x with ⟨_ | _⟩ <;> rfl
  mul_one x := by rcases x with ⟨_ | _⟩ <;> rfl
  mul_comm x y := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rfl
  mul_assoc x y z := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩ <;> rfl

/-- `AdjoinTopQuantale L` is an integral multiplicative lattice (`1 = ⊤`). -/
instance instIsIntegral [CompleteLattice L] :
    MultiplicativeLattice.IsIntegral (AdjoinTopQuantale L) where
  one_eq_top := by rfl

lemma top_mul_eq [CompleteLattice L] (x : AdjoinTopQuantale L) : ⊤ * x = x :=
  MultiplicativeLattice.top_mul x

lemma mul_top_eq [CompleteLattice L] (x : AdjoinTopQuantale L) : x * ⊤ = x :=
  MultiplicativeLattice.mul_top x

@[simp] lemma of_mul_of [CompleteLattice L] (a b : L) : of a * of b = ⊥ := by rfl

private lemma mul_sSup_distrib_aux [CompleteLattice L] (x : AdjoinTopQuantale L)
    (s : Set (AdjoinTopQuantale L)) : x * sSup s = ⨆ y ∈ s, x * y := by
  rcases eq_top_or_exists_of x with rfl | ⟨a, rfl⟩
  · rw [top_mul_eq]
    exact le_antisymm (sSup_le fun y hy ↦ le_iSup₂_of_le y hy (by rw [top_mul_eq]))
      (iSup₂_le fun y hy ↦ by rw [top_mul_eq]; exact le_sSup hy)
  · by_cases hs : (⊤ : AdjoinTopQuantale L) ∈ s
    · rw [sSup_eq_top_iff.mpr hs, mul_top_eq]
      refine le_antisymm (le_iSup₂_of_le ⊤ hs (by rw [mul_top_eq])) (iSup₂_le fun y _ ↦ ?_)
      rcases eq_top_or_exists_of y with rfl | ⟨b, rfl⟩
      · rw [mul_top_eq]
      · rw [of_mul_of]; exact bot_le
    · rcases eq_top_or_exists_of (sSup s) with htop | ⟨b, hb⟩
      · exact absurd (sSup_eq_top_iff.mp htop) hs
      · rw [hb, of_mul_of]
        refine (iSup₂_eq_bot.mpr fun y hy ↦ ?_).symm
        rcases eq_top_or_exists_of y with rfl | ⟨c, rfl⟩
        · exact absurd hy hs
        · exact of_mul_of a c

/-- `AdjoinTopQuantale L` is a quantale (`IsQuantale`): multiplication distributes over arbitrary
suprema on both sides. -/
instance instIsQuantale [CompleteLattice L] : IsQuantale (AdjoinTopQuantale L) where
  mul_sSup_distrib := mul_sSup_distrib_aux
  sSup_mul_distrib s y := by
    rw [mul_comm, show (⨆ x ∈ s, x * y) = ⨆ x ∈ s, y * x from
      iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm x y]
    exact mul_sSup_distrib_aux y s

end AdjoinTopQuantale

end Papers.arxiv_2503_06739
