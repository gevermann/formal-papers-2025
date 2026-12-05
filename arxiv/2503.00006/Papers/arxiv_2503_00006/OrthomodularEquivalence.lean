module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Classification of
   states on certain orthomodular structures", arXiv:2503.00006,
   https://arxiv.org/abs/2503.00006. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_00006/README.md.
-/

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg
public import Papers.arxiv_2503_00006.Preliminaries

/-!
# Implicative-Orthomodular Lattices and Orthomodular Equivalence

This module formalizes the middle part of Section 2 of Lavinia Corina Ciungu's preprint
*Classification of states on certain orthomodular structures* (`arXiv:2503.00006`), introducing
implicative-orthomodular lattices (`ImplicativeOrthomodularLattice`), proving their bundled
term-equivalence with `ComplOrthomodularLattice`, deriving their basic arithmetic and $\le_Q$-order
identities (including the $\le_Q$-cancellation counterexample and sharp repair), and proving
their equivalences with quantum-Wajsberg axioms and with $\le_L \subseteq \le_Q$.

## Main declarations

- `Papers.arxiv_2503_00006.SatisfiesIOM`, `Papers.arxiv_2503_00006.SatisfiesIOM'`,
  `Papers.arxiv_2503_00006.SatisfiesIOM''`, `Papers.arxiv_2503_00006.iom_tfae`:
  equivalent orthomodular conditions `(IOM)`, `(IOM')`, and `(IOM'')`.
- `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice`,
  `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.ext`,
  `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.toComplOrthomodularLattice`,
  `Papers.arxiv_2503_00006.ComplOrthomodularLattice.toImplicativeOrthomodularLattice`,
  `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.equivComplOrthomodularLattice`:
  implicative-orthomodular lattices and their term-equivalence with `ComplOrthomodularLattice`.
- `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra`,
  `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.eq_of_leQ_of_ge`,
  `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.not_ioml_prop6_bool`,
  `Papers.arxiv_2503_00006.ImplicativeOrthomodularLattice.leQ_iff_leL`: quantum-Wajsberg
  structure, $\le_Q$-identities, and the repaired cancellation law.
- `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.ioml_tfae_qw`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.ioml_tfae_leL`: TFAE
  characterizations of IOMLs via `(QW_1)`/`(QW_2)`/`(QW)` and via $\le_L \subseteq \le_Q$.

## Source correspondence

- Lemma `\ref{ioml-30}`, Definition `\ref{ioml-30-10}`, and orthomodular term-equivalence:
  `iom_tfae`, `ImplicativeOrthomodularLattice`,
  `ImplicativeOrthomodularLattice.equivComplOrthomodularLattice`.
- Propositions `\ref{ioml-40}` and `\ref{ioml-50}`: `ImplicativeOrthomodularLattice` order and
  arithmetic laws (`cap_cup_left`, `cup_cap_left`, `cup_eq_left_of_leQ`, `bCompl_leQ_bCompl`,
  `imp_leQ_imp_of_leQ_left`, `imp_leQ_imp_of_leQ_right`, `cap_leQ_cap_right`, `cup_leQ_cup_right`,
  `imp_cap_right`, `cup_imp_bCompl_imp`, `cap_imp_cap_imp_self`, `imp_imp_cap`, `leQPartialOrder`,
  `eq_of_leQ_of_ge`, `not_ioml_prop6_bool`, `cap_leQ_right`, `right_leQ_cup`,
  `cap_imp_cap_comm_eq_one`, `cup_imp_cup_comm_eq_one`).
- Theorems `\ref{ioml-90-10}` and `\ref{dioml-05-50}`: `ioml_tfae_qw`, `ioml_tfae_leL`,
  `ImplicativeOrthomodularLattice.leQ_iff_leL`.

## Formalization Notes

- Proposition `\ref{ioml-50}`(6): $x \le_Q y$ and $x \le y$ do not imply $x = y$ in an IOML
  (counterexample on `Bool`: `false ≤_Q true` and `false ≤ true`, `not_ioml_prop6_bool`); the
  valid law replaces $x \le y$ with $y \le x$ (`ImplicativeOrthomodularLattice.eq_of_leQ_of_ge`).
-/

public section

namespace Papers.arxiv_2503_00006

open BEAlgebra BoundedBEAlgebra _root_.InvolutiveBEAlgebra QuantumWajsbergAlgebra

section ImplicativeOrthomodularLattices

section IOMLConditions

/-- Orthomodular condition `(IOM)`: $x \Cap (y \to x) = x$. -/
def SatisfiesIOM (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cap x (imp y x) = x

/-- Equivalent orthomodular condition `(IOM')`: $x \Cap (x^* \to y) = x$. -/
def SatisfiesIOM' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cap x (imp (bCompl x) y) = x

/-- Equivalent orthomodular condition `(IOM'')`: $x \Cup (x \to y)^* = x$. -/
def SatisfiesIOM'' (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, cup x (bCompl (imp x y)) = x

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Definitional characterization of `SatisfiesIOM`. -/
@[simp]
lemma satisfiesIOM_iff : SatisfiesIOM X ↔ ∀ x y : X, cap x (imp y x) = x := by
  exact Iff.rfl

/-- Definitional characterization of `SatisfiesIOM'`. -/
@[simp]
lemma satisfiesIOM'_iff : SatisfiesIOM' X ↔ ∀ x y : X, cap x (imp (bCompl x) y) = x := by
  exact Iff.rfl

/-- Definitional characterization of `SatisfiesIOM''`. -/
@[simp]
lemma satisfiesIOM''_iff : SatisfiesIOM'' X ↔ ∀ x y : X, cup x (bCompl (imp x y)) = x := by
  exact Iff.rfl

/-- Equivalence `(IOM) ↔ (IOM')` between `SatisfiesIOM` and `SatisfiesIOM'`. -/
lemma iom_iff_iom' : SatisfiesIOM X ↔ SatisfiesIOM' X := by
  constructor
  · intro h x y
    rw [bCompl_imp_comm x y]
    exact h x (bCompl y)
  · intro h x y
    conv_lhs => rw [← bCompl_bCompl y, bCompl_imp_comm (bCompl y) x]
    exact h x (bCompl y)

/-- Equivalence `(IOM') ↔ (IOM'')` between `SatisfiesIOM'` and `SatisfiesIOM''`. -/
lemma iom'_iff_iom'' : SatisfiesIOM' X ↔ SatisfiesIOM'' X := by
  constructor
  · intro h x y
    apply bCompl_injective
    rw [bCompl_cup, bCompl_bCompl]
    have hxy := h (bCompl x) y
    rwa [bCompl_bCompl] at hxy
  · intro h x y
    apply bCompl_injective
    rw [bCompl_cap]
    exact h (bCompl x) y

/-- TFAE equivalence of `(IOM)`, `(IOM')`, and `(IOM'')` in any involutive BE algebra. -/
theorem iom_tfae :
    List.TFAE [SatisfiesIOM X, SatisfiesIOM' X, SatisfiesIOM'' X] := by
  tfae_have 1 ↔ 2 := iom_iff_iom'
  tfae_have 2 ↔ 3 := iom'_iff_iom''
  tfae_finish

end IOMLConditions

/-- An *implicative-orthomodular lattice* (IOML) is an implicative involutive BE algebra
satisfying `(IOM)`: $x \Cap (y \to x) = x$ for all $x, y$. -/
class ImplicativeOrthomodularLattice (X : Type*)
    extends ImplicativeInvolutiveBEAlgebra X where
  /-- Implicative orthomodular law `(IOM)`: $x \Cap (y \to x) = x$. -/
  cap_imp_self (x y : X) : cap x (imp y x) = x

namespace ImplicativeOrthomodularLattice

/-- Extensionality for `ImplicativeOrthomodularLattice` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeOrthomodularLattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact ImplicativeInvolutiveBEAlgebra.ext h1 h0 himp

/-- Construct an `ImplicativeOrthomodularLattice` from `(IOM)`. -/
@[expose, instance_reducible]
def ofIOM {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) : ImplicativeOrthomodularLattice X where
  cap_imp_self := satisfiesIOM_iff.1 h

/-- Construct an `ImplicativeOrthomodularLattice` from `(IOM')`. -/
@[expose, instance_reducible]
def ofIOM' {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : SatisfiesIOM' X) : ImplicativeOrthomodularLattice X :=
  ofIOM (iom_iff_iom'.2 h)

/-- Construct an `ImplicativeOrthomodularLattice` from `(IOM'')`. -/
@[expose, instance_reducible]
def ofIOM'' {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    (h : SatisfiesIOM'' X) : ImplicativeOrthomodularLattice X :=
  ofIOM' (iom'_iff_iom''.2 h)

/-- Every implicative-orthomodular lattice satisfies `(IOM)`. -/
lemma satisfiesIOM {X : Type*} [ImplicativeOrthomodularLattice X] : SatisfiesIOM X :=
  cap_imp_self

/-- Every implicative-orthomodular lattice satisfies `(IOM')`. -/
lemma satisfiesIOM' {X : Type*} [ImplicativeOrthomodularLattice X] : SatisfiesIOM' X :=
  iom_iff_iom'.1 cap_imp_self

/-- Every implicative-orthomodular lattice satisfies `(IOM'')`. -/
lemma satisfiesIOM'' {X : Type*} [ImplicativeOrthomodularLattice X] : SatisfiesIOM'' X :=
  iom'_iff_iom''.1 satisfiesIOM'

/-- In an IOML, $x \le_L y$ implies $y = y \Cup x$. -/
lemma cup_eq_left_of_leL {X : Type*} [ImplicativeOrthomodularLattice X]
    {x y : X} (h : leL x y) : y = cup y x := by
  have himp : imp y (bCompl x) = bCompl x :=
    ((leL_iff_bCompl_eq x y).1 h).symm
  have hcap : cap (bCompl y) (bCompl x) = bCompl y := by
    have hiom := satisfiesIOM' (bCompl y) (bCompl x)
    rwa [bCompl_bCompl, himp] at hiom
  apply bCompl_injective
  rw [bCompl_cup, hcap]

/-- In an IOML, $x \le_L y$ implies $x \le_Q y$. -/
lemma leQ_of_leL {X : Type*} [ImplicativeOrthomodularLattice X]
    {x y : X} (h : leL x y) : leQ x y := by
  have hyx : leL (bCompl y) (bCompl x) :=
    (ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl x y).1 h
  have hcup : bCompl x = cup (bCompl x) (bCompl y) := cup_eq_left_of_leL hyx
  rw [leQ_iff, cap_eq_bCompl_cup_bCompl]
  conv_lhs => rw [← bCompl_bCompl x, hcup]

/-- Equivalence $x \le_Q y \iff x \le_L y$ in an implicative-orthomodular lattice. -/
lemma leQ_iff_leL {X : Type*} [ImplicativeOrthomodularLattice X] (x y : X) :
    leQ x y ↔ leL x y :=
  ⟨ImplicativeInvolutiveBEAlgebra.leL_of_leQ, leQ_of_leL⟩

/-- Canonical orthomodular lattice structure `ComplOrthomodularLattice` induced by an
implicative-orthomodular lattice, with $x \wedge y := (x \to y^*)^*$, $x \vee y := x^* \to y$,
and $x' := x^*$. -/
@[instance_reducible]
def toComplOrthomodularLattice {X : Type*} (A : ImplicativeOrthomodularLattice X) :
    ComplOrthomodularLattice X :=
  let _ := A
  { le := leL
    lt x y := leL x y ∧ ¬ leL y x
    le_refl := ImplicativeInvolutiveBEAlgebra.leL_refl
    le_trans _ _ _ := leL_trans
    lt_iff_le_not_ge _ _ := Iff.rfl
    le_antisymm _ _ := leL_antisymm
    sup := oplus
    inf := odot
    le_sup_left x y := by
      rw [oplus_def]
      have h := ImplicativeInvolutiveBEAlgebra.bCompl_leL_imp (bCompl x) y
      rwa [bCompl_bCompl] at h
    le_sup_right x y := by
      rw [oplus_def]
      exact ImplicativeInvolutiveBEAlgebra.leL_imp_right y (bCompl x)
    sup_le _ _ _ := ImplicativeInvolutiveBEAlgebra.oplus_leL
    inf_le_left x y := by
      rw [ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl, odot_def, bCompl_bCompl]
      exact ImplicativeInvolutiveBEAlgebra.bCompl_leL_imp x (bCompl y)
    inf_le_right x y := by
      rw [odot_comm, ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl, odot_def,
        bCompl_bCompl]
      exact ImplicativeInvolutiveBEAlgebra.bCompl_leL_imp y (bCompl x)
    le_inf x y z hxy hxz := by
      rw [ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl] at hxy hxz ⊢
      have hsup := ImplicativeInvolutiveBEAlgebra.oplus_leL hxy hxz
      rw [oplus_def, bCompl_bCompl] at hsup
      rwa [odot_def, bCompl_bCompl]
    top := 1
    bot := 0
    le_top x := by rw [leL_iff_odot, odot_one]
    bot_le x := by rw [leL_iff_odot, zero_odot]
    compl := bCompl
    compl_compl := bCompl_bCompl
    compl_anti h := (ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl _ _).1 h
    inf_compl_eq_bot := odot_bCompl_self
    sup_compl_eq_top := oplus_bCompl_self
    orthomodular {x y} h := by
      have hcup : y = oplus x (odot y (bCompl x)) := by
        rw [oplus_def, odot_def, bCompl_bCompl, imp_bCompl_comm, bCompl_bCompl, ← cup_def]
        exact cup_eq_left_of_leL h
      exact hcup }

/-- The partial order on `toComplOrthomodularLattice A` coincides with `leL`. -/
lemma toComplOrthomodularLattice_le {X : Type*} (A : ImplicativeOrthomodularLattice X) (x y : X) :
    @LE.le X A.toComplOrthomodularLattice.toLE x y ↔ @leL X A.toInvolutiveBEAlgebra x y := by
  exact Iff.rfl

/-- Meet in `toComplOrthomodularLattice A` coincides with `odot`. -/
lemma toComplOrthomodularLattice_inf {X : Type*} (A : ImplicativeOrthomodularLattice X)
    (x y : X) :
    @Min.min X A.toComplOrthomodularLattice.toMin x y =
      @odot X A.toInvolutiveBEAlgebra x y := by
  rfl

/-- Join in `toComplOrthomodularLattice A` coincides with `oplus`. -/
lemma toComplOrthomodularLattice_sup {X : Type*} (A : ImplicativeOrthomodularLattice X)
    (x y : X) :
    @Max.max X A.toComplOrthomodularLattice.toMax x y =
      @oplus X A.toInvolutiveBEAlgebra x y := by
  rfl

/-- Orthocomplement in `toComplOrthomodularLattice A` coincides with `bCompl`. -/
lemma toComplOrthomodularLattice_compl {X : Type*} (A : ImplicativeOrthomodularLattice X)
    (x : X) :
    @Compl.compl X A.toComplOrthomodularLattice.toCompl x =
      @bCompl X A.toBoundedBEAlgebra x := by
  rfl

/-- Top in `toComplOrthomodularLattice A` coincides with `1`. -/
lemma toComplOrthomodularLattice_top {X : Type*} (A : ImplicativeOrthomodularLattice X) :
    @Top.top X A.toComplOrthomodularLattice.toTop = @One.one X A.toOne := by
  rfl

/-- Bottom in `toComplOrthomodularLattice A` coincides with `0`. -/
lemma toComplOrthomodularLattice_bot {X : Type*} (A : ImplicativeOrthomodularLattice X) :
    @Bot.bot X A.toComplOrthomodularLattice.toBot = @Zero.zero X A.toZero := by
  rfl

end ImplicativeOrthomodularLattice

section OrthomodularEquivalence

private lemma ortholattice_ext {X : Type*} {A B : Ortholattice X}
    (hle : ∀ x y : X, @LE.le X A.toLE x y ↔ @LE.le X B.toLE x y)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (hcompl : ∀ x : X, @Compl.compl X A.toCompl x = @Compl.compl X B.toCompl x) : A = B := by
  have hlat : A.toLattice = B.toLattice := Lattice.ext hle
  cases A with | @mk lA bA cA _ _ _ _ =>
  cases B with | @mk lB bB cB _ _ _ _ =>
  dsimp only at hlat
  subst hlat
  have hb : bA = bB := by
    cases bA with | @mk tA botA => cases bB with | @mk tB botB =>
    cases tA with | @mk topA _ => cases tB with | @mk topB _ =>
    cases topA with | @mk topA'' => cases topB with | @mk topB'' =>
    cases botA with | @mk botA' _ => cases botB with | @mk botB' _ =>
    cases botA' with | @mk botA'' => cases botB' with | @mk botB'' =>
    have ht : topA'' = topB'' := htop
    have hb' : botA'' = botB'' := hbot
    subst ht hb'
    rfl
  have hc : cA = cB := by
    cases cA with | @mk complA => cases cB with | @mk complB =>
    have hc' : complA = complB := funext hcompl
    subst hc'
    rfl
  subst hb hc
  rfl

private lemma complOrthomodularLattice_ext {X : Type*} {A B : ComplOrthomodularLattice X}
    (hle : ∀ x y : X, @LE.le X A.toLE x y ↔ @LE.le X B.toLE x y)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (hcompl : ∀ x : X, @Compl.compl X A.toCompl x = @Compl.compl X B.toCompl x) : A = B := by
  cases A; cases B
  congr 1
  exact ortholattice_ext hle htop hbot hcompl

namespace ComplOrthomodularLattice

/-- Canonical implicative-orthomodular lattice structure induced by an orthomodular lattice
`ComplOrthomodularLattice L`, with $x \to y := x' \vee y$, $0 := \bot$, and $1 := \top$. -/
@[instance_reducible]
def toImplicativeOrthomodularLattice (L : Type*)
    [A : ComplOrthomodularLattice L] : ImplicativeOrthomodularLattice L :=
  let _ := A
  let Q := _root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra L
  { toInvolutiveBEAlgebra := Q.toInvolutiveBEAlgebra
    imp_imp_eq_self := fun x y ↦ by
      simp only [_root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp,
        Ortholattice.compl_sup, Ortholattice.compl_compl]
      rw [sup_comm, sup_inf_self]
    cap_imp_self := fun x y ↦ by
      apply @InvolutiveBEAlgebra.bCompl_injective L Q.toInvolutiveBEAlgebra
      rw [@InvolutiveBEAlgebra.bCompl_cap L Q.toInvolutiveBEAlgebra]
      simp only [_root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_cup,
        _root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_bCompl,
        _root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp,
        Ortholattice.compl_sup, Ortholattice.compl_compl]
      have hortho := A.orthomodular (@inf_le_left L A.toLattice.toSemilatticeInf xᶜ y)
      rw [inf_comm xᶜ y, sup_comm] at hortho
      exact hortho.symm }

/-- Top element `1` in `ComplOrthomodularLattice.toImplicativeOrthomodularLattice L` equals `⊤`. -/
lemma toImplicativeOrthomodularLattice_one (L : Type*) [A : ComplOrthomodularLattice L] :
    @One.one L (toImplicativeOrthomodularLattice L).toOne = ⊤ := by
  exact _root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_one L

/-- Zero element `0` in `ComplOrthomodularLattice.toImplicativeOrthomodularLattice L` equals
`⊥`. -/
lemma toImplicativeOrthomodularLattice_zero (L : Type*) [A : ComplOrthomodularLattice L] :
    @Zero.zero L (toImplicativeOrthomodularLattice L).toZero = ⊥ := by
  exact _root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_zero L

/-- Implication in `ComplOrthomodularLattice.toImplicativeOrthomodularLattice L` equals
$x^c \sqcup y$. -/
lemma toImplicativeOrthomodularLattice_imp (L : Type*) [A : ComplOrthomodularLattice L]
    (x y : L) :
    @imp L (toImplicativeOrthomodularLattice L).toBEAlgebra x y = xᶜ ⊔ y := by
  exact _root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp L x y

/-- Complement `bCompl` in `ComplOrthomodularLattice.toImplicativeOrthomodularLattice L` equals
$x^c$. -/
lemma toImplicativeOrthomodularLattice_bCompl (L : Type*) [A : ComplOrthomodularLattice L]
    (x : L) :
    @bCompl L (toImplicativeOrthomodularLattice L).toBoundedBEAlgebra x = xᶜ := by
  exact _root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_bCompl L x

/-- The relation $\le_L$ in `ComplOrthomodularLattice.toImplicativeOrthomodularLattice L` coincides
with the lattice order $\le$ on `L`. -/
lemma toImplicativeOrthomodularLattice_leL (L : Type*) [A : ComplOrthomodularLattice L]
    (x y : L) :
    @leL L (toImplicativeOrthomodularLattice L).toInvolutiveBEAlgebra x y ↔
      @LE.le L A.toLE x y := by
  let I := @toImplicativeOrthomodularLattice L A
  change @leL L I.toInvolutiveBEAlgebra x y ↔ @LE.le L A.toLE x y
  rw [@leL_iff L I.toInvolutiveBEAlgebra,
    @toImplicativeOrthomodularLattice_bCompl L A,
    @toImplicativeOrthomodularLattice_imp L A,
    @toImplicativeOrthomodularLattice_bCompl L A,
    @Ortholattice.compl_sup L A.toOrtholattice,
    @Ortholattice.compl_compl L A.toOrtholattice,
    @Ortholattice.compl_compl L A.toOrtholattice]
  exact ⟨fun h ↦ h ▸ @inf_le_right L A.toLattice.toSemilatticeInf x y,
    fun h ↦ (@inf_eq_left L A.toLattice.toSemilatticeInf x y).2 h |>.symm⟩

end ComplOrthomodularLattice

/-- Bundled term-equivalence between implicative-orthomodular lattices and orthomodular lattices
on the same carrier `X`. -/
def ImplicativeOrthomodularLattice.equivComplOrthomodularLattice (X : Type*) :
    ImplicativeOrthomodularLattice X ≃ ComplOrthomodularLattice X where
  toFun := ImplicativeOrthomodularLattice.toComplOrthomodularLattice
  invFun A := @ComplOrthomodularLattice.toImplicativeOrthomodularLattice X A
  left_inv A := by
    refine ImplicativeOrthomodularLattice.ext
      ((@ComplOrthomodularLattice.toImplicativeOrthomodularLattice_one X
          A.toComplOrthomodularLattice).trans
        (ImplicativeOrthomodularLattice.toComplOrthomodularLattice_top A))
      ((@ComplOrthomodularLattice.toImplicativeOrthomodularLattice_zero X
          A.toComplOrthomodularLattice).trans
        (ImplicativeOrthomodularLattice.toComplOrthomodularLattice_bot A))
      (fun x y ↦ ?_)
    rw [@ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp X
        A.toComplOrthomodularLattice x y,
      ImplicativeOrthomodularLattice.toComplOrthomodularLattice_sup,
      ImplicativeOrthomodularLattice.toComplOrthomodularLattice_compl,
      @oplus_def X A.toInvolutiveBEAlgebra, @bCompl_bCompl X A.toInvolutiveBEAlgebra]
  right_inv A := by
    refine complOrthomodularLattice_ext (fun x y ↦ ?_)
      ((ImplicativeOrthomodularLattice.toComplOrthomodularLattice_top
        (@ComplOrthomodularLattice.toImplicativeOrthomodularLattice X A)).trans
        (@ComplOrthomodularLattice.toImplicativeOrthomodularLattice_one X A))
      ((ImplicativeOrthomodularLattice.toComplOrthomodularLattice_bot
        (@ComplOrthomodularLattice.toImplicativeOrthomodularLattice X A)).trans
        (@ComplOrthomodularLattice.toImplicativeOrthomodularLattice_zero X A))
      (fun x ↦
        (ImplicativeOrthomodularLattice.toComplOrthomodularLattice_compl
          (@ComplOrthomodularLattice.toImplicativeOrthomodularLattice X A) x).trans
          (@ComplOrthomodularLattice.toImplicativeOrthomodularLattice_bCompl X A x))
    rw [ImplicativeOrthomodularLattice.toComplOrthomodularLattice_le]
    exact @ComplOrthomodularLattice.toImplicativeOrthomodularLattice_leL X A x y

/-- Forward evaluation of `equivComplOrthomodularLattice` yields
`ImplicativeOrthomodularLattice.toComplOrthomodularLattice`. -/
@[simp]
lemma ImplicativeOrthomodularLattice.equivComplOrthomodularLattice_apply {X : Type*}
    (A : ImplicativeOrthomodularLattice X) :
    equivComplOrthomodularLattice X A = toComplOrthomodularLattice A := by
  rfl

/-- Inverse evaluation of `equivComplOrthomodularLattice` yields
`ComplOrthomodularLattice.toImplicativeOrthomodularLattice`. -/
@[simp]
lemma ImplicativeOrthomodularLattice.equivComplOrthomodularLattice_symm_apply {X : Type*}
    (A : ComplOrthomodularLattice X) :
    (equivComplOrthomodularLattice X).symm A =
      @ComplOrthomodularLattice.toImplicativeOrthomodularLattice X A := by
  rfl

end OrthomodularEquivalence

namespace ImplicativeOrthomodularLattice

/-- Canonical quantum-Wajsberg algebra structure on any implicative-orthomodular lattice. -/
@[expose, instance_reducible]
def toQuantumWajsbergAlgebra {X : Type*} (A : ImplicativeOrthomodularLattice X) :
    QuantumWajsbergAlgebra X :=
  let Q := @_root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra X
    A.toComplOrthomodularLattice
  { toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
    imp_cap_cap := fun x y z ↦ by
      have hQ : Q.toInvolutiveBEAlgebra = A.toInvolutiveBEAlgebra := by
        refine InvolutiveBEAlgebra.ext
          ((@_root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_one X
            A.toComplOrthomodularLattice).trans (toComplOrthomodularLattice_top A))
          ((@_root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_zero X
            A.toComplOrthomodularLattice).trans (toComplOrthomodularLattice_bot A))
          (fun u v ↦ ?_)
        rw [@_root_.ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp X
            A.toComplOrthomodularLattice u v,
          toComplOrthomodularLattice_sup, toComplOrthomodularLattice_compl,
          @oplus_def X A.toInvolutiveBEAlgebra, @bCompl_bCompl X A.toInvolutiveBEAlgebra]
      have h := @QuantumWajsbergAlgebra.imp_cap_cap X Q x y z
      rwa [hQ] at h }

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- Absorption law $x \Cap (y \Cup x) = x$ in an IOML. -/
@[simp, grind =]
lemma cap_cup_left (x y : X) : cap x (cup y x) = x :=
  @QuantumWajsbergAlgebra.cap_cup_left X (toQuantumWajsbergAlgebra ‹_›) x y

/-- Absorption law $x \Cup (y \Cap x) = x$ in an IOML. -/
@[simp, grind =]
lemma cup_cap_left (x y : X) : cup x (cap y x) = x :=
  @QuantumWajsbergAlgebra.cup_cap_left X (toQuantumWajsbergAlgebra ‹_›) x y

/-- Order absorption $x \le_Q y \implies y = y \Cup x$ in an IOML. -/
lemma cup_eq_left_of_leQ {x y : X} (h : leQ x y) : y = cup y x :=
  @QuantumWajsbergAlgebra.cup_eq_left_of_leQ X (toQuantumWajsbergAlgebra ‹_›) x y h

/-- Antitonicity $x \le_Q y \implies y^* \le_Q x^*$ in an IOML. -/
lemma bCompl_leQ_bCompl {x y : X} (h : leQ x y) : leQ (bCompl y) (bCompl x) :=
  @QuantumWajsbergAlgebra.bCompl_leQ_bCompl X (toQuantumWajsbergAlgebra ‹_›) x y h

/-- Antitonicity of implication in its first argument: $x \le_Q y \implies y \to z \le_Q x \to z$
in an IOML. -/
lemma imp_leQ_imp_of_leQ_left {x y : X} (h : leQ x y) (z : X) :
    leQ (imp y z) (imp x z) :=
  @QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_left X (toQuantumWajsbergAlgebra ‹_›) x y h z

/-- Monotonicity of implication in its second argument: $x \le_Q y \implies z \to x \le_Q z \to y$
in an IOML. -/
lemma imp_leQ_imp_of_leQ_right {x y : X} (h : leQ x y) (z : X) :
    leQ (imp z x) (imp z y) :=
  @QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_right X (toQuantumWajsbergAlgebra ‹_›) x y h z

/-- Right monotonicity of $\Cap$: $x \le_Q y \implies x \Cap z \le_Q y \Cap z$ in an IOML. -/
lemma cap_leQ_cap_right {x y : X} (h : leQ x y) (z : X) :
    leQ (cap x z) (cap y z) :=
  @QuantumWajsbergAlgebra.cap_leQ_cap_right X (toQuantumWajsbergAlgebra ‹_›) x y h z

/-- Right monotonicity of $\Cup$: $x \le_Q y \implies x \Cup z \le_Q y \Cup z$ in an IOML. -/
lemma cup_leQ_cup_right {x y : X} (h : leQ x y) (z : X) :
    leQ (cup x z) (cup y z) :=
  @QuantumWajsbergAlgebra.cup_leQ_cup_right X (toQuantumWajsbergAlgebra ‹_›) x y h z

/-- Implication-meet identity $x \to (y \Cap x) = x \to y$ in an IOML. -/
@[simp, grind =]
lemma imp_cap_right (x y : X) : imp x (cap y x) = imp x y :=
  @QuantumWajsbergAlgebra.imp_cap_right X (toQuantumWajsbergAlgebra ‹_›) x y

/-- Identity $(x \Cup y) \to (x \to y)^* = y^*$ in an IOML. -/
lemma cup_imp_bCompl_imp (x y : X) :
    imp (cup x y) (bCompl (imp x y)) = bCompl y := by
  rw [imp_bCompl_comm (cup x y) (imp x y), bCompl_cup, ← bCompl_imp_bCompl y x]
  exact @QuantumWajsbergAlgebra.imp_imp_cap X (toQuantumWajsbergAlgebra ‹_›) (bCompl y) (bCompl x)

/-- Iterated implication absorption $x \Cap ((y \to x) \Cap (z \to x)) = x$ in an IOML. -/
lemma cap_imp_cap_imp_self (x y z : X) :
    cap x (cap (imp y x) (imp z x)) = x := by
  let Q := toQuantumWajsbergAlgebra ‹_›
  have h := cap_leQ_cap_right (@QuantumWajsbergAlgebra.leQ_imp X Q x y) (imp z x)
  rw [← (leQ_iff x (imp z x)).1 (@QuantumWajsbergAlgebra.leQ_imp X Q x z), leQ_iff] at h
  exact h.symm

/-- Absorption identity $(x \to y) \to (y \Cap x) = x$ in an IOML. -/
lemma imp_imp_cap (x y : X) : imp (imp x y) (cap y x) = x :=
  @QuantumWajsbergAlgebra.imp_imp_cap X (toQuantumWajsbergAlgebra ‹_›) x y

/-- Partial order induced by $\le_Q$ on any IOML. -/
@[instance_reducible]
def leQPartialOrder : PartialOrder X :=
  (toQuantumWajsbergAlgebra ‹_›).leQPartialOrder

/-- Order cancellation: $x \le_Q y$ and $y \le x$ imply $x = y$ in an IOML. -/
lemma eq_of_leQ_of_ge {x y : X} (hxy : leQ x y) (hyx : y ≤ x) : x = y := by
  have h1 : x = cap x y := (leQ_iff x y).1 hxy
  have h2 : cap x y = y :=
    (@QuantumWajsbergAlgebra.le_iff_cap_eq X (toQuantumWajsbergAlgebra ‹_›) y x).1 hyx
  exact h1.trans h2

/-- Counterexample in `Bool` (an IOML) showing that $x \le_Q y$ and $x \le y$ do not imply
$x = y$, since `false ≤_Q true` and `false ≤ true` both hold while `false ≠ true`. -/
theorem not_ioml_prop6_bool :
    ¬ ∀ x y : Bool, leQ x y → x ≤ y → x = y := by
  intro h
  have h1 : leQ false true := Bool.leQ_false_true
  have h2 : false ≤ true := by decide
  exact Bool.false_ne_true (h false true h1 h2)

/-- Right meet lower bound $x \Cap y \le_Q y$ in an IOML. -/
lemma cap_leQ_right (x y : X) : leQ (cap x y) y :=
  @QuantumWajsbergAlgebra.cap_leQ_right X (toQuantumWajsbergAlgebra ‹_›) x y

/-- Right join upper bound $y \le_Q x \Cup y$ in an IOML. -/
lemma right_leQ_cup (x y : X) : leQ y (cup x y) :=
  @QuantumWajsbergAlgebra.right_leQ_cup X (toQuantumWajsbergAlgebra ‹_›) x y

/-- Commutation implication law $(x \Cup y) \to (y \Cup x) = 1$ in an IOML. -/
@[simp, grind =]
lemma cup_imp_cup_comm_eq_one (x y : X) : imp (cup x y) (cup y x) = 1 := by
  have h : imp (cup x y) x = imp y x :=
    (@QuantumWajsbergAlgebra.cup_imp_left X (toQuantumWajsbergAlgebra ‹_›) x y).1
  rw [cup_def y x, imp_left_comm]
  change imp (imp y x) (imp (cup x y) x) = 1
  rw [h]
  exact imp_self (imp y x)

/-- Commutation implication law $(x \Cap y) \to (y \Cap x) = 1$ in an IOML. -/
@[simp, grind =]
lemma cap_imp_cap_comm_eq_one (x y : X) : imp (cap x y) (cap y x) = 1 := by
  rw [← bCompl_imp_bCompl (cap y x) (cap x y), bCompl_cap, bCompl_cap]
  exact cup_imp_cup_comm_eq_one (bCompl y) (bCompl x)

end ImplicativeOrthomodularLattice

namespace ImplicativeInvolutiveBEAlgebra

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

private lemma satisfiesIOM_of_satisfiesQW1 (h1 : SatisfiesQW1 X) : SatisfiesIOM X := by
  rw [iom_iff_iom', iom'_iff_iom'']
  intro x y
  set w : X := bCompl (imp x y)
  set s : X := cup x w
  have hxw : imp (bCompl x) w = x := by
    rw [bCompl_imp_bCompl]
    exact ImplicativeBEAlgebra.imp_imp_eq_self x y
  have hxs : imp (bCompl x) s = x := by
    rw [imp_cup, hxw]
    exact ImplicativeBEAlgebra.imp_imp_eq_self x w
  have hs : bCompl s = imp x (bCompl s) := by
    conv_lhs => rw [← ImplicativeBEAlgebra.imp_imp_eq_self (bCompl s) x]
    rw [bCompl_imp_comm s x, hxs]
  have hcup1 : imp (imp (bCompl x) s) s = 1 := by
    calc
      imp (imp (bCompl x) s) s
        = imp (imp (bCompl x) (imp (imp x w) w)) s := by dsimp only [s]; rw [cup_def]
      _ = imp (imp (imp x w) (imp (bCompl x) w)) s := by rw [imp_left_comm]
      _ = imp (imp (imp x w) x) s := by rw [hxw]
      _ = imp x s := by rw [ImplicativeBEAlgebra.imp_imp_eq_self]
      _ = 1 := (le_iff_imp_eq_one x s).1 (le_cup x w)
  have hcap0 : cap x (bCompl s) = 0 := by
    rw [cap_def, bCompl_bCompl, hcup1, bCompl_one]
  have hqw := (satisfiesQW1_iff.1 h1) x (bCompl s)
  rw [hcap0, ← bCompl_def, ← hs] at hqw
  exact bCompl_injective hqw.symm

private lemma satisfiesIOM_of_satisfiesQW2 (h2 : SatisfiesQW2 X) : SatisfiesIOM X := by
  intro x y
  have h := (satisfiesQW2_iff.1 h2) (bCompl x) 0 (bCompl y)
  rw [zero_cap, ← bCompl_def, bCompl_bCompl, bCompl_imp_bCompl] at h
  exact h.symm

/-- TFAE equivalence between `SatisfiesIOM`, `SatisfiesQW1`, `SatisfiesQW2`, and `(QW)` for an
implicative involutive BE algebra. -/
theorem ioml_tfae_qw :
    List.TFAE
      [ SatisfiesIOM X,
        SatisfiesQW1 X,
        SatisfiesQW2 X,
        ∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z) ] := by
  tfae_have 1 → 4 := by
    intro h
    let A := ImplicativeOrthomodularLattice.ofIOM h
    exact @(ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra A).imp_cap_cap
  tfae_have 4 → 2 := fun h ↦ (qw_iff_satisfiesQW1_and_satisfiesQW2.1 h).1
  tfae_have 4 → 3 := fun h ↦ (qw_iff_satisfiesQW1_and_satisfiesQW2.1 h).2
  tfae_have 2 → 1 := satisfiesIOM_of_satisfiesQW1
  tfae_have 3 → 1 := satisfiesIOM_of_satisfiesQW2
  tfae_finish

/-- TFAE equivalence between `SatisfiesIOM`, `∀ x y, leL x y → leQ x y`, and
`∀ x y, leL x y → y = cup y x` for an implicative involutive BE algebra. -/
theorem ioml_tfae_leL :
    List.TFAE
      [ SatisfiesIOM X,
        ∀ x y : X, leL x y → leQ x y,
        ∀ x y : X, leL x y → y = cup y x ] := by
  tfae_have 1 → 2 := by
    intro h x y hxy
    let A := ImplicativeOrthomodularLattice.ofIOM h
    exact @ImplicativeOrthomodularLattice.leQ_of_leL X A x y hxy
  tfae_have 2 → 3 := by
    intro h x y hxy
    have hyx : leQ (bCompl y) (bCompl x) :=
      h (bCompl y) (bCompl x) ((leL_iff_bCompl_leL_bCompl x y).1 hxy)
    apply bCompl_injective
    rw [bCompl_cup]
    exact (leQ_iff (bCompl y) (bCompl x)).1 hyx
  tfae_have 3 → 1 := by
    rw [iom_iff_iom', iom'_iff_iom'']
    intro h x y
    have hle : leL (bCompl (imp x y)) x := by
      have h1 := bCompl_leL_imp x y
      rw [leL_iff_bCompl_leL_bCompl, bCompl_bCompl] at h1
      exact h1
    exact (h (bCompl (imp x y)) x hle).symm
  tfae_finish

end ImplicativeInvolutiveBEAlgebra

end ImplicativeOrthomodularLattices

end Papers.arxiv_2503_00006

end
