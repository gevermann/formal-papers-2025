module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Zurab Janelidze, Graham
   Manuell, "Frobenius reciprocity, modular connections, lattice isomorphism theorem and
   abstract principal ideals", arXiv:2502.06010, https://arxiv.org/abs/2502.06010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MultiplicativeLattice.Noether
public import Mathlib.Order.LatticeIntervals
public import Papers.arxiv_2502_06010.Connections
public import Papers.arxiv_2502_06010.ModularConnections

import Mathlib.Tactic.TFAE

/-!
# Frobenius Reciprocity, Abstract Principal Elements, and Theorem A

This module formalizes Section 4 ("Principal elements and Frobenius reciprocity") of Goswami,
Janelidze, and Manuell (`arXiv:2502.06010`), together with the bridge to `MultiplicativeLattice`
principal elements in commutative quantales and `Ideal R`.

## Main declarations

- `SatisfiesRF0`, `SatisfiesLF0`: Frobenius reciprocity `(LF0)` and its dual `(RF0)`, with
  composition stability (`SatisfiesLF0.comp`, `SatisfiesRF0.comp`) and specialization to
  `(LM0)` / `(RM0)`.
- `quantaleMulRightGC`, `quantaleMulRightAdjointConnection`,
  `satisfiesLF0_quantaleMulRight_iff_isMeetPrincipal`,
  `satisfiesRF0_quantaleMulRight_iff_isJoinPrincipal`,
  `satisfiesLF0_and_satisfiesRF0_quantaleMulRight_iff_isPrincipalElement`: identification of
  Dilworth's meet-principal, join-principal, and principal elements in a commutative quantale
  with `(LF0)` and `(RF0)` for `(· * e, Quantale.leftMulResiduation e)`, specialized to
  `Ideal R`.
- `SatisfiesRM4`, `SatisfiesRM5`, `satisfiesRM0_tfae_of_semilatticeSup_orderBot`,
  `SatisfiesLM4`, `SatisfiesLM5`, `satisfiesLM0_tfae_of_orderTop_semilatticeInf`:
  equivalences of `(RM0)`, `(RM4)`, `(RM5)` and dually `(LM0)`, `(LM4)`, `(LM5)`.
- `SatisfiesLF1`, `restrictDownOrderHom`, `SatisfiesLF2`, `satisfiesLF1_iff_satisfiesLF2`,
  `satisfiesLF_tfae`: Theorem A establishing the equivalence of `(LF1)`, `(LF2)`, and `(LF0)`.
- `SatisfiesRF1`, `restrictUpOrderHom`, `SatisfiesRF2`, `satisfiesRF1_iff_satisfiesRF2`,
  `satisfiesRF_tfae`: dual theorem establishing the equivalence of `(RF1)`, `(RF2)`, and `(RF0)`.

## Source correspondence

- `paper.tex`, Section 4 (lines 158--238):
  - Commutative quantale and principal ideals (lines 162--172): `quantaleMulRightGC`,
    `quantaleMulRightAdjointConnection`, `satisfiesLF0_quantaleMulRight_iff_isMeetPrincipal`,
    `satisfiesRF0_quantaleMulRight_iff_isJoinPrincipal`, `idealMulSpanSingleton_satisfiesLF0`,
    `idealMulSpanSingleton_satisfiesRF0`.
  - `(RF0)`, `(LF0)`, composition stability, specialization to `(RM0)`/`(LM0)` (lines 169--177):
    `SatisfiesRF0`, `SatisfiesLF0`, `SatisfiesRF0.comp`, `SatisfiesLF0.comp`,
    `SatisfiesRF0.toSatisfiesRM0Eq`, `SatisfiesLF0.toSatisfiesLM0Eq`.
  - Theorem on `(RM0)`/`(RM4)`/`(RM5)` (lines 181--197) and dual `(LM0)`/`(LM4)`/`(LM5)`
    (lines 201--208): `satisfiesRM0_tfae_of_semilatticeSup_orderBot`,
    `satisfiesLM0_tfae_of_orderTop_semilatticeInf`.
  - Theorem (`\label{ThmA}`, lines 212--226): `satisfiesLF1_iff_satisfiesLF2`,
    `satisfiesLF1_iff_satisfiesLF0`, `satisfiesLF_tfae`.
  - Dual Theorem (lines 230--238): `satisfiesRF1_iff_satisfiesRF2`,
    `satisfiesRF1_iff_satisfiesRF0`, `satisfiesRF_tfae`.

## Formalization Notes

- In `paper.tex:232--235`, the dual conditions to `(LF1)`/`(LF2)` are mislabeled `(LF1)`/`(LF2)`
  and `c ∈ P` instead of `(RF1)`/`(RF2)` and `c ∈ Q`; formalized here as `SatisfiesRF1` and
  `SatisfiesRF2` with `c : Q`.
-/

public section

namespace Papers.arxiv_2502_06010

open OrderDual

universe u v w

section FrobeniusDefinitions

variable {P : Type u} {Q : Type v}

/-- Condition `(RF0)`: dual Frobenius reciprocity `a ⊔ g c = g (f a ⊔ c)` for all `a : P` and
`c : Q`. -/
def SatisfiesRF0 [Max P] [Max Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ (a : P) (c : Q), a ⊔ g c = g (f a ⊔ c)

/-- Definitional unfolding of `SatisfiesRF0`. -/
lemma satisfiesRF0_def [Max P] [Max Q] (f : P → Q) (g : Q → P) :
    SatisfiesRF0 f g = ∀ (a : P) (c : Q), a ⊔ g c = g (f a ⊔ c) := by
  rfl

/-- Characterization of `SatisfiesRF0`. -/
@[simp, grind =]
lemma satisfiesRF0_iff [Max P] [Max Q] {f : P → Q} {g : Q → P} :
    SatisfiesRF0 f g ↔ ∀ (a : P) (c : Q), a ⊔ g c = g (f a ⊔ c) := by
  rfl

/-- Condition `(LF0)`: Lawvere's Frobenius reciprocity `c ⊓ f b = f (g c ⊓ b)` for all `c : Q`
and `b : P`. -/
def SatisfiesLF0 [Min P] [Min Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ (c : Q) (b : P), c ⊓ f b = f (g c ⊓ b)

/-- Definitional unfolding of `SatisfiesLF0`. -/
lemma satisfiesLF0_def [Min P] [Min Q] (f : P → Q) (g : Q → P) :
    SatisfiesLF0 f g = ∀ (c : Q) (b : P), c ⊓ f b = f (g c ⊓ b) := by
  rfl

/-- Characterization of `SatisfiesLF0`. -/
@[simp, grind =]
lemma satisfiesLF0_iff [Min P] [Min Q] {f : P → Q} {g : Q → P} :
    SatisfiesLF0 f g ↔ ∀ (c : Q) (b : P), c ⊓ f b = f (g c ⊓ b) := by
  rfl

/-- `(RF0)` for `(f, g)` is equivalent to `(LF0)` for the dual pair. -/
theorem satisfiesRF0_iff_dual [SemilatticeSup P] [SemilatticeSup Q] (f : P → Q) (g : Q → P) :
    SatisfiesRF0 f g ↔
      SatisfiesLF0 (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)
        (OrderDual.toDual ∘ f ∘ OrderDual.ofDual) := by
  constructor
  · intro h a' c'
    have := h (OrderDual.ofDual a') (OrderDual.ofDual c')
    exact congrArg OrderDual.toDual this
  · intro h a c
    have := h (OrderDual.toDual a) (OrderDual.toDual c)
    exact congrArg OrderDual.ofDual this

/-- `(LF0)` for `(f, g)` is equivalent to `(RF0)` for the dual pair. -/
theorem satisfiesLF0_iff_dual [SemilatticeInf P] [SemilatticeInf Q] (f : P → Q) (g : Q → P) :
    SatisfiesLF0 f g ↔
      SatisfiesRF0 (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)
        (OrderDual.toDual ∘ f ∘ OrderDual.ofDual) := by
  constructor
  · intro h c' b'
    have := h (OrderDual.ofDual c') (OrderDual.ofDual b')
    exact congrArg OrderDual.toDual this
  · intro h c b
    have := h (OrderDual.toDual c) (OrderDual.toDual b)
    exact congrArg OrderDual.ofDual this

end FrobeniusDefinitions

section CompositionAndSpecialization

/-- `(LF0)` is stable under composition of pairs of maps. -/
theorem SatisfiesLF0.comp {P : Type u} {Q : Type v} {T : Type w}
    [Min P] [Min Q] [Min T]
    {f₁ : P → Q} {g₁ : Q → P} {f₂ : Q → T} {g₂ : T → Q}
    (h₁ : SatisfiesLF0 f₁ g₁) (h₂ : SatisfiesLF0 f₂ g₂) :
    SatisfiesLF0 (f₂ ∘ f₁) (g₁ ∘ g₂) := by
  intro c b
  simp only [Function.comp_apply]
  rw [h₂ c (f₁ b), h₁ (g₂ c) b]

/-- `(RF0)` is stable under composition of pairs of maps. -/
theorem SatisfiesRF0.comp {P : Type u} {Q : Type v} {T : Type w}
    [Max P] [Max Q] [Max T]
    {f₁ : P → Q} {g₁ : Q → P} {f₂ : Q → T} {g₂ : T → Q}
    (h₁ : SatisfiesRF0 f₁ g₁) (h₂ : SatisfiesRF0 f₂ g₂) :
    SatisfiesRF0 (f₂ ∘ f₁) (g₁ ∘ g₂) := by
  intro a c
  simp only [Function.comp_apply]
  rw [h₁ a (g₂ c), h₂ (f₁ a) c]

/-- `(LF0)` is stable under composition of adjoint connections. -/
theorem AdjointConnection.satisfiesLF0_comp {P : Type u} {Q : Type v} {T : Type w}
    [Lattice P] [Lattice Q] [Lattice T]
    {R : AdjointConnection P Q} {S : AdjointConnection Q T}
    (hR : SatisfiesLF0 R.leftAdj R.rightAdj) (hS : SatisfiesLF0 S.leftAdj S.rightAdj) :
    SatisfiesLF0 (R.comp S).leftAdj (R.comp S).rightAdj := by
  rw [AdjointConnection.comp_leftAdj, AdjointConnection.comp_rightAdj]
  exact hR.comp hS

/-- `(RF0)` is stable under composition of adjoint connections. -/
theorem AdjointConnection.satisfiesRF0_comp {P : Type u} {Q : Type v} {T : Type w}
    [Lattice P] [Lattice Q] [Lattice T]
    {R : AdjointConnection P Q} {S : AdjointConnection Q T}
    (hR : SatisfiesRF0 R.leftAdj R.rightAdj) (hS : SatisfiesRF0 S.leftAdj S.rightAdj) :
    SatisfiesRF0 (R.comp S).leftAdj (R.comp S).rightAdj := by
  rw [AdjointConnection.comp_leftAdj, AdjointConnection.comp_rightAdj]
  exact hR.comp hS

/-- Specializing `(LF0)` at `b = ⊤` yields `(LM0)` in equational form. -/
theorem SatisfiesLF0.toSatisfiesLM0Eq {P : Type u} {Q : Type v}
    [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q]
    {f : P → Q} {g : Q → P} (h : SatisfiesLF0 f g) :
    SatisfiesLM0Eq f g := by
  rw [satisfiesLM0Eq_iff]
  intro y
  have hy := h y ⊤
  rw [inf_top_eq] at hy
  exact hy.symm

/-- Specializing `(LF0)` at `b = ⊤` yields `(LM0)`. -/
theorem SatisfiesLF0.toSatisfiesLM0 {P : Type u} {Q : Type v}
    [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q]
    {f : P → Q} {g : Q → P} (h : SatisfiesLF0 f g) :
    SatisfiesLM0 f g :=
  (satisfiesLM0_iff_satisfiesLM0Eq f g).mpr h.toSatisfiesLM0Eq

/-- Specializing `(RF0)` at `c = ⊥` yields `(RM0)` in equational form. -/
theorem SatisfiesRF0.toSatisfiesRM0Eq {P : Type u} {Q : Type v}
    [SemilatticeSup P] [SemilatticeSup Q] [OrderBot Q]
    {f : P → Q} {g : Q → P} (h : SatisfiesRF0 f g) :
    SatisfiesRM0Eq f g := by
  rw [satisfiesRM0Eq_iff]
  intro x
  have hx := h x ⊥
  rw [sup_bot_eq] at hx
  exact hx.symm

/-- Specializing `(RF0)` at `c = ⊥` yields `(RM0)`. -/
theorem SatisfiesRF0.toSatisfiesRM0 {P : Type u} {Q : Type v}
    [SemilatticeSup P] [SemilatticeSup Q] [OrderBot Q]
    {f : P → Q} {g : Q → P} (h : SatisfiesRF0 f g) :
    SatisfiesRM0 f g :=
  (satisfiesRM0_iff_satisfiesRM0Eq f g).mpr h.toSatisfiesRM0Eq

end CompositionAndSpecialization

section QuantalePrincipalBridge

/-- In any commutative quantale `L`, multiplication on the right by a fixed element `e : L`
is left adjoint to residuation `Quantale.leftMulResiduation e`. -/
theorem quantaleMulRightGC {L : Type u} [CommSemigroup L] [CompleteLattice L] [IsQuantale L]
    (e : L) :
    GaloisConnection (· * e) (Quantale.leftMulResiduation e) := fun _ _ ↦
  Quantale.leftMulResiduation_le_iff_mul_le.symm

/-- Bundled `AdjointConnection` on a commutative quantale `L` associated to `(· * e, (· : e))`. -/
def quantaleMulRightAdjointConnection {L : Type u} [CommSemigroup L] [CompleteLattice L]
    [IsQuantale L] (e : L) : AdjointConnection L L :=
  AdjointConnection.ofGaloisConnection (quantaleMulRightGC e)

/-- Unfolding `leftAdj` for `quantaleMulRightAdjointConnection`. -/
@[simp]
lemma quantaleMulRightAdjointConnection_leftAdj {L : Type u} [CommSemigroup L] [CompleteLattice L]
    [IsQuantale L] (e : L) :
    (quantaleMulRightAdjointConnection e).leftAdj = (· * e) :=
  AdjointConnection.ofGaloisConnection_leftAdj (quantaleMulRightGC e)

/-- Unfolding `rightAdj` for `quantaleMulRightAdjointConnection`. -/
@[simp]
lemma quantaleMulRightAdjointConnection_rightAdj {L : Type u} [CommSemigroup L] [CompleteLattice L]
    [IsQuantale L] (e : L) :
    (quantaleMulRightAdjointConnection e).rightAdj = Quantale.leftMulResiduation e :=
  AdjointConnection.ofGaloisConnection_rightAdj (quantaleMulRightGC e)

private lemma residual_eq_leftMulResiduation {L : Type u} [CommMonoid L] [CompleteLattice L]
    [IsQuantale L] (a b : L) :
    MultiplicativeLattice.residual a b = Quantale.leftMulResiduation b a :=
  le_antisymm
    (Quantale.leftMulResiduation_le_iff_mul_le.mpr (MultiplicativeLattice.residual_mul_le a b))
    (MultiplicativeLattice.le_residual_iff.mpr
      (Quantale.leftMulResiduation_le_iff_mul_le.mp le_rfl))

/-- In a commutative unital quantale `L`, `(LF0)` for `(· * e, Quantale.leftMulResiduation e)`
is identical to Dilworth's `MultiplicativeLattice.IsMeetPrincipal e`. -/
theorem satisfiesLF0_quantaleMulRight_iff_isMeetPrincipal {L : Type u}
    [CommMonoid L] [CompleteLattice L] [IsQuantale L] (e : L) :
    SatisfiesLF0 (· * e) (Quantale.leftMulResiduation e) ↔
      MultiplicativeLattice.IsMeetPrincipal e := by
  simp only [satisfiesLF0_iff, MultiplicativeLattice.isMeetPrincipal_iff,
    residual_eq_leftMulResiduation]

/-- In a commutative unital quantale `L`, `(RF0)` for `(· * e, Quantale.leftMulResiduation e)`
is equivalent to Dilworth's `MultiplicativeLattice.IsJoinPrincipal e`. -/
theorem satisfiesRF0_quantaleMulRight_iff_isJoinPrincipal {L : Type u}
    [CommMonoid L] [CompleteLattice L] [IsQuantale L] (e : L) :
    SatisfiesRF0 (· * e) (Quantale.leftMulResiduation e) ↔
      MultiplicativeLattice.IsJoinPrincipal e := by
  simp only [satisfiesRF0_iff, MultiplicativeLattice.isJoinPrincipal_iff,
    residual_eq_leftMulResiduation]
  constructor
  · intro h a b
    rw [← h a b, sup_comm]
  · intro h a c
    rw [h a c, sup_comm]

/-- An element `e` of a commutative unital quantale `L` is principal in Dilworth's sense
(`MultiplicativeLattice.IsPrincipalElement e`) if and only if `(· * e, leftMulResiduation e)`
satisfies both `(LF0)` and `(RF0)`. -/
theorem satisfiesLF0_and_satisfiesRF0_quantaleMulRight_iff_isPrincipalElement {L : Type u}
    [CommMonoid L] [CompleteLattice L] [IsQuantale L] (e : L) :
    (SatisfiesLF0 (· * e) (Quantale.leftMulResiduation e) ∧
      SatisfiesRF0 (· * e) (Quantale.leftMulResiduation e)) ↔
      MultiplicativeLattice.IsPrincipalElement e := by
  rw [MultiplicativeLattice.isPrincipalElement_iff,
    satisfiesLF0_quantaleMulRight_iff_isMeetPrincipal,
    satisfiesRF0_quantaleMulRight_iff_isJoinPrincipal]

/-- For any commutative ring `R` and `x : R`, multiplication by the principal ideal
`Ideal.span {x}` satisfies `(LF0)` in `Ideal R`. -/
theorem idealMulSpanSingleton_satisfiesLF0 {R : Type u} [CommRing R] (x : R) :
    SatisfiesLF0 (· * Ideal.span {x}) (Quantale.leftMulResiduation (Ideal.span {x})) :=
  (satisfiesLF0_quantaleMulRight_iff_isMeetPrincipal (Ideal.span {x})).mpr
    (Ideal.isPrincipalElement_span_singleton x).1

/-- For any commutative ring `R` and `x : R`, multiplication by the principal ideal
`Ideal.span {x}` satisfies `(RF0)` in `Ideal R`. -/
theorem idealMulSpanSingleton_satisfiesRF0 {R : Type u} [CommRing R] (x : R) :
    SatisfiesRF0 (· * Ideal.span {x}) (Quantale.leftMulResiduation (Ideal.span {x})) :=
  (satisfiesRF0_quantaleMulRight_iff_isJoinPrincipal (Ideal.span {x})).mpr
    (Ideal.isPrincipalElement_span_singleton x).2

end QuantalePrincipalBridge

section RM4RM5AndLM4LM5

section

variable {P : Type u} {Q : Type v}

/-- Condition `(RM4)`: `f a = f b` implies `a ⊔ g ⊥ = b ⊔ g ⊥`. -/
def SatisfiesRM4 [Max P] [Bot Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃a b : P⦄, f a = f b → a ⊔ g ⊥ = b ⊔ g ⊥

/-- Characterization of `SatisfiesRM4`. -/
@[simp, grind =]
lemma satisfiesRM4_iff [Max P] [Bot Q] {f : P → Q} {g : Q → P} :
    SatisfiesRM4 f g ↔ ∀ ⦃a b : P⦄, f a = f b → a ⊔ g ⊥ = b ⊔ g ⊥ := by
  rfl

/-- Condition `(RM5)`: `f a ≤ f b` implies `a ≤ b ⊔ g ⊥`. -/
def SatisfiesRM5 [Max P] [LE P] [LE Q] [Bot Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃a b : P⦄, f a ≤ f b → a ≤ b ⊔ g ⊥

/-- Characterization of `SatisfiesRM5`. -/
@[simp, grind =]
lemma satisfiesRM5_iff [Max P] [LE P] [LE Q] [Bot Q] {f : P → Q} {g : Q → P} :
    SatisfiesRM5 f g ↔ ∀ ⦃a b : P⦄, f a ≤ f b → a ≤ b ⊔ g ⊥ := by
  rfl

/-- Condition `(LM4)`: `g c = g d` implies `c ⊓ f ⊤ = d ⊓ f ⊤`. -/
def SatisfiesLM4 [Top P] [Min Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃c d : Q⦄, g c = g d → c ⊓ f ⊤ = d ⊓ f ⊤

/-- Characterization of `SatisfiesLM4`. -/
@[simp, grind =]
lemma satisfiesLM4_iff [Top P] [Min Q] {f : P → Q} {g : Q → P} :
    SatisfiesLM4 f g ↔ ∀ ⦃c d : Q⦄, g c = g d → c ⊓ f ⊤ = d ⊓ f ⊤ := by
  rfl

/-- Condition `(LM5)`: `g c ≤ g d` implies `c ⊓ f ⊤ ≤ d`. -/
def SatisfiesLM5 [LE P] [Top P] [Min Q] [LE Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃c d : Q⦄, g c ≤ g d → c ⊓ f ⊤ ≤ d

/-- Characterization of `SatisfiesLM5`. -/
@[simp, grind =]
lemma satisfiesLM5_iff [LE P] [Top P] [Min Q] [LE Q] {f : P → Q} {g : Q → P} :
    SatisfiesLM5 f g ↔ ∀ ⦃c d : Q⦄, g c ≤ g d → c ⊓ f ⊤ ≤ d := by
  rfl

end

/-- **Section 4 Theorem 1 (equational `(RM0)`)**: for a Galois connection `(f, g)` where `P` has
binary joins and `Q` has `⊥`, conditions `(RM0)`, `(RM4)`, and `(RM5)` are equivalent. -/
theorem satisfiesRM0Eq_tfae_of_semilatticeSup_orderBot {P : Type u} {Q : Type v}
    [SemilatticeSup P] [PartialOrder Q] [OrderBot Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesRM0Eq f g, SatisfiesRM4 f g, SatisfiesRM5 f g].TFAE := by
  tfae_have 1 → 2 := by
    intro h0 a b hab
    rw [satisfiesRM0Eq_iff] at h0
    rw [← h0 a, ← h0 b, hab]
  tfae_have 2 → 3 := by
    intro h4 a b hle
    have hsup : f (a ⊔ b) = f b := le_antisymm
      (gc.l_le (sup_le (gc.le_u hle) (gc.le_u le_rfl)))
      (gc.monotone_l le_sup_right)
    have h4ab := h4 hsup
    have ha_le : a ≤ a ⊔ b ⊔ g ⊥ := le_sup_left.trans le_sup_left
    rwa [h4ab] at ha_le
  tfae_have 3 → 1 := by
    intro h5
    rw [satisfiesRM0Eq_iff]
    intro b
    have hle : f (g (f b)) ≤ f b := gc.l_u_le (f b)
    exact le_antisymm (h5 hle) (sup_le (gc.le_u_l b) (gc.monotone_u bot_le))
  tfae_finish

/-- **Section 4 Theorem 1 (`IsLUB` form of `(RM0)`)**: `(RM0)`, `(RM4)`, and `(RM5)` are
equivalent when `P` has binary joins and `Q` has `⊥`. -/
theorem satisfiesRM0_tfae_of_semilatticeSup_orderBot {P : Type u} {Q : Type v}
    [SemilatticeSup P] [PartialOrder Q] [OrderBot Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesRM0 f g, SatisfiesRM4 f g, SatisfiesRM5 f g].TFAE := by
  have h := satisfiesRM0Eq_tfae_of_semilatticeSup_orderBot gc
  tfae_have 1 ↔ 2 := (satisfiesRM0_iff_satisfiesRM0Eq f g).trans (h.out 1 2)
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_finish

/-- `(RM0)`/`(RM4)`/`(RM5)` equivalence on a bundled `AdjointConnection`. -/
theorem AdjointConnection.satisfiesRM0Eq_tfae {P : Type u} {Q : Type v}
    [SemilatticeSup P] [PartialOrder Q] [OrderBot Q] (R : AdjointConnection P Q) :
    [SatisfiesRM0Eq R.leftAdj R.rightAdj, SatisfiesRM4 R.leftAdj R.rightAdj,
      SatisfiesRM5 R.leftAdj R.rightAdj].TFAE :=
  satisfiesRM0Eq_tfae_of_semilatticeSup_orderBot R.galoisConnection

/-- **Section 4 Dual Theorem 1 (equational `(LM0)`)**: for a Galois connection `(f, g)` where `P`
has `⊤` and `Q` has binary meets, conditions `(LM0)`, `(LM4)`, and `(LM5)` are equivalent. -/
theorem satisfiesLM0Eq_tfae_of_orderTop_semilatticeInf {P : Type u} {Q : Type v}
    [PartialOrder P] [OrderTop P] [SemilatticeInf Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesLM0Eq f g, SatisfiesLM4 f g, SatisfiesLM5 f g].TFAE := by
  tfae_have 1 → 2 := by
    intro h0 c d hcd
    rw [satisfiesLM0Eq_iff] at h0
    rw [← h0 c, ← h0 d, hcd]
  tfae_have 2 → 3 := by
    intro h4 c d hle
    have hinf : g (c ⊓ d) = g c := le_antisymm
      (gc.monotone_u inf_le_left)
      (gc.le_u (le_inf (gc.l_u_le c) ((gc.l_u_le d).trans' (gc.monotone_l hle))))
    have h4cd := h4 hinf
    have hle_d : (c ⊓ d) ⊓ f ⊤ ≤ d := inf_le_left.trans inf_le_right
    rwa [h4cd] at hle_d
  tfae_have 3 → 1 := by
    intro h5
    rw [satisfiesLM0Eq_iff]
    intro c
    have hle : g c ≤ g (f (g c)) := gc.le_u_l (g c)
    exact le_antisymm (le_inf (gc.l_u_le c) (gc.monotone_l le_top)) (h5 hle)
  tfae_finish

/-- **Section 4 Dual Theorem 1 (`IsGLB` form of `(LM0)`)**: `(LM0)`, `(LM4)`, and `(LM5)` are
equivalent when `P` has `⊤` and `Q` has binary meets. -/
theorem satisfiesLM0_tfae_of_orderTop_semilatticeInf {P : Type u} {Q : Type v}
    [PartialOrder P] [OrderTop P] [SemilatticeInf Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesLM0 f g, SatisfiesLM4 f g, SatisfiesLM5 f g].TFAE := by
  have h := satisfiesLM0Eq_tfae_of_orderTop_semilatticeInf gc
  tfae_have 1 ↔ 2 := (satisfiesLM0_iff_satisfiesLM0Eq f g).trans (h.out 1 2)
  tfae_have 2 ↔ 3 := h.out 2 3
  tfae_finish

/-- `(LM0)`/`(LM4)`/`(LM5)` equivalence on a bundled `AdjointConnection`. -/
theorem AdjointConnection.satisfiesLM0Eq_tfae {P : Type u} {Q : Type v}
    [PartialOrder P] [OrderTop P] [SemilatticeInf Q] (R : AdjointConnection P Q) :
    [SatisfiesLM0Eq R.leftAdj R.rightAdj, SatisfiesLM4 R.leftAdj R.rightAdj,
      SatisfiesLM5 R.leftAdj R.rightAdj].TFAE :=
  satisfiesLM0Eq_tfae_of_orderTop_semilatticeInf R.galoisConnection

end RM4RM5AndLM4LM5

section TheoremAAndDual

section LeftFrobenius

variable {P : Type u} {Q : Type v}

/-- Condition `(LF1)`: whenever `c ≤ f b`, there exists `a ≤ b` such that `c = f a`. -/
def SatisfiesLF1 [LE P] [LE Q] (f : P → Q) : Prop :=
  ∀ ⦃c : Q⦄ ⦃b : P⦄, c ≤ f b → ∃ a : P, a ≤ b ∧ c = f a

/-- Characterization of `SatisfiesLF1`. -/
@[simp, grind =]
lemma satisfiesLF1_iff [LE P] [LE Q] {f : P → Q} :
    SatisfiesLF1 f ↔ ∀ ⦃c : Q⦄ ⦃b : P⦄, c ≤ f b → ∃ a : P, a ≤ b ∧ c = f a := by
  rfl

/-- Restriction of a monotone map `f : P →o Q` to principal downsets `Set.Iic a →o Set.Iic (f a)`.
-/
def restrictDownOrderHom [Preorder P] [Preorder Q] (f : P →o Q) (a : P) :
    Set.Iic a →o Set.Iic (f a) where
  toFun x := ⟨f x.1, f.monotone x.2⟩
  monotone' _ _ h := f.monotone h

/-- Evaluation of `restrictDownOrderHom`. -/
@[simp]
lemma restrictDownOrderHom_coe [Preorder P] [Preorder Q] (f : P →o Q) (a : P)
    (x : Set.Iic a) :
    ((restrictDownOrderHom f a x : Set.Iic (f a)) : Q) = f x.1 := by
  rfl

/-- Condition `(LF2)`: for every `a : P`, the restricted map `a↓ → f(a)↓` satisfies `(LM1)`. -/
def SatisfiesLF2 [Preorder P] [Preorder Q] (f : P →o Q) : Prop :=
  ∀ a : P, SatisfiesLM1 (restrictDownOrderHom f a)

/-- Characterization of `SatisfiesLF2`. -/
@[simp, grind =]
lemma satisfiesLF2_iff [Preorder P] [Preorder Q] {f : P →o Q} :
    SatisfiesLF2 f ↔ ∀ a : P, SatisfiesLM1 (restrictDownOrderHom f a) := by
  rfl

/-- **Theorem A (part 1)**: for any monotone map `f : P →o Q` between preorders, `(LF1)` is
equivalent to `(LF2)`. -/
theorem satisfiesLF1_iff_satisfiesLF2 [Preorder P] [Preorder Q] (f : P →o Q) :
    SatisfiesLF1 f ↔ SatisfiesLF2 f := by
  constructor
  · intro h1 a
    rw [satisfiesLM1_iff]
    intro c b hcb
    obtain ⟨x, hxa, hx⟩ := h1 (b := b.1) (c := c.1) hcb
    exact ⟨⟨x, hxa.trans b.2⟩, Subtype.ext hx⟩
  · intro h2 c b hcb
    have hc_le : c ≤ f b := hcb
    obtain ⟨⟨x, hxb⟩, hx⟩ :=
      (satisfiesLM1_iff.mp (h2 b)) (c := ⟨c, hc_le⟩) (b := ⟨b, le_rfl⟩) hc_le
    exact ⟨x, hxb, congrArg Subtype.val hx⟩

/-- For any left adjoint connection `R : Connection P Q` with left adjoint map `f`, `(LF1)` is
equivalent to `(LF2)` on the induced monotone map. -/
theorem IsLeftAdjointMap.satisfiesLF1_iff_satisfiesLF2 [PartialOrder P] [PartialOrder Q]
    {R : Connection P Q} {f : P → Q} (hf : IsLeftAdjointMap R.rel f) :
    SatisfiesLF1 f ↔ SatisfiesLF2 ⟨f, hf.monotone⟩ :=
  Papers.arxiv_2502_06010.satisfiesLF1_iff_satisfiesLF2 ⟨f, hf.monotone⟩

/-- **Theorem A (part 2)**: for any Galois connection `(f, g)` between meet-semilattices, `(LF1)`
is equivalent to `(LF0)`. -/
theorem satisfiesLF1_iff_satisfiesLF0 [SemilatticeInf P] [SemilatticeInf Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    SatisfiesLF1 f ↔ SatisfiesLF0 f g := by
  constructor
  · intro h1 c b
    have hle_left : f (g c ⊓ b) ≤ c ⊓ f b :=
      le_inf ((gc.monotone_l inf_le_left).trans (gc.l_u_le c)) (gc.monotone_l inf_le_right)
    obtain ⟨a, hab, ha⟩ := h1 (inf_le_right : c ⊓ f b ≤ f b)
    have hac : f a ≤ c := ha ▸ inf_le_left
    have hag : a ≤ g c := gc.le_u hac
    have hle_right : c ⊓ f b ≤ f (g c ⊓ b) := by
      rw [ha]
      exact gc.monotone_l (le_inf hag hab)
    exact le_antisymm hle_right hle_left
  · intro h0 c b hcb
    refine ⟨g c ⊓ b, inf_le_right, ?_⟩
    rw [← h0 c b]
    exact (inf_of_le_left hcb).symm

/-- **Theorem A (full TFAE)**: for any Galois connection `(f, g)` between meet-semilattices,
`(LF0)`, `(LF1)`, and `(LF2)` are all equivalent. -/
theorem satisfiesLF_tfae [SemilatticeInf P] [SemilatticeInf Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesLF0 f g, SatisfiesLF1 f, SatisfiesLF2 ⟨f, gc.monotone_l⟩].TFAE := by
  tfae_have 1 ↔ 2 := (satisfiesLF1_iff_satisfiesLF0 gc).symm
  tfae_have 2 ↔ 3 := satisfiesLF1_iff_satisfiesLF2 ⟨f, gc.monotone_l⟩
  tfae_finish

/-- Theorem A on a bundled `AdjointConnection` between meet-semilattices. -/
theorem AdjointConnection.satisfiesLF_tfae [SemilatticeInf P] [SemilatticeInf Q]
    (R : AdjointConnection P Q) :
    [SatisfiesLF0 R.leftAdj R.rightAdj, SatisfiesLF1 R.leftAdj,
      SatisfiesLF2 ⟨R.leftAdj, R.monotone_leftAdj⟩].TFAE :=
  Papers.arxiv_2502_06010.satisfiesLF_tfae R.galoisConnection

end LeftFrobenius

section RightFrobenius

variable {P : Type u} {Q : Type v}

/-- Condition `(RF1)`: whenever `g c ≤ b`, there exists `d ≥ c` such that `b = g d`. -/
def SatisfiesRF1 [LE P] [LE Q] (g : Q → P) : Prop :=
  ∀ ⦃b : P⦄ ⦃c : Q⦄, g c ≤ b → ∃ d : Q, c ≤ d ∧ b = g d

/-- Characterization of `SatisfiesRF1`. -/
@[simp, grind =]
lemma satisfiesRF1_iff [LE P] [LE Q] {g : Q → P} :
    SatisfiesRF1 g ↔ ∀ ⦃b : P⦄ ⦃c : Q⦄, g c ≤ b → ∃ d : Q, c ≤ d ∧ b = g d := by
  rfl

/-- Restriction of a monotone map `g : Q →o P` to principal upsets `Set.Ici c →o Set.Ici (g c)`.
-/
def restrictUpOrderHom [Preorder P] [Preorder Q] (g : Q →o P) (c : Q) :
    Set.Ici c →o Set.Ici (g c) where
  toFun y := ⟨g y.1, g.monotone y.2⟩
  monotone' _ _ h := g.monotone h

/-- Evaluation of `restrictUpOrderHom`. -/
@[simp]
lemma restrictUpOrderHom_coe [Preorder P] [Preorder Q] (g : Q →o P) (c : Q)
    (y : Set.Ici c) :
    ((restrictUpOrderHom g c y : Set.Ici (g c)) : P) = g y.1 := by
  rfl

/-- Condition `(RF2)`: for every `c : Q`, the restricted map `c↑ → g(c)↑` satisfies `(RM1)`. -/
def SatisfiesRF2 [Preorder P] [Preorder Q] (g : Q →o P) : Prop :=
  ∀ c : Q, SatisfiesRM1 (restrictUpOrderHom g c)

/-- Characterization of `SatisfiesRF2`. -/
@[simp, grind =]
lemma satisfiesRF2_iff [Preorder P] [Preorder Q] {g : Q →o P} :
    SatisfiesRF2 g ↔ ∀ c : Q, SatisfiesRM1 (restrictUpOrderHom g c) := by
  rfl

/-- **Dual Theorem A (part 1)**: for any monotone map `g : Q →o P` between preorders, `(RF1)` is
equivalent to `(RF2)`. -/
theorem satisfiesRF1_iff_satisfiesRF2 [Preorder P] [Preorder Q] (g : Q →o P) :
    SatisfiesRF1 g ↔ SatisfiesRF2 g := by
  constructor
  · intro h1 c
    rw [satisfiesRM1_iff]
    intro b y hcb
    obtain ⟨d, hcd, hd⟩ := h1 (c := y.1) (b := b.1) hcb
    exact ⟨⟨d, y.2.trans hcd⟩, Subtype.ext hd⟩
  · intro h2 b c hcb
    have hc_le : g c ≤ b := hcb
    obtain ⟨⟨d, hcd⟩, hd⟩ :=
      (satisfiesRM1_iff.mp (h2 c)) (b := ⟨b, hc_le⟩) (c := ⟨c, le_rfl⟩) hc_le
    exact ⟨d, hcd, congrArg Subtype.val hd⟩

/-- For any right adjoint connection `R : Connection P Q` with right adjoint map `g`, `(RF1)` is
equivalent to `(RF2)` on the induced monotone map. -/
theorem IsRightAdjointMap.satisfiesRF1_iff_satisfiesRF2 [PartialOrder P] [PartialOrder Q]
    {R : Connection P Q} {g : Q → P} (hg : IsRightAdjointMap R.rel g) :
    SatisfiesRF1 g ↔ SatisfiesRF2 ⟨g, hg.monotone⟩ :=
  Papers.arxiv_2502_06010.satisfiesRF1_iff_satisfiesRF2 ⟨g, hg.monotone⟩

/-- **Dual Theorem A (part 2)**: for any Galois connection `(f, g)` between join-semilattices,
`(RF1)` is equivalent to `(RF0)`. -/
theorem satisfiesRF1_iff_satisfiesRF0 [SemilatticeSup P] [SemilatticeSup Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    SatisfiesRF1 g ↔ SatisfiesRF0 f g := by
  constructor
  · intro h1 a c
    have hle_right : a ⊔ g c ≤ g (f a ⊔ c) :=
      sup_le ((gc.le_u_l a).trans (gc.monotone_u le_sup_left)) (gc.monotone_u le_sup_right)
    obtain ⟨d, hcd, hd⟩ := h1 (le_sup_right : g c ≤ a ⊔ g c)
    have hfd : c ≤ d := hcd
    have had : f a ≤ d := gc.l_le (hd ▸ le_sup_left)
    have hle_left : g (f a ⊔ c) ≤ a ⊔ g c := by
      rw [hd]
      exact gc.monotone_u (sup_le had hfd)
    exact le_antisymm hle_right hle_left
  · intro h0 b c hcb
    refine ⟨f b ⊔ c, le_sup_right, ?_⟩
    rw [← h0 b c]
    exact (sup_of_le_left hcb).symm

/-- **Dual Theorem A (full TFAE)**: for any Galois connection `(f, g)` between join-semilattices,
`(RF0)`, `(RF1)`, and `(RF2)` are all equivalent. -/
theorem satisfiesRF_tfae [SemilatticeSup P] [SemilatticeSup Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesRF0 f g, SatisfiesRF1 g, SatisfiesRF2 ⟨g, gc.monotone_u⟩].TFAE := by
  tfae_have 1 ↔ 2 := (satisfiesRF1_iff_satisfiesRF0 gc).symm
  tfae_have 2 ↔ 3 := satisfiesRF1_iff_satisfiesRF2 ⟨g, gc.monotone_u⟩
  tfae_finish

/-- Dual Theorem A on a bundled `AdjointConnection` between join-semilattices. -/
theorem AdjointConnection.satisfiesRF_tfae [SemilatticeSup P] [SemilatticeSup Q]
    (R : AdjointConnection P Q) :
    [SatisfiesRF0 R.leftAdj R.rightAdj, SatisfiesRF1 R.rightAdj,
      SatisfiesRF2 ⟨R.rightAdj, R.monotone_rightAdj⟩].TFAE :=
  Papers.arxiv_2502_06010.satisfiesRF_tfae R.galoisConnection

end RightFrobenius

end TheoremAAndDual

end Papers.arxiv_2502_06010
