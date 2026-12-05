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
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Fin.Basic
public import Papers.arxiv_2502_06010.Connections
public import Papers.arxiv_2502_06010.ModularConnections
public import Papers.arxiv_2502_06010.FrobeniusAndPrincipal

/-!
# Modular Lattice Equivalences, Erratum Counterexamples, and Joint Domain Witnesses

This module formalizes the modular-lattice equivalence theorems relating `(LM0)`/`(RM0)` to
`(LF0)`/`(RF0)` (Section 3, line 126; Section 4, line 242 of `arXiv:2502.06010`), proves finite
distributive counterexamples refuting the one-sided claim at line 242, and establishes nontrivial
joint domain witnesses on `Ideal ℤ` and `Bool × Bool`.

## Main declarations

- `satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq`,
  `satisfiesRF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq`,
  `satisfiesLM0Eq_iff_satisfiesLF0_of_satisfiesRM0Eq`,
  `satisfiesRM0Eq_iff_satisfiesRF0_of_satisfiesLM0Eq`,
  `isModularConnection_iff_satisfiesRF0_and_satisfiesLF0`: sharp modular lattice theorems and
  Grandis's equivalence between modular connections and simultaneous Frobenius reciprocity.
- `exBoolProdL`, `exBoolProdR`, `exBoolProdGC`, `exBoolProdGC_satisfiesLM0Eq`,
  `exBoolProdGC_not_satisfiesLF0`, `exists_isModularLattice_satisfiesLM0Eq_not_satisfiesLF0`,
  `exists_isModularLattice_satisfiesRM0Eq_not_satisfiesRF0`: concrete bounded distributive
  (hence modular) counterexamples refuting the one-sided equivalence claim at `paper.tex:242`.
- `idealZTwoSpan_nondegenerate`, `idealZTwoSpan_joint_witness`, `prodFstBoolGC`,
  `prodFstBool_joint_witness`: nontrivial joint domain witnesses on `Ideal ℤ` and `Bool × Bool`.

## Source correspondence

- `paper.tex`, Section 3 (line 126) & Section 4 (line 242):
  - Equivalence of `(RM0) ∧ (LM0)` with `(RF0) ∧ (LF0)` in modular lattices:
    `satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq`,
    `satisfiesRF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq`,
    `isModularConnection_iff_satisfiesRF0_and_satisfiesLF0`.
  - Sharpness refutation of the one-sided modular equivalence claim (`paper.tex:242`):
    `exists_isModularLattice_satisfiesLM0Eq_not_satisfiesLF0`,
    `exists_isModularLattice_satisfiesRM0Eq_not_satisfiesRF0`.

## Formalization Notes

- In `paper.tex:242`, the claim that for an adjoint connection between bounded lattices `P`
  modular implies `(LM0) ↔ (LF0)` (and dually `Q` modular implies `(RM0) ↔ (RF0)`) is false;
  counterexamples `exists_isModularLattice_satisfiesLM0Eq_not_satisfiesLF0` and
  `exists_isModularLattice_satisfiesRM0Eq_not_satisfiesRF0` refute both halves, while the sharp
  statements assuming both `(LM0)` and `(RM0)` hold in
  `satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq` and
  `satisfiesRF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq`.
-/

public section

namespace Papers.arxiv_2502_06010

open CategoryTheory OrderDual

universe u v

section ModularEquivalenceTheorems

variable {P : Type u} {Q : Type v}

/-- **Sharp Modularity Theorem (left)**: for a Galois connection `(f, g)` between bounded
lattices where `P` is modular and both `(LM0)` and `(RM0)` hold, Frobenius reciprocity `(LF0)`
holds. -/
theorem satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq
    [Lattice P] [BoundedOrder P] [IsModularLattice P]
    [Lattice Q] [BoundedOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g)
    (hLM : SatisfiesLM0Eq f g) (hRM : SatisfiesRM0Eq f g) :
    SatisfiesLF0 f g := by
  rw [satisfiesLM0Eq_iff] at hLM
  rw [satisfiesRM0Eq_iff] at hRM
  rw [satisfiesLF0_iff]
  intro c b
  have hle_right : f (g c ⊓ b) ≤ c ⊓ f b :=
    le_inf ((gc.monotone_l inf_le_left).trans (gc.l_u_le c)) (gc.monotone_l inf_le_right)
  have hfg_cb : f (g (c ⊓ f b)) = c ⊓ f b := by
    rw [hLM (c ⊓ f b)]
    exact inf_of_le_left (inf_le_right.trans (gc.monotone_l le_top))
  have hg_bot_le : g ⊥ ≤ g (c ⊓ f b) := gc.monotone_u bot_le
  have hg_le_gfb : g (c ⊓ f b) ≤ g (f b) := gc.monotone_u inf_le_right
  have hmod := sup_inf_assoc_of_le b hg_bot_le
  have hgf_eq : (g ⊥ ⊔ b) ⊓ g (c ⊓ f b) = g (c ⊓ f b) := by
    rw [sup_comm, ← hRM b]
    exact inf_of_le_right hg_le_gfb
  rw [hgf_eq] at hmod
  have hfg_bot : f (g ⊥) = ⊥ := le_antisymm (gc.l_u_le ⊥) bot_le
  have hcf_eq : c ⊓ f b = f (b ⊓ g (c ⊓ f b)) := by
    calc c ⊓ f b = f (g (c ⊓ f b)) := hfg_cb.symm
      _ = f (g ⊥ ⊔ (b ⊓ g (c ⊓ f b))) := congrArg f hmod
      _ = f (g ⊥) ⊔ f (b ⊓ g (c ⊓ f b)) := gc.l_sup
      _ = f (b ⊓ g (c ⊓ f b)) := by rw [hfg_bot, bot_sup_eq]
  have hmono : f (b ⊓ g (c ⊓ f b)) ≤ f (g c ⊓ b) := by
    rw [inf_comm b]
    exact gc.monotone_l (inf_le_inf_right b (gc.monotone_u inf_le_left))
  exact le_antisymm (hcf_eq ▸ hmono) hle_right

/-- **Sharp Modularity Theorem (right)**: for a Galois connection `(f, g)` between bounded
lattices where `Q` is modular and both `(LM0)` and `(RM0)` hold, dual Frobenius reciprocity
`(RF0)` holds. -/
theorem satisfiesRF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq
    [Lattice P] [BoundedOrder P]
    [Lattice Q] [BoundedOrder Q] [IsModularLattice Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g)
    (hLM : SatisfiesLM0Eq f g) (hRM : SatisfiesRM0Eq f g) :
    SatisfiesRF0 f g := by
  rw [satisfiesLM0Eq_iff] at hLM
  rw [satisfiesRM0Eq_iff] at hRM
  rw [satisfiesRF0_iff_dual]
  apply satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq gc.dual
  · rw [satisfiesLM0Eq_iff]
    intro x'
    have := congrArg OrderDual.toDual (hRM (OrderDual.ofDual x'))
    simpa [Function.comp_apply, OrderDual.toDual_ofDual, OrderDual.toDual_bot] using this
  · rw [satisfiesRM0Eq_iff]
    intro y'
    have := congrArg OrderDual.toDual (hLM (OrderDual.ofDual y'))
    simpa [Function.comp_apply, OrderDual.toDual_ofDual, OrderDual.toDual_top] using this

/-- When `P` is modular and `(RM0)` holds, `(LM0)` is equivalent to `(LF0)`. -/
theorem satisfiesLM0Eq_iff_satisfiesLF0_of_satisfiesRM0Eq
    [Lattice P] [BoundedOrder P] [IsModularLattice P]
    [Lattice Q] [BoundedOrder Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g)
    (hRM : SatisfiesRM0Eq f g) :
    SatisfiesLM0Eq f g ↔ SatisfiesLF0 f g :=
  ⟨fun hLM ↦ satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq gc hLM hRM,
    fun hLF ↦ hLF.toSatisfiesLM0Eq⟩

/-- When `Q` is modular and `(LM0)` holds, `(RM0)` is equivalent to `(RF0)`. -/
theorem satisfiesRM0Eq_iff_satisfiesRF0_of_satisfiesLM0Eq
    [Lattice P] [BoundedOrder P]
    [Lattice Q] [BoundedOrder Q] [IsModularLattice Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g)
    (hLM : SatisfiesLM0Eq f g) :
    SatisfiesRM0Eq f g ↔ SatisfiesRF0 f g :=
  ⟨fun hRM ↦ satisfiesRF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq gc hLM hRM,
    fun hRF ↦ hRF.toSatisfiesRM0Eq⟩

/-- **Grandis's Modularity Equivalence (`paper.tex:126, 242`)**: for an adjoint connection
`R : AdjointConnection P Q` between bounded modular lattices `P` and `Q`, `R` is modular
(`(RM0) ∧ (LM0)`) if and only if it satisfies both `(RF0)` and `(LF0)`. -/
theorem isModularConnection_iff_satisfiesRF0_and_satisfiesLF0
    [Lattice P] [BoundedOrder P] [IsModularLattice P]
    [Lattice Q] [BoundedOrder Q] [IsModularLattice Q]
    (R : AdjointConnection P Q) :
    IsModularConnection R ↔
      SatisfiesRF0 R.leftAdj R.rightAdj ∧ SatisfiesLF0 R.leftAdj R.rightAdj := by
  rw [isModularConnection_iff]
  constructor
  · rintro ⟨hRM, hLM⟩
    exact ⟨satisfiesRF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq R.galoisConnection hLM hRM,
      satisfiesLF0_of_satisfiesLM0Eq_of_satisfiesRM0Eq R.galoisConnection hLM hRM⟩
  · rintro ⟨hRF, hLF⟩
    exact ⟨hRF.toSatisfiesRM0Eq, hLF.toSatisfiesLM0Eq⟩

end ModularEquivalenceTheorems

section ErratumCounterexamples

/-- Left adjoint map `Bool × Bool → Fin 3` of the counterexample to `paper.tex:242`. -/
def exBoolProdL : Bool × Bool → Fin 3
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 2

/-- Right adjoint map `Fin 3 → Bool × Bool` of the counterexample to `paper.tex:242`. -/
def exBoolProdR : Fin 3 → Bool × Bool
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, true)

/-- `(exBoolProdL, exBoolProdR)` is a Galois connection between the bounded distributive (hence
modular) lattices `Bool × Bool` and `Fin 3`. -/
theorem exBoolProdGC : GaloisConnection exBoolProdL exBoolProdR := by
  intro x y
  revert x y
  decide

/-- The counterexample `(exBoolProdL, exBoolProdR)` satisfies `(LM0)`. -/
theorem exBoolProdGC_satisfiesLM0Eq : SatisfiesLM0Eq exBoolProdL exBoolProdR := by
  rw [satisfiesLM0Eq_iff]
  intro y
  revert y
  decide

/-- The counterexample `(exBoolProdL, exBoolProdR)` fails `(LF0)` at `c = 1`, `b = (true, false)`.
-/
theorem exBoolProdGC_not_satisfiesLF0 : ¬ SatisfiesLF0 exBoolProdL exBoolProdR := by
  rw [satisfiesLF0_iff]
  intro h
  have h1 := h 1 (true, false)
  revert h1
  decide

/-- Formal refutation of the first half of `paper.tex:242`: there exist bounded modular
(even distributive) lattices `P` and `Q` and an adjoint connection `R : AdjointConnection P Q`
satisfying `(LM0)` while failing `(LF0)`. -/
theorem exists_isModularLattice_satisfiesLM0Eq_not_satisfiesLF0 :
    ∃ (P Q : Type) (_ : Lattice P) (_ : BoundedOrder P) (_ : IsModularLattice P)
      (_ : Lattice Q) (_ : BoundedOrder Q) (_ : IsModularLattice Q)
      (R : AdjointConnection P Q),
      SatisfiesLM0Eq R.leftAdj R.rightAdj ∧ ¬ SatisfiesLF0 R.leftAdj R.rightAdj := by
  refine ⟨Bool × Bool, Fin 3, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    AdjointConnection.ofGaloisConnection exBoolProdGC, ?_, ?_⟩
  · simpa [AdjointConnection.ofGaloisConnection_leftAdj,
      AdjointConnection.ofGaloisConnection_rightAdj] using exBoolProdGC_satisfiesLM0Eq
  · simpa [AdjointConnection.ofGaloisConnection_leftAdj,
      AdjointConnection.ofGaloisConnection_rightAdj] using exBoolProdGC_not_satisfiesLF0

/-- Formal refutation of the second half of `paper.tex:242`: taking order duals gives bounded
modular (even distributive) lattices `P'` and `Q'` and an adjoint connection satisfying `(RM0)`
while failing `(RF0)`. -/
theorem exists_isModularLattice_satisfiesRM0Eq_not_satisfiesRF0 :
    ∃ (P Q : Type) (_ : Lattice P) (_ : BoundedOrder P) (_ : IsModularLattice P)
      (_ : Lattice Q) (_ : BoundedOrder Q) (_ : IsModularLattice Q)
      (R : AdjointConnection P Q),
      SatisfiesRM0Eq R.leftAdj R.rightAdj ∧ ¬ SatisfiesRF0 R.leftAdj R.rightAdj := by
  refine ⟨(Fin 3)ᵒᵈ, (Bool × Bool)ᵒᵈ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (AdjointConnection.ofGaloisConnection exBoolProdGC).op, ?_, ?_⟩
  · rw [satisfiesRM0Eq_iff]
    intro x'
    have hLM := satisfiesLM0Eq_iff.mp exBoolProdGC_satisfiesLM0Eq (OrderDual.ofDual x')
    have h := congrArg OrderDual.toDual hLM
    simpa [AdjointConnection.op_leftAdj, AdjointConnection.op_rightAdj,
      AdjointConnection.ofGaloisConnection_leftAdj,
      AdjointConnection.ofGaloisConnection_rightAdj, OrderDual.toDual_top] using h
  · intro hRF
    rw [satisfiesRF0_iff] at hRF
    apply exBoolProdGC_not_satisfiesLF0
    rw [satisfiesLF0_iff]
    intro c b
    have h0 := hRF (OrderDual.toDual c) (OrderDual.toDual b)
    have h := congrArg OrderDual.ofDual h0
    simpa [AdjointConnection.op_leftAdj, AdjointConnection.op_rightAdj,
      AdjointConnection.ofGaloisConnection_leftAdj,
      AdjointConnection.ofGaloisConnection_rightAdj] using h

end ErratumCounterexamples

section JointDomainWitnesses

/-- Non-degeneracy of the principal ideal `(2) : Ideal ℤ`. -/
theorem idealZTwoSpan_nondegenerate :
    Ideal.span {(2 : ℤ)} ≠ ⊥ ∧ Ideal.span {(2 : ℤ)} ≠ ⊤ := by
  constructor
  · intro h
    have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span rfl
    simp only [Ideal.mem_bot] at hmem
    norm_num at hmem
  · intro h
    have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at hmem
    norm_num at hmem

/-- **Nontrivial joint witness on `Ideal ℤ`**: for `e = Ideal.span {(2 : ℤ)}`, the adjoint
connection `(· * e, leftMulResiduation e)` satisfies `IsModularConnection`, `(LF0)`, `(RF0)`,
`(LM1)`, `(RM1)`, `(LF1)`, `(RF1)`, cartesian counit, and nullary monad simultaneously. -/
theorem idealZTwoSpan_joint_witness :
    let e : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let R := quantaleMulRightAdjointConnection e
    IsModularConnection R ∧
      SatisfiesLF0 R.leftAdj R.rightAdj ∧
      SatisfiesRF0 R.leftAdj R.rightAdj ∧
      SatisfiesLM1 R.leftAdj ∧
      SatisfiesRM1 R.rightAdj ∧
      SatisfiesLF1 R.leftAdj ∧
      SatisfiesRF1 R.rightAdj ∧
      IsCartesianNatTrans R.galoisConnection.adjunction.counit ∧
      (R.galoisConnection.adjunction.toMonad).IsNullary := by
  dsimp only
  set e : Ideal ℤ := Ideal.span {(2 : ℤ)}
  set R := quantaleMulRightAdjointConnection e
  have hLF : SatisfiesLF0 R.leftAdj R.rightAdj := by
    rw [quantaleMulRightAdjointConnection_leftAdj, quantaleMulRightAdjointConnection_rightAdj]
    exact idealMulSpanSingleton_satisfiesLF0 (2 : ℤ)
  have hRF : SatisfiesRF0 R.leftAdj R.rightAdj := by
    rw [quantaleMulRightAdjointConnection_leftAdj, quantaleMulRightAdjointConnection_rightAdj]
    exact idealMulSpanSingleton_satisfiesRF0 (2 : ℤ)
  have hLM0 : SatisfiesLM0Eq R.leftAdj R.rightAdj := hLF.toSatisfiesLM0Eq
  have hRM0 : SatisfiesRM0Eq R.leftAdj R.rightAdj := hRF.toSatisfiesRM0Eq
  have hLM1 : SatisfiesLM1 R.leftAdj :=
    ((R.satisfiesLM_tfae_of_orderTop).out 1 2).mp ((satisfiesLM0_iff_satisfiesLM0Eq _ _).mpr hLM0)
  have hRM1 : SatisfiesRM1 R.rightAdj :=
    ((R.satisfiesRM_tfae_of_orderBot).out 1 2).mp ((satisfiesRM0_iff_satisfiesRM0Eq _ _).mpr hRM0)
  have hLF1 : SatisfiesLF1 R.leftAdj := (satisfiesLF1_iff_satisfiesLF0 R.galoisConnection).mpr hLF
  have hRF1 : SatisfiesRF1 R.rightAdj := (satisfiesRF1_iff_satisfiesRF0 R.galoisConnection).mpr hRF
  have hCart : IsCartesianNatTrans R.galoisConnection.adjunction.counit :=
    (satisfiesLM0_iff_isCartesianNatTrans_counit R.galoisConnection).mp
      ((satisfiesLM0_iff_satisfiesLM0Eq _ _).mpr hLM0)
  have hNull : (R.galoisConnection.adjunction.toMonad).IsNullary :=
    (satisfiesRM0Eq_iff_isNullary_toMonad R.galoisConnection).mp hRM0
  exact ⟨isModularConnection_iff.mpr ⟨hRM0, hLM0⟩,
    hLF, hRF, hLM1, hRM1, hLF1, hRF1, hCart, hNull⟩

/-- Galois connection between `Bool × Bool` and `Bool` given by `(Prod.fst, fun b ↦ (b, true))`.
-/
theorem prodFstBoolGC :
    GaloisConnection (Prod.fst : Bool × Bool → Bool) (fun b ↦ (b, true)) := by
  intro x y
  revert x y
  decide

/-- **Finite non-trivial joint witness**: the first projection `Prod.fst : Bool × Bool → Bool`
with right adjoint `fun b ↦ (b, true)` is a modular connection satisfying `(LF0)` and `(RF0)`
with `g ⊥ ≠ ⊥`. -/
theorem prodFstBool_joint_witness :
    let R := AdjointConnection.ofGaloisConnection prodFstBoolGC
    R.rightAdj ⊥ ≠ ⊥ ∧
      IsModularConnection R ∧
      SatisfiesLF0 R.leftAdj R.rightAdj ∧
      SatisfiesRF0 R.leftAdj R.rightAdj := by
  dsimp only
  rw [AdjointConnection.ofGaloisConnection_leftAdj,
    AdjointConnection.ofGaloisConnection_rightAdj,
    isModularConnection_iff,
    AdjointConnection.ofGaloisConnection_leftAdj,
    AdjointConnection.ofGaloisConnection_rightAdj,
    satisfiesRM0Eq_iff, satisfiesLM0Eq_iff, satisfiesLF0_iff, satisfiesRF0_iff]
  refine ⟨by decide, ⟨fun x ↦ by revert x; decide, fun y ↦ by revert y; decide⟩,
    fun c b ↦ by revert c b; decide, fun a c ↦ by revert a c; decide⟩

end JointDomainWitnesses

end Papers.arxiv_2502_06010
