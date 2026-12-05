
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01708.AnnihilatorDual
public import Mathlib.Algebra.Ring.MinimalAxioms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Decidable Finite-Field Models for Section 7 Examples

Explicit decidable field models `ConcreteF4` ($\mathbb{F}_4$), `ConcreteF8` ($\mathbb{F}_8$), and
`ConcreteF9` ($\mathbb{F}_9$) equipped with Frobenius algebra automorphisms and prime-field bases,
together with reusable finite-Ore-extension and Gray-matrix coding helpers (`oreOfVec`,
`ore_eq_of_coeff`, `oreOfVec_mul_eq_X_pow_sub_C`, `skewDagger_oreOfVec_eq`, `mem_gray_row`) for
`Papers.«arxiv-2501.01708».Examples`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01708

open TauCeti TauCeti.OreExtension

/-! ### Decidable Finite-Field Models for $\mathbb{F}_4$, $\mathbb{F}_8$, and $\mathbb{F}_9$ -/

section ConcreteFiniteFields

/-- Explicit decidable model of `𝔽₄ = 𝔽₂[w]/(w² + w + 1)` as pairs `(a, b)` for `a + b w`. -/
@[ext] structure ConcreteF4 where
  /-- Constant coefficient in `ZMod 2`. -/
  a : ZMod 2
  /-- Coefficient of `w` in `ZMod 2`. -/
  b : ZMod 2
  deriving DecidableEq

/-- Explicit decidable model of `𝔽₈ = 𝔽₂[w]/(w³ + w + 1)` as triples `(a, b, c)`. -/
@[ext] structure ConcreteF8 where
  /-- Constant coefficient in `ZMod 2`. -/
  a : ZMod 2
  /-- Coefficient of `w` in `ZMod 2`. -/
  b : ZMod 2
  /-- Coefficient of `w²` in `ZMod 2`. -/
  c : ZMod 2
  deriving DecidableEq

/-- Explicit decidable model of `𝔽₉ = 𝔽₃[w]/(w² + 2w + 2)` (`w² = w + 1`) as pairs `(a, b)`. -/
@[ext] structure ConcreteF9 where
  /-- Constant coefficient in `ZMod 3`. -/
  a : ZMod 3
  /-- Coefficient of `w` in `ZMod 3`. -/
  b : ZMod 3
  deriving DecidableEq

/-- Primitive root `w` of `w² + w + 1 = 0` in `ConcreteF4`. -/
def ConcreteF4.w : ConcreteF4 := ⟨0, 1⟩
/-- Primitive root `w` of `w³ + w + 1 = 0` in `ConcreteF8`. -/
def ConcreteF8.w : ConcreteF8 := ⟨0, 1, 0⟩
/-- Primitive root `w` of `w² + 2w + 2 = 0` in `ConcreteF9`. -/
def ConcreteF9.w : ConcreteF9 := ⟨0, 1⟩

instance ConcreteF4.instFintype : Fintype ConcreteF4 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.a, x.b), fun _ ↦ rfl, fun _ ↦ rfl⟩
instance ConcreteF8.instFintype : Fintype ConcreteF8 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2)
    ⟨fun p ↦ ⟨p.1, p.2.1, p.2.2⟩, fun x ↦ (x.a, x.b, x.c), fun _ ↦ rfl, fun _ ↦ rfl⟩
instance ConcreteF9.instFintype : Fintype ConcreteF9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.a, x.b), fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace ConcreteFieldBuild

/-- Addition on `ConcreteF4`. -/
def f4Add (x y : ConcreteF4) : ConcreteF4 := ⟨x.a + y.a, x.b + y.b⟩
/-- Negation on `ConcreteF4`. -/
def f4Neg (x : ConcreteF4) : ConcreteF4 := ⟨-x.a, -x.b⟩
/-- Multiplication on `ConcreteF4` modulo `w² + w + 1 = 0`. -/
def f4Mul (x y : ConcreteF4) : ConcreteF4 :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
/-- Frobenius inverse `x ↦ x²` (`= x⁻¹` for `x ≠ 0`) on `ConcreteF4`. -/
def f4Inv (x : ConcreteF4) : ConcreteF4 := f4Mul x x

/-- Addition on `ConcreteF8`. -/
def f8Add (x y : ConcreteF8) : ConcreteF8 := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
/-- Negation on `ConcreteF8`. -/
def f8Neg (x : ConcreteF8) : ConcreteF8 := ⟨-x.a, -x.b, -x.c⟩
/-- Multiplication on `ConcreteF8` modulo `w³ + w + 1 = 0`. -/
def f8Mul (x y : ConcreteF8) : ConcreteF8 :=
  ⟨x.a * y.a + x.b * y.c + x.c * y.b,
   x.a * y.b + x.b * y.a + x.b * y.c + x.c * y.b + x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c⟩
/-- Frobenius inverse `x ↦ x⁶` (`= x⁻¹` for `x ≠ 0`) on `ConcreteF8`. -/
def f8Inv (x : ConcreteF8) : ConcreteF8 :=
  let s := f8Mul x x
  f8Mul s (f8Mul s s)

/-- Addition on `ConcreteF9`. -/
def f9Add (x y : ConcreteF9) : ConcreteF9 := ⟨x.a + y.a, x.b + y.b⟩
/-- Negation on `ConcreteF9`. -/
def f9Neg (x : ConcreteF9) : ConcreteF9 := ⟨-x.a, -x.b⟩
/-- Multiplication on `ConcreteF9` modulo `w² + 2w + 2 = 0`. -/
def f9Mul (x y : ConcreteF9) : ConcreteF9 :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
/-- Inverse `x ↦ x⁷` (`= x⁻¹` for `x ≠ 0`) on `ConcreteF9`. -/
def f9Inv (x : ConcreteF9) : ConcreteF9 :=
  let s := f9Mul x x
  f9Mul (f9Mul x s) (f9Mul s s)

theorem f8_mul_assoc : ∀ x y z : ConcreteF8,
    f8Mul (f8Mul x y) z = f8Mul x (f8Mul y z) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
  refine ConcreteF8.ext ?_ ?_ ?_ <;> (dsimp only [f8Mul]; ring)

theorem f8_left_distrib : ∀ x y z : ConcreteF8,
    f8Mul x (f8Add y z) = f8Add (f8Mul x y) (f8Mul x z) := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by
  refine ConcreteF8.ext ?_ ?_ ?_ <;> (dsimp only [f8Mul, f8Add]; ring)

theorem f9_mul_assoc : ∀ x y z : ConcreteF9,
    f9Mul (f9Mul x y) z = f9Mul x (f9Mul y z) := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by
  refine ConcreteF9.ext ?_ ?_ <;> (dsimp only [f9Mul]; ring)

theorem f9_left_distrib : ∀ x y z : ConcreteF9,
    f9Mul x (f9Add y z) = f9Add (f9Mul x y) (f9Mul x z) := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by
  refine ConcreteF9.ext ?_ ?_ <;> (dsimp only [f9Mul, f9Add]; ring)

end ConcreteFieldBuild

@[instance_reducible]
instance ConcreteF4.instField : Field ConcreteF4 :=
  let _z : Zero ConcreteF4 := ⟨⟨0, 0⟩⟩
  let _o : One ConcreteF4 := ⟨⟨1, 0⟩⟩
  let _a : Add ConcreteF4 := ⟨ConcreteFieldBuild.f4Add⟩
  let _n : Neg ConcreteF4 := ⟨ConcreteFieldBuild.f4Neg⟩
  let _m : Mul ConcreteF4 := ⟨ConcreteFieldBuild.f4Mul⟩
  let cr : CommRing ConcreteF4 :=
    @CommRing.ofMinimalAxioms ConcreteF4 _a _m _n _z _o
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  { cr with
    inv := ConcreteFieldBuild.f4Inv
    div x y := ConcreteFieldBuild.f4Mul x (ConcreteFieldBuild.f4Inv y)
    exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
    mul_inv_cancel := by decide
    inv_zero := by decide
    div_eq_mul_inv := fun _ _ ↦ rfl
    nnqsmul := _
    qsmul := _ }

/-- Canonical ring homomorphism `ZMod 2 →+* ConcreteF4`. -/
def ConcreteF4.zmodHom : ZMod 2 →+* ConcreteF4 where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

instance ConcreteF4.instAlgebraZMod2 : Algebra (ZMod 2) ConcreteF4 :=
  RingHom.toAlgebra ConcreteF4.zmodHom

theorem ConcreteF4.card : Nat.card ConcreteF4 = 4 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr
    ⟨fun x : ConcreteF4 ↦ (x.a, x.b), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
  decide

theorem ConcreteF4.w_eq : ConcreteF4.w ^ 2 + ConcreteF4.w + 1 = 0 := by decide

/-- Frobenius `ZMod 2`-algebra automorphism `σ₂(x) = x²` on `ConcreteF4`. -/
def ConcreteF4.frob : ConcreteF4 ≃ₐ[ZMod 2] ConcreteF4 where
  toFun x := x * x
  invFun x := x * x
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide
  commutes' := by decide

@[simp]
lemma ConcreteF4.frob_apply (x : ConcreteF4) : ConcreteF4.frob x = x * x := rfl

@[instance_reducible]
instance ConcreteF8.instField : Field ConcreteF8 :=
  let _z : Zero ConcreteF8 := ⟨⟨0, 0, 0⟩⟩
  let _o : One ConcreteF8 := ⟨⟨1, 0, 0⟩⟩
  let _a : Add ConcreteF8 := ⟨ConcreteFieldBuild.f8Add⟩
  let _n : Neg ConcreteF8 := ⟨ConcreteFieldBuild.f8Neg⟩
  let _m : Mul ConcreteF8 := ⟨ConcreteFieldBuild.f8Mul⟩
  let cr : CommRing ConcreteF8 :=
    @CommRing.ofMinimalAxioms ConcreteF8 _a _m _n _z _o
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨_, _, _⟩ ↦
        ConcreteF8.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _))
      (fun ⟨_, _, _⟩ ↦ ConcreteF8.ext (zero_add _) (zero_add _) (zero_add _))
      (fun ⟨_, _, _⟩ ↦ ConcreteF8.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _))
      ConcreteFieldBuild.f8_mul_assoc (by decide) (by decide) ConcreteFieldBuild.f8_left_distrib
  { cr with
    inv := ConcreteFieldBuild.f8Inv
    div x y := ConcreteFieldBuild.f8Mul x (ConcreteFieldBuild.f8Inv y)
    exists_pair_ne := ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, by decide⟩
    mul_inv_cancel := by decide
    inv_zero := by decide
    div_eq_mul_inv := fun _ _ ↦ rfl
    nnqsmul := _
    qsmul := _ }

/-- Canonical ring homomorphism `ZMod 2 →+* ConcreteF8`. -/
def ConcreteF8.zmodHom : ZMod 2 →+* ConcreteF8 where
  toFun r := ⟨r, 0, 0⟩
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

instance ConcreteF8.instAlgebraZMod2 : Algebra (ZMod 2) ConcreteF8 :=
  RingHom.toAlgebra ConcreteF8.zmodHom

theorem ConcreteF8.fintype_card : Fintype.card ConcreteF8 = 8 := by
  rw [Fintype.card_congr
    ⟨fun x : ConcreteF8 ↦ (x.a, x.b, x.c), fun p ↦ ⟨p.1, p.2.1, p.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩]
  decide

theorem ConcreteF8.card : Nat.card ConcreteF8 = 8 :=
  Nat.card_eq_fintype_card.trans ConcreteF8.fintype_card

theorem ConcreteF8.w_eq : ConcreteF8.w ^ 3 + ConcreteF8.w + 1 = 0 := by decide

/-- Frobenius `ZMod 2`-algebra automorphism `σ₂(x) = x²` on `ConcreteF8`. -/
def ConcreteF8.frob : ConcreteF8 ≃ₐ[ZMod 2] ConcreteF8 where
  toFun x := x * x
  invFun x := (x * x) * (x * x)
  left_inv := by decide
  right_inv := by decide
  map_mul' _ _ := by ring
  map_add' := by decide
  commutes' := by decide

@[simp]
lemma ConcreteF8.frob_apply (x : ConcreteF8) : ConcreteF8.frob x = x * x := rfl

/-- Squared Frobenius `ZMod 2`-algebra automorphism `σ₂²(x) = x⁴` on `ConcreteF8`. -/
def ConcreteF8.frobSq : ConcreteF8 ≃ₐ[ZMod 2] ConcreteF8 where
  toFun x := (x * x) * (x * x)
  invFun x := x * x
  left_inv := by decide
  right_inv := by decide
  map_mul' _ _ := by ring
  map_add' := by decide
  commutes' := by decide

@[simp]
lemma ConcreteF8.frobSq_apply (x : ConcreteF8) :
    ConcreteF8.frobSq x = (x * x) * (x * x) := rfl

/-- Canonical `ZMod 2`-basis `(1, w, w²)` of `ConcreteF8`. -/
noncomputable def ConcreteF8.basis : Module.Basis (Fin 3) (ZMod 2) ConcreteF8 :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.a, x.b, x.c]
      invFun := fun v ↦ ⟨v 0, v 1, v 2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun r x ↦ funext fun i ↦ by
        rw [Algebra.smul_def]
        exact (by decide : ∀ (r : ZMod 2) (x : ConcreteF8) (i : Fin 3),
          (![(ConcreteF8.zmodHom r * x).a, (ConcreteF8.zmodHom r * x).b,
            (ConcreteF8.zmodHom r * x).c] : Fin 3 → ZMod 2) i = r * ![x.a, x.b, x.c] i) r x i }

@[instance_reducible]
instance ConcreteF9.instField : Field ConcreteF9 :=
  let _z : Zero ConcreteF9 := ⟨⟨0, 0⟩⟩
  let _o : One ConcreteF9 := ⟨⟨1, 0⟩⟩
  let _a : Add ConcreteF9 := ⟨ConcreteFieldBuild.f9Add⟩
  let _n : Neg ConcreteF9 := ⟨ConcreteFieldBuild.f9Neg⟩
  let _m : Mul ConcreteF9 := ⟨ConcreteFieldBuild.f9Mul⟩
  let cr : CommRing ConcreteF9 :=
    @CommRing.ofMinimalAxioms ConcreteF9 _a _m _n _z _o
      (fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ ConcreteF9.ext (add_assoc _ _ _) (add_assoc _ _ _))
      (by decide) (by decide)
      ConcreteFieldBuild.f9_mul_assoc (by decide) (by decide) ConcreteFieldBuild.f9_left_distrib
  { cr with
    inv := ConcreteFieldBuild.f9Inv
    div x y := ConcreteFieldBuild.f9Mul x (ConcreteFieldBuild.f9Inv y)
    exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
    mul_inv_cancel := by decide
    inv_zero := by decide
    div_eq_mul_inv := fun _ _ ↦ rfl
    nnqsmul := _
    qsmul := _ }

/-- Canonical ring homomorphism `ZMod 3 →+* ConcreteF9`. -/
def ConcreteF9.zmodHom : ZMod 3 →+* ConcreteF9 where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

instance ConcreteF9.instAlgebraZMod3 : Algebra (ZMod 3) ConcreteF9 :=
  RingHom.toAlgebra ConcreteF9.zmodHom

theorem ConcreteF9.fintype_card : Fintype.card ConcreteF9 = 9 := by
  rw [Fintype.card_congr
    ⟨fun x : ConcreteF9 ↦ (x.a, x.b), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
  decide

theorem ConcreteF9.card : Nat.card ConcreteF9 = 9 :=
  Nat.card_eq_fintype_card.trans ConcreteF9.fintype_card

theorem ConcreteF9.w_eq : ConcreteF9.w ^ 2 + 2 * ConcreteF9.w + 2 = 0 := by decide

/-- Frobenius `ZMod 3`-algebra automorphism `σ₃(x) = x³` on `ConcreteF9`. -/
def ConcreteF9.frob : ConcreteF9 ≃ₐ[ZMod 3] ConcreteF9 where
  toFun x := x * (x * x)
  invFun x := x * (x * x)
  left_inv := by decide
  right_inv := by decide
  map_mul' _ _ := by ring
  map_add' := by decide
  commutes' := by decide

@[simp]
lemma ConcreteF9.frob_apply (x : ConcreteF9) : ConcreteF9.frob x = x * (x * x) := rfl

/-- Canonical `ZMod 3`-basis `(1, w)` of `ConcreteF9`. -/
noncomputable def ConcreteF9.basis : Module.Basis (Fin 2) (ZMod 3) ConcreteF9 :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.a, x.b]
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun r x ↦ funext fun i ↦ by
        rw [Algebra.smul_def]
        exact (by decide : ∀ (r : ZMod 3) (x : ConcreteF9) (i : Fin 2),
          (![(ConcreteF9.zmodHom r * x).a, (ConcreteF9.zmodHom r * x).b] : Fin 2 → ZMod 3) i =
            r * ![x.a, x.b] i) r x i }

end ConcreteFiniteFields

/-! ### Reusable Helpers -/

section ConcreteHelpers

lemma skewConstacyclicCodeOfGen_C_mul {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    {θ : F →ₐ[k] F} {δ : SigmaDerivation θ} {n : ℕ} [NeZero n] {α c : F} (hc : c ≠ 0)
    (g : OreExtension θ δ) :
    skewConstacyclicCodeOfGen θ δ (n := n) α (OreExtension.C c * g) =
      skewConstacyclicCodeOfGen θ δ (n := n) α g := by
  ext x; refine ⟨fun ⟨q, hq⟩ ↦ ⟨q * OreExtension.C c, by rw [hq, mul_assoc]⟩, fun ⟨q, hq⟩ ↦
    ⟨q * OreExtension.C c⁻¹, by
      rw [hq, mul_assoc, ← mul_assoc (OreExtension.C c⁻¹), ← C_mul, inv_mul_cancel₀ hc, C_one,
        one_mul]⟩⟩

lemma code_eq_generatedBy_of_le_finrank {F : Type*} [Field F] {k n : ℕ}
    (code : LinearCode F (Fin n)) (G : Matrix (Fin k) (Fin n) F)
    (hrows : ∀ i : Fin k, G.row i ∈ code) (hdim : Module.finrank F code = k)
    (hli : LinearIndependent F G.row) : code = G.generatedBy := by
  have hle : G.generatedBy ≤ code := by
    rw [Matrix.generatedBy_eq_span_rows, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hrows i
  have hfin : Module.finrank F G.generatedBy = k := by
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hdim.symm)).symm

lemma linearIndependent_row_of_mul_eq_one {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (R : Matrix (Fin n) (Fin k) F) (hGR : G * R = 1) :
    LinearIndependent F G.row := by
  rw [← Matrix.vecMul_injective_iff]; intro a b hab
  simpa [Matrix.vecMul_vecMul, hGR] using congrArg (fun u ↦ Matrix.vecMul u R) hab

lemma dual_le_self_of_selfOrthogonal {F : Type*} [Field F] {k n : ℕ}
    {code : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F} (hcode : code = G.generatedBy)
    (hdim : Module.finrank F code = k) (hkn : 2 * k = n) (horth : G * G.transpose = 0) :
    code.euclideanDual ≤ code := by
  have hle : code ≤ code.euclideanDual := by
    rw [hcode]; intro x hx; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    rw [Submodule.mem_euclideanDual]; intro y hy
    obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    calc (Matrix.vecMul b G) ⬝ᵥ (Matrix.vecMul a G)
        = b ⬝ᵥ (Matrix.mulVec (G * G.transpose) a) := by
          rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      _ = 0 := by rw [horth, Matrix.zero_mulVec, dotProduct_zero]
  have hsum := Submodule.finrank_add_finrank_euclideanDual code
  rw [hdim, Fintype.card_fin] at hsum; exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).ge

lemma hammingMinDist_eq_of_bounds {F : Type*} [Field F] [DecidableEq F] {n d : ℕ}
    {code : LinearCode F (Fin n)} (hw : ∃ x ∈ code, x ≠ 0 ∧ hammingNorm x = d)
    (hlb : ∀ x ∈ code, x ≠ 0 → d ≤ hammingNorm x) :
    (code : Set (Fin n → F)).hammingMinDist = d := by
  obtain ⟨x₀, hx₀C, hx₀ne, hx₀wt⟩ := hw
  have hCne : code ≠ ⊥ := fun h ↦ hx₀ne (by simpa [h] using hx₀C)
  have hle := hx₀wt ▸ Set.hammingMinDist_le_hammingNorm code.zero_mem hx₀C hx₀ne
  have hge := (Set.le_hammingMinDist_iff_hammingNorm
    (E := code.toAddSubgroup) (fun h ↦ hCne (Submodule.toAddSubgroup_injective h))).mpr hlb
  simp only [Submodule.coe_toAddSubgroup] at hge; omega

/-- Build a polynomial in `OreExtension θ δ` directly from a `Fin d`-vector of coefficients. -/
noncomputable def oreOfVec {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {d : ℕ} (v : Fin d → R) : OreExtension θ δ :=
  ∑ i : Fin d, monomial (i : ℕ) (v i)

@[simp]
lemma oreOfVec_singleton {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} (a : R) :
    oreOfVec (θ := θ) (δ := δ) ![a] = OreExtension.C a := by
  simp [oreOfVec, ← C_mul_X_pow_eq_monomial]

@[simp]
lemma coeff_oreOfVec {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {d : ℕ} (v : Fin d → R) (m : ℕ) :
    coeff (oreOfVec (θ := θ) (δ := δ) v) m = if h : m < d then v ⟨m, h⟩ else 0 := by
  rw [oreOfVec, finsetSum_coeff]; by_cases hm : m < d
  · simp only [hm, ↓reduceDIte]
    exact (Finset.sum_eq_single ⟨m, hm⟩
      (fun b _ hb ↦ by simp [show (b : ℕ) ≠ m from fun h ↦ hb (Fin.ext h)])
      fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp)
  · simp only [hm, ↓reduceDIte]
    exact Finset.sum_eq_zero fun b _ ↦ by simp [show (b : ℕ) ≠ m from fun h ↦ hm (h ▸ b.isLt)]

lemma natDegree_oreOfVec_eq {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {d : ℕ} (v : Fin (d + 1) → R)
    (hv : v (Fin.last d) ≠ 0) : (oreOfVec (θ := θ) (δ := δ) v).natDegree = d :=
  le_antisymm
    (natDegree_le_iff.mpr fun m hm ↦ by rw [coeff_oreOfVec]; simp [show ¬ m < d + 1 by omega])
    (le_natDegree_of_ne_zero (by rw [coeff_oreOfVec]; simpa [Fin.last] using hv))

lemma ore_eq_of_coeff {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {p q : OreExtension θ δ} (B : ℕ)
    (hlow : ∀ m : Fin B, coeff p m.1 = coeff q m.1)
    (hp : ∀ m : ℕ, B ≤ m → coeff p m = 0) (hq : ∀ m : ℕ, B ≤ m → coeff q m = 0) : p = q :=
  OreExtension.ext fun m ↦ if hm : m < B then hlow ⟨m, hm⟩
    else (hp m (by omega)).trans (hq m (by omega)).symm

lemma wordToOre_eq_ore_of_coeff {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {δ : SigmaDerivation θ} {n : ℕ} (w : Fin n → R) (p : OreExtension θ δ)
    (hlow : ∀ m : Fin n, w m = coeff p m.1) (hp : ∀ m : ℕ, n ≤ m → coeff p m = 0) :
    wordToOre (θ := θ) (δ := δ) w = p :=
  ore_eq_of_coeff n (fun m ↦ by simpa [coeff_wordToOre] using hlow m)
    (fun m hm ↦ by simp [coeff_wordToOre, show ¬ m < n by omega]) hp

lemma coeff_oreOfVec_mul_zero {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {du dv : ℕ} (u : Fin du → R) (v : Fin dv → R) (m : ℕ) :
    coeff (oreOfVec (θ := θ) (δ := 0) u * oreOfVec v) m =
      ∑ a : Fin du, if h : (a : ℕ) ≤ m ∧ m - a.1 < dv then
        u a * (θ : R → R)^[a.1] (v ⟨m - a.1, h.2⟩) else 0 := by
  rw [coeff_mul_zero_derivation, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff (oreOfVec (θ := θ) (δ := 0) u) i *
      (θ : R → R)^[i] (coeff (oreOfVec (θ := θ) (δ := 0) v) j))]
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ i < du ∧ m - i < dv) fun i _ hne ↦ by
    by_contra hnot; rcases not_and_or.mp hnot with h1 | h2 <;>
      simp [coeff_oreOfVec, *, iterate_map_zero] at hne]
  symm
  rw [← Finset.sum_filter_of_ne
    (f := fun a : Fin du ↦ if h : (a : ℕ) ≤ m ∧ m - a.1 < dv then
      u a * (θ : R → R)^[a.1] (v ⟨m - a.1, h.2⟩) else 0)
    (p := fun a : Fin du ↦ (a : ℕ) ≤ m ∧ m - a.1 < dv)
    (fun a _ hne ↦ by by_contra hnot; simp [hnot] at hne)]
  refine Finset.sum_bij (fun a _ ↦ a.1)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a.isLt, ha.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨⟨i, hi.2.1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hi.1, hi.2.2⟩, rfl⟩)
    (fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; simp [ha.1, ha.2])

/-- Check `oreOfVec u * oreOfVec v = X^n - C α` in `OreExtension θ 0` over `Fin (n + 1)`. -/
lemma oreOfVec_mul_eq_X_pow_sub_C {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {du dv n : ℕ} (hle : du + dv ≤ n + 2) (u : Fin du → R) (v : Fin dv → R)
    (α : R)
    (hcheck : ∀ m : Fin (n + 1),
      (∑ a : Fin du, if h : (a : ℕ) ≤ m.1 ∧ m.1 - a.1 < dv then
          u a * (θ : R → R)^[a.1] (v ⟨m.1 - a.1, h.2⟩) else 0) =
        (if n = m.1 then 1 else 0) - (if m.1 = 0 then α else 0)) :
    oreOfVec (θ := θ) (δ := 0) u * oreOfVec v = X ^ n - OreExtension.C α :=
  ore_eq_of_coeff (n + 1)
    (fun m ↦ by rw [coeff_oreOfVec_mul_zero, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
                exact hcheck m)
    (fun m hm ↦ by
      rw [coeff_oreOfVec_mul_zero]; exact Finset.sum_eq_zero fun a _ ↦ by
        simp [show ¬ ((a : ℕ) ≤ m ∧ m - a.1 < dv) by have := a.isLt; omega])
    (fun m hm ↦ by
      rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
      simp [show n ≠ m by omega, show m ≠ 0 by omega])

lemma oreOfVec_mul_eq_oreOfVec {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {du dv dw : ℕ} (hle : du + dv ≤ dw + 1) (u : Fin du → R) (v : Fin dv → R)
    (w : Fin dw → R)
    (hcheck : ∀ m : Fin dw,
      (∑ a : Fin du, if h : (a : ℕ) ≤ m.1 ∧ m.1 - a.1 < dv then
          u a * (θ : R → R)^[a.1] (v ⟨m.1 - a.1, h.2⟩) else 0) = w m) :
    oreOfVec (θ := θ) (δ := 0) u * oreOfVec v = oreOfVec w :=
  ore_eq_of_coeff dw
    (fun m ↦ by rw [coeff_oreOfVec_mul_zero, coeff_oreOfVec]
                simp only [m.isLt, ↓reduceDIte]; exact hcheck m)
    (fun m hm ↦ by
      rw [coeff_oreOfVec_mul_zero]; exact Finset.sum_eq_zero fun a _ ↦ by
        simp [show ¬ ((a : ℕ) ≤ m ∧ m - a.1 < dv) by have := a.isLt; omega])
    (fun m hm ↦ by rw [coeff_oreOfVec]; simp [show ¬ m < dw by omega])

lemma skewDagger_oreOfVec_eq {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {d : ℕ} (u : Fin (d + 1) → R) (hu : u (Fin.last d) ≠ 0) (w : Fin (d + 1) → R)
    (hw : ∀ m : Fin (d + 1), (θ : R → R)^[m.1] (u ⟨d - m.1, by omega⟩) = w m) :
    skewDagger θ (oreOfVec u) = oreOfVec w := by
  have hdeg := natDegree_oreOfVec_eq (θ := θ) (δ := 0) u hu
  refine ore_eq_of_coeff (d + 1) (fun m ↦ ?_)
    (fun m hm ↦ by rw [coeff_skewDagger, hdeg]; simp [show ¬ m ≤ d by omega])
    (fun m hm ↦ by rw [coeff_oreOfVec]; simp [show ¬ m < d + 1 by omega])
  rw [coeff_skewDagger, hdeg, coeff_oreOfVec, coeff_oreOfVec]
  have h1 : m.1 ≤ d := by omega
  have h2 : d - m.1 < d + 1 := by omega
  simp only [h1, h2, m.isLt, ↓reduceIte, ↓reduceDIte]; exact hw m

lemma coeff_X_pow_mul_oreOfVec {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {θ : R →ₐ[k] R} {d : ℕ} (v : Fin d → R) (j m : ℕ) :
    coeff ((X (σ := θ) (δ := 0) ^ j) * oreOfVec v) m =
      if h : j ≤ m ∧ m - j < d then (θ : R → R)^[j] (v ⟨m - j, h.2⟩) else 0 := by
  rw [coeff_mul_zero_derivation]
  by_cases hjm : j ≤ m
  · rw [Finset.sum_eq_single (j, m - j)]
    · simp only [X_pow_eq_monomial, coeff_monomial, ↓reduceIte, one_mul, coeff_oreOfVec]
      by_cases hlt : m - j < d <;> simp [hjm, hlt, iterate_map_zero]
    · rintro ⟨a, b⟩ hab hne; rw [Finset.mem_antidiagonal] at hab
      simp [X_pow_eq_monomial, show j ≠ a from fun h ↦ hne (Prod.ext h.symm (by omega))]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hjm)) h
  · have hcond : ¬ (j ≤ m ∧ m - j < d) := fun h ↦ hjm h.1
    simp only [hcond, ↓reduceDIte]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
    simp [X_pow_eq_monomial, show j ≠ ab.1 by omega]

lemma mem_code_of_X_pow_mul_oreOfVec {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Nontrivial R] {θ : R →ₐ[k] R} {d n : ℕ} [NeZero n] {α : R} (v : Fin d → R)
    {j : ℕ} (hj : j + d ≤ n) :
    (fun m : Fin n ↦ coeff ((X (σ := θ) (δ := 0) ^ j) * oreOfVec v) (m : ℕ)) ∈
      skewConstacyclicCodeOfGen θ 0 (n := n) α (oreOfVec v) :=
  ⟨X ^ j, by
    rw [wordToOreQuot_apply]; congr 1; ext m; rw [coeff_wordToOre]; split_ifs with hm
    · rfl
    · rw [coeff_X_pow_mul_oreOfVec]; simp [show ¬ (j ≤ m ∧ m - j < d) by omega]⟩

lemma finrank_skewConstacyclic_of_vec {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    {θ : F →ₐ[k] F} {d n : ℕ} [NeZero n] {α : F} (v : Fin (d + 1) → F) (hv : v (Fin.last d) ≠ 0)
    (hdvd : OreExtension.RightDvd (oreOfVec (θ := θ) (δ := 0) v) (X ^ n - OreExtension.C α)) :
    Module.finrank F (skewConstacyclicCodeOfGen θ 0 (n := n) α (oreOfVec v)) = n - d := by
  let gm : OreExtension θ 0 := OreExtension.C (v (Fin.last d))⁻¹ * oreOfVec v
  have hgm_coeff : ∀ m : ℕ, coeff gm m =
      (v (Fin.last d))⁻¹ * coeff (oreOfVec (θ := θ) (δ := 0) v) m :=
    fun m ↦ by dsimp only [gm]; rw [← smul_eq_C_mul, coeff_smul, smul_eq_mul]
  have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
  have hgm_deg : gm.natDegree = d := le_antisymm
    (natDegree_le_iff.mpr fun m hm ↦ by
      rw [hgm_coeff, coeff_oreOfVec]; simp [show ¬ m < d + 1 by omega])
    (le_natDegree_of_ne_zero (by
      rw [hgm_coeff, coeff_oreOfVec]
      simp only [Nat.lt_succ_self, ↓reduceDIte, hlast]; exact mul_ne_zero (inv_ne_zero hv) hv))
  have hgm_mon : gm.Monic := by
    rw [monic_iff, leadingCoeff_def, hgm_deg, hgm_coeff, coeff_oreOfVec]
    simp only [Nat.lt_succ_self, ↓reduceDIte, hlast]; exact inv_mul_cancel₀ hv
  have hgm_dvd : OreExtension.RightDvd gm (X ^ n - OreExtension.C α) := by
    obtain ⟨q, hq⟩ := hdvd; refine ⟨q * OreExtension.C (v (Fin.last d)), ?_⟩
    rw [hq, mul_assoc, ← mul_assoc (OreExtension.C (v (Fin.last d))), ← C_mul,
      mul_inv_cancel₀ hv, C_one, one_mul]
  have hcode : skewConstacyclicCodeOfGen θ 0 (n := n) α (oreOfVec v) =
      skewConstacyclicCodeOfGen θ 0 (n := n) α gm := by
    have : oreOfVec (θ := θ) (δ := 0) v = OreExtension.C (v (Fin.last d)) * gm := by
      simp only [gm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hv, C_one, one_mul]
    conv_lhs => rw [this]; exact skewConstacyclicCodeOfGen_C_mul hv gm
  rw [hcode, finrank_skewConstacyclicCodeOfGen hgm_mon hgm_dvd, hgm_deg]

lemma mem_gray_of_component {F : Type*} [Field F] {n : ℕ}
    {C : LinearCode (Fin 2 → F) (Fin n)} {M : (Matrix (Fin 2) (Fin 2) F)ˣ} {idx : Fin 2}
    {w : Fin n → F} (hw : w ∈ prodComponentCode C idx) {r : Fin (n * 2) → F}
    (hr : ∀ k : Fin (n * 2),
      w (finProdFinEquiv.symm k).1 * M.1 idx (finProdFinEquiv.symm k).2 = r k) :
    r ∈ (C.restrictScalars F).map (matrixGrayFinEquiv n 2 (fun _ ↦ M)).toLinearMap := by
  refine ⟨codewordIncl F n 2 idx w, codewordIncl_mem_of_mem_prodComponentCode hw, funext fun k ↦ ?_⟩
  let p := finProdFinEquiv.symm k; have hk := hr k
  change matrixGrayEquiv n 2 (fun _ ↦ M) (codewordIncl F n 2 idx w) p = r k
  rw [matrixGrayEquiv_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases idx
  · change codewordProj F n 2 0 (codewordIncl F n 2 0 w) p.1 * M.1 0 p.2 +
      codewordProj F n 2 1 (codewordIncl F n 2 0 w) p.1 * M.1 1 p.2 = r k
    rw [codewordProj_codewordIncl_same, codewordProj_codewordIncl_ne (by decide)]
    simpa [p] using hk
  · change codewordProj F n 2 0 (codewordIncl F n 2 1 w) p.1 * M.1 0 p.2 +
      codewordProj F n 2 1 (codewordIncl F n 2 1 w) p.1 * M.1 1 p.2 = r k
    rw [codewordProj_codewordIncl_ne (by decide), codewordProj_codewordIncl_same]
    simpa [p] using hk

lemma mem_gray_row {k F : Type*} [CommSemiring k] [Field F] [Algebra k F]
    {n d : ℕ} [NeZero n] (C : Fin 2 → LinearCode F (Fin n)) (idx : Fin 2)
    (θ : F →ₐ[k] F) (α : F) (v : Fin d → F)
    (hC : C idx = skewConstacyclicCodeOfGen θ 0 (n := n) α (oreOfVec v))
    (M : (Matrix (Fin 2) (Fin 2) F)ˣ) (fpow : ℕ → F → F)
    (hfpow : ∀ t x, (θ : F → F)^[t] x = fpow t x) (j : ℕ) (hj : j + d ≤ n)
    {r : Fin (n * 2) → F}
    (hr : ∀ m : Fin (n * 2),
      (if h : j ≤ m.divNat.1 ∧ m.divNat.1 - j < d then
        fpow j (v ⟨m.divNat.1 - j, h.2⟩) * M.1 idx m.modNat else 0) = r m) :
    r ∈ ((prodCodeOfComponents C).restrictScalars F).map
      (matrixGrayFinEquiv n 2 (fun _ ↦ M)).toLinearMap := by
  refine mem_gray_of_component (idx := idx)
    (w := fun i : Fin n ↦ coeff ((X (σ := θ) (δ := 0) ^ j) * oreOfVec v) i.1)
    (by rw [prodComponentCode_prodCodeOfComponents, hC]; exact mem_code_of_X_pow_mul_oreOfVec v hj)
    fun m ↦ Eq.trans ?_ (hr m)
  rw [coeff_X_pow_mul_oreOfVec, finProdFinEquiv_symm_apply]
  split_ifs with h
  · rw [hfpow]
  · rw [zero_mul]

lemma ConcreteF4.X_mul_w_id :
    let θ : ConcreteF4 →ₐ[ZMod 2] ConcreteF4 := ConcreteF4.frob
    let δ := innerSigmaDeriv θ ConcreteF4.w
    (X (σ := θ) (δ := δ) * OreExtension.C ConcreteF4.w =
      OreExtension.C (ConcreteF4.w + 1) * X + OreExtension.C ConcreteF4.w) ∧
      (X (σ := θ) (δ := δ) * OreExtension.C (ConcreteF4.w + 1) =
        OreExtension.C ConcreteF4.w * X + OreExtension.C ConcreteF4.w) ∧
      (X (σ := θ) (δ := δ) ^ 2 * OreExtension.C ConcreteF4.w =
        OreExtension.C ConcreteF4.w * X ^ 2 + X + OreExtension.C ConcreteF4.w) := by
  set θ := (ConcreteF4.frob : ConcreteF4 →ₐ[ZMod 2] ConcreteF4)
  set δ := innerSigmaDeriv θ ConcreteF4.w
  have hXw : (X : OreExtension θ δ) * OreExtension.C ConcreteF4.w =
      OreExtension.C (ConcreteF4.w + 1) * X + OreExtension.C ConcreteF4.w := by
    rw [X_mul_C, show θ ConcreteF4.w = ConcreteF4.w + 1 from by decide,
      show δ ConcreteF4.w = ConcreteF4.w from by
        change innerSigmaDeriv θ ConcreteF4.w ConcreteF4.w = _; rw [innerSigmaDeriv_apply]; decide]
  have hXw1 : (X : OreExtension θ δ) * OreExtension.C (ConcreteF4.w + 1) =
      OreExtension.C ConcreteF4.w * X + OreExtension.C ConcreteF4.w := by
    rw [X_mul_C, show θ (ConcreteF4.w + 1) = ConcreteF4.w from by decide,
      show δ (ConcreteF4.w + 1) = ConcreteF4.w from by
        change innerSigmaDeriv θ ConcreteF4.w (ConcreteF4.w + 1) = _
        rw [innerSigmaDeriv_apply]; decide]
  have hsum : OreExtension.C (σ := θ) (δ := δ) ConcreteF4.w +
      OreExtension.C (ConcreteF4.w + 1) = 1 := by
    rw [← map_add, show ConcreteF4.w + (ConcreteF4.w + 1) = 1 from by decide, C_one]
  refine ⟨hXw, hXw1, ?_⟩
  calc (X : OreExtension θ δ) ^ 2 * OreExtension.C ConcreteF4.w
      = X * (OreExtension.C (ConcreteF4.w + 1) * X + OreExtension.C ConcreteF4.w) := by
        rw [sq, mul_assoc, hXw]
    _ = (OreExtension.C ConcreteF4.w * X + OreExtension.C ConcreteF4.w) * X +
          (OreExtension.C (ConcreteF4.w + 1) * X + OreExtension.C ConcreteF4.w) := by
        rw [mul_add, ← mul_assoc, hXw1, hXw]
    _ = OreExtension.C ConcreteF4.w * X ^ 2 +
          (OreExtension.C ConcreteF4.w + OreExtension.C (ConcreteF4.w + 1)) * X +
          OreExtension.C ConcreteF4.w := by noncomm_ring
    _ = OreExtension.C ConcreteF4.w * X ^ 2 + X + OreExtension.C ConcreteF4.w := by
        rw [hsum, one_mul]

lemma ConcreteF4.ore_add_self {θ : ConcreteF4 →ₐ[ZMod 2] ConcreteF4}
    {δ : SigmaDerivation θ} (p : OreExtension θ δ) : p + p = 0 := by
  have h2x : ∀ x : ConcreteF4, x + x = 0 := by decide
  exact OreExtension.ext fun m ↦ by rw [coeff_add, coeff_zero]; exact h2x (coeff p m)

end ConcreteHelpers

end Papers.arxiv_2501_01708
