module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Youssef, "Pure Data Spaces",
   arXiv:2508.14271 (v1), https://arxiv.org/abs/2508.14271. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14271.Foundation
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Global Structure, Pure Data Spaces, and Morphisms

This module formalizes Section 5 (*Global Structure*), Section 6 (*Spaces*), and Section 6.1
(*Morphisms*) of Saul Youssef, *Pure Data Spaces* (`arXiv:2508.14271v1`):

- **Global Structure (Section 5)**: On any data monoid `(D, *, 1)` (instantiated on `PureData` with
  concatenation `++` and empty sequence `[]`, as well as general data monoids), data operators
  `DataOp D := D → D` carry associative composition `(A · B) : X = A : (B : X)` with unit `pass`
  and associative pointwise addition `(A + B) : X = (A : X) * (B : X)` with unit `null`,
  satisfying right distributivity `(A + B) · C = (A · C) + (B · C)` (Equations 2–4).
- **Properties of Data Operators**: `IsIdempotent`, `IsInvolution`, `HasInverse`,
  `IsAlgebraic` (commutativity), `IsDistributive`, induced binary operation
  `X *_A Y = A(X * Y)`, and `IsAssociative` (including the idempotent equivalence
  `binOp_assoc_iff_isAssociative_of_idempotent` and the non-idempotent counterexample
  `binOp_assoc_not_isAssociative_counterexample`).
- **Spaces (Section 6, Definition 3)**: `IsSpace S` defined by associativity
  `S(X * Y) = S(S(X) * Y) = S(X * S(Y))`, proved equivalent to idempotence plus Equation 5
  `S(X * Y) = S(S(X) * S(Y))` (`isSpace_iff_idempotent_and_eq5`), inducing a canonical `Monoid`
  structure on `SpaceCarrier S := {x : D // S x = x}` with neutral element `S 1`, together with
  concrete examples `boolDataOp` and `apDataOp J` on `FreeMonoid Coda`.
- **Morphisms and Homomorphisms (Section 6.1)**: `IsMorphism S T F`, morphism addition
  `F ⊕_T G = T · (F + G)`, `IsHomomorphism S T H` (Equation 6), Equation 7 characterization of
  subspaces among idempotent endomorphisms (`isSpace_iff_eq7_of_idempotent`),
  `isSpace_of_idempotent_homomorphism` for any codomain `T`, and counterexamples showing Equation 7
  requires idempotence (`eq7_not_isSpace_counterexample`) and identical domain/codomain
  (`eq7_distinct_codomain_counterexample`).

## Main declarations

- `Papers.«arxiv-2508.14271».DataOp`, `Papers.«arxiv-2508.14271».IsSpace`
- `Papers.«arxiv-2508.14271».binOp_assoc_iff_isAssociative_of_idempotent`,
  `Papers.«arxiv-2508.14271».binOp_assoc_not_isAssociative_counterexample`
- `Papers.«arxiv-2508.14271».isSpace_iff_idempotent_and_eq5`,
  `Papers.«arxiv-2508.14271».isSpace_boolDataOp`,
  `Papers.«arxiv-2508.14271».isSpace_apDataOp_of_idempotent`,
  `Papers.«arxiv-2508.14271».isSpace_mul_of_comm`
- `Papers.«arxiv-2508.14271».IsMorphism`, `Papers.«arxiv-2508.14271».IsHomomorphism`
- `Papers.«arxiv-2508.14271».isSpace_iff_eq7_of_idempotent`,
  `Papers.«arxiv-2508.14271».isSpace_of_idempotent_homomorphism`,
  `Papers.«arxiv-2508.14271».eq7_distinct_codomain_counterexample`

## Source correspondence

- Equations (2)–(4) & Section 5 (`space.tex`, lines 255–283):
  `DataOp`, `DataOp.pass`, `DataOp.null`, `DataOp.add_mul_right_distrib`, `DataOp.IsIdempotent`,
  `DataOp.IsInvolution`, `DataOp.IsAlgebraic`, `DataOp.IsDistributive`, `DataOp.IsAssociative`,
  `binOp_assoc_iff_isAssociative_of_idempotent`, `binOp_assoc_not_isAssociative_counterexample`.
- Equation (5) & Definition 3 (`space.tex`, lines 284–312): `IsSpace`,
  `isSpace_iff_idempotent_and_eq5`, `isSpace_of_idempotent_of_distributive`, `isSpace_boolDataOp`,
  `isSpace_apDataOp_of_idempotent`, `isSpace_mul_of_comm`.
- Equations (6)–(7) & Section 6.1 (`space.tex`, lines 313–334): `IsMorphism`, `morphAdd`,
  `IsHomomorphism`, `isSpace_iff_eq7_of_idempotent`, `isSpace_of_idempotent_homomorphism`,
  `eq7_not_isSpace_counterexample`, `eq7_distinct_codomain_counterexample`.

## Formalization notes

- In Section 5 (`space.tex`, lines 276–277), associativity of the induced binary operation
  `X *_A Y = A : (X Y)` is equivalent to `DataOp.IsAssociative A` when `A` is idempotent
  (`binOp_assoc_iff_isAssociative_of_idempotent`); without idempotence, `x ↦ x * ofAdd 1` on
  `Multiplicative ℕ` induces an associative binary operation while failing `DataOp.IsAssociative`
  (`binOp_assoc_not_isAssociative_counterexample`).
- In Section 6.1, Equation (7) (`space.tex`, lines 327–331), the characterization
  `U · (f ⊕_S g) = U · ((U · f) ⊕_S (U · g))` characterizes spaces among *idempotent endomorphisms*
  `U` of `S` (as used in Section 6.5, Equation 9): (a) without idempotence, the non-idempotent
  involution `x ↦ x + 1` on `ZMod 2` satisfies Equation (7) while not being a space
  (`eq7_not_isSpace_counterexample`); (b) for distinct codomain `T ≠ S`, even when `S`, `T`, and
  `U` are all spaces and `U` is a morphism `S → T`, Equation (7) with `⊕_T` can fail
  (`eq7_distinct_codomain_counterexample`). On the other hand, every idempotent homomorphism
  `S --U--> T` into any codomain `T` is unconditionally a space
  (`isSpace_of_idempotent_homomorphism`).
-/

@[expose] public section

namespace Papers.arxiv_2508_14271

/-! ### Section 5: Global Structure of Data Operators -/

/-- The carrier of pure data operators `D → D` acting on a data monoid `(D, *, 1)` (where `*`
models sequence concatenation `A B` and `1` models the empty sequence `()`). -/
def DataOp (D : Type*) : Type _ := D → D

namespace DataOp

variable {D : Type*}

/-- Evaluation `A : X` of a data operator `A` on data `X`. -/
@[simp]
def eval (A : DataOp D) (X : D) : D := A X

/-- Identity data operator `pass` (`pass : X = X`). -/
def pass : DataOp D := fun X => X

/-- Associative composition `(A · B) : X = A : (B : X)` (Equation 2). -/
instance instMul : Mul (DataOp D) := ⟨fun A B X => A (B X)⟩

instance instOne : One (DataOp D) := ⟨pass⟩

@[simp]
lemma mul_apply (A B : DataOp D) (X : D) : (A * B) X = A (B X) := rfl

@[simp]
lemma one_apply (X : D) : (1 : DataOp D) X = X := rfl

@[simp]
lemma pass_apply (X : D) : (pass : DataOp D) X = X := rfl

@[ext]
lemma ext {A B : DataOp D} (h : ∀ X, A X = B X) : A = B := funext h

instance instMonoid : Monoid (DataOp D) where
  mul := (· * ·)
  mul_assoc _ _ _ := rfl
  one := 1
  one_mul _ := rfl
  mul_one _ := rfl

/-- Constant data operator `(const K) : X = K`. -/
def const (K : D) : DataOp D := fun _ => K

@[simp]
lemma const_apply (K X : D) : const K X = K := rfl

@[simp]
lemma const_mul (K : D) (A : DataOp D) : const K * A = const K := rfl

@[simp]
lemma mul_const (A : DataOp D) (K : D) : A * const K = const (A K) := rfl

section MonoidData

variable [Monoid D]

/-- Empty data operator `null` (`null : X = ()`). -/
def null : DataOp D := fun _ => 1

/-- Pointwise concatenation sum `(A + B) : X = (A : X) (B : X)` (Equation 3). -/
instance instAdd : Add (DataOp D) := ⟨fun A B X => A X * B X⟩

instance instZero : Zero (DataOp D) := ⟨null⟩

@[simp]
lemma add_apply (A B : DataOp D) (X : D) : (A + B) X = A X * B X := rfl

@[simp]
lemma zero_apply (X : D) : (0 : DataOp D) X = 1 := rfl

@[simp]
lemma null_apply (X : D) : (null : DataOp D) X = 1 := rfl

instance instAddMonoid : AddMonoid (DataOp D) where
  add := (· + ·)
  add_assoc A B C := ext fun X => mul_assoc (A X) (B X) (C X)
  zero := 0
  zero_add A := ext fun X => one_mul (A X)
  add_zero A := ext fun X => mul_one (A X)
  nsmul := nsmulRec

/-- Right distributivity of composition over addition: `(A + B) · C = (A · C) + (B · C)`
(Equation 4). -/
theorem add_mul_right_distrib (A B C : DataOp D) :
    (A + B) * C = A * C + B * C := rfl

/-- `pass` and `null` are the multiplicative and additive units of `DataOp D`. -/
theorem pass_and_null_units (A : DataOp D) :
    pass * A = A ∧ A * pass = A ∧ A + null = A ∧ null + A = A :=
  ⟨one_mul A, mul_one A, add_zero A, zero_add A⟩

@[simp]
lemma zero_mul (A : DataOp D) : (0 : DataOp D) * A = 0 := rfl

@[simp]
lemma mul_zero_eq_const (A : DataOp D) : A * (0 : DataOp D) = const (A 1) := rfl

end MonoidData

/-! ### Properties of Data Operators (Section 5) -/

/-- Data `A` is idempotent if `A · A = A`. -/
def IsIdempotent (A : DataOp D) : Prop := A * A = A

/-- Data `A` is an involution if `A · A = 1`. -/
def IsInvolution (A : DataOp D) : Prop := A * A = 1

/-- Data `A` has an inverse if `A · A' = A' · A = 1` for some `A'`. -/
def HasInverse (A : DataOp D) : Prop := ∃ A' : DataOp D, A * A' = 1 ∧ A' * A = 1

variable [Monoid D]

/-- Data `A` is algebraic (commutative) if `A : (X Y) = A : (Y X)` for all `X, Y`. -/
def IsAlgebraic (A : DataOp D) : Prop := ∀ X Y : D, A (X * Y) = A (Y * X)

/-- Data `A` is distributive if `A : (X Y) = (A : X) (A : Y)` for all `X, Y`. -/
def IsDistributive (A : DataOp D) : Prop := ∀ X Y : D, A (X * Y) = A X * A Y

/-- The binary operator `X *_A Y := A : (X Y)` defined by data `A`. -/
def binOp (A : DataOp D) (X Y : D) : D := A (X * Y)

/-- Data `A` is associative if `A : (X Y) = A : ((A : X) Y) = A : (X (A : Y))` for all `X, Y`. -/
def IsAssociative (A : DataOp D) : Prop :=
  ∀ X Y : D, A (X * Y) = A (A X * Y) ∧ A (X * Y) = A (X * A Y)

/-- If `A` is associative, its induced binary operator `X *_A Y = A : (X Y)` is associative. -/
theorem binOp_assoc_of_isAssociative {A : DataOp D} (hA : IsAssociative A) (X Y Z : D) :
    binOp A (binOp A X Y) Z = binOp A X (binOp A Y Z) := by
  simp only [binOp]
  rw [← (hA (X * Y) Z).1, mul_assoc, ← (hA X (Y * Z)).2]

end DataOp

/-- For any idempotent data operator `A`, associativity of the induced binary operation
`X *_A Y = A : (X Y)` is equivalent to `DataOp.IsAssociative A`. -/
theorem binOp_assoc_iff_isAssociative_of_idempotent {D : Type*} [Monoid D] {A : DataOp D}
    (hIdemp : DataOp.IsIdempotent A) :
    (∀ X Y Z : D,
      DataOp.binOp A (DataOp.binOp A X Y) Z = DataOp.binOp A X (DataOp.binOp A Y Z)) ↔
      DataOp.IsAssociative A := by
  constructor
  · intro hAssoc X Y
    have hAA : ∀ W : D, A (A W) = A W := fun W => congrFun hIdemp W
    have hL := hAssoc 1 X Y
    have hR := hAssoc X Y 1
    simp only [DataOp.binOp, one_mul, mul_one, hAA] at hL hR
    exact ⟨hL.symm, hR⟩
  · exact DataOp.binOp_assoc_of_isAssociative

/-- Counterexample on `Multiplicative ℕ`: `x ↦ x * Multiplicative.ofAdd 1` induces an associative
binary operation `binOp A`, yet is neither associative (`DataOp.IsAssociative`) nor idempotent
(`DataOp.IsIdempotent`). -/
theorem binOp_assoc_not_isAssociative_counterexample :
    let A : DataOp (Multiplicative ℕ) := fun x => x * Multiplicative.ofAdd 1
    (∀ X Y Z : Multiplicative ℕ,
      DataOp.binOp A (DataOp.binOp A X Y) Z = DataOp.binOp A X (DataOp.binOp A Y Z)) ∧
      ¬ DataOp.IsAssociative A ∧
      ¬ DataOp.IsIdempotent A := by
  dsimp
  refine ⟨fun X Y Z => ?_, ?_, ?_⟩
  · simp only [DataOp.binOp, ← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_ofAdd]
    omega
  · intro hAssoc
    have h1 := (hAssoc 1 1).1
    have hadd := congrArg Multiplicative.toAdd h1
    simp [toAdd_mul, toAdd_ofAdd] at hadd
  · intro hIdemp
    have h1 := congrFun hIdemp 1
    change ((1 : Multiplicative ℕ) * Multiplicative.ofAdd 1) * Multiplicative.ofAdd 1 =
      (1 : Multiplicative ℕ) * Multiplicative.ofAdd 1 at h1
    have hadd := congrArg Multiplicative.toAdd h1
    simp [toAdd_mul, toAdd_ofAdd] at hadd

/-! ### Section 6: Spaces (Definition 3) -/

section Spaces

variable {D : Type*} [Monoid D]

/-- Definition 3: Data `S` is a space if `S` is associative. -/
def IsSpace (S : DataOp D) : Prop := DataOp.IsAssociative S

/-- Data `S` is idempotent and satisfies Equation (5) `S : (X Y) = S : ((S : X) (S : Y))` if and
only if `S` is associative (a space). -/
theorem isSpace_iff_idempotent_and_eq5 (S : DataOp D) :
    IsSpace S ↔
      DataOp.IsIdempotent S ∧ ∀ X Y : D, S (X * Y) = S (S X * S Y) := by
  constructor
  · intro hS
    have hidemp : DataOp.IsIdempotent S := by
      ext X
      have h1 := (hS X 1).1
      rw [mul_one, mul_one] at h1
      exact h1.symm
    refine ⟨hidemp, fun X Y => ?_⟩
    calc
      S (X * Y) = S (S X * Y) := (hS X Y).1
      _ = S (S X * S Y) := (hS (S X) Y).2
  · rintro ⟨hidemp, heq5⟩ X Y
    have hSX : ∀ Z, S (S Z) = S Z := fun Z => congrFun hidemp Z
    refine ⟨?_, ?_⟩
    · rw [heq5 X Y, heq5 (S X) Y, hSX X]
    · rw [heq5 X Y, heq5 X (S Y), hSX Y]

/-- Every space is idempotent (`S · S = S`). -/
lemma IsSpace.isIdempotent {S : DataOp D} (hS : IsSpace S) : DataOp.IsIdempotent S :=
  (isSpace_iff_idempotent_and_eq5 S).mp hS |>.1

@[simp]
lemma IsSpace.mul_self {S : DataOp D} (hS : IsSpace S) : S * S = S :=
  hS.isIdempotent

lemma IsSpace.apply_apply {S : DataOp D} (hS : IsSpace S) (X : D) : S (S X) = S X :=
  congrFun hS.isIdempotent X

/-- Equation (5) for a space `S`: `S : (X Y) = S : ((S : X) (S : Y))`. -/
lemma IsSpace.eq5 {S : DataOp D} (hS : IsSpace S) (X Y : D) :
    S (X * Y) = S (S X * S Y) :=
  (isSpace_iff_idempotent_and_eq5 S).mp hS |>.2 X Y

/-- Data `X` is in space `S` if `X = S : Y` for some `Y` (equivalently `S : X = X`). -/
def MemSpace (S : DataOp D) (X : D) : Prop := S X = X

/-- The neutral data `(S : ())` of a space `S`. -/
def neutralData (S : DataOp D) : D := S 1

/-- For any space `S`, the image `{S : Y | Y : D}` coincides with the fixed points
`{X : D | S : X = X}`, and contains the neutral data `S : ()`. -/
theorem memSpace_iff_exists_and_neutral {S : DataOp D} (hS : IsSpace S) (X : D) :
    (MemSpace S X ↔ ∃ Y : D, S Y = X) ∧ MemSpace S (neutralData S) := by
  refine ⟨⟨fun h => ⟨X, h⟩, ?_⟩, hS.apply_apply 1⟩
  rintro ⟨Y, rfl⟩
  exact hS.apply_apply Y

/-- The subtype of data elements belonging to a space `S`, equipped with the space addition
`X *_S Y = S(X * Y)` and neutral element `S 1`, forms a `Monoid`. -/
def SpaceCarrier (S : DataOp D) : Type _ := {X : D // S X = X}

/-- Monoid structure on the elements of a space `S` under `X *_S Y = S(X * Y)`. -/
@[instance_reducible]
def spaceCarrierMonoid {S : DataOp D} (hS : IsSpace S) : Monoid (SpaceCarrier S) where
  mul X Y := ⟨S (X.1 * Y.1), hS.apply_apply _⟩
  mul_assoc X Y Z := Subtype.ext (DataOp.binOp_assoc_of_isAssociative hS X.1 Y.1 Z.1)
  one := ⟨S 1, hS.apply_apply 1⟩
  one_mul X := Subtype.ext <| by
    calc
      S (S 1 * X.1) = S (1 * X.1) := (hS 1 X.1).1.symm
      _ = S X.1 := by rw [one_mul]
      _ = X.1 := X.2
  mul_one X := Subtype.ext <| by
    calc
      S (X.1 * S 1) = S (X.1 * 1) := (hS X.1 1).2.symm
      _ = S X.1 := by rw [mul_one]
      _ = X.1 := X.2

/-- `pass`, `null`, and `const K` are all spaces. -/
theorem isSpace_pass_null_const (K : D) :
    IsSpace (DataOp.pass : DataOp D) ∧
      IsSpace (DataOp.null : DataOp D) ∧
      IsSpace (DataOp.const K) :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Any data operator that is both idempotent and distributive is a space. -/
theorem isSpace_of_idempotent_of_distributive {S : DataOp D}
    (hidemp : DataOp.IsIdempotent S) (hdist : DataOp.IsDistributive S) :
    IsSpace S := by
  rw [isSpace_iff_idempotent_and_eq5]
  refine ⟨hidemp, fun X Y => ?_⟩
  have hSX : ∀ Z, S (S Z) = S Z := fun Z => congrFun hidemp Z
  rw [hdist (S X) (S Y), hSX X, hSX Y, ← hdist X Y]

/-- If spaces `S` and `T` commute (`S · T = T · S`), then their product `S · T` is a space. -/
theorem isSpace_mul_of_comm {S T : DataOp D} (hS : IsSpace S) (hT : IsSpace T)
    (hcomm : S * T = T * S) : IsSpace (S * T) := by
  rw [isSpace_iff_idempotent_and_eq5]
  have hST : ∀ Z, S (T Z) = T (S Z) := fun Z => congrFun hcomm Z
  refine ⟨?_, fun X Y => ?_⟩
  · calc
      (S * T) * (S * T) = S * (T * S) * T := by simp [mul_assoc]
      _ = S * (S * T) * T := by rw [hcomm]
      _ = (S * S) * (T * T) := by simp [mul_assoc]
      _ = S * T := by rw [hS.mul_self, hT.mul_self]
  · simp only [DataOp.mul_apply]
    calc
      S (T (X * Y)) = S (T (T X * T Y)) := by rw [hT.eq5 X Y]
      _ = T (S (T X * T Y)) := hST _
      _ = T (S (S (T X) * S (T Y))) := by rw [hS.eq5 (T X) (T Y)]
      _ = S (T (S (T X) * S (T Y))) := (hST _).symm

end Spaces

/-- The `bool` data operator on `FreeMonoid Coda`, mapping the empty sequence `1` to `1` and any
nonempty sequence to `[colonCoda]`. -/
def boolDataOp : DataOp (FreeMonoid Coda) := fun X =>
  if (FreeMonoid.toList X).isEmpty then 1 else FreeMonoid.ofList [colonCoda]

/-- `boolDataOp` on `FreeMonoid Coda` is an algebraic space. -/
theorem isSpace_boolDataOp :
    IsSpace boolDataOp ∧ DataOp.IsAlgebraic boolDataOp := by
  have hEmpty : ∀ X : FreeMonoid Coda,
      (FreeMonoid.toList (boolDataOp X)).isEmpty = (FreeMonoid.toList X).isEmpty := fun X => by
    dsimp [boolDataOp]
    split_ifs with h <;> simp [h]
  have hApp : ∀ l₁ l₂ : List Coda, (l₁ ++ l₂).isEmpty = (l₁.isEmpty && l₂.isEmpty) := by
    intro l₁ l₂; cases l₁ <;> simp
  refine ⟨fun X Y => ⟨?_, ?_⟩, fun X Y => ?_⟩
  · change (if (X.toList ++ Y.toList).isEmpty then 1 else FreeMonoid.ofList [colonCoda]) =
      (if ((boolDataOp X).toList ++ Y.toList).isEmpty then 1 else FreeMonoid.ofList [colonCoda])
    simp only [hApp, hEmpty]
  · change (if (X.toList ++ Y.toList).isEmpty then 1 else FreeMonoid.ofList [colonCoda]) =
      (if (X.toList ++ (boolDataOp Y).toList).isEmpty then 1 else FreeMonoid.ofList [colonCoda])
    simp only [hApp, hEmpty]
  · change (if (X.toList ++ Y.toList).isEmpty then 1 else FreeMonoid.ofList [colonCoda]) =
      (if (Y.toList ++ X.toList).isEmpty then 1 else FreeMonoid.ofList [colonCoda])
    simp only [hApp, Bool.and_comm]

/-- The operator `ap J` on `FreeMonoid Coda` applying `J : Coda → FreeMonoid Coda` to each coda
in a sequence and concatenating the results. -/
def apDataOp (J : Coda → FreeMonoid Coda) : DataOp (FreeMonoid Coda) := fun X =>
  FreeMonoid.ofList ((FreeMonoid.toList X).flatMap (fun c => FreeMonoid.toList (J c)))

/-- For any `J : Coda → FreeMonoid Coda`, `apDataOp J` is distributive, and if `apDataOp J` fixes
every `J c`, then `apDataOp J` is idempotent and hence a space. -/
theorem isSpace_apDataOp_of_idempotent (J : Coda → FreeMonoid Coda) :
    DataOp.IsDistributive (apDataOp J) ∧
      ((∀ c : Coda, apDataOp J (J c) = J c) →
        DataOp.IsIdempotent (apDataOp J) ∧ IsSpace (apDataOp J)) := by
  have hDist : DataOp.IsDistributive (apDataOp J) := fun X Y => by
    change FreeMonoid.ofList ((X.toList ++ Y.toList).flatMap _) =
      FreeMonoid.ofList ((X.toList.flatMap _) ++ (Y.toList.flatMap _))
    exact congrArg FreeMonoid.ofList List.flatMap_append
  refine ⟨hDist, fun hJ => ?_⟩
  have hIdemp : DataOp.IsIdempotent (apDataOp J) := DataOp.ext fun X => by
    change FreeMonoid.ofList ((X.toList.flatMap _).flatMap _) =
      FreeMonoid.ofList (X.toList.flatMap _)
    apply congrArg FreeMonoid.ofList
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro c _
    have hc := congrArg FreeMonoid.toList (hJ c)
    simpa [apDataOp] using hc
  exact ⟨hIdemp, isSpace_of_idempotent_of_distributive hIdemp hDist⟩

/-! ### Section 6.1: Morphisms and Homomorphisms -/

section Morphisms

variable {D : Type*} [Monoid D]

/-- A morphism from space `S` to space `T` (`S --F--> T`) is a product starting with `S` and ending
with `T`, characterized by `F = F · S = T · F`. -/
def IsMorphism (S T F : DataOp D) : Prop :=
  F * S = F ∧ T * F = F

/-- For spaces `S` and `T`, `F` satisfies `F · S = F` and `T · F = F` iff `F = T · X · S` for some
`X`. In particular, `T · S` is always a morphism from `S` to `T`. -/
theorem isMorphism_iff_exists {S T : DataOp D} (hS : IsSpace S) (hT : IsSpace T)
    (F : DataOp D) :
    (IsMorphism S T F ↔ ∃ X : DataOp D, F = T * X * S) ∧
      IsMorphism S T (T * S) := by
  refine ⟨⟨fun ⟨hFS, hTF⟩ => ⟨F, by rw [hTF, hFS]⟩, ?_⟩, ?_⟩
  · rintro ⟨X, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, hS.mul_self]
    · rw [← mul_assoc, ← mul_assoc, hT.mul_self]
  · exact ⟨by rw [mul_assoc, hS.mul_self], by rw [← mul_assoc, hT.mul_self]⟩

omit [Monoid D] in
/-- Morphisms compose: if `S --F--> T` and `T --G--> U`, then `S --(G · F)--> U`. -/
theorem IsMorphism.comp {S T U F G : DataOp D}
    (hF : IsMorphism S T F) (hG : IsMorphism T U G) :
    IsMorphism S U (G * F) :=
  ⟨by rw [mul_assoc, hF.1], by rw [← mul_assoc, hG.2]⟩

/-- Addition of morphisms into `T`: `F ⊕_T G := T · (F + G)`. -/
def morphAdd (T F G : DataOp D) : DataOp D := T * (F + G)

/-- If `F` and `G` are morphisms from `S` to `T` (where `T` is a space), then `F ⊕_T G` is a
morphism from `S` to `T` and equals `T · (F + G) · S`. -/
theorem IsMorphism.morphAdd {S T F G : DataOp D} (hT : IsSpace T)
    (hF : IsMorphism S T F) (hG : IsMorphism S T G) :
    IsMorphism S T (morphAdd T F G) ∧
      morphAdd T F G = T * (F + G) * S := by
  have hS_right : T * (F + G) * S = T * (F + G) := by
    rw [mul_assoc, DataOp.add_mul_right_distrib, hF.1, hG.1]
  refine ⟨⟨hS_right, ?_⟩, hS_right.symm⟩
  dsimp [Papers.arxiv_2508_14271.morphAdd]
  rw [← mul_assoc, hT.mul_self]

/-- An endomorphism of `S` is a morphism from `S` to `S`. -/
def IsEndomorphism (S f : DataOp D) : Prop := IsMorphism S S f

/-- Equation (6): A morphism `S --H--> T` is a homomorphism if
`H · (f ⊕_S g) = (H · f) ⊕_T (H · g)` for all endomorphisms `f, g` of `S`. -/
def IsHomomorphism (S T H : DataOp D) : Prop :=
  IsMorphism S T H ∧
    ∀ f g : DataOp D, IsEndomorphism S f → IsEndomorphism S g →
      H * morphAdd S f g = morphAdd T (H * f) (H * g)

/-- Elementwise characterization of homomorphisms `S --H--> T`: `H` is a homomorphism iff
`H` is a morphism and `H : (S : (X Y)) = T : ((H : X) (H : Y))` for all `X, Y`. -/
theorem isHomomorphism_iff_apply {S T H : DataOp D} (hS : IsSpace S) :
    IsHomomorphism S T H ↔
      IsMorphism S T H ∧ ∀ X Y : D, H (S (X * Y)) = T (H X * H Y) := by
  constructor
  · rintro ⟨hM, hHom⟩
    refine ⟨hM, fun X Y => ?_⟩
    let f : DataOp D := S * DataOp.const X * S
    let g : DataOp D := S * DataOp.const Y * S
    have hf : IsEndomorphism S f :=
      (isMorphism_iff_exists hS hS f).1.mpr ⟨DataOp.const X, rfl⟩
    have hg : IsEndomorphism S g :=
      (isMorphism_iff_exists hS hS g).1.mpr ⟨DataOp.const Y, rfl⟩
    have h1 := congrFun (hHom f g hf hg) 1
    simp only [morphAdd, DataOp.mul_apply, DataOp.add_apply, f, g, DataOp.const_apply] at h1
    have hHS : ∀ Z, H (S Z) = H Z := fun Z => congrFun hM.1 Z
    rw [← hS.eq5 X Y] at h1
    simpa only [hHS X, hHS Y] using h1
  · rintro ⟨hM, hEq⟩
    refine ⟨hM, fun f g _ _ => ?_⟩
    ext Z
    simp only [morphAdd, DataOp.mul_apply, DataOp.add_apply]
    exact hEq (f Z) (g Z)

/-- Homomorphisms are closed under composition. -/
theorem IsHomomorphism.comp {S T U H₁ H₂ : DataOp D} (hS : IsSpace S) (hT : IsSpace T)
    (h₁ : IsHomomorphism S T H₁) (h₂ : IsHomomorphism T U H₂) :
    IsHomomorphism S U (H₂ * H₁) := by
  rw [isHomomorphism_iff_apply hS] at h₁ ⊢
  rw [isHomomorphism_iff_apply hT] at h₂
  refine ⟨h₁.1.comp h₂.1, fun X Y => ?_⟩
  simp only [DataOp.mul_apply]
  rw [h₁.2 X Y, h₂.2 (H₁ X) (H₁ Y)]

/-- Equation (7): An idempotent endomorphism `U` of a space `S` is a space if and only if
`U · (f ⊕_S g) = U · ((U · f) ⊕_S (U · g))` for all endomorphisms `f, g` of `S`. -/
theorem isSpace_iff_eq7_of_idempotent {S U : DataOp D} (hS : IsSpace S)
    (hEnd : IsEndomorphism S U) (hIdemp : DataOp.IsIdempotent U) :
    IsSpace U ↔
      ∀ f g : DataOp D, IsEndomorphism S f → IsEndomorphism S g →
        U * morphAdd S f g = U * morphAdd S (U * f) (U * g) := by
  have hUS : ∀ Z, U (S Z) = U Z := fun Z => congrFun hEnd.1 Z
  rw [isSpace_iff_idempotent_and_eq5]
  constructor
  · rintro ⟨_, heq5⟩ f g _ _
    ext Z
    simp only [morphAdd, DataOp.mul_apply, DataOp.add_apply, hUS]
    exact heq5 (f Z) (g Z)
  · intro hEq7
    refine ⟨hIdemp, fun X Y => ?_⟩
    let f : DataOp D := S * DataOp.const X * S
    let g : DataOp D := S * DataOp.const Y * S
    have hf : IsEndomorphism S f :=
      (isMorphism_iff_exists hS hS f).1.mpr ⟨DataOp.const X, rfl⟩
    have hg : IsEndomorphism S g :=
      (isMorphism_iff_exists hS hS g).1.mpr ⟨DataOp.const Y, rfl⟩
    have h1 := congrFun (hEq7 f g hf hg) 1
    simp only [morphAdd, DataOp.mul_apply, DataOp.add_apply, f, g, DataOp.const_apply,
      hUS] at h1
    calc
      U (X * Y) = U (S (X * Y)) := (hUS (X * Y)).symm
      _ = U (S (S X * S Y)) := by rw [hS.eq5 X Y]
      _ = U (S X * S Y) := hUS (S X * S Y)
      _ = U (U X * U Y) := h1

/-- Any idempotent homomorphism `U` from a space `S` to any codomain `T` is a space. -/
theorem isSpace_of_idempotent_homomorphism {S T U : DataOp D} (hS : IsSpace S)
    (hHom : IsHomomorphism S T U) (hIdemp : DataOp.IsIdempotent U) :
    IsSpace U := by
  rw [isSpace_iff_idempotent_and_eq5]
  refine ⟨hIdemp, fun X Y => ?_⟩
  have ⟨hM, hEq⟩ := (isHomomorphism_iff_apply hS).mp hHom
  have hUS : ∀ Z, U (S Z) = U Z := fun Z => congrFun hM.1 Z
  have hUU : ∀ Z, U (U Z) = U Z := fun Z => congrFun hIdemp Z
  calc
    U (X * Y) = U (S (X * Y)) := (hUS (X * Y)).symm
    _ = T (U X * U Y) := hEq X Y
    _ = T (U (U X) * U (U Y)) := by rw [hUU X, hUU Y]
    _ = U (S (U X * U Y)) := (hEq (U X) (U Y)).symm
    _ = U (U X * U Y) := hUS (U X * U Y)

/-- Counterexample on `Multiplicative (ZMod 2)` showing that without idempotence `U · U = U`,
Equation (7) does not imply `IsSpace U`: the non-idempotent involution `x ↦ x + 1` satisfies
Equation (7) on `S = pass`, yet is not idempotent and hence not a space. -/
theorem eq7_not_isSpace_counterexample :
    let S : DataOp (Multiplicative (ZMod 2)) := DataOp.pass
    let U : DataOp (Multiplicative (ZMod 2)) := fun x => x * Multiplicative.ofAdd 1
    IsSpace S ∧
      IsEndomorphism S U ∧
      (∀ f g : DataOp (Multiplicative (ZMod 2)),
        U * morphAdd S f g = U * morphAdd S (U * f) (U * g)) ∧
      ¬ IsSpace U := by
  dsimp
  have hZ2 : ∀ a b : ZMod 2, (a + b) + 1 = (a + 1) + (b + 1) + 1 := by decide
  refine ⟨(isSpace_pass_null_const 1).1, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro f g
    ext x
    exact congrArg Multiplicative.ofAdd
      (hZ2 (Multiplicative.toAdd (f x)) (Multiplicative.toAdd (g x)))
  · intro hU
    have hidemp := congrFun hU.isIdempotent (Multiplicative.ofAdd 0)
    revert hidemp
    decide

/-- Counterexample on `Multiplicative ℕ` showing that Equation (7) with distinct codomain `T ≠ S`
(`U · (f ⊕_S g) = U · ((U · f) ⊕_T (U · g))`) can fail even when `S`, `T`, and `U` are all spaces
and `U` is a morphism from `S` to `T`: take `S = pass`, `T n = n % 2`, `U n = min n 1`, and
`f = g = const 1`. -/
theorem eq7_distinct_codomain_counterexample :
    let S : DataOp (Multiplicative ℕ) := DataOp.pass
    let T : DataOp (Multiplicative ℕ) :=
      fun x => Multiplicative.ofAdd (Multiplicative.toAdd x % 2)
    let U : DataOp (Multiplicative ℕ) :=
      fun x => Multiplicative.ofAdd (min (Multiplicative.toAdd x) 1)
    let f : DataOp (Multiplicative ℕ) := DataOp.const (Multiplicative.ofAdd 1)
    let g : DataOp (Multiplicative ℕ) := DataOp.const (Multiplicative.ofAdd 1)
    IsSpace S ∧ IsSpace T ∧ IsSpace U ∧ IsMorphism S T U ∧
      U * morphAdd S f g ≠ U * morphAdd T (U * f) (U * g) := by
  dsimp
  refine ⟨(isSpace_pass_null_const 1).1, ?_, ?_, ⟨rfl, ?_⟩, ?_⟩
  · intro X Y
    refine ⟨congrArg Multiplicative.ofAdd ?_, congrArg Multiplicative.ofAdd ?_⟩ <;>
      simp only [toAdd_mul, toAdd_ofAdd] <;> omega
  · intro X Y
    refine ⟨congrArg Multiplicative.ofAdd ?_, congrArg Multiplicative.ofAdd ?_⟩ <;>
      simp only [toAdd_mul, toAdd_ofAdd] <;> omega
  · ext X
    change Multiplicative.ofAdd (min (Multiplicative.toAdd X) 1 % 2) =
      Multiplicative.ofAdd (min (Multiplicative.toAdd X) 1)
    apply congrArg Multiplicative.ofAdd
    omega
  · intro hEq
    have h1 := congrFun hEq 1
    change Multiplicative.ofAdd (min (Multiplicative.toAdd (Multiplicative.ofAdd 1 *
        Multiplicative.ofAdd 1)) 1) =
      Multiplicative.ofAdd (min ((Multiplicative.toAdd
        (Multiplicative.ofAdd (min (Multiplicative.toAdd (Multiplicative.ofAdd 1)) 1) *
          Multiplicative.ofAdd (min (Multiplicative.toAdd (Multiplicative.ofAdd 1)) 1))) % 2) 1)
      at h1
    have h2 := congrArg Multiplicative.toAdd h1
    simp only [toAdd_ofAdd, toAdd_mul] at h2
    omega

end Morphisms

end Papers.arxiv_2508_14271
