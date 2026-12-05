module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Li, Yanyong Hong, "Infinite-dimensional
   pre-Lie bialgebras via affinization of pre-Novikov bialgebras", arXiv:2507.00492,
   https://arxiv.org/abs/2507.00492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Novikov
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Pre-Novikov Algebras, Right Novikov Dialgebras, Laurent Gradings, and Coalgebra Predicates

Core algebraic and coalgebraic carriers for `arXiv:2507.00492` (*Infinite-dimensional pre-Lie
bialgebras via affinization of pre-Novikov bialgebras* by Yue Li and Yanyong Hong), proved under
standard Lean axioms over arbitrary commutative base rings:

1. **Pre-Novikov rings, algebras, and associated Novikov algebras**: `PreNovikovRing`,
   `PreNovikovAlgebra`, `circ`, `symmDot`, `symmStar`, `IsPreNovikovPair`, and `AssocNovikov A`.
2. **Right Novikov dialgebras**: `RightNovikovDialgebraRing`, `RightNovikovDialgebra`,
   `IsRightNovikovDialgebraPair`, and the specialization bridge `DialgebraOfRightNovikov B`.
3. **`ℤ`-gradings and the Laurent right Novikov algebra**: `gradedProj`, `tensorGrading`,
   `trivialGrading`, and the `ℤ`-graded Laurent right Novikov algebra `LaurentRightNovikov R`.
4. **Triple-tensor operators and coalgebra predicates**: `coassocLeft`, `coassocRight`, `swap12`,
   `swap23`, `swap13`, `IsPreNovikovCoalgebra`, `IsRightNovikovCodialgebra`,
   `IsRightNovikovCoalgebra`, and `IsPreLieCoalgebra`.

## Main declarations

- `Papers.arxiv_2507_00492.PreNovikovRing`, `Papers.arxiv_2507_00492.PreNovikovAlgebra`,
  `Papers.arxiv_2507_00492.IsPreNovikovPair`, `Papers.arxiv_2507_00492.AssocNovikov`
- `Papers.arxiv_2507_00492.RightNovikovDialgebraRing`,
  `Papers.arxiv_2507_00492.RightNovikovDialgebra`,
  `Papers.arxiv_2507_00492.IsRightNovikovDialgebraPair`,
  `Papers.arxiv_2507_00492.DialgebraOfRightNovikov`
- `Papers.arxiv_2507_00492.gradedProj`, `Papers.arxiv_2507_00492.tensorGrading`,
  `Papers.arxiv_2507_00492.tensorGradingPieceEquiv`, `Papers.arxiv_2507_00492.trivialGrading`,
  `Papers.arxiv_2507_00492.LaurentRightNovikov`, `Papers.arxiv_2507_00492.laurentGrading`,
  `Papers.arxiv_2507_00492.laurentRightNovikovGrading`
- `Papers.arxiv_2507_00492.coassocLeft`, `Papers.arxiv_2507_00492.coassocRight`,
  `Papers.arxiv_2507_00492.IsPreNovikovCoalgebra`,
  `Papers.arxiv_2507_00492.IsRightNovikovCodialgebra`,
  `Papers.arxiv_2507_00492.IsRightNovikovCoalgebra`,
  `Papers.arxiv_2507_00492.IsPreLieCoalgebra`

## Source correspondence

- `Aff-pre-Nov-bialgebra-Li-Hong-7-1.tex` (`arXiv:2507.00492v1`):
  `\label{pNov}`, `\label{RN-di1}`–`\label{RN-di4}`,
  `\label{RNov-Codialg-1}`–`\label{RNov-Codialg-4}`, `\label{co-pL}`.
- Implementation note on `\label{RNov-Codialg-3}`–`\label{RNov-Codialg-4}` (lines 688–689):
  `\da(b)` is a minor typographical slip for the coproduct map `\da` (`\Delta_\alpha`), formalized
  using `Δa`.
-/

@[expose] public section

namespace Papers.arxiv_2507_00492

open TensorProduct
open scoped TensorProduct DirectSum LaurentPolynomial

/-! ### 1. Pre-Novikov Rings, Algebras, and Associated Novikov Algebra -/

/-- A *pre-Novikov ring* is an additive commutative group `A` equipped with two bi-additive binary
operations `prec` (`◁`) and `succ` (`▷`) satisfying the four pre-Novikov identities with respect to
`a ∘ b = prec a b + succ a b`. -/
@[ext]
class PreNovikovRing (A : Type*) extends AddCommGroup A where
  /-- Left-triangle binary operation `a ◁ b`. -/
  prec : A → A → A
  /-- Right-triangle binary operation `a ▷ b`. -/
  succ : A → A → A
  /-- Right distributivity of `prec` over addition. -/
  add_prec (a b c : A) : prec (a + b) c = prec a c + prec b c
  /-- Left distributivity of `prec` over addition. -/
  prec_add (a b c : A) : prec a (b + c) = prec a b + prec a c
  /-- Right distributivity of `succ` over addition. -/
  add_succ (a b c : A) : succ (a + b) c = succ a c + succ b c
  /-- Left distributivity of `succ` over addition. -/
  succ_add (a b c : A) : succ a (b + c) = succ a b + succ a c
  /-- First pre-Novikov identity: `a ▷ (b ▷ c) = (a ∘ b) ▷ c + b ▷ (a ▷ c) - (b ∘ a) ▷ c`. -/
  succ_succ (a b c : A) : succ a (succ b c) =
    succ (prec a b + succ a b) c + succ b (succ a c) - succ (prec b a + succ b a) c
  /-- Second pre-Novikov identity: `a ▷ (b ◁ c) = (a ▷ b) ◁ c + b ◁ (a ∘ c) - (b ◁ a) ◁ c`. -/
  succ_prec (a b c : A) : succ a (prec b c) =
    prec (succ a b) c + prec b (prec a c + succ a c) - prec (prec b a) c
  /-- Third pre-Novikov identity: `(a ∘ b) ▷ c = (a ▷ c) ◁ b`. -/
  circ_succ_eq_succ_prec (a b c : A) : succ (prec a b + succ a b) c = prec (succ a c) b
  /-- Fourth pre-Novikov identity: `(a ◁ b) ◁ c = (a ◁ c) ◁ b`. -/
  prec_right_comm (a b c : A) : prec (prec a b) c = prec (prec a c) b

attribute [scoped simp, scoped grind =] PreNovikovRing.add_prec PreNovikovRing.prec_add
  PreNovikovRing.add_succ PreNovikovRing.succ_add

/-- A *pre-Novikov `R`-algebra* over a commutative ring `R` is a pre-Novikov ring carrying an
`R`-module action under which both `prec` and `succ` are `R`-bilinear. -/
@[ext]
class PreNovikovAlgebra (R A : Type*) [CommRing R] [PreNovikovRing A] extends Module R A where
  /-- Left `R`-linearity of `prec`. -/
  smul_prec (r : R) (a b : A) : PreNovikovRing.prec (r • a) b = r • PreNovikovRing.prec a b
  /-- Right `R`-linearity of `prec`. -/
  prec_smul (r : R) (a b : A) : PreNovikovRing.prec a (r • b) = r • PreNovikovRing.prec a b
  /-- Left `R`-linearity of `succ`. -/
  smul_succ (r : R) (a b : A) : PreNovikovRing.succ (r • a) b = r • PreNovikovRing.succ a b
  /-- Right `R`-linearity of `succ`. -/
  succ_smul (r : R) (a b : A) : PreNovikovRing.succ a (r • b) = r • PreNovikovRing.succ a b

attribute [scoped simp, scoped grind =] PreNovikovAlgebra.smul_prec PreNovikovAlgebra.prec_smul
  PreNovikovAlgebra.smul_succ PreNovikovAlgebra.succ_smul

open PreNovikovRing PreNovikovAlgebra

section PreNovikovOps
variable {A : Type*} [PreNovikovRing A]

/-- Associated total product `a ∘ b = prec a b + succ a b` on a pre-Novikov ring. -/
def circ (a b : A) : A := prec a b + succ a b
theorem circ_def (a b : A) : circ a b = prec a b + succ a b := rfl

/-- Auxiliary binary operation `a ⊙ b = succ a b + prec b a` on a pre-Novikov ring. -/
def symmDot (a b : A) : A := succ a b + prec b a
theorem symmDot_def (a b : A) : symmDot a b = succ a b + prec b a := rfl

/-- Symmetrized total product `a ⋆ b = circ a b + circ b a` on a pre-Novikov ring. -/
def symmStar (a b : A) : A := circ a b + circ b a
theorem symmStar_def (a b : A) : symmStar a b = circ a b + circ b a := rfl
theorem symmStar_comm (a b : A) : symmStar a b = symmStar b a := add_comm _ _

@[simp, grind =] theorem zero_prec (b : A) : prec 0 b = 0 := by
  have h := add_prec 0 0 b; rw [zero_add] at h; grind
@[simp, grind =] theorem prec_zero (a : A) : prec a 0 = 0 := by
  have h := prec_add a 0 0; rw [zero_add] at h; grind
@[simp, grind =] theorem zero_succ (b : A) : succ 0 b = 0 := by
  have h := add_succ 0 0 b; rw [zero_add] at h; grind
@[simp, grind =] theorem succ_zero (a : A) : succ a 0 = 0 := by
  have h := succ_add a 0 0; rw [zero_add] at h; grind
@[simp, grind =] theorem neg_prec (a b : A) : prec (-a) b = -prec a b :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_prec, neg_add_cancel, zero_prec]
@[simp, grind =] theorem prec_neg (a b : A) : prec a (-b) = -prec a b :=
  eq_neg_of_add_eq_zero_left <| by rw [← prec_add, neg_add_cancel, prec_zero]
@[simp, grind =] theorem neg_succ (a b : A) : succ (-a) b = -succ a b :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_succ, neg_add_cancel, zero_succ]
@[simp, grind =] theorem succ_neg (a b : A) : succ a (-b) = -succ a b :=
  eq_neg_of_add_eq_zero_left <| by rw [← succ_add, neg_add_cancel, succ_zero]
@[simp, grind =] theorem sub_prec (a b c : A) : prec (a - b) c = prec a c - prec b c := by
  rw [sub_eq_add_neg, add_prec, neg_prec, ← sub_eq_add_neg]
@[simp, grind =] theorem prec_sub (a b c : A) : prec a (b - c) = prec a b - prec a c := by
  rw [sub_eq_add_neg, prec_add, prec_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem sub_succ (a b c : A) : succ (a - b) c = succ a c - succ b c := by
  rw [sub_eq_add_neg, add_succ, neg_succ, ← sub_eq_add_neg]
@[simp, grind =] theorem succ_sub (a b c : A) : succ a (b - c) = succ a b - succ a c := by
  rw [sub_eq_add_neg, succ_add, succ_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem nsmul_prec (n : ℕ) (a b : A) : prec (n • a) b = n • prec a b :=
  (AddMonoidHom.mk' (fun x ↦ prec x b) (fun x y ↦ add_prec x y b)).map_nsmul n a
@[simp, grind =] theorem prec_nsmul (n : ℕ) (a b : A) : prec a (n • b) = n • prec a b :=
  (AddMonoidHom.mk' (fun y ↦ prec a y) (fun x y ↦ prec_add a x y)).map_nsmul n b
@[simp, grind =] theorem nsmul_succ (n : ℕ) (a b : A) : succ (n • a) b = n • succ a b :=
  (AddMonoidHom.mk' (fun x ↦ succ x b) (fun x y ↦ add_succ x y b)).map_nsmul n a
@[simp, grind =] theorem succ_nsmul (n : ℕ) (a b : A) : succ a (n • b) = n • succ a b :=
  (AddMonoidHom.mk' (fun y ↦ succ a y) (fun x y ↦ succ_add a x y)).map_nsmul n b

/-- Every pre-Novikov ring is canonically a pre-Novikov `ℤ`-algebra. -/
instance PreNovikovRing.instPreNovikovAlgebraInt : PreNovikovAlgebra ℤ A where
  smul_prec z a b := (AddMonoidHom.mk' (fun x ↦ prec x b) (fun x y ↦ add_prec x y b)).map_zsmul z a
  prec_smul z a b := (AddMonoidHom.mk' (fun y ↦ prec a y) (fun x y ↦ prec_add a x y)).map_zsmul z b
  smul_succ z a b := (AddMonoidHom.mk' (fun x ↦ succ x b) (fun x y ↦ add_succ x y b)).map_zsmul z a
  succ_smul z a b := (AddMonoidHom.mk' (fun y ↦ succ a y) (fun x y ↦ succ_add a x y)).map_zsmul z b

@[grind =] theorem zsmul_prec (z : ℤ) (a b : A) : prec (z • a) b = z • prec a b := smul_prec z a b
@[grind =] theorem prec_zsmul (z : ℤ) (a b : A) : prec a (z • b) = z • prec a b := prec_smul z a b
@[grind =] theorem zsmul_succ (z : ℤ) (a b : A) : succ (z • a) b = z • succ a b := smul_succ z a b
@[grind =] theorem succ_zsmul (z : ℤ) (a b : A) : succ a (z • b) = z • succ a b := succ_smul z a b

@[simp, grind =] theorem zero_circ (b : A) : circ 0 b = 0 := by simp [circ_def]
@[simp, grind =] theorem circ_zero (a : A) : circ a 0 = 0 := by simp [circ_def]
@[simp, grind =] theorem neg_circ (a b : A) : circ (-a) b = -circ a b := by simp [circ_def]; abel
@[simp, grind =] theorem circ_neg (a b : A) : circ a (-b) = -circ a b := by simp [circ_def]; abel
@[simp, grind =] theorem add_circ (a b c : A) : circ (a + b) c = circ a c + circ b c := by
  simp only [circ_def, add_prec, add_succ]; abel
@[simp, grind =] theorem circ_add (a b c : A) : circ a (b + c) = circ a b + circ a c := by
  simp only [circ_def, prec_add, succ_add]; abel
@[simp, grind =] theorem sub_circ (a b c : A) : circ (a - b) c = circ a c - circ b c := by
  simp only [circ_def, sub_prec, sub_succ]; abel
@[simp, grind =] theorem circ_sub (a b c : A) : circ a (b - c) = circ a b - circ a c := by
  simp only [circ_def, prec_sub, succ_sub]; abel
@[simp, grind =] theorem nsmul_circ (n : ℕ) (a b : A) : circ (n • a) b = n • circ a b := by
  simp [circ_def, smul_add]
@[simp, grind =] theorem circ_nsmul (n : ℕ) (a b : A) : circ a (n • b) = n • circ a b := by
  simp [circ_def, smul_add]

@[simp, grind =] theorem zero_symmDot (b : A) : symmDot 0 b = 0 := by simp [symmDot_def]
@[simp, grind =] theorem symmDot_zero (a : A) : symmDot a 0 = 0 := by simp [symmDot_def]
@[simp, grind =] theorem neg_symmDot (a b : A) : symmDot (-a) b = -symmDot a b := by
  simp only [symmDot_def, neg_succ, prec_neg]; abel
@[simp, grind =] theorem symmDot_neg (a b : A) : symmDot a (-b) = -symmDot a b := by
  simp only [symmDot_def, succ_neg, neg_prec]; abel
@[simp, grind =] theorem add_symmDot (a b c : A) : symmDot (a + b) c = symmDot a c + symmDot b c :=
  by simp only [symmDot_def, add_succ, prec_add]; abel
@[simp, grind =] theorem symmDot_add (a b c : A) : symmDot a (b + c) = symmDot a b + symmDot a c :=
  by simp only [symmDot_def, succ_add, add_prec]; abel
@[simp, grind =] theorem sub_symmDot (a b c : A) : symmDot (a - b) c = symmDot a c - symmDot b c :=
  by simp only [symmDot_def, sub_succ, prec_sub]; abel
@[simp, grind =] theorem symmDot_sub (a b c : A) : symmDot a (b - c) = symmDot a b - symmDot a c :=
  by simp only [symmDot_def, succ_sub, sub_prec]; abel
@[simp, grind =] theorem nsmul_symmDot (n : ℕ) (a b : A) : symmDot (n • a) b = n • symmDot a b := by
  simp [symmDot_def, smul_add]
@[simp, grind =] theorem symmDot_nsmul (n : ℕ) (a b : A) : symmDot a (n • b) = n • symmDot a b := by
  simp [symmDot_def, smul_add]

@[simp, grind =] theorem zero_symmStar (b : A) : symmStar 0 b = 0 := by simp [symmStar_def]
@[simp, grind =] theorem symmStar_zero (a : A) : symmStar a 0 = 0 := by simp [symmStar_def]
@[simp, grind =] theorem neg_symmStar (a b : A) : symmStar (-a) b = -symmStar a b := by
  simp only [symmStar_def, neg_circ, circ_neg]; abel
@[simp, grind =] theorem symmStar_neg (a b : A) : symmStar a (-b) = -symmStar a b := by
  simp only [symmStar_def, circ_neg, neg_circ]; abel
@[simp, grind =] theorem add_symmStar (a b c : A) :
    symmStar (a + b) c = symmStar a c + symmStar b c := by simp [symmStar_def]; abel
@[simp, grind =] theorem symmStar_add (a b c : A) :
    symmStar a (b + c) = symmStar a b + symmStar a c := by simp [symmStar_def]; abel
@[simp, grind =] theorem sub_symmStar (a b c : A) :
    symmStar (a - b) c = symmStar a c - symmStar b c := by simp [symmStar_def]; abel
@[simp, grind =] theorem symmStar_sub (a b c : A) :
    symmStar a (b - c) = symmStar a b - symmStar a c := by simp [symmStar_def]; abel
@[simp, grind =] theorem nsmul_symmStar (n : ℕ) (a b : A) :
    symmStar (n • a) b = n • symmStar a b := by simp [symmStar_def, smul_add]
@[simp, grind =] theorem symmStar_nsmul (n : ℕ) (a b : A) :
    symmStar a (n • b) = n • symmStar a b := by simp [symmStar_def, smul_add]

/-- Left-symmetry `(a ∘ b) ∘ c - a ∘ (b ∘ c) = (b ∘ a) ∘ c - b ∘ (a ∘ c)` of `circ`. -/
theorem circ_assoc_symm (a b c : A) :
    circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c) := by
  have h1 := succ_succ a b c; have h2 := succ_prec a b c; have h3 := succ_prec b a c
  simp only [circ_def, add_prec, prec_add, add_succ, succ_add]
  rw [h1, h2, h3]; simp only [prec_add, add_succ]; abel

/-- Right-commutativity `(a ∘ b) ∘ c = (a ∘ c) ∘ b` of `circ` on any pre-Novikov ring. -/
theorem circ_right_comm (a b c : A) : circ (circ a b) c = circ (circ a c) b := by
  simp only [circ_def, add_prec]
  rw [prec_right_comm a b c, circ_succ_eq_succ_prec a b c, ← circ_succ_eq_succ_prec a c b]; abel

end PreNovikovOps

section PreNovikovAlgebraOps
variable {R A : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]

@[simp, grind =] theorem smul_circ (r : R) (a b : A) : circ (r • a) b = r • circ a b := by
  simp [circ_def, smul_add]
@[simp, grind =] theorem circ_smul (r : R) (a b : A) : circ a (r • b) = r • circ a b := by
  simp [circ_def, smul_add]
@[simp, grind =] theorem smul_symmDot (r : R) (a b : A) : symmDot (r • a) b = r • symmDot a b := by
  simp [symmDot_def, smul_add]
@[simp, grind =] theorem symmDot_smul (r : R) (a b : A) : symmDot a (r • b) = r • symmDot a b := by
  simp [symmDot_def, smul_add]
@[simp, grind =] theorem smul_symmStar (r : R) (a b : A) :
    symmStar (r • a) b = r • symmStar a b := by simp [symmStar_def, smul_add]
@[simp, grind =] theorem symmStar_smul (r : R) (a b : A) :
    symmStar a (r • b) = r • symmStar a b := by simp [symmStar_def, smul_add]

@[grind =] theorem zsmul_circ {B : Type*} [PreNovikovRing B] (z : ℤ) (a b : B) :
    circ (z • a) b = z • circ a b := smul_circ z a b
@[grind =] theorem circ_zsmul {B : Type*} [PreNovikovRing B] (z : ℤ) (a b : B) :
    circ a (z • b) = z • circ a b := circ_smul z a b
@[grind =] theorem zsmul_symmDot {B : Type*} [PreNovikovRing B] (z : ℤ) (a b : B) :
    symmDot (z • a) b = z • symmDot a b := smul_symmDot z a b
@[grind =] theorem symmDot_zsmul {B : Type*} [PreNovikovRing B] (z : ℤ) (a b : B) :
    symmDot a (z • b) = z • symmDot a b := symmDot_smul z a b
@[grind =] theorem zsmul_symmStar {B : Type*} [PreNovikovRing B] (z : ℤ) (a b : B) :
    symmStar (z • a) b = z • symmStar a b := smul_symmStar z a b
@[grind =] theorem symmStar_zsmul {B : Type*} [PreNovikovRing B] (z : ℤ) (a b : B) :
    symmStar a (z • b) = z • symmStar a b := symmStar_smul z a b

variable (R A)

/-- Bundled `R`-bilinear map `(a, b) ↦ prec a b` on a pre-Novikov `R`-algebra. -/
def precBilin : A →ₗ[R] A →ₗ[R] A where
  toFun a := ⟨⟨fun b ↦ prec a b, fun b c ↦ prec_add a b c⟩, fun r b ↦ prec_smul r a b⟩
  map_add' a b := by ext c; exact add_prec a b c
  map_smul' r a := by ext c; exact smul_prec r a c

/-- Bundled `R`-bilinear map `(a, b) ↦ succ a b` on a pre-Novikov `R`-algebra. -/
def succBilin : A →ₗ[R] A →ₗ[R] A where
  toFun a := ⟨⟨fun b ↦ succ a b, fun b c ↦ succ_add a b c⟩, fun r b ↦ succ_smul r a b⟩
  map_add' a b := by ext c; exact add_succ a b c
  map_smul' r a := by ext c; exact smul_succ r a c

@[simp, grind =] theorem precBilin_apply (a b : A) : precBilin R A a b = prec a b := rfl
@[simp, grind =] theorem succBilin_apply (a b : A) : succBilin R A a b = succ a b := rfl

/-- Bundled `R`-bilinear map `(a, b) ↦ circ a b` (`= precBilin R A + succBilin R A`). -/
def circBilin : A →ₗ[R] A →ₗ[R] A := precBilin R A + succBilin R A
theorem circBilin_def : circBilin R A = precBilin R A + succBilin R A := rfl
@[simp, grind =] theorem circBilin_apply (a b : A) : circBilin R A a b = circ a b := rfl

/-- Bundled `R`-bilinear map `(a, b) ↦ symmDot a b`. -/
def symmDotBilin : A →ₗ[R] A →ₗ[R] A := succBilin R A + (precBilin R A).flip
theorem symmDotBilin_def : symmDotBilin R A = succBilin R A + (precBilin R A).flip := rfl
@[simp, grind =] theorem symmDotBilin_apply (a b : A) : symmDotBilin R A a b = symmDot a b := rfl

/-- Bundled `R`-bilinear map `(a, b) ↦ symmStar a b`. -/
def symmStarBilin : A →ₗ[R] A →ₗ[R] A := circBilin R A + (circBilin R A).flip
theorem symmStarBilin_def : symmStarBilin R A = circBilin R A + (circBilin R A).flip := rfl
@[simp, grind =] theorem symmStarBilin_apply (a b : A) :
    symmStarBilin R A a b = symmStar a b := rfl

/-- Left multiplication operator `L_◁ : a ↦ (b ↦ prec a b)`. -/
def lPrec : A →ₗ[R] Module.End R A := precBilin R A
/-- Right multiplication operator `R_◁ : a ↦ (b ↦ prec b a)`. -/
def rPrec : A →ₗ[R] Module.End R A := (precBilin R A).flip
/-- Left multiplication operator `L_▷ : a ↦ (b ↦ succ a b)`. -/
def lSucc : A →ₗ[R] Module.End R A := succBilin R A
/-- Right multiplication operator `R_▷ : a ↦ (b ↦ succ b a)`. -/
def rSucc : A →ₗ[R] Module.End R A := (succBilin R A).flip
/-- Left multiplication operator `L_∘ : a ↦ (b ↦ circ a b)`. -/
def lCirc : A →ₗ[R] Module.End R A := circBilin R A
/-- Right multiplication operator `R_∘ : a ↦ (b ↦ circ b a)`. -/
def rCirc : A →ₗ[R] Module.End R A := (circBilin R A).flip

@[simp, grind =] theorem lPrec_apply (a b : A) : lPrec R A a b = prec a b := rfl
@[simp, grind =] theorem rPrec_apply (a b : A) : rPrec R A a b = prec b a := rfl
@[simp, grind =] theorem lSucc_apply (a b : A) : lSucc R A a b = succ a b := rfl
@[simp, grind =] theorem rSucc_apply (a b : A) : rSucc R A a b = succ b a := rfl
@[simp, grind =] theorem lCirc_apply (a b : A) : lCirc R A a b = circ a b := rfl
@[simp, grind =] theorem rCirc_apply (a b : A) : rCirc R A a b = circ b a := rfl

/-- The associated bilinear product `circBilin R A` is left-symmetric. -/
theorem isLeftSymmetric_circBilin : LinearMap.IsLeftSymmetric (circBilin R A) :=
  fun a b c ↦ circ_assoc_symm a b c

end PreNovikovAlgebraOps

section PreNovikovPair
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Predicate asserting that two `R`-bilinear maps `precMap` and `succMap` on an `R`-module `A`
satisfy the four pre-Novikov algebra identities. -/
def IsPreNovikovPair (precMap succMap : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ a b c : A, succMap a (succMap b c) = succMap (precMap a b + succMap a b) c +
    succMap b (succMap a c) - succMap (precMap b a + succMap b a) c) ∧
  (∀ a b c : A, succMap a (precMap b c) = precMap (succMap a b) c +
    precMap b (precMap a c + succMap a c) - precMap (precMap b a) c) ∧
  (∀ a b c : A, succMap (precMap a b + succMap a b) c = precMap (succMap a c) b) ∧
  (∀ a b c : A, precMap (precMap a b) c = precMap (precMap a c) b)

theorem isPreNovikovPair_def (precMap succMap : A →ₗ[R] A →ₗ[R] A) :
    IsPreNovikovPair precMap succMap ↔
      (∀ a b c : A, succMap a (succMap b c) = succMap (precMap a b + succMap a b) c +
        succMap b (succMap a c) - succMap (precMap b a + succMap b a) c) ∧
      (∀ a b c : A, succMap a (precMap b c) = precMap (succMap a b) c +
        precMap b (precMap a c + succMap a c) - precMap (precMap b a) c) ∧
      (∀ a b c : A, succMap (precMap a b + succMap a b) c = precMap (succMap a c) b) ∧
      (∀ a b c : A, precMap (precMap a b) c = precMap (precMap a c) b) := Iff.rfl

@[simp, grind =] theorem isPreNovikovPair_iff (precMap succMap : A →ₗ[R] A →ₗ[R] A) :
    IsPreNovikovPair precMap succMap ↔
      (∀ a b c : A, succMap a (succMap b c) = succMap (precMap a b + succMap a b) c +
        succMap b (succMap a c) - succMap (precMap b a + succMap b a) c) ∧
      (∀ a b c : A, succMap a (precMap b c) = precMap (succMap a b) c +
        precMap b (precMap a c + succMap a c) - precMap (precMap b a) c) ∧
      (∀ a b c : A, succMap (precMap a b + succMap a b) c = precMap (succMap a c) b) ∧
      (∀ a b c : A, precMap (precMap a b) c = precMap (precMap a c) b) := Iff.rfl

/-- Construct a `PreNovikovRing` structure on `A` from `IsPreNovikovPair`. -/
@[instance_reducible]
def preNovikovRingOfPair {precMap succMap : A →ₗ[R] A →ₗ[R] A}
    (h : IsPreNovikovPair precMap succMap) : PreNovikovRing A where
  prec a b := precMap a b
  succ a b := succMap a b
  add_prec a b c := by simp
  prec_add a b c := by simp
  add_succ a b c := by simp
  succ_add a b c := by simp
  succ_succ := h.1
  succ_prec := h.2.1
  circ_succ_eq_succ_prec := h.2.2.1
  prec_right_comm := h.2.2.2

/-- Construct a `PreNovikovAlgebra R A` structure from `IsPreNovikovPair`. -/
@[instance_reducible]
def preNovikovAlgebraOfPair {precMap succMap : A →ₗ[R] A →ₗ[R] A}
    (h : IsPreNovikovPair precMap succMap) :
    @PreNovikovAlgebra R A _ (preNovikovRingOfPair h) :=
  @PreNovikovAlgebra.mk R A _ (preNovikovRingOfPair h) inferInstance
    (fun r a b ↦ by change precMap (r • a) b = r • precMap a b; simp)
    (fun r a b ↦ by change precMap a (r • b) = r • precMap a b; simp)
    (fun r a b ↦ by change succMap (r • a) b = r • succMap a b; simp)
    (fun r a b ↦ by change succMap a (r • b) = r • succMap a b; simp)

end PreNovikovPair

/-- The bundled operations `(precBilin R A, succBilin R A)` satisfy `IsPreNovikovPair`. -/
theorem PreNovikovAlgebra.isPreNovikovPair (R A : Type*) [CommRing R] [PreNovikovRing A]
    [PreNovikovAlgebra R A] : IsPreNovikovPair (precBilin R A) (succBilin R A) :=
  ⟨succ_succ, succ_prec, circ_succ_eq_succ_prec, prec_right_comm⟩

/-- Type wrapper equipping a pre-Novikov ring `A` with its associated left Novikov multiplication
`x * y = circ x.val y.val`. -/
@[ext] structure AssocNovikov (A : Type*) where
  /-- Underlying element of `A`. -/
  val : A

section AssocNovikovInstances
variable {R A : Type*}

instance [Zero A] : Zero (AssocNovikov A) := ⟨⟨0⟩⟩
instance [Zero A] : Inhabited (AssocNovikov A) := ⟨0⟩
instance [Add A] : Add (AssocNovikov A) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance [Neg A] : Neg (AssocNovikov A) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance [Sub A] : Sub (AssocNovikov A) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance {S : Type*} [SMul S A] : SMul S (AssocNovikov A) := ⟨fun s x ↦ ⟨s • x.val⟩⟩
instance [PreNovikovRing A] : Mul (AssocNovikov A) := ⟨fun x y ↦ ⟨circ x.val y.val⟩⟩
@[simp, grind =] theorem AssocNovikov.zero_val [Zero A] : (0 : AssocNovikov A).val = 0 := rfl
@[simp, grind =] theorem AssocNovikov.add_val [Add A] (x y : AssocNovikov A) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem AssocNovikov.neg_val [Neg A] (x : AssocNovikov A) : (-x).val = -x.val :=
  rfl
@[simp, grind =] theorem AssocNovikov.sub_val [Sub A] (x y : AssocNovikov A) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem AssocNovikov.smul_val {S : Type*} [SMul S A] (s : S)
    (x : AssocNovikov A) : (s • x).val = s • x.val := rfl
@[simp, grind =] theorem AssocNovikov.mul_val [PreNovikovRing A] (x y : AssocNovikov A) :
    (x * y).val = circ x.val y.val := rfl

instance [AddCommGroup A] : AddCommGroup (AssocNovikov A) :=
  Function.Injective.addCommGroup AssocNovikov.val (fun _ _ ↦ AssocNovikov.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [CommRing R] [AddCommGroup A] [Module R A] : Module R (AssocNovikov A) :=
  Function.Injective.module R ⟨⟨AssocNovikov.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ AssocNovikov.ext) (fun _ _ ↦ rfl)
instance [Nontrivial A] : Nontrivial (AssocNovikov A) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne A
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg AssocNovikov.val h)⟩⟩

/-- Canonical `R`-linear equivalence wrapping `A` into `AssocNovikov A`. -/
def ofAssocNovikov (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    A ≃ₗ[R] AssocNovikov A :=
  { toFun := AssocNovikov.mk, invFun := AssocNovikov.val,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical `R`-linear equivalence unwrapping `AssocNovikov A` to `A`. -/
def toAssocNovikov (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    AssocNovikov A ≃ₗ[R] A := (ofAssocNovikov R A).symm

section AssocNovikovEquivSimp
variable [CommRing R] [AddCommGroup A] [Module R A]
@[simp, grind =] theorem val_ofAssocNovikov (a : A) : (ofAssocNovikov R A a).val = a := rfl
@[simp, grind =] theorem toAssocNovikov_apply (x : AssocNovikov A) :
    toAssocNovikov R A x = x.val := rfl
@[simp, grind =] theorem toAssocNovikov_ofAssocNovikov (a : A) :
    toAssocNovikov R A (ofAssocNovikov R A a) = a := rfl
@[simp, grind =] theorem ofAssocNovikov_val (x : AssocNovikov A) : ofAssocNovikov R A x.val = x :=
  rfl
@[grind =] theorem ofAssocNovikov_toAssocNovikov (x : AssocNovikov A) :
    ofAssocNovikov R A (toAssocNovikov R A x) = x := rfl
end AssocNovikovEquivSimp

instance [PreNovikovRing A] : NonUnitalNonAssocRing (AssocNovikov A) where
  __ := (inferInstance : AddCommGroup (AssocNovikov A))
  left_distrib _ _ _ := AssocNovikov.ext <| by simp
  right_distrib _ _ _ := AssocNovikov.ext <| by simp
  zero_mul _ := AssocNovikov.ext <| by simp
  mul_zero _ := AssocNovikov.ext <| by simp

/-- `AssocNovikov A` is a `LeftPreLieRing` under `circ`. -/
instance [PreNovikovRing A] : LeftPreLieRing (AssocNovikov A) where
  assoc_symm' x y z := AssocNovikov.ext <| circ_assoc_symm x.val y.val z.val

/-- `AssocNovikov A` is a `LeftNovikovRing` under `circ`. -/
instance [PreNovikovRing A] : LeftNovikovRing (AssocNovikov A) where
  mul_right_comm' x y z := AssocNovikov.ext <| circ_right_comm x.val y.val z.val

section AssocNovikovAlg
variable [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]
instance : IsScalarTower R (AssocNovikov A) (AssocNovikov A) :=
  ⟨fun r x y ↦ AssocNovikov.ext <| smul_circ r x.val y.val⟩
instance : SMulCommClass R (AssocNovikov A) (AssocNovikov A) :=
  ⟨fun r x y ↦ AssocNovikov.ext <| (circ_smul r x.val y.val).symm⟩
instance : LeftPreLieAlgebra R (AssocNovikov A) where
/-- For any `PreNovikovAlgebra R A`, `AssocNovikov A` is a `LeftNovikovAlgebra R`. -/
instance : LeftNovikovAlgebra R (AssocNovikov A) where
end AssocNovikovAlg

end AssocNovikovInstances

/-! ### 2. Right Novikov Dialgebras and Bridge from Right Novikov Algebras -/

/-- A *right Novikov dialgebra ring* is an additive commutative group `B` equipped with two
bi-additive binary operations `barLeft` (`⊣`) and `barRight` (`⊢`) satisfying the six right
Novikov dialgebra compatibility identities. -/
@[ext]
class RightNovikovDialgebraRing (B : Type*) extends AddCommGroup B where
  /-- Left bar operation `x ⊣ y`. -/
  barLeft : B → B → B
  /-- Right bar operation `x ⊢ y`. -/
  barRight : B → B → B
  /-- Right distributivity of `barLeft` over addition. -/
  add_barLeft (x y z : B) : barLeft (x + y) z = barLeft x z + barLeft y z
  /-- Left distributivity of `barLeft` over addition. -/
  barLeft_add (x y z : B) : barLeft x (y + z) = barLeft x y + barLeft x z
  /-- Right distributivity of `barRight` over addition. -/
  add_barRight (x y z : B) : barRight (x + y) z = barRight x z + barRight y z
  /-- Left distributivity of `barRight` over addition. -/
  barRight_add (x y z : B) : barRight x (y + z) = barRight x y + barRight x z
  /-- Left-commutativity of `barRight`: `x ⊢ (y ⊢ z) = y ⊢ (x ⊢ z)`. -/
  barRight_left_comm (x y z : B) : barRight x (barRight y z) = barRight y (barRight x z)
  /-- Mixed left-commutativity: `x ⊢ (y ⊣ z) = y ⊣ (x ⊣ z)`. -/
  barRight_barLeft (x y z : B) : barRight x (barLeft y z) = barLeft y (barLeft x z)
  /-- Left bar-difference annihilation: `(x ⊢ y - x ⊣ y) ⊢ z = 0`. -/
  sub_barRight_zero (x y z : B) : barRight (barRight x y - barLeft x y) z = 0
  /-- Right bar-difference annihilation: `x ⊣ (y ⊢ z - y ⊣ z) = 0`. -/
  barLeft_sub_zero (x y z : B) : barLeft x (barRight y z - barLeft y z) = 0
  /-- Right-bar right-pre-Lie dialgebra law:
  `x ⊢ (y ⊢ z - z ⊣ y) = (x ⊢ y) ⊢ z - (x ⊢ z) ⊣ y`. -/
  barRight_sub_barLeft (x y z : B) :
    barRight x (barRight y z - barLeft z y) = barRight (barRight x y) z - barLeft (barRight x z) y
  /-- Left-bar right-pre-Lie dialgebra law:
  `x ⊣ (y ⊢ z - z ⊣ y) = (x ⊣ y) ⊣ z - (x ⊣ z) ⊣ y`. -/
  barLeft_sub_barLeft (x y z : B) :
    barLeft x (barRight y z - barLeft z y) = barLeft (barLeft x y) z - barLeft (barLeft x z) y

attribute [scoped simp, scoped grind =] RightNovikovDialgebraRing.add_barLeft
  RightNovikovDialgebraRing.barLeft_add RightNovikovDialgebraRing.add_barRight
  RightNovikovDialgebraRing.barRight_add

/-- A *right Novikov `R`-dialgebra* over a commutative ring `R` is a right Novikov dialgebra ring
carrying an `R`-module structure under which `barLeft` and `barRight` are `R`-bilinear. -/
@[ext]
class RightNovikovDialgebra (R B : Type*) [CommRing R] [RightNovikovDialgebraRing B]
    extends Module R B where
  /-- Left `R`-linearity of `barLeft`. -/
  smul_barLeft (r : R) (x y : B) :
    RightNovikovDialgebraRing.barLeft (r • x) y = r • RightNovikovDialgebraRing.barLeft x y
  /-- Right `R`-linearity of `barLeft`. -/
  barLeft_smul (r : R) (x y : B) :
    RightNovikovDialgebraRing.barLeft x (r • y) = r • RightNovikovDialgebraRing.barLeft x y
  /-- Left `R`-linearity of `barRight`. -/
  smul_barRight (r : R) (x y : B) :
    RightNovikovDialgebraRing.barRight (r • x) y = r • RightNovikovDialgebraRing.barRight x y
  /-- Right `R`-linearity of `barRight`. -/
  barRight_smul (r : R) (x y : B) :
    RightNovikovDialgebraRing.barRight x (r • y) = r • RightNovikovDialgebraRing.barRight x y

attribute [scoped simp, scoped grind =] RightNovikovDialgebra.smul_barLeft
  RightNovikovDialgebra.barLeft_smul RightNovikovDialgebra.smul_barRight
  RightNovikovDialgebra.barRight_smul

open RightNovikovDialgebraRing RightNovikovDialgebra

section DialgebraOps
variable {B : Type*} [RightNovikovDialgebraRing B]

@[simp, grind =] theorem zero_barLeft (y : B) : barLeft 0 y = 0 := by
  have h := add_barLeft 0 0 y; rw [zero_add] at h; grind
@[simp, grind =] theorem barLeft_zero (x : B) : barLeft x 0 = 0 := by
  have h := barLeft_add x 0 0; rw [zero_add] at h; grind
@[simp, grind =] theorem zero_barRight (y : B) : barRight 0 y = 0 := by
  have h := add_barRight 0 0 y; rw [zero_add] at h; grind
@[simp, grind =] theorem barRight_zero (x : B) : barRight x 0 = 0 := by
  have h := barRight_add x 0 0; rw [zero_add] at h; grind
@[simp, grind =] theorem neg_barLeft (x y : B) : barLeft (-x) y = -barLeft x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_barLeft, neg_add_cancel, zero_barLeft]
@[simp, grind =] theorem barLeft_neg (x y : B) : barLeft x (-y) = -barLeft x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← barLeft_add, neg_add_cancel, barLeft_zero]
@[simp, grind =] theorem neg_barRight (x y : B) : barRight (-x) y = -barRight x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← add_barRight, neg_add_cancel, zero_barRight]
@[simp, grind =] theorem barRight_neg (x y : B) : barRight x (-y) = -barRight x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← barRight_add, neg_add_cancel, barRight_zero]
@[simp, grind =] theorem sub_barLeft (x y z : B) : barLeft (x - y) z = barLeft x z - barLeft y z :=
  by rw [sub_eq_add_neg, add_barLeft, neg_barLeft, ← sub_eq_add_neg]
@[simp, grind =] theorem barLeft_sub (x y z : B) : barLeft x (y - z) = barLeft x y - barLeft x z :=
  by rw [sub_eq_add_neg, barLeft_add, barLeft_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem sub_barRight (x y z : B) :
    barRight (x - y) z = barRight x z - barRight y z := by
  rw [sub_eq_add_neg, add_barRight, neg_barRight, ← sub_eq_add_neg]
@[simp, grind =] theorem barRight_sub (x y z : B) :
    barRight x (y - z) = barRight x y - barRight x z := by
  rw [sub_eq_add_neg, barRight_add, barRight_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem nsmul_barLeft (n : ℕ) (x y : B) : barLeft (n • x) y = n • barLeft x y :=
  (AddMonoidHom.mk' (fun a ↦ barLeft a y) (fun a b ↦ add_barLeft a b y)).map_nsmul n x
@[simp, grind =] theorem barLeft_nsmul (n : ℕ) (x y : B) : barLeft x (n • y) = n • barLeft x y :=
  (AddMonoidHom.mk' (fun b ↦ barLeft x b) (fun a b ↦ barLeft_add x a b)).map_nsmul n y
@[simp, grind =] theorem nsmul_barRight (n : ℕ) (x y : B) : barRight (n • x) y = n • barRight x y :=
  (AddMonoidHom.mk' (fun a ↦ barRight a y) (fun a b ↦ add_barRight a b y)).map_nsmul n x
@[simp, grind =] theorem barRight_nsmul (n : ℕ) (x y : B) : barRight x (n • y) = n • barRight x y :=
  (AddMonoidHom.mk' (fun b ↦ barRight x b) (fun a b ↦ barRight_add x a b)).map_nsmul n y

/-- Every right Novikov dialgebra ring is canonically a right Novikov `ℤ`-dialgebra. -/
instance RightNovikovDialgebraRing.instRightNovikovDialgebraInt : RightNovikovDialgebra ℤ B where
  smul_barLeft z x y := (AddMonoidHom.mk' (barLeft · y) (add_barLeft · · y)).map_zsmul z x
  barLeft_smul z x y := (AddMonoidHom.mk' (barLeft x ·) (barLeft_add x · ·)).map_zsmul z y
  smul_barRight z x y := (AddMonoidHom.mk' (barRight · y) (add_barRight · · y)).map_zsmul z x
  barRight_smul z x y := (AddMonoidHom.mk' (barRight x ·) (barRight_add x · ·)).map_zsmul z y

@[grind =] theorem zsmul_barLeft (z : ℤ) (x y : B) : barLeft (z • x) y = z • barLeft x y :=
  smul_barLeft z x y
@[grind =] theorem barLeft_zsmul (z : ℤ) (x y : B) : barLeft x (z • y) = z • barLeft x y :=
  barLeft_smul z x y
@[grind =] theorem zsmul_barRight (z : ℤ) (x y : B) : barRight (z • x) y = z • barRight x y :=
  smul_barRight z x y
@[grind =] theorem barRight_zsmul (z : ℤ) (x y : B) : barRight x (z • y) = z • barRight x y :=
  barRight_smul z x y

theorem barRight_barRight_eq_barLeft_barRight (x y z : B) :
    barRight (barRight x y) z = barRight (barLeft x y) z := by
  have h := sub_barRight_zero x y z; rw [sub_barRight, sub_eq_zero] at h; exact h
theorem barLeft_barRight_eq_barLeft_barLeft (x y z : B) :
    barLeft x (barRight y z) = barLeft x (barLeft y z) := by
  have h := barLeft_sub_zero x y z; rw [barLeft_sub, sub_eq_zero] at h; exact h
end DialgebraOps

section DialgebraBilin
variable (R B : Type*) [CommRing R] [RightNovikovDialgebraRing B] [RightNovikovDialgebra R B]

/-- Bundled `R`-bilinear map `(x, y) ↦ barLeft x y` on a right Novikov `R`-dialgebra. -/
def barLeftBilin : B →ₗ[R] B →ₗ[R] B where
  toFun x := ⟨⟨fun y ↦ barLeft x y, fun y z ↦ barLeft_add x y z⟩, fun r y ↦ barLeft_smul r x y⟩
  map_add' x y := by ext z; exact add_barLeft x y z
  map_smul' r x := by ext z; exact smul_barLeft r x z

/-- Bundled `R`-bilinear map `(x, y) ↦ barRight x y` on a right Novikov `R`-dialgebra. -/
def barRightBilin : B →ₗ[R] B →ₗ[R] B where
  toFun x := ⟨⟨fun y ↦ barRight x y, fun y z ↦ barRight_add x y z⟩, fun r y ↦ barRight_smul r x y⟩
  map_add' x y := by ext z; exact add_barRight x y z
  map_smul' r x := by ext z; exact smul_barRight r x z

@[simp, grind =] theorem barLeftBilin_apply (x y : B) : barLeftBilin R B x y = barLeft x y := rfl
@[simp, grind =] theorem barRightBilin_apply (x y : B) : barRightBilin R B x y = barRight x y := rfl
end DialgebraBilin

section DialgebraPair
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

/-- Predicate asserting that two `R`-bilinear maps `barLeftMap` and `barRightMap` on `B` satisfy
the six right Novikov dialgebra identities. -/
def IsRightNovikovDialgebraPair (barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B) : Prop :=
  (∀ x y z : B, barRightMap x (barRightMap y z) = barRightMap y (barRightMap x z)) ∧
  (∀ x y z : B, barRightMap x (barLeftMap y z) = barLeftMap y (barLeftMap x z)) ∧
  (∀ x y z : B, barRightMap (barRightMap x y - barLeftMap x y) z = 0) ∧
  (∀ x y z : B, barLeftMap x (barRightMap y z - barLeftMap y z) = 0) ∧
  (∀ x y z : B, barRightMap x (barRightMap y z - barLeftMap z y) =
    barRightMap (barRightMap x y) z - barLeftMap (barRightMap x z) y) ∧
  (∀ x y z : B, barLeftMap x (barRightMap y z - barLeftMap z y) =
    barLeftMap (barLeftMap x y) z - barLeftMap (barLeftMap x z) y)

theorem isRightNovikovDialgebraPair_def (barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B) :
    IsRightNovikovDialgebraPair barLeftMap barRightMap ↔
      (∀ x y z : B, barRightMap x (barRightMap y z) = barRightMap y (barRightMap x z)) ∧
      (∀ x y z : B, barRightMap x (barLeftMap y z) = barLeftMap y (barLeftMap x z)) ∧
      (∀ x y z : B, barRightMap (barRightMap x y - barLeftMap x y) z = 0) ∧
      (∀ x y z : B, barLeftMap x (barRightMap y z - barLeftMap y z) = 0) ∧
      (∀ x y z : B, barRightMap x (barRightMap y z - barLeftMap z y) =
        barRightMap (barRightMap x y) z - barLeftMap (barRightMap x z) y) ∧
      (∀ x y z : B, barLeftMap x (barRightMap y z - barLeftMap z y) =
        barLeftMap (barLeftMap x y) z - barLeftMap (barLeftMap x z) y) := Iff.rfl

@[simp, grind =] theorem isRightNovikovDialgebraPair_iff
    (barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B) :
    IsRightNovikovDialgebraPair barLeftMap barRightMap ↔
      (∀ x y z : B, barRightMap x (barRightMap y z) = barRightMap y (barRightMap x z)) ∧
      (∀ x y z : B, barRightMap x (barLeftMap y z) = barLeftMap y (barLeftMap x z)) ∧
      (∀ x y z : B, barRightMap (barRightMap x y - barLeftMap x y) z = 0) ∧
      (∀ x y z : B, barLeftMap x (barRightMap y z - barLeftMap y z) = 0) ∧
      (∀ x y z : B, barRightMap x (barRightMap y z - barLeftMap z y) =
        barRightMap (barRightMap x y) z - barLeftMap (barRightMap x z) y) ∧
      (∀ x y z : B, barLeftMap x (barRightMap y z - barLeftMap z y) =
        barLeftMap (barLeftMap x y) z - barLeftMap (barLeftMap x z) y) := Iff.rfl

/-- Construct a `RightNovikovDialgebraRing` from `IsRightNovikovDialgebraPair`. -/
@[instance_reducible]
def rightNovikovDialgebraRingOfPair {barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B}
    (h : IsRightNovikovDialgebraPair barLeftMap barRightMap) : RightNovikovDialgebraRing B where
  barLeft x y := barLeftMap x y
  barRight x y := barRightMap x y
  add_barLeft x y z := by simp
  barLeft_add x y z := by simp
  add_barRight x y z := by simp
  barRight_add x y z := by simp
  barRight_left_comm := h.1
  barRight_barLeft := h.2.1
  sub_barRight_zero := h.2.2.1
  barLeft_sub_zero := h.2.2.2.1
  barRight_sub_barLeft := h.2.2.2.2.1
  barLeft_sub_barLeft := h.2.2.2.2.2

/-- Construct a `RightNovikovDialgebra R B` from `IsRightNovikovDialgebraPair`. -/
@[instance_reducible]
def rightNovikovDialgebraOfPair {barLeftMap barRightMap : B →ₗ[R] B →ₗ[R] B}
    (h : IsRightNovikovDialgebraPair barLeftMap barRightMap) :
    @RightNovikovDialgebra R B _ (rightNovikovDialgebraRingOfPair h) :=
  @RightNovikovDialgebra.mk R B _ (rightNovikovDialgebraRingOfPair h) inferInstance
    (fun r x y ↦ by change barLeftMap (r • x) y = r • barLeftMap x y; simp)
    (fun r x y ↦ by change barLeftMap x (r • y) = r • barLeftMap x y; simp)
    (fun r x y ↦ by change barRightMap (r • x) y = r • barRightMap x y; simp)
    (fun r x y ↦ by change barRightMap x (r • y) = r • barRightMap x y; simp)
end DialgebraPair

/-- `(barLeftBilin R B, barRightBilin R B)` satisfies `IsRightNovikovDialgebraPair`. -/
theorem RightNovikovDialgebra.isRightNovikovDialgebraPair (R B : Type*) [CommRing R]
    [RightNovikovDialgebraRing B] [RightNovikovDialgebra R B] :
    IsRightNovikovDialgebraPair (barLeftBilin R B) (barRightBilin R B) :=
  ⟨barRight_left_comm, barRight_barLeft, sub_barRight_zero, barLeft_sub_zero,
    barRight_sub_barLeft, barLeft_sub_barLeft⟩

/-- Every right Novikov ring gives a right Novikov dialgebra ring with `barLeft = barRight`.
See note [reducible non-instances]. -/
abbrev RightNovikovRing.toRightNovikovDialgebraRing {B : Type*} [RightNovikovRing B] :
    RightNovikovDialgebraRing B where
  barLeft := (· * ·)
  barRight := (· * ·)
  add_barLeft := add_mul
  barLeft_add := mul_add
  add_barRight := add_mul
  barRight_add := mul_add
  barRight_left_comm := RightNovikovRing.mul_left_comm
  barRight_barLeft := RightNovikovRing.mul_left_comm
  sub_barRight_zero x y z := by rw [sub_self, zero_mul]
  barLeft_sub_zero x y z := by rw [sub_self, mul_zero]
  barRight_sub_barLeft x y z := by
    have h := RightPreLieRing.assoc_symm x y z; simp only [associator_apply] at h; rw [mul_sub]
    grind
  barLeft_sub_barLeft x y z := by
    have h := RightPreLieRing.assoc_symm x y z; simp only [associator_apply] at h; rw [mul_sub]
    grind

/-- Every right Novikov `R`-algebra gives a right Novikov `R`-dialgebra with `barLeft = barRight`.
See note [reducible non-instances]. -/
abbrev RightNovikovAlgebra.toRightNovikovDialgebra {R B : Type*} [CommRing R] [RightNovikovRing B]
    [RightNovikovAlgebra R B] :
    @RightNovikovDialgebra R B _ RightNovikovRing.toRightNovikovDialgebraRing :=
  @RightNovikovDialgebra.mk R B _ RightNovikovRing.toRightNovikovDialgebraRing inferInstance
    smul_mul_assoc mul_smul_comm smul_mul_assoc mul_smul_comm

/-- For any right Novikov `R`-algebra `B`, `(LinearMap.mul R B, LinearMap.mul R B)` satisfies
`IsRightNovikovDialgebraPair`. -/
theorem isRightNovikovDialgebraPair_mul (R B : Type*) [CommRing R] [RightNovikovRing B]
    [RightNovikovAlgebra R B] :
    IsRightNovikovDialgebraPair (LinearMap.mul R B) (LinearMap.mul R B) := by
  let _ : RightNovikovDialgebraRing B := RightNovikovRing.toRightNovikovDialgebraRing
  let _ : RightNovikovDialgebra R B := RightNovikovAlgebra.toRightNovikovDialgebra
  exact RightNovikovDialgebra.isRightNovikovDialgebraPair R B

/-- Type wrapper equipping a right Novikov ring `B` with its canonical `RightNovikovDialgebraRing`
and `RightNovikovDialgebra R` instances (`barLeft = barRight = (· * ·)`). -/
@[ext] structure DialgebraOfRightNovikov (B : Type*) where
  /-- Underlying element of `B`. -/
  val : B

section DialgebraOfRightNovikovInstances
variable {R B : Type*}

instance [Zero B] : Zero (DialgebraOfRightNovikov B) := ⟨⟨0⟩⟩
instance [Zero B] : Inhabited (DialgebraOfRightNovikov B) := ⟨0⟩
instance [Add B] : Add (DialgebraOfRightNovikov B) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance [Neg B] : Neg (DialgebraOfRightNovikov B) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance [Sub B] : Sub (DialgebraOfRightNovikov B) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance {S : Type*} [SMul S B] : SMul S (DialgebraOfRightNovikov B) := ⟨fun s x ↦ ⟨s • x.val⟩⟩
@[simp, grind =] theorem DialgebraOfRightNovikov.zero_val [Zero B] :
    (0 : DialgebraOfRightNovikov B).val = 0 := rfl
@[simp, grind =] theorem DialgebraOfRightNovikov.add_val [Add B]
    (x y : DialgebraOfRightNovikov B) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem DialgebraOfRightNovikov.neg_val [Neg B]
    (x : DialgebraOfRightNovikov B) : (-x).val = -x.val := rfl
@[simp, grind =] theorem DialgebraOfRightNovikov.sub_val [Sub B]
    (x y : DialgebraOfRightNovikov B) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem DialgebraOfRightNovikov.smul_val {S : Type*} [SMul S B] (s : S)
    (x : DialgebraOfRightNovikov B) : (s • x).val = s • x.val := rfl

instance [AddCommGroup B] : AddCommGroup (DialgebraOfRightNovikov B) :=
  Function.Injective.addCommGroup DialgebraOfRightNovikov.val
    (fun _ _ ↦ DialgebraOfRightNovikov.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance [CommRing R] [AddCommGroup B] [Module R B] : Module R (DialgebraOfRightNovikov B) :=
  Function.Injective.module R ⟨⟨DialgebraOfRightNovikov.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ DialgebraOfRightNovikov.ext) (fun _ _ ↦ rfl)
instance [Nontrivial B] : Nontrivial (DialgebraOfRightNovikov B) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne B
  ⟨⟨⟨x⟩, ⟨y⟩, fun h ↦ hxy (congrArg DialgebraOfRightNovikov.val h)⟩⟩

instance [RightNovikovRing B] : RightNovikovDialgebraRing (DialgebraOfRightNovikov B) where
  __ := (inferInstance : AddCommGroup (DialgebraOfRightNovikov B))
  barLeft x y := ⟨x.val * y.val⟩
  barRight x y := ⟨x.val * y.val⟩
  add_barLeft x y z := DialgebraOfRightNovikov.ext <| add_mul x.val y.val z.val
  barLeft_add x y z := DialgebraOfRightNovikov.ext <| mul_add x.val y.val z.val
  add_barRight x y z := DialgebraOfRightNovikov.ext <| add_mul x.val y.val z.val
  barRight_add x y z := DialgebraOfRightNovikov.ext <| mul_add x.val y.val z.val
  barRight_left_comm x y z :=
    DialgebraOfRightNovikov.ext <| RightNovikovRing.mul_left_comm x.val y.val z.val
  barRight_barLeft x y z :=
    DialgebraOfRightNovikov.ext <| RightNovikovRing.mul_left_comm x.val y.val z.val
  sub_barRight_zero _ _ _ := DialgebraOfRightNovikov.ext <| by simp [sub_self]
  barLeft_sub_zero _ _ _ := DialgebraOfRightNovikov.ext <| by simp [sub_self]
  barRight_sub_barLeft x y z := DialgebraOfRightNovikov.ext <|
    RightNovikovRing.toRightNovikovDialgebraRing.barRight_sub_barLeft x.val y.val z.val
  barLeft_sub_barLeft x y z := DialgebraOfRightNovikov.ext <|
    RightNovikovRing.toRightNovikovDialgebraRing.barLeft_sub_barLeft x.val y.val z.val

@[simp, grind =] theorem DialgebraOfRightNovikov.barLeft_val [RightNovikovRing B]
    (x y : DialgebraOfRightNovikov B) : (barLeft x y).val = x.val * y.val := rfl
@[simp, grind =] theorem DialgebraOfRightNovikov.barRight_val [RightNovikovRing B]
    (x y : DialgebraOfRightNovikov B) : (barRight x y).val = x.val * y.val := rfl

instance [CommRing R] [RightNovikovRing B] [RightNovikovAlgebra R B] :
    RightNovikovDialgebra R (DialgebraOfRightNovikov B) where
  smul_barLeft r x y := DialgebraOfRightNovikov.ext <| smul_mul_assoc r x.val y.val
  barLeft_smul r x y := DialgebraOfRightNovikov.ext <| mul_smul_comm r x.val y.val
  smul_barRight r x y := DialgebraOfRightNovikov.ext <| smul_mul_assoc r x.val y.val
  barRight_smul r x y := DialgebraOfRightNovikov.ext <| mul_smul_comm r x.val y.val

/-- Canonical `R`-linear equivalence wrapping `B` into `DialgebraOfRightNovikov B`. -/
def ofDialgebraOfRightNovikov (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B] :
    B ≃ₗ[R] DialgebraOfRightNovikov B :=
  { toFun := DialgebraOfRightNovikov.mk, invFun := DialgebraOfRightNovikov.val,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical `R`-linear equivalence unwrapping `DialgebraOfRightNovikov B` to `B`. -/
def toDialgebraOfRightNovikov (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B] :
    DialgebraOfRightNovikov B ≃ₗ[R] B := (ofDialgebraOfRightNovikov R B).symm

section DialgebraOfRightNovikovEquivSimp
variable [CommRing R] [AddCommGroup B] [Module R B]
@[simp, grind =] theorem val_ofDialgebraOfRightNovikov (b : B) :
    (ofDialgebraOfRightNovikov R B b).val = b := rfl
@[simp, grind =] theorem toDialgebraOfRightNovikov_apply (x : DialgebraOfRightNovikov B) :
    toDialgebraOfRightNovikov R B x = x.val := rfl
@[simp, grind =] theorem toDialgebraOfRightNovikov_ofDialgebraOfRightNovikov (b : B) :
    toDialgebraOfRightNovikov R B (ofDialgebraOfRightNovikov R B b) = b := rfl
@[simp, grind =] theorem ofDialgebraOfRightNovikov_val (x : DialgebraOfRightNovikov B) :
    ofDialgebraOfRightNovikov R B x.val = x := rfl
@[grind =] theorem ofDialgebraOfRightNovikov_toDialgebraOfRightNovikov
    (x : DialgebraOfRightNovikov B) :
    ofDialgebraOfRightNovikov R B (toDialgebraOfRightNovikov R B x) = x := rfl
end DialgebraOfRightNovikovEquivSimp
end DialgebraOfRightNovikovInstances

/-! ### 3. `ℤ`-Gradings, `tensorGrading`, `trivialGrading`, and Laurent Right Novikov Algebra -/

section Gradings
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

section GradedProj
variable (ℬ : ℤ → Submodule R B) [DirectSum.Decomposition ℬ]

/-- Homogeneous degree-`i` `R`-linear projection `B →ₗ[R] ℬ i` associated to an internal
`ℤ`-grading `DirectSum.Decomposition ℬ`. -/
def gradedProj (i : ℤ) : B →ₗ[R] ℬ i :=
  DirectSum.component R ℤ (fun j ↦ ℬ j) i ∘ₗ (DirectSum.decomposeLinearEquiv ℬ).toLinearMap

theorem gradedProj_def (i : ℤ) : gradedProj ℬ i = DirectSum.component R ℤ (fun j ↦ ℬ j) i ∘ₗ
    (DirectSum.decomposeLinearEquiv ℬ).toLinearMap := rfl
theorem gradedProj_apply (i : ℤ) (b : B) : gradedProj ℬ i b = DirectSum.decompose ℬ b i := rfl
@[simp, grind =] theorem gradedProj_coe (i : ℤ) (x : ℬ i) : gradedProj ℬ i (x : B) = x := by
  simp [gradedProj]
@[simp] theorem gradedProj_comp_subtype (i : ℤ) : gradedProj ℬ i ∘ₗ (ℬ i).subtype = LinearMap.id :=
  LinearMap.ext fun x ↦ gradedProj_coe ℬ i x
theorem gradedProj_of_mem_same {i : ℤ} {b : B} (hb : b ∈ ℬ i) : gradedProj ℬ i b = ⟨b, hb⟩ :=
  gradedProj_coe ℬ i ⟨b, hb⟩
theorem gradedProj_of_mem_ne {i j : ℤ} {b : B} (hb : b ∈ ℬ i) (hij : i ≠ j) :
    gradedProj ℬ j b = 0 := Subtype.ext <| DirectSum.decompose_of_mem_ne ℬ hb hij
@[simp, grind =] theorem gradedProj_coe_of_ne {i j : ℤ} (x : ℬ i) (hij : i ≠ j) :
    gradedProj ℬ j (x : B) = 0 := gradedProj_of_mem_ne ℬ x.2 hij
end GradedProj

section TensorGrading
variable (A : Type*) [AddCommGroup A] [Module R A] (ℬ : ℤ → Submodule R B)

/-- Degree-`i` homogeneous submodule `LinearMap.range ((ℬ i).subtype.lTensor A)` of `A ⊗[R] B`
induced by a `ℤ`-grading `ℬ` of `B` (viewing `A` in degree `0`). -/
def tensorGrading (i : ℤ) : Submodule R (A ⊗[R] B) := LinearMap.range ((ℬ i).subtype.lTensor A)

theorem tmul_mem_tensorGrading {i : ℤ} (a : A) {b : B} (hb : b ∈ ℬ i) :
    a ⊗ₜ[R] b ∈ tensorGrading A ℬ i := ⟨a ⊗ₜ[R] ⟨b, hb⟩, rfl⟩

variable [DirectSum.Decomposition ℬ]

/-- `(gradedProj ℬ i).lTensor A` is a left inverse to `(ℬ i).subtype.lTensor A`. -/
theorem lTensor_subtype_leftInverse (i : ℤ) :
    Function.LeftInverse ((gradedProj ℬ i).lTensor A) ((ℬ i).subtype.lTensor A) := fun t ↦ by
  have hcomp : (gradedProj ℬ i).lTensor A ∘ₗ (ℬ i).subtype.lTensor A = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, gradedProj_comp_subtype, LinearMap.lTensor_id]
  exact DFunLike.congr_fun hcomp t

/-- `(ℬ i).subtype.lTensor A` is injective over any commutative ring `R`. -/
theorem lTensor_subtype_injective (i : ℤ) : Function.Injective ((ℬ i).subtype.lTensor A) :=
  (lTensor_subtype_leftInverse A ℬ i).injective

/-- Canonical `R`-linear equivalence `(A ⊗[R] ℬ i) ≃ₗ[R] tensorGrading A ℬ i`. -/
def tensorGradingPieceEquiv (i : ℤ) : (A ⊗[R] ℬ i) ≃ₗ[R] tensorGrading A ℬ i :=
  LinearEquiv.ofLinearMap
    ((ℬ i).subtype.lTensor A).rangeRestrict
    ((gradedProj ℬ i).lTensor A ∘ₗ (tensorGrading A ℬ i).subtype)
    (LinearMap.ext fun ⟨_, t, ht⟩ ↦ Subtype.ext <| by
      subst ht; exact congrArg ((ℬ i).subtype.lTensor A) (lTensor_subtype_leftInverse A ℬ i t))
    (LinearMap.ext fun t ↦ lTensor_subtype_leftInverse A ℬ i t)

@[simp, grind =] theorem val_tensorGradingPieceEquiv_apply (i : ℤ) (t : A ⊗[R] ℬ i) :
    (tensorGradingPieceEquiv A ℬ i t).val = (ℬ i).subtype.lTensor A t := rfl
@[simp, grind =] theorem val_tensorGradingPieceEquiv_tmul (i : ℤ) (a : A) (x : ℬ i) :
    (tensorGradingPieceEquiv A ℬ i (a ⊗ₜ[R] x)).val = a ⊗ₜ[R] (x : B) := rfl
@[simp, grind =] theorem tensorGradingPieceEquiv_symm_apply (i : ℤ) (u : tensorGrading A ℬ i) :
    (tensorGradingPieceEquiv A ℬ i).symm u = (gradedProj ℬ i).lTensor A u.val := rfl
@[simp, grind =] theorem tensorGradingPieceEquiv_symm_tmul (i : ℤ) (a : A) (b : B)
    (h : a ⊗ₜ[R] b ∈ tensorGrading A ℬ i) :
    (tensorGradingPieceEquiv A ℬ i).symm ⟨a ⊗ₜ[R] b, h⟩ = a ⊗ₜ[R] gradedProj ℬ i b := rfl

theorem tensorGradingPieceEquiv_symm_tmul_of_mem {i : ℤ} (a : A) {b : B} (hb : b ∈ ℬ i) :
    (tensorGradingPieceEquiv A ℬ i).symm ⟨a ⊗ₜ[R] b, tmul_mem_tensorGrading A ℬ a hb⟩ =
      a ⊗ₜ[R] ⟨b, hb⟩ := by
  rw [tensorGradingPieceEquiv_symm_tmul, gradedProj_of_mem_same ℬ hb]

/-- Degree-`i` summand injection `ℬ i →ₗ[R] A →ₗ[R] ⨁ j, tensorGrading A ℬ j`. -/
def tensorDecompStep (i : ℤ) : ℬ i →ₗ[R] A →ₗ[R] ⨁ j : ℤ, tensorGrading A ℬ j where
  toFun x := DirectSum.lof R ℤ (fun j ↦ tensorGrading A ℬ j) i ∘ₗ
    (tensorGradingPieceEquiv A ℬ i).toLinearMap ∘ₗ (TensorProduct.mk R A (ℬ i)).flip x
  map_add' x y := by ext a; simp
  map_smul' r x := by ext a; simp

/-- Canonical decomposition map `A ⊗[R] B →ₗ[R] ⨁ j : ℤ, tensorGrading A ℬ j`. -/
def tensorDecompMap : A ⊗[R] B →ₗ[R] ⨁ j : ℤ, tensorGrading A ℬ j :=
  TensorProduct.lift
    (DirectSum.toModule R ℤ (A →ₗ[R] ⨁ j : ℤ, tensorGrading A ℬ j)
      (tensorDecompStep A ℬ)).flip ∘ₗ
    (DirectSum.decomposeLinearEquiv ℬ).toLinearMap.lTensor A

theorem tensorDecompMap_tmul_coe (a : A) {i : ℤ} (x : ℬ i) :
    tensorDecompMap A ℬ (a ⊗ₜ[R] (x : B)) =
      DirectSum.lof R ℤ (fun j ↦ tensorGrading A ℬ j) i
        (tensorGradingPieceEquiv A ℬ i (a ⊗ₜ[R] x)) := by simp [tensorDecompMap, tensorDecompStep]

/-- Internal `ℤ`-graded direct-sum decomposition `A ⊗[R] B = ⨁_{i ∈ ℤ} tensorGrading A ℬ i`. -/
instance instDecompositionTensorGrading : DirectSum.Decomposition (tensorGrading A ℬ) :=
  DirectSum.Decomposition.ofLinearMap (tensorGrading A ℬ) (tensorDecompMap A ℬ)
    (TensorProduct.ext' fun a b ↦ by
      induction b using DirectSum.Decomposition.inductionOn ℬ with
      | zero => simp
      | homogeneous x => simp [tensorDecompMap_tmul_coe]
      | add _ _ ih₁ ih₂ =>
        rw [tmul_add, map_add, LinearMap.id_apply]; exact congrArg₂ (· + ·) ih₁ ih₂)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun u ↦ by
      obtain ⟨t, rfl⟩ := (tensorGradingPieceEquiv A ℬ i).surjective u
      induction t using TensorProduct.inductionOn with
      | tmul a x => simp [tensorDecompMap_tmul_coe]
      | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) ih₁ ih₂)

@[simp, grind =] theorem gradedProj_tensorGrading_tmul (a : A) (b : B) (i : ℤ) :
    gradedProj (tensorGrading A ℬ) i (a ⊗ₜ[R] b) =
      tensorGradingPieceEquiv A ℬ i (a ⊗ₜ[R] gradedProj ℬ i b) := by
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | @homogeneous j x =>
    have hmem : a ⊗ₜ[R] (x : B) ∈ tensorGrading A ℬ j := tmul_mem_tensorGrading A ℬ a x.2
    by_cases hji : j = i
    · subst hji; rw [gradedProj_of_mem_same (tensorGrading A ℬ) hmem, gradedProj_coe]
      exact Subtype.ext rfl
    · rw [gradedProj_of_mem_ne (tensorGrading A ℬ) hmem hji, gradedProj_coe_of_ne ℬ x hji,
        tmul_zero, map_zero]
  | add _ _ ih₁ ih₂ => rw [tmul_add, map_add, map_add, tmul_add, map_add, ih₁, ih₂]

end TensorGrading
end Gradings

section TrivialGradingDefs
variable (R B : Type*) [CommRing R] [AddCommGroup B] [Module R B]

/-- Trivial `ℤ`-grading concentrating an `R`-module `B` entirely in degree `0`. -/
def trivialGrading (i : ℤ) : Submodule R B := if i = 0 then ⊤ else ⊥

theorem trivialGrading_def (i : ℤ) : trivialGrading R B i = if i = 0 then ⊤ else ⊥ := rfl
@[grind =] theorem trivialGrading_zero : trivialGrading R B 0 = ⊤ := rfl
theorem trivialGrading_of_ne {i : ℤ} (hi : i ≠ 0) : trivialGrading R B i = ⊥ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hi

/-- Canonical `R`-linear equivalence `B ≃ₗ[R] trivialGrading R B 0`. -/
def trivialGradingPieceZeroEquiv : B ≃ₗ[R] trivialGrading R B 0 where
  toFun b := ⟨b, Submodule.mem_top⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end TrivialGradingDefs

section TrivialGradingInstances
variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

@[simp, grind =] theorem val_trivialGradingPieceZeroEquiv (b : B) :
    (trivialGradingPieceZeroEquiv R B b).val = b := rfl
@[simp, grind =] theorem trivialGradingPieceZeroEquiv_symm_apply (x : trivialGrading R B 0) :
    (trivialGradingPieceZeroEquiv R B).symm x = x.val := rfl

/-- For `i ≠ 0`, `trivialGrading R B i` is a subsingleton. -/
theorem subsingleton_trivialGrading_of_ne {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (trivialGrading R B i) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  rw [trivialGrading_of_ne R B hi, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm

instance instSubsingletonTrivialGradingOfNe {i : ℤ} [NeZero i] :
    Subsingleton (trivialGrading R B i) := subsingleton_trivialGrading_of_ne NeZero.out

/-- Internal `ℤ`-graded direct-sum decomposition for `trivialGrading R B`. -/
instance instDecompositionTrivialGrading : DirectSum.Decomposition (trivialGrading R B) :=
  DirectSum.Decomposition.ofLinearMap (trivialGrading R B)
    (DirectSum.lof R ℤ (trivialGrading R B ·) 0 ∘ₗ (trivialGradingPieceZeroEquiv R B).toLinearMap)
    (LinearMap.ext fun b ↦ by simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]; rfl)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
      by_cases hi : i = 0
      · subst hi
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]; rfl
      · rw [trivialGrading_of_ne R B hi, Submodule.mem_bot] at hx; subst hx
        have hzero : (⟨0, (trivialGrading R B i).zero_mem⟩ : trivialGrading R B i) = 0 := rfl
        rw [hzero, map_zero, map_zero])

instance instModuleFiniteTrivialGrading [Module.Finite R B] (i : ℤ) :
    Module.Finite R (trivialGrading R B i) := by
  by_cases hi : i = 0
  · subst hi; exact Module.Finite.equiv (trivialGradingPieceZeroEquiv R B)
  · have := subsingleton_trivialGrading_of_ne (R := R) (B := B) hi
    exact Module.Finite.of_surjective (0 : R →ₗ[R] trivialGrading R B i)
      fun x ↦ ⟨0, Subsingleton.elim _ _⟩

end TrivialGradingInstances

/-- Every non-unital nonassociative ring `B` is `ℤ`-graded under `trivialGrading R B`. -/
instance instGradedMulTrivialGrading {R B : Type*} [CommRing R] [NonUnitalNonAssocRing B]
    [Module R B] : SetLike.GradedMul (trivialGrading R B) where
  mul_mem {i j gi gj} hi hj := by
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · subst hi0 hj0; exact Submodule.mem_top
      · rw [trivialGrading_of_ne R B hj0, Submodule.mem_bot] at hj
        rw [hj, mul_zero]; exact (trivialGrading R B _).zero_mem
    · rw [trivialGrading_of_ne R B hi0, Submodule.mem_bot] at hi
      rw [hi, zero_mul]; exact (trivialGrading R B _).zero_mem

noncomputable section LaurentRightNovikov

/-- Two `R`-linear maps out of `R[T;T⁻¹]` agree if and only if they agree on all monomials
`LaurentPolynomial.T i` (`i : ℤ`). -/
theorem laurent_lhom_ext {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f g : R[T;T⁻¹] →ₗ[R] M} (h : ∀ i : ℤ, f (LaurentPolynomial.T i) = g (LaurentPolynomial.T i)) :
    f = g :=
  (AddMonoidAlgebra.basis ℤ R).ext h

@[grind =] theorem coeff_smul_T_same {R : Type*} [CommRing R] (r : R) (m : ℤ) :
    (r • LaurentPolynomial.T m).coeff m = r := by simp

section LaurentExplicitR
variable (R : Type*) [CommRing R]

/-- Right Novikov multiplication `t^i ◇ t^j = i t^{i+j-1}` on Laurent polynomials `R[T;T⁻¹]`. -/
def laurentRightNovikovMul : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  (AddMonoidAlgebra.basis ℤ R).constr R fun i ↦
    (AddMonoidAlgebra.basis ℤ R).constr R fun j ↦ i • LaurentPolynomial.T (i + j - 1)

/-- Right Novikov algebra on `R[T;T⁻¹]` with multiplication `t^i ◇ t^j = i t^{i+j-1}`. -/
abbrev LaurentRightNovikov := LinearMap.BilinAlg (laurentRightNovikovMul R)
/-- Canonical `R`-linear equivalence `R[T;T⁻¹] ≃ₗ[R] LaurentRightNovikov R`. -/
abbrev ofLaurentRightNovikov : R[T;T⁻¹] ≃ₗ[R] LaurentRightNovikov R :=
  LinearMap.toBilinAlg (laurentRightNovikovMul R)
/-- Canonical `R`-linear equivalence `LaurentRightNovikov R ≃ₗ[R] R[T;T⁻¹]`. -/
abbrev toLaurentRightNovikov : LaurentRightNovikov R ≃ₗ[R] R[T;T⁻¹] :=
  LinearMap.ofBilinAlg (laurentRightNovikovMul R)
/-- Monomial `t^i` inside `LaurentRightNovikov R`. -/
def LaurentRightNovikov.T (i : ℤ) : LaurentRightNovikov R :=
  ofLaurentRightNovikov R (LaurentPolynomial.T i)
/-- Degree-`i` homogeneous submodule `R · t^{i+1}` of `R[T;T⁻¹]`. -/
def laurentGrading (i : ℤ) : Submodule R R[T;T⁻¹] :=
  LinearMap.range (LinearMap.toSpanSingleton R R[T;T⁻¹] (LaurentPolynomial.T (i + 1)))

/-- Canonical `R`-linear equivalence `R ≃ₗ[R] laurentGrading R i` sending `r` to `r • t^{i+1}`. -/
def laurentGradingEquiv (i : ℤ) : R ≃ₗ[R] laurentGrading R i where
  toFun r := ⟨r • LaurentPolynomial.T (i + 1), ⟨r, rfl⟩⟩
  invFun x := x.val.coeff (i + 1)
  left_inv r := coeff_smul_T_same r (i + 1)
  right_inv x := by
    obtain ⟨r, hr⟩ := x.2; apply Subtype.ext
    change x.val.coeff (i + 1) • LaurentPolynomial.T (i + 1) = x.val
    rw [← hr, LinearMap.toSpanSingleton_apply, coeff_smul_T_same]
  map_add' r s := Subtype.ext <| add_smul r s _
  map_smul' r s := Subtype.ext <| mul_smul r s _

/-- Singleton `R`-basis `{t^{i+1}}` of `laurentGrading R i`. -/
def laurentGradingBasis (i : ℤ) : Module.Basis Unit R (laurentGrading R i) :=
  (Module.Basis.singleton Unit R).map (laurentGradingEquiv R i)
/-- Canonical decomposition map `R[T;T⁻¹] →ₗ[R] ⨁ i : ℤ, laurentGrading R i`. -/
def laurentGradingDecomp : R[T;T⁻¹] →ₗ[R] ⨁ i : ℤ, laurentGrading R i :=
  (AddMonoidAlgebra.basis ℤ R).constr R fun m ↦
    DirectSum.lof R ℤ (laurentGrading R ·) (m - 1) (laurentGradingEquiv R (m - 1) 1)
/-- Degree-`i` homogeneous submodule `R · t^{i+1}` of `LaurentRightNovikov R`. -/
def laurentRightNovikovGrading (i : ℤ) : Submodule R (LaurentRightNovikov R) :=
  LinearMap.range (LinearMap.toSpanSingleton R (LaurentRightNovikov R)
    (LaurentRightNovikov.T R (i + 1)))

/-- Canonical `R`-linear equivalence `laurentGrading R i ≃ₗ[R] laurentRightNovikovGrading R i`. -/
def laurentGradingEquivRightNovikov (i : ℤ) :
    laurentGrading R i ≃ₗ[R] laurentRightNovikovGrading R i :=
  { toFun := fun x ↦ ⟨ofLaurentRightNovikov R x.val,
      let ⟨r, hr⟩ := x.2; ⟨r, LinearMap.BilinAlg.ext hr⟩⟩,
    invFun := fun y ↦ ⟨(ofLaurentRightNovikov R).symm y.val,
      let ⟨r, hr⟩ := y.2; ⟨r, congrArg LinearMap.BilinAlg.val hr⟩⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Canonical `R`-linear equivalence `R ≃ₗ[R] laurentRightNovikovGrading R i`. -/
def laurentRightNovikovGradingEquiv (i : ℤ) : R ≃ₗ[R] laurentRightNovikovGrading R i :=
  laurentGradingEquiv R i ≪≫ₗ laurentGradingEquivRightNovikov R i
/-- Singleton `R`-basis `{t^{i+1}}` of `laurentRightNovikovGrading R i`. -/
def laurentRightNovikovGradingBasis (i : ℤ) :
    Module.Basis Unit R (laurentRightNovikovGrading R i) :=
  (Module.Basis.singleton Unit R).map (laurentRightNovikovGradingEquiv R i)
end LaurentExplicitR

section LaurentTheorems
variable {R : Type*} [CommRing R]

@[simp, grind =] theorem laurentRightNovikovMul_T (i j : ℤ) :
    laurentRightNovikovMul R (LaurentPolynomial.T i) (LaurentPolynomial.T j) =
      i • LaurentPolynomial.T (i + j - 1) := by
  have h1 := Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ R) R
    (fun m ↦ (AddMonoidAlgebra.basis ℤ R).constr R fun n ↦
      m • LaurentPolynomial.T (R := R) (m + n - 1)) i
  have h2 := Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ R) R
    (fun n ↦ i • LaurentPolynomial.T (R := R) (i + n - 1)) j
  exact (DFunLike.congr_fun h1 (LaurentPolynomial.T j)).trans h2

/-- Left-commutativity `x ◇ (y ◇ z) = y ◇ (x ◇ z)` of `laurentRightNovikovMul R`. -/
theorem laurentRightNovikovMul_left_comm (x y z : R[T;T⁻¹]) :
    laurentRightNovikovMul R x (laurentRightNovikovMul R y z) =
      laurentRightNovikovMul R y (laurentRightNovikovMul R x z) := by
  let M := laurentRightNovikovMul R
  suffices h : ∀ p q : R[T;T⁻¹], M p ∘ₗ M q = M q ∘ₗ M p from DFunLike.congr_fun (h x y) z
  intro p q; apply laurent_lhom_ext; intro k
  suffices h2 : M p ∘ₗ M.flip (LaurentPolynomial.T k) = M.flip (M p (LaurentPolynomial.T k)) from
    DFunLike.congr_fun h2 q
  apply laurent_lhom_ext; intro j
  suffices h3 : M.flip (M (LaurentPolynomial.T j) (LaurentPolynomial.T k)) =
      M (LaurentPolynomial.T j) ∘ₗ M.flip (LaurentPolynomial.T k) from DFunLike.congr_fun h3 p
  apply laurent_lhom_ext; intro i
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, M,
    laurentRightNovikovMul_T, map_zsmul, smul_smul]
  have hexp : i + (j + k - 1) - 1 = j + (i + k - 1) - 1 := by omega
  rw [hexp, mul_comm j i]

/-- Right pre-Lie associator symmetry of `laurentRightNovikovMul R`. -/
theorem laurentRightNovikovMul_assoc_symm (x y z : R[T;T⁻¹]) :
    laurentRightNovikovMul R (laurentRightNovikovMul R x y) z -
        laurentRightNovikovMul R x (laurentRightNovikovMul R y z) =
      laurentRightNovikovMul R (laurentRightNovikovMul R x z) y -
        laurentRightNovikovMul R x (laurentRightNovikovMul R z y) := by
  let M := laurentRightNovikovMul R
  suffices h1 : ∀ p q : R[T;T⁻¹],
      M (M p q) - M p ∘ₗ M q = M.flip q ∘ₗ M p - M p ∘ₗ M.flip q from
    DFunLike.congr_fun (h1 x y) z
  intro p q; apply laurent_lhom_ext; intro k
  let tk := LaurentPolynomial.T (R := R) k
  suffices h2 : M.flip tk ∘ₗ M p - M p ∘ₗ M.flip tk = M (M p tk) - M p ∘ₗ M tk from
    DFunLike.congr_fun h2 q
  apply laurent_lhom_ext; intro j
  let tj := LaurentPolynomial.T (R := R) j
  suffices h3 : M.flip tk ∘ₗ M.flip tj - M.flip (M tj tk) =
      M.flip tj ∘ₗ M.flip tk - M.flip (M tk tj) from DFunLike.congr_fun h3 p
  apply laurent_lhom_ext; intro i
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply,
    M, tj, tk, laurentRightNovikovMul_T, map_zsmul, smul_smul]
  have e1 : i + j - 1 + k - 1 = i + j + k - 2 := by omega
  have e2 : i + (j + k - 1) - 1 = i + j + k - 2 := by omega
  have e3 : i + k - 1 + j - 1 = i + j + k - 2 := by omega
  have e4 : i + (k + j - 1) - 1 = i + j + k - 2 := by omega
  have c1 : i * (i + j - 1) = i * (i - 1) + j * i := by ring
  have c2 : i * (i + k - 1) = i * (i - 1) + k * i := by ring
  rw [e1, e2, e3, e4, c1, c2, add_zsmul, add_zsmul, add_sub_cancel_right, add_sub_cancel_right]

@[simp, grind =] theorem LaurentRightNovikov.val_T (i : ℤ) :
    (LaurentRightNovikov.T R i).val = LaurentPolynomial.T i := rfl
@[simp, grind =] theorem LaurentRightNovikov.T_mul_T (i j : ℤ) :
    LaurentRightNovikov.T R i * LaurentRightNovikov.T R j =
      i • LaurentRightNovikov.T R (i + j - 1) :=
  LinearMap.BilinAlg.ext <| laurentRightNovikovMul_T i j
instance [Nontrivial R] : Nontrivial (LaurentRightNovikov R) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg LinearMap.BilinAlg.val h)⟩⟩
/-- `LaurentRightNovikov R` is a `RightPreLieRing`. -/
instance : RightPreLieRing (LaurentRightNovikov R) where
  assoc_symm' x y z := LinearMap.BilinAlg.ext <| laurentRightNovikovMul_assoc_symm x.val y.val z.val
/-- `LaurentRightNovikov R` is a `RightNovikovRing`. -/
instance : RightNovikovRing (LaurentRightNovikov R) where
  mul_left_comm' x y z :=
    LinearMap.BilinAlg.ext <| laurentRightNovikovMul_left_comm x.val y.val z.val
instance : RightPreLieAlgebra R (LaurentRightNovikov R) where
/-- `LaurentRightNovikov R` is a `RightNovikovAlgebra R`. -/
instance : RightNovikovAlgebra R (LaurentRightNovikov R) where

theorem T_succ_mem_laurentGrading (i : ℤ) : LaurentPolynomial.T (i + 1) ∈ laurentGrading R i :=
  ⟨1, one_smul R _⟩
theorem smul_T_succ_mem_laurentGrading (r : R) (i : ℤ) :
    r • LaurentPolynomial.T (i + 1) ∈ laurentGrading R i := ⟨r, rfl⟩
@[simp, grind =] theorem val_laurentGradingEquiv (i : ℤ) (r : R) :
    (laurentGradingEquiv R i r).val = r • LaurentPolynomial.T (i + 1) := rfl
@[simp, grind =] theorem laurentGradingEquiv_symm_apply (i : ℤ) (x : laurentGrading R i) :
    (laurentGradingEquiv R i).symm x = x.val.coeff (i + 1) := rfl
instance instModuleFiniteLaurentGrading (i : ℤ) : Module.Finite R (laurentGrading R i) :=
  Module.Finite.equiv (laurentGradingEquiv R i)
instance instModuleFreeLaurentGrading (i : ℤ) : Module.Free R (laurentGrading R i) :=
  Module.Free.of_equiv (laurentGradingEquiv R i)

theorem laurentGradingDecomp_T (m : ℤ) :
    laurentGradingDecomp R (LaurentPolynomial.T m) =
      DirectSum.lof R ℤ (laurentGrading R ·) (m - 1) (laurentGradingEquiv R (m - 1) 1) :=
  Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ R) R
    (fun k ↦ DirectSum.lof R ℤ (laurentGrading R ·) (k - 1) (laurentGradingEquiv R (k - 1) 1)) m

/-- Internal `ℤ`-graded direct-sum decomposition `R[T;T⁻¹] = ⨁_{i ∈ ℤ} R · t^{i+1}`. -/
instance instDecompositionLaurentGrading : DirectSum.Decomposition (laurentGrading R) :=
  DirectSum.Decomposition.ofLinearMap (laurentGrading R) (laurentGradingDecomp R)
    (laurent_lhom_ext fun m ↦ by
      rw [LinearMap.comp_apply, laurentGradingDecomp_T, DirectSum.coeLinearMap_lof,
        val_laurentGradingEquiv, one_smul, sub_add_cancel, LinearMap.id_apply])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ by
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, m - 1 = i := ⟨i + 1, add_sub_cancel_right i 1⟩
      obtain ⟨r, rfl⟩ := (laurentGradingEquiv R (m - 1)).surjective x
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, val_laurentGradingEquiv,
        sub_add_cancel, map_smul, laurentGradingDecomp_T, LinearMap.id_apply]
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one])

theorem T_succ_mem_laurentRightNovikovGrading (i : ℤ) :
    LaurentRightNovikov.T R (i + 1) ∈ laurentRightNovikovGrading R i := ⟨1, one_smul R _⟩
theorem smul_T_succ_mem_laurentRightNovikovGrading (r : R) (i : ℤ) :
    r • LaurentRightNovikov.T R (i + 1) ∈ laurentRightNovikovGrading R i := ⟨r, rfl⟩
@[simp, grind =] theorem val_laurentGradingEquivRightNovikov (i : ℤ) (u : laurentGrading R i) :
    (laurentGradingEquivRightNovikov R i u).val = ofLaurentRightNovikov R u.val := rfl
@[simp, grind =] theorem val_laurentRightNovikovGradingEquiv (i : ℤ) (r : R) :
    (laurentRightNovikovGradingEquiv R i r).val = r • LaurentRightNovikov.T R (i + 1) := rfl
instance instModuleFiniteLaurentRightNovikovGrading (i : ℤ) :
    Module.Finite R (laurentRightNovikovGrading R i) :=
  Module.Finite.equiv (laurentRightNovikovGradingEquiv R i)
instance instModuleFreeLaurentRightNovikovGrading (i : ℤ) :
    Module.Free R (laurentRightNovikovGrading R i) :=
  Module.Free.of_equiv (laurentRightNovikovGradingEquiv R i)

/-- Internal `ℤ`-graded direct-sum decomposition of `LaurentRightNovikov R`. -/
instance instDecompositionLaurentRightNovikovGrading :
    DirectSum.Decomposition (laurentRightNovikovGrading R) :=
  DirectSum.Decomposition.ofLinearMap (laurentRightNovikovGrading R)
    (DirectSum.lmap (fun i ↦ (laurentGradingEquivRightNovikov R i).toLinearMap) ∘ₗ
      (DirectSum.decomposeLinearEquiv (laurentGrading R)).toLinearMap ∘ₗ
      (toLaurentRightNovikov R).toLinearMap)
    (LinearMap.ext fun x ↦ by
      have hx : x = ofLaurentRightNovikov R (toLaurentRightNovikov R x) := rfl
      rw [hx]; generalize toLaurentRightNovikov R x = p
      induction p using DirectSum.Decomposition.inductionOn (laurentGrading R) with
      | zero => simp
      | homogeneous u => simp
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add, LinearMap.id_apply] at ih₁ ih₂ ⊢; exact congrArg₂ (· + ·) ih₁ ih₂)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      obtain ⟨u, rfl⟩ := (laurentGradingEquivRightNovikov R i).surjective y
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
      have hval : (toLaurentRightNovikov R).toLinearMap
          ((laurentGradingEquivRightNovikov R i) u).val = (u : R[T;T⁻¹]) := rfl
      rw [hval, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply_coe,
        DirectSum.lmap_lof]; rfl)

/-- `LaurentRightNovikov R` is `ℤ`-graded under `laurentRightNovikovGrading R`. -/
instance instGradedMulLaurentRightNovikovGrading :
    SetLike.GradedMul (laurentRightNovikovGrading R) where
  mul_mem {i j gi gj} hi hj := by
    obtain ⟨r, rfl⟩ := hi; obtain ⟨s, rfl⟩ := hj
    change (r • LaurentRightNovikov.T R (i + 1)) * (s • LaurentRightNovikov.T R (j + 1)) ∈
      laurentRightNovikovGrading R (i + j)
    rw [smul_mul_assoc, mul_smul_comm, LaurentRightNovikov.T_mul_T]
    have hexp : i + 1 + (j + 1) - 1 = i + j + 1 := by omega
    rw [hexp, ← Int.cast_smul_eq_zsmul R (i + 1), smul_smul, smul_smul]
    exact smul_T_succ_mem_laurentRightNovikovGrading _ (i + j)

end LaurentTheorems
end LaurentRightNovikov

/-! ### 4. Triple-Tensor Operators and Finite-Dimensional Coalgebra Predicates -/

section TripleTensor
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Left coassociative composition `(f ⊗ id) ∘ g` landing in `A ⊗[R] (A ⊗[R] A)`. -/
def coassocLeft (f g : A →ₗ[R] A ⊗[R] A) : A →ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ f.rTensor A ∘ₗ g

theorem coassocLeft_def (f g : A →ₗ[R] A ⊗[R] A) :
    coassocLeft f g = (TensorProduct.assoc R A A A).toLinearMap ∘ₗ f.rTensor A ∘ₗ g := rfl
@[simp, grind =] theorem coassocLeft_apply (f g : A →ₗ[R] A ⊗[R] A) (a : A) :
    coassocLeft f g a = TensorProduct.assoc R A A A (f.rTensor A (g a)) := rfl
theorem coassocLeft_tmul {f g : A →ₗ[R] A ⊗[R] A} {a x y p q : A}
    (hg : g a = x ⊗ₜ[R] y) (hf : f x = p ⊗ₜ[R] q) :
    coassocLeft f g a = p ⊗ₜ[R] (q ⊗ₜ[R] y) := by
  rw [coassocLeft_apply, hg, LinearMap.rTensor_tmul, hf, TensorProduct.assoc_tmul]

/-- Right coassociative composition `(id ⊗ f) ∘ g` landing in `A ⊗[R] (A ⊗[R] A)`. -/
def coassocRight (f g : A →ₗ[R] A ⊗[R] A) : A →ₗ[R] A ⊗[R] (A ⊗[R] A) := f.lTensor A ∘ₗ g

theorem coassocRight_def (f g : A →ₗ[R] A ⊗[R] A) : coassocRight f g = f.lTensor A ∘ₗ g := rfl
@[simp, grind =] theorem coassocRight_apply (f g : A →ₗ[R] A ⊗[R] A) (a : A) :
    coassocRight f g a = f.lTensor A (g a) := rfl
theorem coassocRight_tmul {f g : A →ₗ[R] A ⊗[R] A} {a x y p q : A}
    (hg : g a = x ⊗ₜ[R] y) (hf : f y = p ⊗ₜ[R] q) :
    coassocRight f g a = x ⊗ₜ[R] (p ⊗ₜ[R] q) := by
  rw [coassocRight_apply, hg, LinearMap.lTensor_tmul, hf]

variable (R A)

/-- Permutation `τ ⊗ id` on `A ⊗[R] (A ⊗[R] A)` sending `x ⊗ₜ (y ⊗ₜ z)` to `y ⊗ₜ (x ⊗ₜ z)`. -/
def swap12 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.assoc R A A A).symm ≪≫ₗ
    (TensorProduct.comm R A A).rTensor A ≪≫ₗ TensorProduct.assoc R A A A

/-- Permutation `id ⊗ τ` on `A ⊗[R] (A ⊗[R] A)` sending `x ⊗ₜ (y ⊗ₜ z)` to `x ⊗ₜ (z ⊗ₜ y)`. -/
def swap23 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A A).lTensor A

/-- Permutation `(1 3)` on `A ⊗[R] (A ⊗[R] A)` sending `x ⊗ₜ (y ⊗ₜ z)` to `z ⊗ₜ (y ⊗ₜ x)`. -/
def swap13 : A ⊗[R] (A ⊗[R] A) ≃ₗ[R] A ⊗[R] (A ⊗[R] A) :=
  swap12 R A ≪≫ₗ swap23 R A ≪≫ₗ swap12 R A

@[simp, grind =] theorem swap12_tmul (x y z : A) :
    swap12 R A (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (x ⊗ₜ[R] z) := rfl
@[simp, grind =] theorem swap23_tmul (x y z : A) :
    swap23 R A (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = x ⊗ₜ[R] (z ⊗ₜ[R] y) := rfl
@[simp, grind =] theorem swap13_tmul (x y z : A) :
    swap13 R A (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = z ⊗ₜ[R] (y ⊗ₜ[R] x) := rfl

@[simp] theorem swap12_swap12 (t : A ⊗[R] (A ⊗[R] A)) : swap12 R A (swap12 R A t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x u =>
    induction u using TensorProduct.inductionOn with
    | tmul y z => rfl
    | add u₁ u₂ ih₁ ih₂ => simp [tmul_add, ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp] theorem swap23_swap23 (t : A ⊗[R] (A ⊗[R] A)) : swap23 R A (swap23 R A t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x u =>
    induction u using TensorProduct.inductionOn with
    | tmul y z => rfl
    | add u₁ u₂ ih₁ ih₂ => simp [tmul_add, ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp] theorem swap13_swap13 (t : A ⊗[R] (A ⊗[R] A)) : swap13 R A (swap13 R A t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul x u =>
    induction u using TensorProduct.inductionOn with
    | tmul y z => rfl
    | add u₁ u₂ ih₁ ih₂ => simp [tmul_add, ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ => simp [ih₁, ih₂]

end TripleTensor

section Coalgebras
variable {R A B L : Type*} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup L] [Module R L]

/-- A *pre-Novikov `R`-coalgebra* consists of two `R`-linear maps `α, β : A →ₗ[R] A ⊗[R] A`
satisfying the four pre-Novikov coidentities. -/
def IsPreNovikovCoalgebra (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  (∀ a : A, coassocLeft α α a + swap12 R A (coassocRight α β a) -
    coassocRight (α + β) α a - swap12 R A (coassocLeft β α a) = 0) ∧
  (∀ a : A, coassocRight β β a + swap12 R A (coassocLeft (α + β) β a) -
    coassocLeft (α + β) β a - swap12 R A (coassocRight β β a) = 0) ∧
  (∀ a : A, swap23 R A (coassocLeft β α a) - coassocLeft (α + β) β a = 0) ∧
  (∀ a : A, swap23 R A (coassocLeft α α a) - coassocLeft α α a = 0)

theorem isPreNovikovCoalgebra_def (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovCoalgebra α β ↔
      (∀ a : A, coassocLeft α α a + swap12 R A (coassocRight α β a) -
        coassocRight (α + β) α a - swap12 R A (coassocLeft β α a) = 0) ∧
      (∀ a : A, coassocRight β β a + swap12 R A (coassocLeft (α + β) β a) -
        coassocLeft (α + β) β a - swap12 R A (coassocRight β β a) = 0) ∧
      (∀ a : A, swap23 R A (coassocLeft β α a) - coassocLeft (α + β) β a = 0) ∧
      (∀ a : A, swap23 R A (coassocLeft α α a) - coassocLeft α α a = 0) := Iff.rfl

@[simp, grind =] theorem isPreNovikovCoalgebra_iff (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovCoalgebra α β ↔
      (∀ a : A, coassocLeft α α a + swap12 R A (coassocRight α β a) -
        coassocRight (α + β) α a - swap12 R A (coassocLeft β α a) = 0) ∧
      (∀ a : A, coassocRight β β a + swap12 R A (coassocLeft (α + β) β a) -
        coassocLeft (α + β) β a - swap12 R A (coassocRight β β a) = 0) ∧
      (∀ a : A, swap23 R A (coassocLeft β α a) - coassocLeft (α + β) β a = 0) ∧
      (∀ a : A, swap23 R A (coassocLeft α α a) - coassocLeft α α a = 0) := Iff.rfl

/-- A *right Novikov `R`-codialgebra* consists of two `R`-linear maps `Δa, Δb : B →ₗ[R] B ⊗[R] B`
satisfying the six right Novikov codialgebra identities. -/
def IsRightNovikovCodialgebra (Δa Δb : B →ₗ[R] B ⊗[R] B) : Prop :=
  (∀ x : B, coassocRight Δb Δb x = swap12 R B (coassocRight Δb Δb x)) ∧
  (∀ x : B, coassocRight Δa Δb x = swap12 R B (coassocRight Δa Δa x)) ∧
  (∀ x : B, coassocLeft Δb Δb x = coassocLeft Δa Δb x) ∧
  (∀ x : B, coassocRight Δb Δa x = coassocRight Δa Δa x) ∧
  (∀ x : B, coassocRight Δb Δb x - swap23 R B (coassocRight Δa Δb x) =
    coassocLeft Δb Δb x - swap23 R B (coassocLeft Δb Δa x)) ∧
  (∀ x : B, coassocRight Δb Δa x - swap23 R B (coassocRight Δa Δa x) =
    coassocLeft Δa Δa x - swap23 R B (coassocLeft Δa Δa x))

theorem isRightNovikovCodialgebra_def (Δa Δb : B →ₗ[R] B ⊗[R] B) :
    IsRightNovikovCodialgebra Δa Δb ↔
      (∀ x : B, coassocRight Δb Δb x = swap12 R B (coassocRight Δb Δb x)) ∧
      (∀ x : B, coassocRight Δa Δb x = swap12 R B (coassocRight Δa Δa x)) ∧
      (∀ x : B, coassocLeft Δb Δb x = coassocLeft Δa Δb x) ∧
      (∀ x : B, coassocRight Δb Δa x = coassocRight Δa Δa x) ∧
      (∀ x : B, coassocRight Δb Δb x - swap23 R B (coassocRight Δa Δb x) =
        coassocLeft Δb Δb x - swap23 R B (coassocLeft Δb Δa x)) ∧
      (∀ x : B, coassocRight Δb Δa x - swap23 R B (coassocRight Δa Δa x) =
        coassocLeft Δa Δa x - swap23 R B (coassocLeft Δa Δa x)) := Iff.rfl

@[simp, grind =] theorem isRightNovikovCodialgebra_iff (Δa Δb : B →ₗ[R] B ⊗[R] B) :
    IsRightNovikovCodialgebra Δa Δb ↔
      (∀ x : B, coassocRight Δb Δb x = swap12 R B (coassocRight Δb Δb x)) ∧
      (∀ x : B, coassocRight Δa Δb x = swap12 R B (coassocRight Δa Δa x)) ∧
      (∀ x : B, coassocLeft Δb Δb x = coassocLeft Δa Δb x) ∧
      (∀ x : B, coassocRight Δb Δa x = coassocRight Δa Δa x) ∧
      (∀ x : B, coassocRight Δb Δb x - swap23 R B (coassocRight Δa Δb x) =
        coassocLeft Δb Δb x - swap23 R B (coassocLeft Δb Δa x)) ∧
      (∀ x : B, coassocRight Δb Δa x - swap23 R B (coassocRight Δa Δa x) =
        coassocLeft Δa Δa x - swap23 R B (coassocLeft Δa Δa x)) := Iff.rfl

/-- A *right Novikov `R`-coalgebra* is an `R`-linear coproduct `Δ : B →ₗ[R] B ⊗[R] B` satisfying
the right-pre-Lie and left-cocommutativity coidentities. -/
def IsRightNovikovCoalgebra (Δ : B →ₗ[R] B ⊗[R] B) : Prop :=
  (∀ x : B, coassocLeft Δ Δ x - swap23 R B (coassocLeft Δ Δ x) =
    coassocRight Δ Δ x - swap23 R B (coassocRight Δ Δ x)) ∧
  (∀ x : B, coassocRight Δ Δ x = swap12 R B (coassocRight Δ Δ x))

theorem isRightNovikovCoalgebra_def (Δ : B →ₗ[R] B ⊗[R] B) :
    IsRightNovikovCoalgebra Δ ↔
      (∀ x : B, coassocLeft Δ Δ x - swap23 R B (coassocLeft Δ Δ x) =
        coassocRight Δ Δ x - swap23 R B (coassocRight Δ Δ x)) ∧
      (∀ x : B, coassocRight Δ Δ x = swap12 R B (coassocRight Δ Δ x)) := Iff.rfl

@[simp, grind =] theorem isRightNovikovCoalgebra_iff (Δ : B →ₗ[R] B ⊗[R] B) :
    IsRightNovikovCoalgebra Δ ↔
      (∀ x : B, coassocLeft Δ Δ x - swap23 R B (coassocLeft Δ Δ x) =
        coassocRight Δ Δ x - swap23 R B (coassocRight Δ Δ x)) ∧
      (∀ x : B, coassocRight Δ Δ x = swap12 R B (coassocRight Δ Δ x)) := Iff.rfl

/-- `(Δ, Δ)` is a right Novikov codialgebra if and only if `Δ` is a right Novikov coalgebra. -/
@[grind =] theorem isRightNovikovCodialgebra_same_iff (Δ : B →ₗ[R] B ⊗[R] B) :
    IsRightNovikovCodialgebra Δ Δ ↔ IsRightNovikovCoalgebra Δ :=
  ⟨fun ⟨h1, _, _, _, h5, _⟩ ↦ ⟨fun x ↦ (h5 x).symm, h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, h2, fun _ ↦ rfl, fun _ ↦ rfl, fun x ↦ (h1 x).symm, fun x ↦ (h1 x).symm⟩⟩

/-- A *left pre-Lie `R`-coalgebra* is an `R`-linear coproduct `δ : L →ₗ[R] L ⊗[R] L` satisfying
`(id ⊗ δ)δ(a) - (τ ⊗ id)(id ⊗ δ)δ(a) = (δ ⊗ id)δ(a) - (τ ⊗ id)(δ ⊗ id)δ(a)`. -/
def IsPreLieCoalgebra (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  ∀ a : L, coassocRight δ δ a - swap12 R L (coassocRight δ δ a) =
    coassocLeft δ δ a - swap12 R L (coassocLeft δ δ a)

theorem isPreLieCoalgebra_def (δ : L →ₗ[R] L ⊗[R] L) :
    IsPreLieCoalgebra δ ↔ ∀ a : L, coassocRight δ δ a - swap12 R L (coassocRight δ δ a) =
      coassocLeft δ δ a - swap12 R L (coassocLeft δ δ a) := Iff.rfl

@[simp, grind =] theorem isPreLieCoalgebra_iff (δ : L →ₗ[R] L ⊗[R] L) :
    IsPreLieCoalgebra δ ↔ ∀ a : L, coassocRight δ δ a - swap12 R L (coassocRight δ δ a) =
      coassocLeft δ δ a - swap12 R L (coassocLeft δ δ a) := Iff.rfl

end Coalgebras

end Papers.arxiv_2507_00492
