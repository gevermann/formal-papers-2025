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
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Contraction
public import Papers.arxiv_2507_00492.AlgebraAffinization
public import Papers.arxiv_2507_00492.Defs
import Mathlib.Tactic.Ring
/-!
# Pre-Novikov Bialgebras, Quadratic Pre-Novikov Algebras, and Double Constructions

Pre-Novikov bialgebras (`\label{lfd1}`–`\label{lfd8}`), `TwoDimPreNovikov R`,
quasi-Frobenius Novikov and quadratic pre-Novikov algebras, the double construction equivalence,
pre-Lie bialgebras, and quadratic right Novikov algebras from `arXiv:2507.00492v1`.
-/
@[expose] public section
namespace Papers.arxiv_2507_00492
open TensorProduct PreNovikovRing PreNovikovAlgebra
open Module (Dual)
open scoped TensorProduct
/-! ### 1. Pre-Novikov Bialgebras (`\label{lfd1}`–`\label{lfd8}`) -/
section PreNovikovBialgebraDefs
variable {R A : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]
/-- First pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd1 (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap; ∀ a b : A, (τ ∘ₗ α + β) (circ a b) =
    ((lSucc R A a + (2 : ℕ) • rPrec R A a).rTensor A + (lCirc R A a).lTensor A) ((τ ∘ₗ α + β) b) +
    (rCirc R A b).lTensor A (((2 : ℕ) • (τ ∘ₗ α) + β) a) - (rPrec R A b).rTensor A (τ (α a))
/-- Second pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd2 (α : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap
  ∀ a b : A, τ (α (circ a b - circ b a)) =
    ((lSucc R A a + rPrec R A a).rTensor A + (lCirc R A a).lTensor A) (τ (α b)) -
    ((lSucc R A b + rPrec R A b).rTensor A + (lCirc R A b).lTensor A) (τ (α a))
/-- Third pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd3 (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap; ∀ a b : A, (α + β) (succ a b + prec b a) =
    (rSucc R A b + lPrec R A b).lTensor A (((2 : ℕ) • (τ ∘ₗ α) + β) a) -
    (lPrec R A b).rTensor A (α a) + ((lSucc R A a + (2 : ℕ) • rPrec R A a).rTensor A +
      (lSucc R A a + rPrec R A a).lTensor A) ((α + β) b)
/-- Fourth pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd4 (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap
  ∀ a b : A, (α + β - τ ∘ₗ α - τ ∘ₗ β) (prec b a) =
    (lPrec R A b).lTensor A ((τ ∘ₗ α + β) a) - (lPrec R A b).rTensor A ((α + τ ∘ₗ β) a) +
    (rPrec R A a).lTensor A ((α + β) b) - (rPrec R A a).rTensor A ((τ ∘ₗ α + τ ∘ₗ β) b)
/-- Fifth pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd5 (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap; ∀ a b : A,
    ((rCirc R A b).lTensor A - (rPrec R A b).rTensor A) ((τ ∘ₗ α + β) a) =
      ((rCirc R A a).lTensor A - (rPrec R A a).rTensor A) ((τ ∘ₗ α + β) b)
/-- Sixth pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd6 (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap; ∀ a b : A, τ (α (circ a b)) =
    (rCirc R A b).lTensor A (τ (α a)) + (lSucc R A a + rPrec R A a).rTensor A ((τ ∘ₗ α + β) b)
/-- Seventh pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd7 (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap; ∀ a b : A,
    (rSucc R A b + lPrec R A b).lTensor A (τ (α a)) =
      (rSucc R A b + lPrec R A b).rTensor A (α a) +
      (lSucc R A a + rPrec R A a).lTensor A ((τ ∘ₗ α + τ ∘ₗ β) b) -
      (lSucc R A a + rPrec R A a).rTensor A ((α + β) b)
/-- Eighth pre-Novikov bialgebra compatibility equation. -/
def IsCompatLfd8 (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  let τ := (TensorProduct.comm R A A).toLinearMap; ∀ a b : A, (α + β) (prec b a) =
    (rSucc R A b + lPrec R A b).lTensor A ((τ ∘ₗ α + β) a) + (rPrec R A a).rTensor A ((α + β) b)
/-- Conjunction of all eight bialgebra compatibility equations between `(A, ◁, ▷)` and `(α, β)`. -/
def IsPreNovikovBialgebraCompat (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsCompatLfd1 α β ∧ IsCompatLfd2 α ∧ IsCompatLfd3 α β ∧ IsCompatLfd4 α β ∧
    IsCompatLfd5 α β ∧ IsCompatLfd6 α β ∧ IsCompatLfd7 α β ∧ IsCompatLfd8 α β
theorem isPreNovikovBialgebraCompat_def (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovBialgebraCompat α β ↔
      IsCompatLfd1 α β ∧ IsCompatLfd2 α ∧ IsCompatLfd3 α β ∧ IsCompatLfd4 α β ∧
        IsCompatLfd5 α β ∧ IsCompatLfd6 α β ∧ IsCompatLfd7 α β ∧ IsCompatLfd8 α β := Iff.rfl
@[simp, grind =] theorem isPreNovikovBialgebraCompat_iff (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovBialgebraCompat α β ↔
      IsCompatLfd1 α β ∧ IsCompatLfd2 α ∧ IsCompatLfd3 α β ∧ IsCompatLfd4 α β ∧
        IsCompatLfd5 α β ∧ IsCompatLfd6 α β ∧ IsCompatLfd7 α β ∧ IsCompatLfd8 α β := Iff.rfl
/-- Pre-Novikov `R`-bialgebra: pre-Novikov coalgebra `(α, β)` with `IsPreNovikovBialgebraCompat`. -/
def IsPreNovikovBialgebra (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  IsPreNovikovCoalgebra α β ∧ IsPreNovikovBialgebraCompat α β
theorem isPreNovikovBialgebra_def (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovBialgebra α β ↔ IsPreNovikovCoalgebra α β ∧ IsPreNovikovBialgebraCompat α β :=
  Iff.rfl
@[simp, grind =] theorem isPreNovikovBialgebra_iff (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovBialgebra α β ↔ IsPreNovikovCoalgebra α β ∧ IsPreNovikovBialgebraCompat α β :=
  Iff.rfl
namespace IsPreNovikovBialgebra
variable {α β : A →ₗ[R] A ⊗[R] A}
theorem coalgebra (h : IsPreNovikovBialgebra α β) : IsPreNovikovCoalgebra α β := h.1
theorem compat (h : IsPreNovikovBialgebra α β) : IsPreNovikovBialgebraCompat α β := h.2
theorem lfd1 (h : IsPreNovikovBialgebra α β) : IsCompatLfd1 α β := h.2.1
theorem lfd2 (h : IsPreNovikovBialgebra α β) : IsCompatLfd2 α := h.2.2.1
theorem lfd3 (h : IsPreNovikovBialgebra α β) : IsCompatLfd3 α β := h.2.2.2.1
theorem lfd4 (h : IsPreNovikovBialgebra α β) : IsCompatLfd4 α β := h.2.2.2.2.1
theorem lfd5 (h : IsPreNovikovBialgebra α β) : IsCompatLfd5 α β := h.2.2.2.2.2.1
theorem lfd6 (h : IsPreNovikovBialgebra α β) : IsCompatLfd6 α β := h.2.2.2.2.2.2.1
theorem lfd7 (h : IsPreNovikovBialgebra α β) : IsCompatLfd7 α β := h.2.2.2.2.2.2.2.1
theorem lfd8 (h : IsPreNovikovBialgebra α β) : IsCompatLfd8 α β := h.2.2.2.2.2.2.2.2
end IsPreNovikovBialgebra
end PreNovikovBialgebraDefs
section PreNovikovBialgebraMaps
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
/-- Unbundled pre-Novikov bialgebra predicate for explicit bilinear maps and coproducts. -/
def IsPreNovikovBialgebraMaps (precMap succMap : A →ₗ[R] A →ₗ[R] A)
    (α β : A →ₗ[R] A ⊗[R] A) : Prop :=
  ∃ hA : IsPreNovikovPair precMap succMap,
    @IsPreNovikovBialgebra R A _ (preNovikovRingOfPair hA) (preNovikovAlgebraOfPair hA) α β
theorem isPreNovikovBialgebraMaps_def (precMap succMap : A →ₗ[R] A →ₗ[R] A)
    (α β : A →ₗ[R] A ⊗[R] A) :
    IsPreNovikovBialgebraMaps precMap succMap α β ↔ ∃ hA : IsPreNovikovPair precMap succMap,
      @IsPreNovikovBialgebra R A _ (preNovikovRingOfPair hA) (preNovikovAlgebraOfPair hA) α β :=
  Iff.rfl
@[simp, grind =] theorem isPreNovikovBialgebraMaps_precBilin_succBilin
    {B : Type*} [PreNovikovRing B] [PreNovikovAlgebra R B] (α β : B →ₗ[R] B ⊗[R] B) :
    IsPreNovikovBialgebraMaps (precBilin R B) (succBilin R B) α β ↔ IsPreNovikovBialgebra α β :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PreNovikovAlgebra.isPreNovikovPair R B, h⟩⟩
end PreNovikovBialgebraMaps
/-! ### 2. Two-Dimensional Pre-Novikov Bialgebra Witness -/
/-- Two-dimensional pre-Novikov bialgebra carrier `R · e₁ ⊕ R · e₂`. -/
@[ext] structure TwoDimPreNovikov (R : Type*) where
  /-- Coordinate along `e₁`. -/
  fst : R
  /-- Coordinate along `e₂`. -/
  snd : R
namespace TwoDimPreNovikov
section BasicOps
variable {R S : Type*}
instance [Zero R] : Zero (TwoDimPreNovikov R) := ⟨⟨0, 0⟩⟩
instance [Add R] : Add (TwoDimPreNovikov R) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance [Neg R] : Neg (TwoDimPreNovikov R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance [Sub R] : Sub (TwoDimPreNovikov R) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance [SMul S R] : SMul S (TwoDimPreNovikov R) := ⟨fun s x ↦ ⟨s • x.fst, s • x.snd⟩⟩
@[simp] theorem zero_fst [Zero R] : (0 : TwoDimPreNovikov R).fst = 0 := rfl
@[simp] theorem zero_snd [Zero R] : (0 : TwoDimPreNovikov R).snd = 0 := rfl
@[simp] theorem add_fst [Add R] (x y : TwoDimPreNovikov R) : (x + y).1 = x.1 + y.1 := rfl
@[simp] theorem add_snd [Add R] (x y : TwoDimPreNovikov R) : (x + y).2 = x.2 + y.2 := rfl
@[simp] theorem neg_fst [Neg R] (x : TwoDimPreNovikov R) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd [Neg R] (x : TwoDimPreNovikov R) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst [Sub R] (x y : TwoDimPreNovikov R) : (x - y).1 = x.1 - y.1 := rfl
@[simp] theorem sub_snd [Sub R] (x y : TwoDimPreNovikov R) : (x - y).2 = x.2 - y.2 := rfl
@[simp] theorem smul_fst [SMul S R] (s : S) (x : TwoDimPreNovikov R) : (s • x).1 = s • x.1 := rfl
@[simp] theorem smul_snd [SMul S R] (s : S) (x : TwoDimPreNovikov R) : (s • x).2 = s • x.2 := rfl
end BasicOps
section ModuleOps
variable {R : Type*} [CommRing R]
instance : AddCommGroup (TwoDimPreNovikov R) :=
  Function.Injective.addCommGroup (fun x : TwoDimPreNovikov R ↦ (x.fst, x.snd))
    (fun _ _ h ↦ TwoDimPreNovikov.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance : Module R (TwoDimPreNovikov R) :=
  Function.Injective.module R ⟨⟨fun x : TwoDimPreNovikov R ↦ (x.fst, x.snd), rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ TwoDimPreNovikov.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) (fun _ _ ↦ rfl)
end ModuleOps
section ExplicitR
variable (R : Type*) [CommRing R]
/-- First basis element `e₁ = (1, 0)`. -/
def e₁ : TwoDimPreNovikov R := ⟨1, 0⟩
/-- Second basis element `e₂ = (0, 1)`. -/
def e₂ : TwoDimPreNovikov R := ⟨0, 1⟩
/-- First coordinate `R`-linear projection on `TwoDimPreNovikov R`. -/
def fstLinear : TwoDimPreNovikov R →ₗ[R] R := ⟨⟨fst, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Second coordinate `R`-linear projection on `TwoDimPreNovikov R`. -/
def sndLinear : TwoDimPreNovikov R →ₗ[R] R := ⟨⟨snd, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
end ExplicitR
section AlgebraOps
variable {R : Type*} [CommRing R]
@[simp] theorem e₁_fst : (e₁ R).fst = 1 := rfl
@[simp] theorem e₁_snd : (e₁ R).snd = 0 := rfl
@[simp] theorem e₂_fst : (e₂ R).fst = 0 := rfl
@[simp] theorem e₂_snd : (e₂ R).snd = 1 := rfl
instance [Nontrivial R] : Nontrivial (TwoDimPreNovikov R) :=
  ⟨⟨0, e₁ R, fun h ↦ zero_ne_one (congrArg fst h)⟩⟩
instance : PreNovikovRing (TwoDimPreNovikov R) :=
  { (inferInstance : AddCommGroup (TwoDimPreNovikov R)) with
    prec := fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩, succ := fun _ _ ↦ 0,
    add_prec := fun _ _ _ ↦ by ext <;> simp <;> ring,
    prec_add := fun _ _ _ ↦ by ext <;> simp <;> ring,
    add_succ := fun _ _ _ ↦ by simp, succ_add := fun _ _ _ ↦ by simp,
    succ_succ := fun _ _ _ ↦ by simp, succ_prec := fun _ _ _ ↦ by ext <;> simp <;> ring,
    circ_succ_eq_succ_prec := fun _ _ _ ↦ by ext <;> simp,
    prec_right_comm := fun _ _ _ ↦ by ext <;> dsimp <;> ring }
@[simp] theorem prec_fst (x y : TwoDimPreNovikov R) : (prec x y).fst = x.fst * y.fst := rfl
@[simp] theorem prec_snd (x y : TwoDimPreNovikov R) :
    (prec x y).snd = x.fst * y.snd + x.snd * y.fst := rfl
@[simp] theorem succ_eq_zero (x y : TwoDimPreNovikov R) : succ x y = 0 := rfl
@[simp] theorem circ_eq_prec (x y : TwoDimPreNovikov R) : circ x y = prec x y := add_zero _
instance : PreNovikovAlgebra R (TwoDimPreNovikov R) :=
  { (inferInstance : Module R (TwoDimPreNovikov R)) with
    smul_prec := fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring,
    prec_smul := fun _ _ _ ↦ by ext <;> simp [smul_eq_mul] <;> ring,
    smul_succ := fun r _ _ ↦ (smul_zero r).symm, succ_smul := fun r _ _ ↦ (smul_zero r).symm }
theorem prec_comm (x y : TwoDimPreNovikov R) : prec x y = prec y x := by ext <;> simp <;> ring
@[simp] theorem prec_e₂_right (x : TwoDimPreNovikov R) : prec x (e₂ R) = x.fst • e₂ R := by
  ext <;> simp
@[simp] theorem prec_e₂_left (x : TwoDimPreNovikov R) : prec (e₂ R) x = x.fst • e₂ R := by
  ext <;> simp [mul_comm]
@[simp] theorem fstLinear_apply (x : TwoDimPreNovikov R) : fstLinear R x = x.fst := rfl
@[simp] theorem sndLinear_apply (x : TwoDimPreNovikov R) : sndLinear R x = x.snd := rfl
end AlgebraOps
end TwoDimPreNovikov
section TwoDimBialgebra
variable (R : Type*) [CommRing R]
/-- Canonical `R`-linear equivalence `(R × R) ≃ₗ[R] TwoDimPreNovikov R`. -/
def ofTwoDimPreNovikov : (R × R) ≃ₗ[R] TwoDimPreNovikov R :=
  { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun x ↦ (x.fst, x.snd),
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- First coproduct `α(x) = x.fst • (e₂ ⊗ₜ e₂)` on `TwoDimPreNovikov R`. -/
def twoDimAlpha : TwoDimPreNovikov R →ₗ[R] TwoDimPreNovikov R ⊗[R] TwoDimPreNovikov R :=
  LinearMap.toSpanSingleton R _ (TwoDimPreNovikov.e₂ R ⊗ₜ[R] TwoDimPreNovikov.e₂ R) ∘ₗ
    TwoDimPreNovikov.fstLinear R
/-- Second coproduct `β = -α` on `TwoDimPreNovikov R`. -/
def twoDimBeta : TwoDimPreNovikov R →ₗ[R] TwoDimPreNovikov R ⊗[R] TwoDimPreNovikov R :=
  -twoDimAlpha R
@[simp, grind =] theorem twoDimAlpha_apply (x : TwoDimPreNovikov R) :
    twoDimAlpha R x = x.fst • (TwoDimPreNovikov.e₂ R ⊗ₜ[R] TwoDimPreNovikov.e₂ R) := rfl
@[simp, grind =] theorem twoDimBeta_apply (x : TwoDimPreNovikov R) :
    twoDimBeta R x = -(x.fst • (TwoDimPreNovikov.e₂ R ⊗ₜ[R] TwoDimPreNovikov.e₂ R)) := rfl
/-- Over any nontrivial commutative ring `R`, `twoDimAlpha R` is nonzero. -/
theorem twoDimAlpha_ne_zero [Nontrivial R] : twoDimAlpha R ≠ 0 := fun h ↦ by
  have h1 := congrArg ((TensorProduct.lid R R).toLinearMap ∘ₗ
      TensorProduct.map (TwoDimPreNovikov.sndLinear R) (TwoDimPreNovikov.sndLinear R))
    (DFunLike.congr_fun h (TwoDimPreNovikov.e₁ R))
  simp at h1
/-- `(twoDimAlpha R, twoDimBeta R)` is a pre-Novikov coalgebra on `TwoDimPreNovikov R`. -/
theorem isPreNovikovCoalgebra_twoDim : IsPreNovikovCoalgebra (twoDimAlpha R) (twoDimBeta R) := by
  have hadd : twoDimAlpha R + twoDimBeta R = 0 := add_neg_cancel (twoDimAlpha R)
  rw [isPreNovikovCoalgebra_iff, hadd]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp
/-- `(TwoDimPreNovikov R, twoDimAlpha R, twoDimBeta R)` is a pre-Novikov `R`-bialgebra. -/
theorem isPreNovikovBialgebra_twoDim : IsPreNovikovBialgebra (twoDimAlpha R) (twoDimBeta R) := by
  refine ⟨isPreNovikovCoalgebra_twoDim R, ?_⟩
  let τ := (TensorProduct.comm R (TwoDimPreNovikov R) (TwoDimPreNovikov R)).toLinearMap
  have hτ : τ ∘ₗ twoDimAlpha R = twoDimAlpha R := by ext x; simp [τ]
  have hadd : twoDimAlpha R + twoDimBeta R = 0 := add_neg_cancel (twoDimAlpha R)
  have hτβ : τ ∘ₗ twoDimAlpha R + twoDimBeta R = 0 := by rw [hτ, hadd]
  have hατβ : twoDimAlpha R + τ ∘ₗ twoDimBeta R = 0 := by
    change twoDimAlpha R + τ ∘ₗ (-twoDimAlpha R) = 0; rw [LinearMap.comp_neg, hτ, add_neg_cancel]
  have hττ : τ ∘ₗ twoDimAlpha R + τ ∘ₗ twoDimBeta R = 0 := by
    rw [← LinearMap.comp_add, hadd, LinearMap.comp_zero]
  have h2 : (2 : ℕ) • (τ ∘ₗ twoDimAlpha R) + twoDimBeta R = twoDimAlpha R := by
    rw [hτ, two_nsmul, add_assoc, hadd, add_zero]
  have hsub : twoDimAlpha R + twoDimBeta R - τ ∘ₗ twoDimAlpha R - τ ∘ₗ twoDimBeta R = 0 := by
    rw [sub_sub, hadd, hττ, sub_zero]
  refine ⟨fun _ _ ↦ by rw [hτβ, h2]; simp [smul_tmul], fun a b ↦ by
      rw [TwoDimPreNovikov.circ_eq_prec, TwoDimPreNovikov.circ_eq_prec,
        TwoDimPreNovikov.prec_comm a b, sub_self]; simp [smul_tmul, smul_smul, mul_comm],
    fun _ _ ↦ by rw [hadd, h2]; simp [smul_tmul],
    fun _ _ ↦ by rw [hsub, hτβ, hατβ, hadd, hττ]; simp,
    fun _ _ ↦ by rw [hτβ]; simp, fun _ _ ↦ by rw [hτβ]; simp [smul_smul],
    fun _ _ ↦ by rw [hττ, hadd]; simp [smul_tmul], fun _ _ ↦ by rw [hadd, hτβ]; simp⟩
end TwoDimBialgebra
/-! ### 3. Quasi-Frobenius Novikov & Quadratic Pre-Novikov Algebras (`\label{qn}`–`\label{t12}`) -/
section BilinearForms
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
/-- A bilinear form `ω : LinearMap.BilinForm R M` is *skew-symmetric* if `ω x y = -ω y x`. -/
def IsSkewSymmBilin (ω : LinearMap.BilinForm R M) : Prop := ∀ x y : M, ω x y = -ω y x
theorem isSkewSymmBilin_def (ω : LinearMap.BilinForm R M) :
    IsSkewSymmBilin ω ↔ ∀ x y : M, ω x y = -ω y x := Iff.rfl
/-- Every alternating bilinear form over a commutative ring is skew-symmetric. -/
theorem isSkewSymmBilin_of_isAlt {ω : LinearMap.BilinForm R M} (h : ω.IsAlt) :
    IsSkewSymmBilin ω := fun x y ↦ neg_eq_iff_eq_neg.mp (h.neg_eq x y)
/-- Over a field of characteristic zero, skew-symmetry is equivalent to being alternating. -/
theorem isSkewSymmBilin_iff_isAlt {k V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] (ω : LinearMap.BilinForm k V) : IsSkewSymmBilin ω ↔ ω.IsAlt := by
  refine ⟨fun h x ↦ ?_, isSkewSymmBilin_of_isAlt⟩
  have hxx : ω x x + ω x x = 0 := add_eq_zero_iff_eq_neg.mpr (h x x)
  rw [← two_mul] at hxx; exact (mul_eq_zero.mp hxx).resolve_left two_ne_zero
theorem eq_of_forall_bilin_right {ω : LinearMap.BilinForm R M} (hnd : ω.Nondegenerate) {x y : M}
    (h : ∀ c : M, ω x c = ω y c) : x = y :=
  sub_eq_zero.mp <| hnd.1 (x - y) fun c ↦ by rw [LinearMap.BilinForm.sub_left, h c, sub_self]
end BilinearForms
section QuasiFrobeniusDefs
variable {R A : Type*} [CommRing R]
/-- Quasi-Frobenius compatibility between `mul : A →ₗ[R] A →ₗ[R] A` and `ω`. -/
def IsQuasiFrobeniusNovikovMul [AddCommGroup A] [Module R A]
    (mul : A →ₗ[R] A →ₗ[R] A) (ω : LinearMap.BilinForm R A) : Prop :=
  IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧
    ∀ a b c : A, ω (mul a b) c - ω (mul a c + mul c a) b + ω (mul c b) a = 0
/-- Quasi-Frobenius Novikov `R`-algebra. -/
def IsQuasiFrobeniusNovikov [LeftNovikovRing A] [LeftNovikovAlgebra R A]
    (ω : LinearMap.BilinForm R A) : Prop :=
  IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧
    ∀ a b c : A, ω (a * b) c - ω (a * c + c * a) b + ω (c * b) a = 0
theorem isQuasiFrobeniusNovikov_iff_mul [LeftNovikovRing A] [LeftNovikovAlgebra R A]
    (ω : LinearMap.BilinForm R A) :
    IsQuasiFrobeniusNovikov ω ↔ IsQuasiFrobeniusNovikovMul (LinearMap.mul R A) ω := Iff.rfl
/-- Quadratic pre-Novikov invariance condition for explicit bilinear maps `precMap, succMap`. -/
def IsQuadraticPreNovikovMaps [AddCommGroup A] [Module R A]
    (precMap succMap : A →ₗ[R] A →ₗ[R] A) (ω : LinearMap.BilinForm R A) : Prop :=
  IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧
    (∀ a b c : A, ω (succMap a b) c =
      ω ((precMap a c + succMap a c) + (precMap c a + succMap c a)) b) ∧
    (∀ a b c : A, ω (precMap a b) c = ω a (precMap c b + succMap c b))
/-- A *quadratic pre-Novikov `R`-algebra*. -/
def IsQuadraticPreNovikov [PreNovikovRing A] [PreNovikovAlgebra R A]
    (ω : LinearMap.BilinForm R A) : Prop :=
  IsSkewSymmBilin ω ∧ ω.Nondegenerate ∧
    (∀ a b c : A, ω (succ a b) c = ω (circ a c + circ c a) b) ∧
    (∀ a b c : A, ω (prec a b) c = ω a (circ c b))
@[simp, grind =] theorem isQuadraticPreNovikovMaps_precBilin_succBilin
    [PreNovikovRing A] [PreNovikovAlgebra R A] (ω : LinearMap.BilinForm R A) :
    IsQuadraticPreNovikovMaps (precBilin R A) (succBilin R A) ω ↔ IsQuadraticPreNovikov ω := Iff.rfl
end QuasiFrobeniusDefs
noncomputable section AssociatedPreNovikov
variable {k A : Type*} [Field k]
section BilinConstruction
variable [AddCommGroup A] [Module k A] [FiniteDimensional k A]
/-- Associated `◁` with `ω (qfPrecOfMul mul ω hnd a b) c = ω a (mul c b)`. -/
def qfPrecOfMul (mul : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A)
    (hnd : ω.Nondegenerate) : A →ₗ[k] A →ₗ[k] A :=
  have inj {x y} := eq_of_forall_bilin_right hnd (x := x) (y := y)
  LinearMap.mk₂ k (fun a b ↦ (ω.toDual hnd).symm (ω a ∘ₗ mul.flip b))
    (fun _ _ _ ↦ inj fun _ ↦ by simp) (fun _ _ _ ↦ inj fun _ ↦ by simp)
    (fun _ _ _ ↦ inj fun _ ↦ by simp) (fun _ _ _ ↦ inj fun _ ↦ by simp)
/-- Associated `▷` with `ω (qfSuccOfMul mul ω hnd a b) c = ω (mul a c + mul c a) b`. -/
def qfSuccOfMul (mul : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A)
    (hnd : ω.Nondegenerate) : A →ₗ[k] A →ₗ[k] A :=
  have inj {x y} := eq_of_forall_bilin_right hnd (x := x) (y := y)
  LinearMap.mk₂ k (fun a b ↦ (ω.toDual hnd).symm (ω.flip b ∘ₗ (mul a + mul.flip a)))
    (fun _ _ _ ↦ inj fun _ ↦ by simp [add_add_add_comm]) (fun _ _ _ ↦ inj fun _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ inj fun _ ↦ by simp) (fun _ _ _ ↦ inj fun _ ↦ by simp)
@[simp, grind =] theorem apply_qfPrecOfMul (mul : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A)
    (hnd : ω.Nondegenerate) (a b c : A) : ω (qfPrecOfMul mul ω hnd a b) c = ω a (mul c b) :=
  ω.apply_toDual_symm_apply (hB := hnd) _ c
@[simp, grind =] theorem apply_qfSuccOfMul (mul : A →ₗ[k] A →ₗ[k] A) (ω : LinearMap.BilinForm k A)
    (hnd : ω.Nondegenerate) (a b c : A) :
    ω (qfSuccOfMul mul ω hnd a b) c = ω (mul a c + mul c a) b :=
  ω.apply_toDual_symm_apply (hB := hnd) _ c
/-- For a quasi-Frobenius bilinear pair `(mul, ω)`, `qfPrecOfMul + qfSuccOfMul = mul`. -/
theorem qfPrecOfMul_add_qfSuccOfMul {mul : A →ₗ[k] A →ₗ[k] A} {ω : LinearMap.BilinForm k A}
    (hω : IsQuasiFrobeniusNovikovMul mul ω) (a b : A) :
    qfPrecOfMul mul ω hω.2.1 a b + qfSuccOfMul mul ω hω.2.1 a b = mul a b :=
  eq_of_forall_bilin_right hω.2.1 fun c ↦ by
    rw [LinearMap.BilinForm.add_left, apply_qfPrecOfMul, apply_qfSuccOfMul, hω.1 a (mul c b)]
    have hqn := hω.2.2 a b c; grind
/-- For left Novikov `mul` and quasi-Frobenius `ω`, `(qfPrecOfMul, qfSuccOfMul)` is pre-Novikov. -/
theorem isPreNovikovPair_qfOfMul {mul : A →ₗ[k] A →ₗ[k] A} {ω : LinearMap.BilinForm k A}
    (hmul : IsLeftNovikovMul mul) (hω : IsQuasiFrobeniusNovikovMul mul ω) :
    IsPreNovikovPair (qfPrecOfMul mul ω hω.2.1) (qfSuccOfMul mul ω hω.2.1) := by
  obtain ⟨hlsa, hrc⟩ := hmul; rw [LinearMap.isLeftSymmetric_iff] at hlsa
  have hsum := qfPrecOfMul_add_qfSuccOfMul hω
  refine ⟨fun a b c ↦ eq_of_forall_bilin_right hω.2.1 fun d ↦ ?_,
    fun a b c ↦ eq_of_forall_bilin_right hω.2.1 fun d ↦ ?_,
    fun a b c ↦ eq_of_forall_bilin_right hω.2.1 fun d ↦ ?_,
    fun a b c ↦ eq_of_forall_bilin_right hω.2.1 fun d ↦ by simp only [apply_qfPrecOfMul, hrc d c b]⟩
  · have hvec : (mul b (mul a d + mul d a) + mul (mul a d + mul d a) b) -
        (mul a (mul b d + mul d b) + mul (mul b d + mul d b) a) =
        (mul (mul b a) d + mul d (mul b a)) - (mul (mul a b) d + mul d (mul a b)) := by
      have h1 := hlsa a b d; have h2 := hlsa a d b; have h3 := hlsa b d a; have h4 := hrc d a b
      simp only [map_add, LinearMap.add_apply]; grind
    rw [hsum a b, hsum b a, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.add_left]
    simp only [apply_qfSuccOfMul]; rw [hω.1 (mul a d + mul d a) _, hω.1 (mul b d + mul d b) _,
      apply_qfSuccOfMul, apply_qfSuccOfMul]
    have hlin := congrArg (ω · c) hvec; simp only [LinearMap.BilinForm.sub_left] at hlin; grind
  · have hvec : mul (mul a d + mul d a) c =
        (mul a (mul d c) + mul (mul d c) a) - mul d (mul a c) + mul (mul d c) a := by
      have h1 := hlsa a d c; rw [hrc d a c] at h1; rw [map_add, LinearMap.add_apply]; grind
    rw [hsum a c, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.add_left]
    simp only [apply_qfSuccOfMul, apply_qfPrecOfMul]
    rw [hω.1 (mul a d + mul d a) _, apply_qfPrecOfMul, hω.1 b _, neg_neg,
      hω.1 b (mul d (mul a c)), hω.1 b (mul (mul d c) a)]
    have hlin := congrArg (fun x ↦ ω x b) hvec
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.sub_left] at hlin
    rw [LinearMap.BilinForm.add_left, hlin]; ring
  · have hvec : mul (mul a b) d + mul d (mul a b) = mul a (mul d b) + mul (mul d b) a := by
      have h1 := hlsa a d b; rw [hrc a d b, hrc d a b] at h1; grind
    rw [hsum a b, apply_qfPrecOfMul, apply_qfSuccOfMul, apply_qfSuccOfMul, hvec]
/-- `(qfPrecOfMul, qfSuccOfMul, ω)` satisfies `IsQuadraticPreNovikovMaps`. -/
theorem isQuadraticPreNovikovMaps_qfOfMul {mul : A →ₗ[k] A →ₗ[k] A} {ω : LinearMap.BilinForm k A}
    (hω : IsQuasiFrobeniusNovikovMul mul ω) :
    IsQuadraticPreNovikovMaps (qfPrecOfMul mul ω hω.2.1) (qfSuccOfMul mul ω hω.2.1) ω := by
  have hsum := qfPrecOfMul_add_qfSuccOfMul hω
  exact ⟨hω.1, hω.2.1, fun a b c ↦ by rw [hsum a c, hsum c a, apply_qfSuccOfMul],
    fun a b c ↦ by rw [hsum c b, apply_qfPrecOfMul]⟩
end BilinConstruction
section LeftNovikovConstruction
variable [LeftNovikovRing A] [LeftNovikovAlgebra k A] [FiniteDimensional k A]
/-- Associated left-triangle bilinear map `a ◁ b` of `(A, *, ω)`. -/
def qfPrec (ω : LinearMap.BilinForm k A) (hnd : ω.Nondegenerate) : A →ₗ[k] A →ₗ[k] A :=
  qfPrecOfMul (LinearMap.mul k A) ω hnd
/-- Associated right-triangle bilinear map `a ▷ b` of `(A, *, ω)`. -/
def qfSucc (ω : LinearMap.BilinForm k A) (hnd : ω.Nondegenerate) : A →ₗ[k] A →ₗ[k] A :=
  qfSuccOfMul (LinearMap.mul k A) ω hnd
@[simp, grind =] theorem apply_qfPrec (ω : LinearMap.BilinForm k A) (hnd : ω.Nondegenerate)
    (a b c : A) : ω (qfPrec ω hnd a b) c = ω a (c * b) := ω.apply_toDual_symm_apply (hB := hnd) _ c
@[simp, grind =] theorem apply_qfSucc (ω : LinearMap.BilinForm k A) (hnd : ω.Nondegenerate)
    (a b c : A) : ω (qfSucc ω hnd a b) c = ω (a * c + c * a) b :=
  ω.apply_toDual_symm_apply (hB := hnd) _ c
/-- On a finite-dimensional quasi-Frobenius Novikov algebra, `qfPrec + qfSucc = (· * ·)`. -/
theorem qfPrec_add_qfSucc {ω : LinearMap.BilinForm k A} (hω : IsQuasiFrobeniusNovikov ω)
    (a b : A) : qfPrec ω hω.2.1 a b + qfSucc ω hω.2.1 a b = a * b :=
  qfPrecOfMul_add_qfSuccOfMul (mul := LinearMap.mul k A) hω a b
/-- `(qfPrec, qfSucc)` defines a pre-Novikov algebra structure on `A`. -/
theorem isPreNovikovPair_qf {ω : LinearMap.BilinForm k A} (hω : IsQuasiFrobeniusNovikov ω) :
    IsPreNovikovPair (qfPrec ω hω.2.1) (qfSucc ω hω.2.1) :=
  isPreNovikovPair_qfOfMul (LeftNovikovAlgebra.isLeftNovikovMul k A) hω
/-- The associated pre-Novikov algebra of `(A, *, ω)` is quadratic with respect to `ω`. -/
theorem isQuadraticPreNovikov_qf {ω : LinearMap.BilinForm k A} (hω : IsQuasiFrobeniusNovikov ω) :
    @IsQuadraticPreNovikov k A _ (preNovikovRingOfPair (isPreNovikovPair_qf hω))
      (preNovikovAlgebraOfPair (isPreNovikovPair_qf hω)) ω :=
  isQuadraticPreNovikovMaps_qfOfMul (mul := LinearMap.mul k A) hω
end LeftNovikovConstruction
end AssociatedPreNovikov
/-! ### 4. Double Construction of Quasi-Frobenius Novikov Algebras -/
section CanonicalSymplecticForm
/-- Canonical skew-symmetric bilinear form `ω((a, f), (b, g)) = f b - g a`. -/
def canonicalDualSympForm (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    LinearMap.BilinForm R (A × Dual R A) :=
  LinearMap.mk₂ R (fun u v ↦ u.2 v.1 - v.2 u.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
@[simp, grind =] theorem canonicalDualSympForm_apply {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (u v : A × Dual R A) : canonicalDualSympForm R A u v = u.2 v.1 - v.2 u.1 := rfl
/-- `canonicalDualSympForm R A` is alternating over any commutative ring `R`. -/
theorem isAlt_canonicalDualSympForm (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    (canonicalDualSympForm R A).IsAlt :=
  fun u ↦ sub_self (u.2 u.1)
/-- `canonicalDualSympForm R A` is skew-symmetric over any commutative ring `R`. -/
theorem isSkewSymmBilin_canonicalDualSympForm (R A : Type*) [CommRing R] [AddCommGroup A]
    [Module R A] : IsSkewSymmBilin (canonicalDualSympForm R A) :=
  fun u v ↦ (neg_sub (v.2 u.1) (u.2 v.1)).symm
/-- Over any field `k`, `canonicalDualSympForm k A` is nondegenerate on `A × Dual k A`. -/
theorem nondegenerate_canonicalDualSympForm (k A : Type*) [Field k] [AddCommGroup A]
    [Module k A] : (canonicalDualSympForm k A).Nondegenerate := by
  have hleft : (canonicalDualSympForm k A).SeparatingLeft := fun ⟨a, f⟩ h ↦
    Prod.ext ((Module.forall_dual_apply_eq_zero_iff k a).mp fun g ↦ by simpa using h (0, g))
      (LinearMap.ext fun b ↦ by simpa using h (b, 0))
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ by
    rw [isSkewSymmBilin_canonicalDualSympForm k A v u, hv u, neg_zero]⟩
end CanonicalSymplecticForm
section ContractionsAndDualComul
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
/-- Dual `R`-bilinear multiplication `γ* : A* →ₗ[R] A* →ₗ[R] A*` (`(f, g) ↦ a ↦ ⟨f ⊗ g, γ a⟩`). -/
def coalgDualMul (γ : A →ₗ[R] A ⊗[R] A) : Dual R A →ₗ[R] Dual R A →ₗ[R] Dual R A :=
  LinearMap.mk₂ R (fun f g ↦ dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ γ)
    (fun _ _ _ ↦ by ext; simp [add_tmul])
    (fun _ _ _ ↦ by ext; simp [smul_tmul, tmul_smul, smul_eq_mul])
    (fun _ _ _ ↦ by ext; simp [tmul_add]) (fun _ _ _ ↦ by ext; simp [tmul_smul, smul_eq_mul])
@[simp, grind =] theorem coalgDualMul_apply (γ : A →ₗ[R] A ⊗[R] A) (f g : Dual R A) (a : A) :
    coalgDualMul γ f g a = dualDistrib R A A (f ⊗ₜ[R] g) (γ a) := rfl
@[simp] theorem coalgDualMul_add (γ₁ γ₂ : A →ₗ[R] A ⊗[R] A) :
    coalgDualMul (γ₁ + γ₂) = coalgDualMul γ₁ + coalgDualMul γ₂ := by ext f g a; simp
/-- Left contraction `(x ⊗ₜ y, f) ↦ f x • y` on `A ⊗[R] A`. -/
def contrLeft : (A ⊗[R] A) →ₗ[R] Dual R A →ₗ[R] A :=
  lift <| LinearMap.mk₂ R (fun x y ↦ LinearMap.smulRight (Module.Dual.eval R A x) y)
    (fun _ _ _ ↦ by ext; simp [add_smul]) (fun _ _ _ ↦ by ext; simp [mul_smul])
    (fun _ _ _ ↦ by ext; simp) (fun r _ _ ↦ by ext; simp [smul_comm r])
/-- Right contraction `(x ⊗ₜ y, g) ↦ g y • x` on `A ⊗[R] A`. -/
def contrRight : (A ⊗[R] A) →ₗ[R] Dual R A →ₗ[R] A :=
  contrLeft ∘ₗ (TensorProduct.comm R A A).toLinearMap
@[simp, grind =] theorem contrLeft_tmul (x y : A) (f : Dual R A) :
    contrLeft (x ⊗ₜ[R] y) f = f x • y := rfl
@[simp, grind =] theorem contrRight_tmul (x y : A) (g : Dual R A) :
    contrRight (x ⊗ₜ[R] y) g = g y • x := by simp [contrRight]
@[simp] theorem dualDistrib_comm_apply (f g : Dual R A) (t : A ⊗[R] A) :
    dualDistrib R A A (f ⊗ₜ[R] g) (TensorProduct.comm R A A t) = dualDistrib R A A (g ⊗ₜ[R] f) t :=
  DFunLike.congr_fun
    (f := dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ (TensorProduct.comm R A A).toLinearMap)
    (g := dualDistrib R A A (g ⊗ₜ[R] f)) (ext' fun _ _ ↦ by simp [mul_comm]) t
@[simp] theorem coalgDualMul_comm_comp (γ : A →ₗ[R] A ⊗[R] A) (f g : Dual R A) :
    coalgDualMul ((TensorProduct.comm R A A).toLinearMap ∘ₗ γ) f g = coalgDualMul γ g f := by
  ext a; simp
@[simp, grind =] theorem apply_contrLeft (t : A ⊗[R] A) (f h : Dual R A) :
    h (contrLeft t f) = dualDistrib R A A (f ⊗ₜ[R] h) t :=
  DFunLike.congr_fun (f := h ∘ₗ contrLeft.flip f) (g := dualDistrib R A A (f ⊗ₜ[R] h))
    (ext' fun _ _ ↦ by simp [smul_eq_mul]) t
@[simp, grind =] theorem apply_contrRight (t : A ⊗[R] A) (g h : Dual R A) :
    h (contrRight t g) = dualDistrib R A A (h ⊗ₜ[R] g) t :=
  (apply_contrLeft (TensorProduct.comm R A A t) g h).trans (dualDistrib_comm_apply g h t)
@[simp] private theorem dd_cr (f h g : Dual R A) (γ : A →ₗ[R] A ⊗[R] A) (t : A ⊗[R] A) :
    dualDistrib R A A (f ⊗ₜ[R] h) (γ (contrRight t g)) =
      dualDistrib R A A (coalgDualMul γ f h ⊗ₜ[R] g) t := apply_contrRight t g (coalgDualMul γ f h)
@[simp] private theorem dd_cl (f h g : Dual R A) (γ : A →ₗ[R] A ⊗[R] A) (t : A ⊗[R] A) :
    dualDistrib R A A (f ⊗ₜ[R] h) (γ (contrLeft t g)) =
      dualDistrib R A A (g ⊗ₜ[R] coalgDualMul γ f h) t := apply_contrLeft t g (coalgDualMul γ f h)
@[simp] theorem dualDistrib_rTensor_apply (f g : Dual R A) (S : Module.End R A) (t : A ⊗[R] A) :
    dualDistrib R A A (f ⊗ₜ[R] g) (S.rTensor A t) = dualDistrib R A A ((f ∘ₗ S) ⊗ₜ[R] g) t :=
  DFunLike.congr_fun (f := dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ S.rTensor A)
    (g := dualDistrib R A A ((f ∘ₗ S) ⊗ₜ[R] g)) (ext' fun _ _ ↦ rfl) t
@[simp] theorem dualDistrib_lTensor_apply (f g : Dual R A) (S : Module.End R A) (t : A ⊗[R] A) :
    dualDistrib R A A (f ⊗ₜ[R] g) (S.lTensor A t) = dualDistrib R A A (f ⊗ₜ[R] (g ∘ₗ S)) t :=
  DFunLike.congr_fun (f := dualDistrib R A A (f ⊗ₜ[R] g) ∘ₗ S.lTensor A)
    (g := dualDistrib R A A (f ⊗ₜ[R] (g ∘ₗ S))) (ext' fun _ _ ↦ rfl) t
private def tEval (f g h : Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  dualDistrib R A (A ⊗[R] A) (f ⊗ₜ[R] dualDistrib R A A (g ⊗ₜ[R] h))
private theorem triple_ext {L₁ L₂ : A ⊗[R] (A ⊗[R] A) →ₗ[R] R}
    (h : ∀ x y z, L₁ (x ⊗ₜ (y ⊗ₜ z)) = L₂ (x ⊗ₜ (y ⊗ₜ z))) (w : A ⊗[R] (A ⊗[R] A)) :
    L₁ w = L₂ w :=
  DFunLike.congr_fun (ext' fun x u ↦ DFunLike.congr_fun
    (f := L₁ ∘ₗ mk R A _ x) (g := L₂ ∘ₗ mk R A _ x) (ext' (h x)) u) w
private theorem tEval_s12 (f g h : Dual R A) (w : A ⊗[R] (A ⊗[R] A)) :
    tEval f g h (swap12 R A w) = tEval g f h w :=
  triple_ext (L₁ := tEval f g h ∘ₗ (swap12 R A).toLinearMap)
    (fun _ _ _ ↦ by simp [tEval, mul_left_comm]) w
private theorem tEval_s23 (f g h : Dual R A) (w : A ⊗[R] (A ⊗[R] A)) :
    tEval f g h (swap23 R A w) = tEval f h g w :=
  triple_ext (L₁ := tEval f g h ∘ₗ (swap23 R A).toLinearMap)
    (fun _ _ z ↦ by simp [tEval, mul_comm (g z)]) w
private theorem tEval_left (f g h : Dual R A) (γ₁ γ₂ : A →ₗ[R] A ⊗[R] A) (a : A) :
    tEval f g h (coassocLeft γ₁ γ₂ a) = coalgDualMul γ₂ (coalgDualMul γ₁ f g) h a :=
  DFunLike.congr_fun
    (f := tEval f g h ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ γ₁.rTensor A)
    (g := dualDistrib R A A (coalgDualMul γ₁ f g ⊗ₜ[R] h))
    (ext' fun u z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, dualDistrib_apply,
        coalgDualMul_apply]
      exact DFunLike.congr_fun
        (f := tEval f g h ∘ₗ (TensorProduct.assoc R A A A).toLinearMap ∘ₗ (mk R _ A).flip z)
        (g := LinearMap.mulRight R (h z) ∘ₗ dualDistrib R A A (f ⊗ₜ[R] g))
        (ext' fun _ _ ↦ by simp [tEval, mul_assoc]) (γ₁ u)) (γ₂ a)
private theorem tEval_right (f g h : Dual R A) (γ₁ γ₂ : A →ₗ[R] A ⊗[R] A) (a : A) :
    tEval f g h (coassocRight γ₁ γ₂ a) = coalgDualMul γ₂ f (coalgDualMul γ₁ g h) a :=
  DFunLike.congr_fun (f := tEval f g h ∘ₗ γ₁.lTensor A)
    (g := dualDistrib R A A (f ⊗ₜ[R] coalgDualMul γ₁ g h))
    (ext' fun _ _ ↦ by simp [tEval]) (γ₂ a)
/-- Any pre-Novikov coalgebra `(α, β)` induces a pre-Novikov algebra on `Dual R A`. -/
theorem isPreNovikovPair_coalgDualMul {α β : A →ₗ[R] A ⊗[R] A}
    (hco : IsPreNovikovCoalgebra α β) : IsPreNovikovPair (coalgDualMul α) (coalgDualMul β) := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hco
  refine ⟨fun f g h ↦ LinearMap.ext fun a ↦ ?_, fun f g h ↦ LinearMap.ext fun a ↦ ?_,
    fun f g h ↦ LinearMap.ext fun a ↦ ?_, fun f g h ↦ LinearMap.ext fun a ↦ ?_⟩
  · have h2 := congrArg (tEval f g h) (hc2 a)
    simp only [map_sub, map_add, map_zero, tEval_right, tEval_s12, tEval_left, coalgDualMul_add,
      LinearMap.add_apply, LinearMap.sub_apply] at h2 ⊢; grind
  · have h1 := congrArg (tEval g f h) (hc1 a)
    simp only [map_sub, map_add, map_zero, tEval_left, tEval_s12, tEval_right, coalgDualMul_add,
      LinearMap.add_apply, LinearMap.sub_apply] at h1 ⊢; grind
  · have h3 := congrArg (tEval f g h) (hc3 a)
    simp only [map_sub, map_zero, tEval_s23, tEval_left, coalgDualMul_add,
      LinearMap.add_apply] at h3 ⊢; grind
  · have h4 := congrArg (tEval f g h) (hc4 a)
    simp only [map_sub, map_zero, tEval_s23, tEval_left] at h4; grind
private theorem dual_circ_assoc_symm {α β : A →ₗ[R] A ⊗[R] A} (hco : IsPreNovikovCoalgebra α β)
    (f g h : Dual R A) : coalgDualMul (α + β) (coalgDualMul (α + β) f g) h -
        coalgDualMul (α + β) f (coalgDualMul (α + β) g h) =
      coalgDualMul (α + β) (coalgDualMul (α + β) g f) h -
        coalgDualMul (α + β) g (coalgDualMul (α + β) f h) := by
  have hd := isPreNovikovPair_coalgDualMul hco; refine LinearMap.ext fun a ↦ ?_
  have h1 := DFunLike.congr_fun (hd.1 f g h) a; have h2 := DFunLike.congr_fun (hd.2.1 f g h) a
  have h3 := DFunLike.congr_fun (hd.2.1 g f h) a
  simp only [coalgDualMul_add, LinearMap.sub_apply, LinearMap.add_apply, map_add] at h1 h2 h3 ⊢
  grind
private theorem dual_circ_right_comm {α β : A →ₗ[R] A ⊗[R] A} (hco : IsPreNovikovCoalgebra α β)
    (f g h : Dual R A) : coalgDualMul (α + β) (coalgDualMul (α + β) f g) h =
      coalgDualMul (α + β) (coalgDualMul (α + β) f h) g := by
  have hd := isPreNovikovPair_coalgDualMul hco; refine LinearMap.ext fun a ↦ ?_
  have h1 := DFunLike.congr_fun (hd.2.2.2 f g h) a; have h2 := DFunLike.congr_fun (hd.2.2.1 f g h) a
  have h3 := DFunLike.congr_fun (hd.2.2.1 f h g) a
  simp only [coalgDualMul_add, LinearMap.add_apply, map_add] at h2 h3 ⊢; grind
end ContractionsAndDualComul
section DoubleProductExplicit
variable {R A : Type*} [CommRing R] [PreNovikovRing A] [PreNovikovAlgebra R A]
section PrivateContrSimp
variable (f g h : Dual R A) (a b : A) (t : A ⊗[R] A)
@[simp] private theorem ap_pr : f (prec b (contrRight t g)) =
    dualDistrib R A A ((f ∘ₗ lPrec R A b) ⊗ₜ[R] g) t := apply_contrRight t g (f ∘ₗ lPrec R A b)
@[simp] private theorem ap_pl : f (prec b (contrLeft t g)) =
    dualDistrib R A A (g ⊗ₜ[R] (f ∘ₗ lPrec R A b)) t := apply_contrLeft t g (f ∘ₗ lPrec R A b)
@[simp] private theorem ap_sr : g (succ (contrRight t f) b) =
    dualDistrib R A A ((g ∘ₗ rSucc R A b) ⊗ₜ[R] f) t := apply_contrRight t f (g ∘ₗ rSucc R A b)
@[simp] private theorem ap_sl : g (succ (contrLeft t f) b) =
    dualDistrib R A A (f ⊗ₜ[R] (g ∘ₗ rSucc R A b)) t := apply_contrLeft t f (g ∘ₗ rSucc R A b)
@[simp] private theorem ap_crl : h (circ (contrRight t f) b) =
    dualDistrib R A A ((h ∘ₗ rCirc R A b) ⊗ₜ[R] f) t := apply_contrRight t f (h ∘ₗ rCirc R A b)
@[simp] private theorem ap_crr : h (circ a (contrRight t f)) =
    dualDistrib R A A ((h ∘ₗ lCirc R A a) ⊗ₜ[R] f) t := apply_contrRight t f (h ∘ₗ lCirc R A a)
@[simp] private theorem ap_cll : h (circ (contrLeft t f) b) =
    dualDistrib R A A (f ⊗ₜ[R] (h ∘ₗ rCirc R A b)) t := apply_contrLeft t f (h ∘ₗ rCirc R A b)
@[simp] private theorem ap_clr : h (circ a (contrLeft t f)) =
    dualDistrib R A A (f ⊗ₜ[R] (h ∘ₗ lCirc R A a)) t := apply_contrLeft t f (h ∘ₗ lCirc R A a)
end PrivateContrSimp
/-- Explicit `R`-bilinear multiplication on `A × Dual R A` realizing the double construction. -/
def doubleNovikovMul (α β : A →ₗ[R] A ⊗[R] A) :
    (A × Dual R A) →ₗ[R] (A × Dual R A) →ₗ[R] (A × Dual R A) :=
  let τ := (TensorProduct.comm R A A).toLinearMap
  LinearMap.mk₂ R
    (fun u v ↦ (circ u.1 v.1 + contrRight (α u.1) v.2 - contrLeft ((β + τ ∘ₗ α) v.1) u.2,
      coalgDualMul (α + β) u.2 v.2 + u.2 ∘ₗ rPrec R A v.1 - v.2 ∘ₗ (lSucc R A u.1 + rPrec R A u.1)))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (LinearMap.ext fun _ ↦ by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by ext; simp [smul_eq_mul]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp; abel) (LinearMap.ext fun _ ↦ by simp; abel))
    (fun _ _ _ ↦ Prod.ext (by simp [smul_sub, smul_add]) (by ext; simp [smul_eq_mul]; ring))
@[simp, grind =] theorem doubleNovikovMul_fst (α β : A →ₗ[R] A ⊗[R] A) (u v : A × Dual R A) :
    (doubleNovikovMul α β u v).1 = circ u.1 v.1 + contrRight (α u.1) v.2 -
      contrLeft ((β + (TensorProduct.comm R A A).toLinearMap ∘ₗ α) v.1) u.2 := rfl
@[simp, grind =] theorem doubleNovikovMul_snd_apply (α β : A →ₗ[R] A ⊗[R] A) (u v : A × Dual R A)
    (c : A) : (doubleNovikovMul α β u v).2 c =
      coalgDualMul (α + β) u.2 v.2 c + u.2 (prec c v.1) - v.2 (succ u.1 c + prec c u.1) := rfl
section HomogeneousRewrites
variable (α β : A →ₗ[R] A ⊗[R] A) (a b : A) (f g : Dual R A) (u v : A × Dual R A)
private theorem dm_ii : doubleNovikovMul α β (a, 0) (b, 0) = (circ a b, 0) :=
  Prod.ext (by simp) (by ext; simp)
private theorem dm_dd : doubleNovikovMul α β (0, f) (0, g) = (0, coalgDualMul (α + β) f g) :=
  Prod.ext (by simp) (by ext; simp)
private theorem dm_id : doubleNovikovMul α β (a, 0) (0, g) =
    (contrRight (α a) g, -(g ∘ₗ (lSucc R A a + rPrec R A a))) := Prod.ext (by simp) (by ext; simp)
private theorem dm_di : doubleNovikovMul α β (0, f) (b, 0) =
    (-contrLeft ((β + (TensorProduct.comm R A A).toLinearMap ∘ₗ α) b) f, f ∘ₗ rPrec R A b) :=
  Prod.ext (by simp) (by ext; simp)
private theorem dm_ir : doubleNovikovMul α β u (b, 0) =
    (circ u.1 b - contrLeft ((β + (TensorProduct.comm R A A).toLinearMap ∘ₗ α) b) u.2,
      u.2 ∘ₗ rPrec R A b) := Prod.ext (by simp) (by ext; simp)
private theorem dm_rr : doubleNovikovMul α β u (0, g) =
    (contrRight (α u.1) g, coalgDualMul (α + β) u.2 g - g ∘ₗ (lSucc R A u.1 + rPrec R A u.1)) :=
  Prod.ext (by simp) (by ext; simp)
private theorem dm_il : doubleNovikovMul α β (a, 0) v =
    (circ a v.1 + contrRight (α a) v.2, -(v.2 ∘ₗ (lSucc R A a + rPrec R A a))) :=
  Prod.ext (by simp) (by ext; simp)
private theorem dm_rl : doubleNovikovMul α β (0, f) v =
    (-contrLeft ((β + (TensorProduct.comm R A A).toLinearMap ∘ₗ α) v.1) f,
      coalgDualMul (α + β) f v.2 + f ∘ₗ rPrec R A v.1) := Prod.ext (by simp) (by ext; simp)
end HomogeneousRewrites
/-- `doubleNovikovMul α β` satisfies `IsQuasiFrobeniusNovikovMul` for `canonicalDualSympForm`. -/
theorem isQuasiFrobeniusNovikovMul_doubleNovikovMul {k B : Type*} [Field k] [PreNovikovRing B]
    [PreNovikovAlgebra k B] (α β : B →ₗ[k] B ⊗[k] B) :
    IsQuasiFrobeniusNovikovMul (doubleNovikovMul α β) (canonicalDualSympForm k B) :=
  ⟨isSkewSymmBilin_canonicalDualSympForm k B, nondegenerate_canonicalDualSympForm k B,
    fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ ↦ by simp [circ_def]; ring⟩
end DoubleProductExplicit
section ProdBilinearReduction
variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]
section Terms
variable {B : Type*} [AddCommGroup B] [Module R B] (M : B →ₗ[R] B →ₗ[R] B) (x y z : B)
private def lsaT : B := (M (M x y) z - M x (M y z)) - (M (M y x) z - M y (M x z))
private def rcT : B := M (M x y) z - M (M x z) y
private theorem lsaT_swap : lsaT M x y z = -lsaT M y x z := (neg_sub _ _).symm
private theorem rcT_swap : rcT M x y z = -rcT M x z y := (neg_sub _ _).symm
end Terms
private theorem trilinear_prod_zero {P : Type*} [AddCommGroup P]
    (T : (M₁ × M₂) → (M₁ × M₂) → (M₁ × M₂) → P)
    (h1 : ∀ u₁ u₂ v w, T (u₁ + u₂) v w = T u₁ v w + T u₂ v w)
    (h2 : ∀ u v₁ v₂ w, T u (v₁ + v₂) w = T u v₁ w + T u v₂ w)
    (h3 : ∀ u v w₁ w₂, T u v (w₁ + w₂) = T u v w₁ + T u v w₂)
    (c111 : ∀ a b c, T (a, 0) (b, 0) (c, 0) = 0) (c112 : ∀ a b h, T (a, 0) (b, 0) (0, h) = 0)
    (c121 : ∀ a g c, T (a, 0) (0, g) (c, 0) = 0) (c122 : ∀ a g h, T (a, 0) (0, g) (0, h) = 0)
    (c211 : ∀ f b c, T (0, f) (b, 0) (c, 0) = 0) (c212 : ∀ f b h, T (0, f) (b, 0) (0, h) = 0)
    (c221 : ∀ f g c, T (0, f) (0, g) (c, 0) = 0) (c222 : ∀ f g h, T (0, f) (0, g) (0, h) = 0)
    (u v w : M₁ × M₂) : T u v w = 0 := by
  have d : ∀ p : M₁ × M₂, p = (p.1, 0) + (0, p.2) :=
    fun p ↦ Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  rw [d u, d v, d w, h1, h2, h2, h3, h3, h3, h3, c111, c112, c121, c122, c211, c212, c221, c222]
  abel
private theorem isLeftSymmetric_prod_iff (M : (M₁ × M₂) →ₗ[R] (M₁ × M₂) →ₗ[R] (M₁ × M₂)) :
    LinearMap.IsLeftSymmetric M ↔
      (∀ a b c, lsaT M (a, 0) (b, 0) (c, 0) = 0) ∧ (∀ f g h, lsaT M (0, f) (0, g) (0, h) = 0) ∧
      (∀ a b f, lsaT M (0, f) (a, 0) (b, 0) = 0) ∧ (∀ a b f, lsaT M (a, 0) (b, 0) (0, f) = 0) ∧
      (∀ a f g, lsaT M (a, 0) (0, f) (0, g) = 0) ∧ (∀ a f g, lsaT M (0, f) (0, g) (a, 0) = 0) := by
  rw [LinearMap.isLeftSymmetric_iff]
  refine ⟨fun H ↦ by simp only [lsaT, sub_eq_zero]; exact ⟨fun _ _ _ ↦ H _ _ _,
      fun _ _ _ ↦ H _ _ _, fun _ _ _ ↦ H _ _ _, fun _ _ _ ↦ H _ _ _, fun _ _ _ ↦ H _ _ _,
      fun _ _ _ ↦ H _ _ _⟩, fun ⟨hAAA, hDDD, h1, h2, h3, h4⟩ u v w ↦ sub_eq_zero.mp ?_⟩
  exact trilinear_prod_zero (lsaT M)
    (fun _ _ _ _ ↦ by simp only [lsaT, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [lsaT, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [lsaT, map_add]; abel)
    hAAA h2 (fun a g c ↦ by rw [lsaT_swap, h1 a c g, neg_zero]) h3 (fun f b c ↦ h1 b c f)
    (fun f b h ↦ by rw [lsaT_swap, h3 b f h, neg_zero]) (fun f g c ↦ h4 c f g) hDDD u v w
private theorem mul_right_comm_prod_iff (M : (M₁ × M₂) →ₗ[R] (M₁ × M₂) →ₗ[R] (M₁ × M₂)) :
    (∀ u v w, M (M u v) w = M (M u w) v) ↔
      (∀ a b c, rcT M (a, 0) (b, 0) (c, 0) = 0) ∧ (∀ f g h, rcT M (0, f) (0, g) (0, h) = 0) ∧
      (∀ a b f, rcT M (0, f) (b, 0) (a, 0) = 0) ∧ (∀ a b f, rcT M (a, 0) (b, 0) (0, f) = 0) ∧
      (∀ a f g, rcT M (a, 0) (0, g) (0, f) = 0) ∧ (∀ a f g, rcT M (0, f) (0, g) (a, 0) = 0) := by
  refine ⟨fun H ↦ by simp only [rcT, sub_eq_zero]; exact ⟨fun _ _ _ ↦ H _ _ _,
      fun _ _ _ ↦ H _ _ _, fun _ _ _ ↦ H _ _ _, fun _ _ _ ↦ H _ _ _, fun _ _ _ ↦ H _ _ _,
      fun _ _ _ ↦ H _ _ _⟩, fun ⟨hAAA, hDDD, h5, h6, h7, h8⟩ u v w ↦ sub_eq_zero.mp ?_⟩
  exact trilinear_prod_zero (rcT M)
    (fun _ _ _ _ ↦ by simp only [rcT, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [rcT, map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ _ ↦ by simp only [rcT, map_add, LinearMap.add_apply]; abel)
    hAAA h6 (fun a g c ↦ by rw [rcT_swap, h6 a c g, neg_zero]) (fun a g h ↦ h7 a h g)
    (fun f b c ↦ h5 c b f) (fun f b h ↦ by rw [rcT_swap, h8 b f h, neg_zero])
    (fun f g c ↦ h8 c f g) hDDD u v w
end ProdBilinearReduction
noncomputable section DoubleEquivalence
private theorem vec_eq_of_forall_dual (k : Type*) {V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {x y : V} (h : ∀ f : Dual k V, f x = f y) : x = y :=
  sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff k (x - y)).mp fun f ↦ by
    rw [map_sub, h f, sub_self]
variable {k A : Type*} [Field k] [PreNovikovRing A] [PreNovikovAlgebra k A] [FiniteDimensional k A]
private theorem tensor_eq_iff_forall_dualDistrib (t₁ t₂ : A ⊗[k] A) :
    t₁ = t₂ ↔ ∀ f g : Dual k A, dualDistrib k A A (f ⊗ₜ[k] g) (t₁ - t₂) = 0 := by
  refine ⟨fun h f g ↦ by rw [h, sub_self, map_zero], fun h ↦ sub_eq_zero.mp ?_⟩
  rw [← Module.forall_dual_apply_eq_zero_iff k]; intro φ
  obtain ⟨u, rfl⟩ := (dualDistribEquiv k A A).surjective φ
  change (dualDistribEquiv k A A).toLinearMap u (t₁ - t₂) = 0; rw [toLinearMap_dualDistribEquiv]
  induction u using TensorProduct.inductionOn with
  | tmul f g => exact h f g
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
private theorem prod_zero_snd_iff (p : A → A → Dual k A → A × Dual k A)
    (lhs rhs : A → A → A ⊗[k] A) (h2 : ∀ a b f c, (p a b f).2 c = 0)
    (h1 : ∀ a b f h, h (p a b f).1 = dualDistrib k A A (f ⊗ₜ[k] h) (lhs a b - rhs a b)) :
    (∀ a b f, p a b f = 0) ↔ ∀ a b, lhs a b = rhs a b := by
  refine ⟨fun H a b ↦ (tensor_eq_iff_forall_dualDistrib _ _).mpr fun f h ↦ ?_,
    fun H a b f ↦ Prod.ext (vec_eq_of_forall_dual k fun h ↦ ?_) (LinearMap.ext (h2 a b f))⟩
  · rw [← h1 a b f h, congrArg (fun q ↦ h q.1) (H a b f), Prod.fst_zero, map_zero]
  · rw [Prod.fst_zero, map_zero, h1 a b f h, H a b, sub_self, map_zero]
private theorem prod_zero_fst_iff (p : A → Dual k A → Dual k A → A × Dual k A)
    (lhs rhs : A → A → A ⊗[k] A) (h1 : ∀ (a : A) (f g h : Dual k A), h (p a f g).1 = 0)
    (h2 : ∀ a b f g, (p a f g).2 b = dualDistrib k A A (f ⊗ₜ[k] g) (lhs a b - rhs a b)) :
    (∀ a f g, p a f g = 0) ↔ ∀ a b, lhs a b = rhs a b := by
  refine ⟨fun H a b ↦ (tensor_eq_iff_forall_dualDistrib _ _).mpr fun f g ↦ ?_,
    fun H a f g ↦ Prod.ext (vec_eq_of_forall_dual k fun h ↦ by
      rw [Prod.fst_zero, map_zero, h1 a f g h]) (LinearMap.ext fun b ↦ ?_)⟩
  · rw [← h2 a b f g, congrArg (fun q ↦ q.2 b) (H a f g), Prod.snd_zero, LinearMap.zero_apply]
  · rw [Prod.snd_zero, LinearMap.zero_apply, h2 a b f g, H a b, sub_self, map_zero]
/-- Double construction of quasi-Frobenius Novikov algebras on `A × Dual k A`. -/
def IsDoubleQuasiFrobeniusNovikov (α β : A →ₗ[k] A ⊗[k] A)
    (mul : (A × Dual k A) →ₗ[k] (A × Dual k A) →ₗ[k] (A × Dual k A)) : Prop :=
  let ω := canonicalDualSympForm k A; let hnd := nondegenerate_canonicalDualSympForm k A
  IsLeftNovikovMul mul ∧ IsQuasiFrobeniusNovikovMul mul ω ∧
    (∀ a b : A, qfPrecOfMul mul ω hnd (a, 0) (b, 0) = (prec a b, 0)) ∧
    (∀ a b : A, qfSuccOfMul mul ω hnd (a, 0) (b, 0) = (succ a b, 0)) ∧
    (∀ f g : Dual k A, qfPrecOfMul mul ω hnd (0, f) (0, g) = (0, coalgDualMul α f g)) ∧
    (∀ f g : Dual k A, qfSuccOfMul mul ω hnd (0, f) (0, g) = (0, coalgDualMul β f g))
/-- Associated pre-Novikov structure of any double construction is quadratic. -/
theorem isQuadraticPreNovikov_of_doubleQuasiFrobeniusNovikov {α β : A →ₗ[k] A ⊗[k] A}
    {mul : (A × Dual k A) →ₗ[k] (A × Dual k A) →ₗ[k] (A × Dual k A)}
    (h : IsDoubleQuasiFrobeniusNovikov α β mul) :
    have hpair := isPreNovikovPair_qfOfMul h.1 h.2.1
    @IsQuadraticPreNovikov k (A × Dual k A) _
      (preNovikovRingOfPair hpair) (preNovikovAlgebraOfPair hpair) (canonicalDualSympForm k A) :=
  isQuadraticPreNovikovMaps_qfOfMul h.2.1
/-- `doubleNovikovMul α β` satisfies all four pre-Novikov subalgebra conditions. -/
theorem subalgebra_qfOfMul_doubleNovikovMul (α β : A →ₗ[k] A ⊗[k] A) :
    let ω := canonicalDualSympForm k A; let hnd := nondegenerate_canonicalDualSympForm k A
    let mul := doubleNovikovMul α β
    (∀ a b : A, qfPrecOfMul mul ω hnd (a, 0) (b, 0) = (prec a b, 0)) ∧
      (∀ a b : A, qfSuccOfMul mul ω hnd (a, 0) (b, 0) = (succ a b, 0)) ∧
      (∀ f g : Dual k A, qfPrecOfMul mul ω hnd (0, f) (0, g) = (0, coalgDualMul α f g)) ∧
      (∀ f g : Dual k A, qfSuccOfMul mul ω hnd (0, f) (0, g) = (0, coalgDualMul β f g)) := by
  dsimp only; have hnd := nondegenerate_canonicalDualSympForm k A
  exact ⟨fun _ _ ↦ eq_of_forall_bilin_right hnd fun ⟨_, _⟩ ↦ by simp,
    fun _ _ ↦ eq_of_forall_bilin_right hnd fun ⟨_, _⟩ ↦ by simp,
    fun _ _ ↦ eq_of_forall_bilin_right hnd fun ⟨_, _⟩ ↦ by simp,
    fun _ _ ↦ eq_of_forall_bilin_right hnd fun ⟨_, _⟩ ↦ by simp⟩
/-- Any `mul` satisfying `IsDoubleQuasiFrobeniusNovikov α β mul` equals `doubleNovikovMul α β`. -/
theorem eq_doubleNovikovMul_of_isDoubleQuasiFrobeniusNovikov {α β : A →ₗ[k] A ⊗[k] A}
    {mul : (A × Dual k A) →ₗ[k] (A × Dual k A) →ₗ[k] (A × Dual k A)}
    (h : IsDoubleQuasiFrobeniusNovikov α β mul) : mul = doubleNovikovMul α β := by
  obtain ⟨_, hqf, hAp, hAs, hDp, hDs⟩ := h; let ω := canonicalDualSympForm k A
  have hsum := qfPrecOfMul_add_qfSuccOfMul hqf
  have hAA : ∀ a b, mul (a, 0) (b, 0) = doubleNovikovMul α β (a, 0) (b, 0) := fun a b ↦ by
    rw [← hsum (a, 0) (b, 0), hAp a b, hAs a b, dm_ii]; exact Prod.ext rfl (add_zero 0)
  have hDD : ∀ f g, mul (0, f) (0, g) = doubleNovikovMul α β (0, f) (0, g) := fun f g ↦ by
    rw [← hsum (0, f) (0, g), hDp f g, hDs f g, dm_dd, coalgDualMul_add]
    exact Prod.ext (add_zero 0) rfl
  have hDA_snd : ∀ f b c, (mul (0, f) (b, 0)).2 c = f (prec c b) := fun f b c ↦ by
    have ht := apply_qfPrecOfMul mul ω hqf.2.1 (c, 0) (b, 0) (0, f)
    rw [hAp c b] at ht; simpa [ω] using ht.symm
  have hAD_snd : ∀ a g c, (mul (a, 0) (0, g)).2 c = -g (succ a c + prec c a) := fun a g c ↦ by
    have ht := apply_qfSuccOfMul mul ω hqf.2.1 (a, 0) (c, 0) (0, g)
    rw [hAs a c] at ht; simp [ω, hDA_snd g a c] at ht ⊢; grind
  have hAD_fst : ∀ a g, (mul (a, 0) (0, g)).1 = contrRight (α a) g := fun a g ↦
    vec_eq_of_forall_dual k fun h ↦ by
      have ht := apply_qfPrecOfMul mul ω hqf.2.1 (0, h) (0, g) (a, 0)
      rw [hDp h g] at ht; simpa [ω] using ht.symm
  have hDA_fst : ∀ f b, (mul (0, f) (b, 0)).1 =
      -contrLeft ((β + (TensorProduct.comm k A A).toLinearMap ∘ₗ α) b) f := fun f b ↦
    vec_eq_of_forall_dual k fun h ↦ by
      have ht := apply_qfSuccOfMul mul ω hqf.2.1 (0, f) (0, h) (b, 0)
      rw [hDs f h] at ht; simp [ω, hAD_fst b f] at ht ⊢; grind
  have hAD : ∀ a g, mul (a, 0) (0, g) = doubleNovikovMul α β (a, 0) (0, g) := fun a g ↦
    Prod.ext (by rw [hAD_fst, dm_id]) (LinearMap.ext fun _ ↦ by rw [hAD_snd, dm_id]; rfl)
  have hDA : ∀ f b, mul (0, f) (b, 0) = doubleNovikovMul α β (0, f) (b, 0) := fun f b ↦
    Prod.ext (by rw [hDA_fst, dm_di]) (LinearMap.ext fun _ ↦ by rw [hDA_snd, dm_di]; rfl)
  refine LinearMap.ext fun ⟨a, f⟩ ↦ LinearMap.ext fun ⟨b, g⟩ ↦ ?_
  have d : ∀ u : A × Dual k A, u = (u.1, 0) + (0, u.2) :=
    fun u ↦ Prod.ext (add_zero u.1).symm (zero_add u.2).symm
  rw [d (a, f), d (b, g)]; simp only [map_add, LinearMap.add_apply, hAA, hAD, hDA, hDD]
private theorem doubleMul_lfd1_iff (α β : A →ₗ[k] A ⊗[k] A) :
    (∀ a b f, lsaT (doubleNovikovMul α β) (0, f) (a, 0) (b, 0) = 0) ↔ IsCompatLfd1 α β := by
  dsimp only [IsCompatLfd1]; refine prod_zero_snd_iff _ _ _ (fun a b f c ↦ ?_) (fun a b f h ↦ ?_)
  · dsimp only [lsaT]; rw [dm_ii, dm_ir, dm_di, dm_di, dm_ir, dm_id, dm_il, dm_di]
    have hsp := congrArg f (succ_prec a c b); have hrc := congrArg f (prec_right_comm c a b)
    simp only [map_sub, map_add, ← circ_def] at hsp; simp; grind
  · dsimp only [lsaT]; rw [dm_ii, dm_ir, dm_di, dm_di, dm_ir, dm_id, dm_il, dm_di]
    simp [two_mul, LinearMap.comp_add]; ring
private theorem doubleMul_lfd2_iff (α β : A →ₗ[k] A ⊗[k] A) :
    (∀ a b f, lsaT (doubleNovikovMul α β) (a, 0) (b, 0) (0, f) = 0) ↔ IsCompatLfd2 α := by
  dsimp only [IsCompatLfd2]; refine prod_zero_snd_iff _ _ _ (fun a b f c ↦ ?_) (fun a b f h ↦ ?_)
  · dsimp only [lsaT]; rw [dm_ii, dm_id, dm_il, dm_id, dm_ii, dm_id, dm_il, dm_id]
    have h1 := congrArg f (succ_succ a b c); have h2 := congrArg f (succ_prec a c b)
    have h3 := congrArg f (succ_prec b c a); have h4 := congrArg f (prec_right_comm c a b)
    simp only [map_sub, map_add, ← circ_def] at h1 h2 h3; simp; grind
  · dsimp only [lsaT]; rw [dm_ii, dm_id, dm_il, dm_id, dm_ii, dm_id, dm_il, dm_id]
    simp [LinearMap.comp_add]; ring
private theorem doubleMul_lfd3_iff {α β : A →ₗ[k] A ⊗[k] A} (hco : IsPreNovikovCoalgebra α β) :
    (∀ a f g, lsaT (doubleNovikovMul α β) (a, 0) (0, f) (0, g) = 0) ↔ IsCompatLfd3 α β := by
  have hd := isPreNovikovPair_coalgDualMul hco; dsimp only [IsCompatLfd3]
  refine prod_zero_fst_iff _ _ _ (fun a f g h ↦ ?_) (fun a b f g ↦ ?_)
  · dsimp only [lsaT]; rw [dm_dd, dm_rr, dm_id, dm_id, dm_rr, dm_di, dm_rl, dm_id]
    have hp := DFunLike.congr_fun (hd.2.1 f h g) a; have hr := DFunLike.congr_fun (hd.2.2.2 h g f) a
    simp at hp hr; simp; grind
  · dsimp only [lsaT]; rw [dm_dd, dm_rr, dm_id, dm_id, dm_rr, dm_di, dm_rl, dm_id]
    simp [two_mul, LinearMap.comp_add]; ring
private theorem doubleMul_lfd4_iff {α β : A →ₗ[k] A ⊗[k] A} (hco : IsPreNovikovCoalgebra α β) :
    (∀ a f g, lsaT (doubleNovikovMul α β) (0, f) (0, g) (a, 0) = 0) ↔ IsCompatLfd4 α β := by
  have hd := isPreNovikovPair_coalgDualMul hco; dsimp only [IsCompatLfd4]
  refine prod_zero_fst_iff _ _ _ (fun a f g h ↦ ?_) (fun a b f g ↦ ?_)
  · dsimp only [lsaT]; rw [dm_dd, dm_di, dm_rl, dm_di, dm_dd, dm_di, dm_rl, dm_di]
    have h1 := DFunLike.congr_fun (hd.1 f g h) a; have h2 := DFunLike.congr_fun (hd.2.1 f h g) a
    have h3 := DFunLike.congr_fun (hd.2.1 g h f) a; have h4 := DFunLike.congr_fun (hd.2.2.2 h f g) a
    simp at h1 h2 h3 h4; simp; grind
  · dsimp only [lsaT]; rw [dm_dd, dm_di, dm_rl, dm_di, dm_dd, dm_di, dm_rl, dm_di]; simp; ring
private theorem doubleMul_lfd5_iff (α β : A →ₗ[k] A ⊗[k] A) :
    (∀ a b f, rcT (doubleNovikovMul α β) (0, f) (b, 0) (a, 0) = 0) ↔ IsCompatLfd5 α β := by
  dsimp only [IsCompatLfd5]; refine prod_zero_snd_iff _ _ _
    (fun a b f c ↦ by dsimp only [rcT]; simp [prec_right_comm c b a])
    (fun a b f h ↦ by dsimp only [rcT]; rw [dm_ir, dm_di, dm_ir, dm_di]; simp; ring)
private theorem doubleMul_lfd6_iff (α β : A →ₗ[k] A ⊗[k] A) :
    (∀ a b f, rcT (doubleNovikovMul α β) (a, 0) (b, 0) (0, f) = 0) ↔ IsCompatLfd6 α β := by
  dsimp only [IsCompatLfd6]; refine prod_zero_snd_iff _ _ _ (fun a b f c ↦ ?_) (fun a b f h ↦ ?_)
  · dsimp only [rcT]; rw [dm_ii, dm_id, dm_ir, dm_id]
    have h1 := congrArg f (succ_prec a c b); have h2 := congrArg f (circ_succ_eq_succ_prec a b c)
    have h3 := congrArg f (prec_right_comm c a b)
    simp only [map_sub, map_add, ← circ_def] at h1 h2; simp; grind
  · dsimp only [rcT]; rw [dm_ii, dm_id, dm_ir, dm_id]; simp [LinearMap.comp_add]; ring
private theorem doubleMul_lfd7_iff {α β : A →ₗ[k] A ⊗[k] A} (hco : IsPreNovikovCoalgebra α β) :
    (∀ a f g, rcT (doubleNovikovMul α β) (a, 0) (0, g) (0, f) = 0) ↔ IsCompatLfd7 α β := by
  have hd := isPreNovikovPair_coalgDualMul hco; dsimp only [IsCompatLfd7]
  refine prod_zero_fst_iff _ _ _ (fun a f g h ↦ ?_) (fun a b f g ↦ ?_)
  · dsimp only [rcT]; rw [dm_rr, dm_id, dm_rr, dm_id]
    have hr := DFunLike.congr_fun (hd.2.2.2 h f g) a; simp at hr; simp [hr]
  · dsimp only [rcT]; rw [dm_rr, dm_id, dm_rr, dm_id]; simp [LinearMap.comp_add]; ring
private theorem doubleMul_lfd8_iff {α β : A →ₗ[k] A ⊗[k] A} (hco : IsPreNovikovCoalgebra α β) :
    (∀ a f g, rcT (doubleNovikovMul α β) (0, f) (0, g) (a, 0) = 0) ↔ IsCompatLfd8 α β := by
  have hd := isPreNovikovPair_coalgDualMul hco; dsimp only [IsCompatLfd8]
  refine prod_zero_fst_iff _ _ _ (fun a f g h ↦ ?_) (fun a b f g ↦ ?_)
  · dsimp only [rcT]; rw [dm_dd, dm_rr, dm_di, dm_di]
    have h1 := DFunLike.congr_fun (hd.2.1 f h g) a; have h2 := DFunLike.congr_fun (hd.2.2.1 f g h) a
    have h3 := DFunLike.congr_fun (hd.2.2.2 h f g) a; simp at h1 h2 h3; simp; grind
  · dsimp only [rcT]; rw [dm_dd, dm_rr, dm_di, dm_di]; simp [LinearMap.comp_add]; ring
/-- For coalgebra `(α, β)`, `doubleNovikovMul α β` is left Novikov iff
`IsPreNovikovBialgebraCompat`. -/
theorem isLeftNovikovMul_doubleNovikovMul_iff {α β : A →ₗ[k] A ⊗[k] A}
    (hco : IsPreNovikovCoalgebra α β) :
    IsLeftNovikovMul (doubleNovikovMul α β) ↔ IsPreNovikovBialgebraCompat α β := by
  have hAAA_lsa : ∀ a b c : A, lsaT (doubleNovikovMul α β) (a, 0) (b, 0) (c, 0) = 0 :=
    fun a b c ↦ Prod.ext (by simp [lsaT, dm_ii, sub_eq_zero.mpr (circ_assoc_symm a b c)])
      (by simp [lsaT, dm_ii])
  have hDDD_lsa : ∀ f g h : Dual k A, lsaT (doubleNovikovMul α β) (0, f) (0, g) (0, h) = 0 :=
    fun f g h ↦ Prod.ext (by simp [lsaT, dm_dd])
      (by simpa [lsaT, dm_dd, sub_eq_zero] using dual_circ_assoc_symm hco f g h)
  have hAAA_rc : ∀ a b c : A, rcT (doubleNovikovMul α β) (a, 0) (b, 0) (c, 0) = 0 :=
    fun a b c ↦ by simp only [rcT, dm_ii, circ_right_comm a b c, sub_self]
  have hDDD_rc : ∀ f g h : Dual k A, rcT (doubleNovikovMul α β) (0, f) (0, g) (0, h) = 0 :=
    fun f g h ↦ by simp only [rcT, dm_dd, dual_circ_right_comm hco f g h, sub_self]
  rw [isLeftNovikovMul_iff, isLeftSymmetric_prod_iff, mul_right_comm_prod_iff,
    doubleMul_lfd1_iff, doubleMul_lfd2_iff, doubleMul_lfd3_iff hco, doubleMul_lfd4_iff hco,
    doubleMul_lfd5_iff, doubleMul_lfd6_iff, doubleMul_lfd7_iff hco, doubleMul_lfd8_iff hco,
    isPreNovikovBialgebraCompat_iff]
  exact ⟨fun ⟨⟨_, _, h1, h2, h3, h4⟩, ⟨_, _, h5, h6, h7, h8⟩⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨⟨hAAA_lsa, hDDD_lsa, h1, h2, h3, h4⟩, ⟨hAAA_rc, hDDD_rc, h5, h6, h7, h8⟩⟩⟩
/-- On finite-dimensional `A`, a pre-Novikov coalgebra `(α, β)` forms a pre-Novikov bialgebra iff
it admits a double construction on `A × Dual k A`. -/
theorem isPreNovikovBialgebra_iff_exists_doubleQuasiFrobeniusNovikov
    {α β : A →ₗ[k] A ⊗[k] A} (hco : IsPreNovikovCoalgebra α β) :
    IsPreNovikovBialgebra α β ↔ ∃ mul, IsDoubleQuasiFrobeniusNovikov α β mul := by
  refine ⟨fun hb ↦ ⟨doubleNovikovMul α β, ?_⟩, fun ⟨mul, hmul⟩ ↦ ⟨hco, ?_⟩⟩
  · have hsub := subalgebra_qfOfMul_doubleNovikovMul α β
    exact ⟨(isLeftNovikovMul_doubleNovikovMul_iff hco).mpr hb.2,
      isQuasiFrobeniusNovikovMul_doubleNovikovMul α β, hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2⟩
  · have h1 := hmul.1; rw [eq_doubleNovikovMul_of_isDoubleQuasiFrobeniusNovikov hmul] at h1
    exact (isLeftNovikovMul_doubleNovikovMul_iff hco).mp h1
end DoubleEquivalence

/-! ### 5. Pre-Lie Bialgebras and Quadratic Right Novikov Algebras -/
section PreLieBialgebraAndQuadRightNovikov
variable {R L B : Type*} [CommRing R]

/-- First pre-Lie bialgebra compatibility equation for explicit maps. -/
def IsPreLieBialgebraCompat1Maps [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  let τ := (TensorProduct.comm R L L).toLinearMap
  ∀ a b : L, (δ - τ ∘ₗ δ) (mul a b) - (mul a).rTensor L ((δ - τ ∘ₗ δ) b) -
    (mul a).lTensor L ((δ - τ ∘ₗ δ) b) - (mul.flip b).lTensor L (δ a) +
    (mul.flip b).rTensor L (τ (δ a)) = 0

/-- Second pre-Lie bialgebra compatibility equation for explicit maps. -/
def IsPreLieBialgebraCompat2Maps [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  ∀ a b : L, δ (mul a b - mul b a) - (mul.flip b - mul b).lTensor L (δ a) -
    (mul a - mul.flip a).lTensor L (δ b) - (mul a).rTensor L (δ b) + (mul b).rTensor L (δ a) = 0

/-- Unbundled pre-Lie bialgebra predicate for explicit multiplication `mul` and coproduct `δ`. -/
def IsPreLieBialgebraMaps [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  LinearMap.IsLeftSymmetric mul ∧ IsPreLieCoalgebra δ ∧
    IsPreLieBialgebraCompat1Maps mul δ ∧ IsPreLieBialgebraCompat2Maps mul δ

theorem isPreLieBialgebraMaps_def [AddCommGroup L] [Module R L]
    (mul : L →ₗ[R] L →ₗ[R] L) (δ : L →ₗ[R] L ⊗[R] L) :
    IsPreLieBialgebraMaps mul δ ↔ LinearMap.IsLeftSymmetric mul ∧ IsPreLieCoalgebra δ ∧
      IsPreLieBialgebraCompat1Maps mul δ ∧ IsPreLieBialgebraCompat2Maps mul δ := Iff.rfl

/-- First pre-Lie bialgebra compatibility equation. -/
def IsPreLieBialgebraCompat1 [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  IsPreLieBialgebraCompat1Maps (LinearMap.mul R L) δ

/-- Second pre-Lie bialgebra compatibility equation. -/
def IsPreLieBialgebraCompat2 [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  IsPreLieBialgebraCompat2Maps (LinearMap.mul R L) δ

/-- Pre-Lie `R`-bialgebra: a pre-Lie coalgebra `δ` satisfying
`IsPreLieBialgebraCompat1` and `IsPreLieBialgebraCompat2`. -/
def IsPreLieBialgebra [LeftPreLieRing L] [LeftPreLieAlgebra R L] (δ : L →ₗ[R] L ⊗[R] L) : Prop :=
  IsPreLieCoalgebra δ ∧ IsPreLieBialgebraCompat1 δ ∧ IsPreLieBialgebraCompat2 δ

theorem isPreLieBialgebra_def [LeftPreLieRing L] [LeftPreLieAlgebra R L] (δ : L →ₗ[R] L ⊗[R] L) :
    IsPreLieBialgebra δ ↔
      IsPreLieCoalgebra δ ∧ IsPreLieBialgebraCompat1 δ ∧ IsPreLieBialgebraCompat2 δ := Iff.rfl

@[simp, grind =] theorem isPreLieBialgebra_iff [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (δ : L →ₗ[R] L ⊗[R] L) :
    IsPreLieBialgebra δ ↔
      IsPreLieCoalgebra δ ∧ IsPreLieBialgebraCompat1 δ ∧ IsPreLieBialgebraCompat2 δ := Iff.rfl

theorem isPreLieBialgebra_iff_maps [LeftPreLieRing L] [LeftPreLieAlgebra R L]
    (δ : L →ₗ[R] L ⊗[R] L) :
    IsPreLieBialgebra δ ↔ IsPreLieBialgebraMaps (LinearMap.mul R L) δ :=
  ⟨fun h ↦ ⟨LeftPreLieAlgebra.isLeftSymmetric_mul, h⟩, fun h ↦ h.2⟩

/-- Right Novikov invariance identity `(x * y, z) = -(x, y * z + z * y)`. -/
def IsRightNovikovInvariantBilin [RightNovikovRing B] [RightNovikovAlgebra R B]
    (form : LinearMap.BilinForm R B) : Prop :=
  ∀ x y z : B, form (x * y) z = -form x (y * z + z * y)

theorem isRightNovikovInvariantBilin_def [RightNovikovRing B] [RightNovikovAlgebra R B]
    (form : LinearMap.BilinForm R B) :
    IsRightNovikovInvariantBilin form ↔ ∀ x y z : B, form (x * y) z = -form x (y * z + z * y) :=
  Iff.rfl

/-- A *quadratic right Novikov `R`-algebra* (`\label{Nov-qua}`, `[HBG]`): a right Novikov algebra
equipped with a symmetric nondegenerate bilinear form satisfying `IsRightNovikovInvariantBilin`
(symmetry is part of `[HBG]`'s definition, used in Remark 3.16 and stated explicitly in
Definition 3.17 when `B = B_0`). -/
def IsQuadraticRightNovikov [RightNovikovRing B] [RightNovikovAlgebra R B]
    (form : LinearMap.BilinForm R B) : Prop :=
  form.IsSymm ∧ form.Nondegenerate ∧ IsRightNovikovInvariantBilin form

theorem isQuadraticRightNovikov_def [RightNovikovRing B] [RightNovikovAlgebra R B]
    (form : LinearMap.BilinForm R B) :
    IsQuadraticRightNovikov form ↔
      form.IsSymm ∧ form.Nondegenerate ∧ IsRightNovikovInvariantBilin form := Iff.rfl

@[simp, grind =] theorem isQuadraticRightNovikov_iff [RightNovikovRing B] [RightNovikovAlgebra R B]
    (form : LinearMap.BilinForm R B) :
    IsQuadraticRightNovikov form ↔
      form.IsSymm ∧ form.Nondegenerate ∧ IsRightNovikovInvariantBilin form := Iff.rfl
end PreLieBialgebraAndQuadRightNovikov
end Papers.arxiv_2507_00492
