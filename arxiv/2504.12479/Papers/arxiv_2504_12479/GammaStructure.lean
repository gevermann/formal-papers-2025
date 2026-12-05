module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim Gritskov, Andrey Losev,
   "Perturbations vs deformations", arXiv:2504.12479 (v1), https://arxiv.org/abs/2504.12479v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12479.BetaField
public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.AlgebraTower

/-!
# Figures, Tangent Spaces, and Gamma Structures (`arXiv:2504.12479v1`)

This module formalizes Definitions 5–7 from Section 3.2 of Maksim Gritskov and Andrey Losev,
*Perturbations vs. Deformations* (`arXiv:2504.12479v1`): $R$-figures on an affine scheme
$\mathrm{Spec}(A)$ over $K$, the $R$-module $T_p$ of tangent vectors to an $R$-figure $p$, its
isomorphism with $p$-derivations, the pullback endomorphism $g^*$ of a $p$-preserving
endomorphism, and the $\gamma_g$-structure $\gamma_g = \left.\frac{d}{dt}\right|_{t=0} (g_t)^*$.

## Main declarations

- **Figures & kernels**: `Figure`, `figureKernel`, `mem_figureKernel_iff`.
- **Tangent space to an $R$-figure**: `TangentToFigure`, `TangentToFigure.mkOfDerivation`,
  `FigureTarget`, `FigureDerivation`, `tangentToFigureEquivDerivation`,
  `tangentToFigureEquivDerivationOfAlgebra`, `tangentToFigure_maps_ker`,
  `mem_tangentToFigure_iff_maps_ker_of_range`, `mem_tangentToFigure_iff_maps_ker_of_surjective`,
  `mem_tangentToFigure_iff_maps_ker`, `exists_maps_ker_ne_of_proj_surjective`.
- **Pullback & $\gamma_g$-structure**: `tangentEndoOfFigure`, `tangentEndoOfFigure_apply_snd`,
  `tangentEndoOfFigure_id`, `tangentEndoOfFigure_comp`, `gammaStructure`,
  `gammaStructure_apply_snd`.

## Source correspondence

- `main.tex` (`arXiv:2504.12479v1`): Section 3.2 (lines 226–237),
  Definitions 5, 6, and 7.

## Formalization Notes

- Section 3.2, Definition 6 (`main.tex` lines 230–232) characterizes the tangent space to an
  $R$-figure $p : P(Y) \to_K R$ as those $K$-algebra morphisms
  $q : P(Y) \to_K R[\delta]/(\delta^2)$ mapping $\mathrm{Ker}(p)$ into $(\delta)$, rather than
  lifts satisfying $\mathrm{fst} \circ q = p$.
  When $R = K$ (or when $K \to R$ is surjective), $q(\mathrm{Ker}(p)) \subseteq (\delta)$ is
  equivalent to $\mathrm{fst} \circ q = p$ (`mem_tangentToFigure_iff_maps_ker_of_surjective`). Over
  general $K$-algebras $R$, even when $p$ is surjective—including the paper's own projection
  $\pi : \mathrm{Pert}_{n,k+1}(\mu) \twoheadrightarrow \mathrm{Pert}_{n,k}(\lambda)$ for
  $n, k \ge 1$ over $\mathbb{R}$—the morphism $q(\mu^\alpha) = 2\lambda^\alpha$ maps
  $\mathrm{Ker}(\pi)$ to $0 \in (\delta)$ while $\mathrm{fst}(q(\mu^\alpha)) = 2\lambda^\alpha
  \ne \pi(\mu^\alpha)$ (`exists_maps_ker_ne_of_proj_surjective`). Accordingly,
  `TangentToFigure` uses the sharp lift condition $\mathrm{fst} \circ q = p$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2504_12479

private theorem finsupp_sum_apply {α M ι : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

/-! ### Section 1: $R$-Figures and Tangent Spaces to $R$-Figures -/

/-- An $R$-figure on the affine scheme $\mathrm{Spec}(A)$ over $K$: a $K$-algebra homomorphism
$p : A \to_K R$. -/
abbrev Figure (K A R : Type*) [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] : Type _ :=
  A →ₐ[K] R

/-- The kernel ideal $\mathrm{Ker}(p) \subseteq A$ of functions vanishing on an $R$-figure $p$. -/
def figureKernel {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) : Ideal A :=
  RingHom.ker p.toRingHom

@[simp]
theorem mem_figureKernel_iff {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) (a : A) :
    a ∈ figureKernel p ↔ p a = 0 :=
  Iff.rfl

/-- The tangent space $T_p$ to an $R$-figure $p : A \to_K R$: $K$-algebra lifts
$q : A \to_K R[\delta]/(\delta^2)$ of $p$ along the canonical projection
$R[\delta]/(\delta^2) \twoheadrightarrow R$. -/
structure TangentToFigure (K A R : Type*) [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) where
  /-- Underlying $K$-algebra morphism into `DualNumber R`. -/
  toAlgHom : A →ₐ[K] DualNumber R
  /-- Lift compatibility with `p`. -/
  fst_comp : (TrivSqZeroExt.fstHom R R R).toRingHom.comp toAlgHom.toRingHom = p.toRingHom

namespace TangentToFigure

variable {K A R : Type*} [CommRing K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  {p : Figure K A R}

@[simp]
theorem fst_apply (q : TangentToFigure K A R p) (a : A) : (q.toAlgHom a).fst = p a :=
  RingHom.congr_fun q.fst_comp a

@[ext]
theorem ext_snd {q₁ q₂ : TangentToFigure K A R p}
    (h : ∀ a : A, (q₁.toAlgHom a).snd = (q₂.toAlgHom a).snd) : q₁ = q₂ := by
  cases q₁ with | mk f₁ hf₁ =>
  cases q₂ with | mk f₂ hf₂ =>
  congr 1
  exact AlgHom.ext fun a ↦ TrivSqZeroExt.ext
    ((RingHom.congr_fun hf₁ a).trans (RingHom.congr_fun hf₂ a).symm) (h a)

/-- Construct an element of `TangentToFigure K A R p` from a $p$-derivation `D : A → R`. -/
def mkOfDerivation (p : Figure K A R) (D : A → R)
    (hadd : ∀ a b, D (a + b) = D a + D b) (hsmul : ∀ (k : K) (a : A), D (k • a) = k • D a)
    (hone : D 1 = 0) (hmul : ∀ a b, D (a * b) = p a * D b + p b * D a) :
    TangentToFigure K A R p where
  toAlgHom :=
    { toFun := fun a ↦ (p a, D a)
      map_one' := TrivSqZeroExt.ext (map_one p) hone
      map_mul' := fun a b ↦ TrivSqZeroExt.ext (map_mul p a b) (by
        change D (a * b) = p a * D b + D a * p b; rw [hmul a b, mul_comm (D a) (p b)])
      map_zero' := TrivSqZeroExt.ext (map_zero p) (by simpa using hsmul 0 0)
      map_add' := fun a b ↦ TrivSqZeroExt.ext (map_add p a b) (hadd a b)
      commutes' := fun k ↦ TrivSqZeroExt.ext (p.commutes k) (by
        have hk : algebraMap K A k = k • (1 : A) := Algebra.algebraMap_eq_smul_one k
        rw [hk, hsmul, hone, smul_zero]; rfl) }
  fst_comp := RingHom.ext fun _ ↦ rfl

/-- Zero tangent vector to `p`, sending every element $a \in A$ to $p(a) + 0 \cdot \delta$. -/
instance instZero : Zero (TangentToFigure K A R p) where
  zero := mkOfDerivation p (fun _ ↦ 0) (fun _ _ ↦ (add_zero 0).symm)
    (fun _ _ ↦ (smul_zero _).symm) rfl (fun _ _ ↦ by simp)

/-- Pointwise addition of tangent vectors in the $\delta$-component over $p$. -/
instance instAdd : Add (TangentToFigure K A R p) where
  add q₁ q₂ := mkOfDerivation p (fun a ↦ (q₁.toAlgHom a).snd + (q₂.toAlgHom a).snd)
    (fun _ _ ↦ by simp only [map_add, TrivSqZeroExt.snd_add]; ring)
    (fun _ _ ↦ by simp only [map_smul, TrivSqZeroExt.snd_smul, smul_add])
    (by simp) (fun _ _ ↦ by simp only [map_mul, DualNumber.snd_mul, fst_apply]; ring)

/-- Pointwise negation of tangent vectors in the $\delta$-component over $p$. -/
instance instNeg : Neg (TangentToFigure K A R p) where
  neg q := mkOfDerivation p (fun a ↦ -(q.toAlgHom a).snd)
    (fun _ _ ↦ by simp only [map_add, TrivSqZeroExt.snd_add]; ring)
    (fun _ _ ↦ by simp only [map_smul, TrivSqZeroExt.snd_smul, smul_neg])
    (by simp) (fun _ _ ↦ by simp only [map_mul, DualNumber.snd_mul, fst_apply]; ring)

/-- Pointwise subtraction of tangent vectors in the $\delta$-component over $p$. -/
instance instSub : Sub (TangentToFigure K A R p) where
  sub q₁ q₂ := mkOfDerivation p (fun a ↦ (q₁.toAlgHom a).snd - (q₂.toAlgHom a).snd)
    (fun _ _ ↦ by simp only [map_add, TrivSqZeroExt.snd_add]; ring)
    (fun _ _ ↦ by simp only [map_smul, TrivSqZeroExt.snd_smul, smul_sub])
    (by simp) (fun _ _ ↦ by simp only [map_mul, DualNumber.snd_mul, fst_apply]; ring)

/-- Scalar action of $R$ on `TangentToFigure K A R p` multiplying the $\delta$-component by $r$. -/
instance instSMulR : SMul R (TangentToFigure K A R p) where
  smul r q := mkOfDerivation p (fun a ↦ r * (q.toAlgHom a).snd)
    (fun _ _ ↦ by simp only [map_add, TrivSqZeroExt.snd_add]; ring)
    (fun _ _ ↦ by
      simp only [map_smul, TrivSqZeroExt.snd_smul]
      rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm])
    (by simp) (fun _ _ ↦ by simp only [map_mul, DualNumber.snd_mul, fst_apply]; ring)

@[simp] theorem zero_snd (a : A) : ((0 : TangentToFigure K A R p).toAlgHom a).snd = 0 := rfl
@[simp] theorem add_snd (q₁ q₂ : TangentToFigure K A R p) (a : A) :
    ((q₁ + q₂).toAlgHom a).snd = (q₁.toAlgHom a).snd + (q₂.toAlgHom a).snd := rfl
@[simp] theorem neg_snd (q : TangentToFigure K A R p) (a : A) :
    ((-q).toAlgHom a).snd = -(q.toAlgHom a).snd := rfl
@[simp] theorem sub_snd (q₁ q₂ : TangentToFigure K A R p) (a : A) :
    ((q₁ - q₂).toAlgHom a).snd = (q₁.toAlgHom a).snd - (q₂.toAlgHom a).snd := rfl
@[simp] theorem smul_snd (r : R) (q : TangentToFigure K A R p) (a : A) :
    ((r • q).toAlgHom a).snd = r * (q.toAlgHom a).snd := rfl

/-- Additive commutative group structure on `TangentToFigure K A R p`. -/
instance instAddCommGroup : AddCommGroup (TangentToFigure K A R p) :=
  let : NSMul (TangentToFigure K A R p) := ⟨fun n q ↦ (n : R) • q⟩
  let : ZSMul (TangentToFigure K A R p) := ⟨fun z q ↦ (z : R) • q⟩
  let m : AddMonoid (TangentToFigure K A R p) :=
    @AddMonoid.mk (TangentToFigure K A R p) _ _
      (fun _ _ _ ↦ ext_snd fun _ ↦ by simp [add_assoc])
      (fun _ ↦ ext_snd fun _ ↦ by simp)
      (fun _ ↦ ext_snd fun _ ↦ by simp)
      _
      (fun q ↦ ext_snd fun _ ↦ by
        rw [show (0 : ℕ) • q = ((0 : ℕ) : R) • q from rfl]; simp)
      (fun n q ↦ ext_snd fun _ ↦ by
        rw [show (n + 1 : ℕ) • q = ((n + 1 : ℕ) : R) • q from rfl,
          show n • q = (n : R) • q from rfl]
        simp [add_mul])
  let s : SubNegMonoid (TangentToFigure K A R p) :=
    @SubNegMonoid.mk (TangentToFigure K A R p) m _ _ _
      (fun _ _ ↦ ext_snd fun _ ↦ by simp [sub_eq_add_neg])
      (fun q ↦ ext_snd fun _ ↦ by
        rw [show (0 : ℤ) • q = ((0 : ℤ) : R) • q from rfl]; simp)
      (fun n q ↦ ext_snd fun _ ↦ by
        rw [show ((n.succ : ℕ) : ℤ) • q = (((n.succ : ℕ) : ℤ) : R) • q from rfl,
          show (n : ℤ) • q = ((n : ℤ) : R) • q from rfl]
        simp [add_mul])
      (fun n q ↦ ext_snd fun _ ↦ by
        rw [show Int.negSucc n • q = (Int.negSucc n : R) • q from rfl,
          show ((n.succ : ℕ) : ℤ) • q = (((n.succ : ℕ) : ℤ) : R) • q from rfl]
        simp [Int.cast_negSucc]; ring)
  @AddCommGroup.mk (TangentToFigure K A R p)
    (@AddGroup.mk (TangentToFigure K A R p) s (fun _ ↦ ext_snd fun _ ↦ by simp))
    (fun _ _ ↦ ext_snd fun _ ↦ by simp [add_comm])

/-- Canonical $R$-module structure on the tangent space $T_p$ to an $R$-figure $p$. -/
instance instModule : Module R (TangentToFigure K A R p) where
  one_smul _ := ext_snd fun _ ↦ by simp
  mul_smul _ _ _ := ext_snd fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext_snd fun _ ↦ by simp
  smul_add _ _ _ := ext_snd fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext_snd fun _ ↦ by simp [add_mul]
  zero_smul _ := ext_snd fun _ ↦ by simp

end TangentToFigure

/-! ### Section 2: Derivation Equivalence & Definition 6 Lift Condition -/

/-- Target ring `R` of a figure `p : Figure K A R`, wrapped as a nominal type equipped with the
`A`-module structure induced by `p` (`a • x = ⟨p a * x.val⟩`). -/
@[ext]
structure FigureTarget {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (_p : Figure K A R) where
  /-- Underlying element of `R`. -/
  val : R

namespace FigureTarget

variable {K A R : Type*} [CommRing K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  (p : Figure K A R)

/-- Additive commutative monoid structure on `FigureTarget p` inherited from `R`. -/
instance instAddCommMonoid : AddCommMonoid (FigureTarget p) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  nsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := FigureTarget.ext (add_assoc _ _ _)
  zero_add _ := FigureTarget.ext (zero_add _)
  add_zero _ := FigureTarget.ext (add_zero _)
  nsmul_zero _ := FigureTarget.ext (zero_nsmul _)
  nsmul_succ _ _ := FigureTarget.ext (succ_nsmul _ _)
  add_comm _ _ := FigureTarget.ext (add_comm _ _)

/-- $A$-module structure on `FigureTarget p` induced along the figure $p : A \to_K R$. -/
instance instModuleA : Module A (FigureTarget p) where
  smul a x := ⟨p a * x.val⟩
  one_smul x := FigureTarget.ext (by change p 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul a b x := FigureTarget.ext (by
    change p (a * b) * x.val = p a * (p b * x.val); rw [map_mul, mul_assoc])
  smul_zero a := FigureTarget.ext (mul_zero (p a))
  smul_add a _ _ := FigureTarget.ext (mul_add (p a) _ _)
  add_smul a b x := FigureTarget.ext (by
    change p (a + b) * x.val = p a * x.val + p b * x.val; rw [map_add, add_mul])
  zero_smul x := FigureTarget.ext (by change p 0 * x.val = 0; rw [map_zero, zero_mul])

/-- Base $K$-module structure on `FigureTarget p` restricted from `A` along `algebraMap K A`
(definitionally equal to `instModuleA` when `A = K`). -/
instance instModuleK : Module K (FigureTarget p) :=
  Module.compHom (FigureTarget p) (algebraMap K A)

/-- Compatibility tower for `K → A` acting on `FigureTarget p`. -/
instance instIsScalarTowerKA : IsScalarTower K A (FigureTarget p) :=
  IsScalarTower.of_compHom K A (FigureTarget p)

@[simp] theorem val_zero : (0 : FigureTarget p).val = 0 := rfl
@[simp] theorem val_add (x y : FigureTarget p) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_smul (a : A) (x : FigureTarget p) : (a • x).val = p a * x.val := rfl

theorem val_smul_base (k : K) (x : FigureTarget p) : (k • x).val = k • x.val := by
  change p (algebraMap K A k) * x.val = k • x.val
  rw [p.commutes, Algebra.smul_def]

end FigureTarget

/-- The $R$-module of $K$-derivations from `A` into `FigureTarget p`, equipping
`Derivation K A (FigureTarget p)` with the left $R$-action `(r • D) a = ⟨r * (D a).val⟩` without
placing a conflicting `Module R` instance on `FigureTarget p`. -/
@[ext]
structure FigureDerivation {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) where
  /-- Underlying $K$-derivation into `FigureTarget p`. -/
  toDerivation : Derivation K A (FigureTarget p)

namespace FigureDerivation

variable {K A R : Type*} [CommRing K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
  (p : Figure K A R)

/-- Zero derivation on `FigureDerivation p`. -/
instance instZero : Zero (FigureDerivation p) := ⟨⟨0⟩⟩

/-- Pointwise sum of derivations in `FigureDerivation p`. -/
instance instAdd : Add (FigureDerivation p) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.toDerivation + D₂.toDerivation⟩⟩

/-- Left $R$-scalar multiplication on `FigureDerivation p` given by multiplication in `R`. -/
instance instSMulR : SMul R (FigureDerivation p) where
  smul r D := ⟨{
    toFun := fun a ↦ ⟨r * (D.toDerivation a).val⟩
    map_add' := fun a b ↦ FigureTarget.ext (by
      have h := congrArg FigureTarget.val (D.toDerivation.map_add a b)
      simp only [FigureTarget.val_add] at h
      change r * (D.toDerivation (a + b)).val =
        r * (D.toDerivation a).val + r * (D.toDerivation b).val
      rw [h, mul_add])
    map_smul' := fun k a ↦ FigureTarget.ext (by
      have h := congrArg FigureTarget.val (D.toDerivation.map_smul k a)
      change r * (D.toDerivation (k • a)).val =
        p (algebraMap K A k) * (r * (D.toDerivation a).val)
      change (D.toDerivation (k • a)).val = p (algebraMap K A k) * (D.toDerivation a).val at h
      rw [h]; ring)
    map_one_eq_zero' := FigureTarget.ext (by
      have h : (D.toDerivation 1).val = 0 :=
        congrArg FigureTarget.val D.toDerivation.map_one_eq_zero
      change r * (D.toDerivation 1).val = 0
      rw [h, mul_zero])
    leibniz' := fun a b ↦ FigureTarget.ext (by
      have h := congrArg FigureTarget.val (D.toDerivation.leibniz a b)
      change (D.toDerivation (a * b)).val =
        p a * (D.toDerivation b).val + p b * (D.toDerivation a).val at h
      change r * (D.toDerivation (a * b)).val =
        p a * (r * (D.toDerivation b).val) + p b * (r * (D.toDerivation a).val)
      rw [h]; ring) }⟩

/-- Negation on `FigureDerivation p` defined via `(-1 : R) • D`. -/
instance instNeg : Neg (FigureDerivation p) := ⟨fun D ↦ (-1 : R) • D⟩

/-- Subtraction on `FigureDerivation p` defined via `D₁ + (-D₂)`. -/
instance instSub : Sub (FigureDerivation p) := ⟨fun D₁ D₂ ↦ D₁ + (-D₂)⟩

@[simp] theorem zero_apply (a : A) : ((0 : FigureDerivation p).toDerivation a).val = 0 := rfl
@[simp] theorem add_apply (D₁ D₂ : FigureDerivation p) (a : A) :
    ((D₁ + D₂).toDerivation a).val = (D₁.toDerivation a).val + (D₂.toDerivation a).val := rfl
@[simp] theorem neg_apply (D : FigureDerivation p) (a : A) :
    ((-D).toDerivation a).val = -(D.toDerivation a).val := by
  change (-1 : R) * (D.toDerivation a).val = -(D.toDerivation a).val; ring
@[simp] theorem sub_apply (D₁ D₂ : FigureDerivation p) (a : A) :
    ((D₁ - D₂).toDerivation a).val = (D₁.toDerivation a).val - (D₂.toDerivation a).val := by
  change (D₁.toDerivation a).val + (-1 : R) * (D₂.toDerivation a).val =
    (D₁.toDerivation a).val - (D₂.toDerivation a).val
  ring
@[simp] theorem smul_apply (r : R) (D : FigureDerivation p) (a : A) :
    ((r • D).toDerivation a).val = r * (D.toDerivation a).val := rfl

/-- Extensionality for `FigureDerivation p` in terms of underlying `R`-values. -/
theorem ext_val {D₁ D₂ : FigureDerivation p}
    (h : ∀ a : A, (D₁.toDerivation a).val = (D₂.toDerivation a).val) : D₁ = D₂ :=
  FigureDerivation.ext (Derivation.ext fun a ↦ FigureTarget.ext (h a))

/-- Additive commutative group structure on `FigureDerivation p`. -/
instance instAddCommGroup : AddCommGroup (FigureDerivation p) :=
  let : NSMul (FigureDerivation p) := ⟨fun n D ↦ (n : R) • D⟩
  let : ZSMul (FigureDerivation p) := ⟨fun z D ↦ (z : R) • D⟩
  let m : AddMonoid (FigureDerivation p) :=
    @AddMonoid.mk (FigureDerivation p) _ _
      (fun _ _ _ ↦ ext_val p fun _ ↦ by simp [add_assoc])
      (fun _ ↦ ext_val p fun _ ↦ by simp)
      (fun _ ↦ ext_val p fun _ ↦ by simp)
      _
      (fun D ↦ ext_val p fun _ ↦ by
        rw [show (0 : ℕ) • D = ((0 : ℕ) : R) • D from rfl]; simp)
      (fun n D ↦ ext_val p fun _ ↦ by
        rw [show (n + 1 : ℕ) • D = ((n + 1 : ℕ) : R) • D from rfl,
          show n • D = (n : R) • D from rfl]
        simp [add_mul])
  let s : SubNegMonoid (FigureDerivation p) :=
    @SubNegMonoid.mk (FigureDerivation p) m _ _ _
      (fun _ _ ↦ ext_val p fun _ ↦ by simp [sub_eq_add_neg])
      (fun D ↦ ext_val p fun _ ↦ by
        rw [show (0 : ℤ) • D = ((0 : ℤ) : R) • D from rfl]; simp)
      (fun n D ↦ ext_val p fun _ ↦ by
        rw [show ((n.succ : ℕ) : ℤ) • D = (((n.succ : ℕ) : ℤ) : R) • D from rfl,
          show (n : ℤ) • D = ((n : ℤ) : R) • D from rfl]
        simp [add_mul])
      (fun n D ↦ ext_val p fun _ ↦ by
        rw [show Int.negSucc n • D = (Int.negSucc n : R) • D from rfl,
          show ((n.succ : ℕ) : ℤ) • D = (((n.succ : ℕ) : ℤ) : R) • D from rfl]
        simp [Int.cast_negSucc]; ring)
  @AddCommGroup.mk (FigureDerivation p)
    (@AddGroup.mk (FigureDerivation p) s (fun _ ↦ ext_val p fun _ ↦ by simp))
    (fun _ _ ↦ ext_val p fun _ ↦ by simp [add_comm])

/-- Left $R$-module structure on `FigureDerivation p` given by multiplication in `R`. -/
instance instModuleR : Module R (FigureDerivation p) where
  one_smul _ := ext_val p fun _ ↦ by simp
  mul_smul _ _ _ := ext_val p fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext_val p fun _ ↦ by simp
  smul_add _ _ _ := ext_val p fun _ ↦ by simp [mul_add]
  add_smul _ _ _ := ext_val p fun _ ↦ by simp [add_mul]
  zero_smul _ := ext_val p fun _ ↦ by simp

end FigureDerivation

/-- Canonical $R$-linear isomorphism between the tangent space `TangentToFigure K A R p` and
the $R$-module `FigureDerivation p` of $p$-twisted $K$-derivations. -/
def tangentToFigureEquivDerivation {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) :
    TangentToFigure K A R p ≃ₗ[R] FigureDerivation p where
  toFun q := ⟨{
    toFun := fun a ↦ ⟨(q.toAlgHom a).snd⟩
    map_add' := fun _ _ ↦ FigureTarget.ext (by simp)
    map_smul' := fun _ _ ↦ FigureTarget.ext (by
      rw [FigureTarget.val_smul_base]; simp)
    map_one_eq_zero' := FigureTarget.ext (by simp)
    leibniz' := fun a b ↦ FigureTarget.ext (by
      have h : (q.toAlgHom (a * b)).snd =
          p a * (q.toAlgHom b).snd + p b * (q.toAlgHom a).snd := by
        simp only [map_mul, DualNumber.snd_mul, TangentToFigure.fst_apply]; ring
      simpa using h) }⟩
  invFun D := TangentToFigure.mkOfDerivation p (fun a ↦ (D.toDerivation a).val)
    (fun a b ↦ congrArg FigureTarget.val (D.toDerivation.map_add a b))
    (fun k a ↦ by
      have h := congrArg FigureTarget.val (D.toDerivation.map_smul k a)
      rwa [FigureTarget.val_smul_base] at h)
    (congrArg FigureTarget.val D.toDerivation.map_one_eq_zero)
    (fun a b ↦ congrArg FigureTarget.val (D.toDerivation.leibniz a b))
  left_inv _ := TangentToFigure.ext_snd fun _ ↦ rfl
  right_inv _ := FigureDerivation.ext (Derivation.ext fun _ ↦ rfl)
  map_add' _ _ := FigureDerivation.ext (Derivation.ext fun _ ↦ rfl)
  map_smul' _ _ := FigureDerivation.ext (Derivation.ext fun _ ↦ rfl)

/-- Canonical $R$-linear isomorphism onto `Derivation K A R` when `R` already carries a compatible
`Algebra A R` instance agreeing with `p`. -/
def tangentToFigureEquivDerivationOfAlgebra {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) [Algebra A R]
    [SMulCommClass R A R] (hp : ∀ a : A, algebraMap A R a = p a) :
    TangentToFigure K A R p ≃ₗ[R] Derivation K A R where
  toFun q :=
    { toFun := fun a ↦ (q.toAlgHom a).snd
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        have h : (q.toAlgHom (a * b)).snd =
            p a * (q.toAlgHom b).snd + p b * (q.toAlgHom a).snd := by
          simp only [map_mul, DualNumber.snd_mul, TangentToFigure.fst_apply]; ring
        simpa [Algebra.smul_def, hp] using h }
  invFun D := TangentToFigure.mkOfDerivation p (fun a ↦ D a)
    (fun a b ↦ D.map_add a b) (fun k a ↦ D.map_smul k a) D.map_one_eq_zero
    (fun a b ↦ by have h := D.leibniz a b; simp only [Algebra.smul_def, hp] at h; exact h)
  left_inv _ := TangentToFigure.ext_snd fun _ ↦ rfl
  right_inv _ := Derivation.ext fun _ ↦ rfl
  map_add' _ _ := Derivation.ext fun _ ↦ rfl
  map_smul' _ _ := Derivation.ext fun _ ↦ rfl

/-- Every tangent vector $q \in T_p$ maps $\mathrm{Ker}(p)$ into the nilpotent ideal
$(\delta) = \mathrm{Ker}(\mathrm{fst})$ of $R[\delta]/(\delta^2)$. -/
theorem tangentToFigure_maps_ker {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] {p : Figure K A R} (q : TangentToFigure K A R p)
    {a : A} (ha : a ∈ figureKernel p) :
    q.toAlgHom a ∈ RingHom.ker (TrivSqZeroExt.fstHom R R R).toRingHom := by
  change (q.toAlgHom a).fst = 0; rw [TangentToFigure.fst_apply]; exact ha

/-- Equivalence between the lift condition $\mathrm{fst} \circ q = p$ and the kernel condition
$q(\mathrm{Ker}(p)) \subseteq (\delta)$ whenever the image of $p$ is contained in the image of
$K \to R$. -/
theorem mem_tangentToFigure_iff_maps_ker_of_range {K A R : Type*} [CommRing K] [CommRing A]
    [CommRing R] [Algebra K A] [Algebra K R] {p : Figure K A R}
    (hrange : ∀ a : A, p a ∈ Set.range (algebraMap K R)) (q : A →ₐ[K] DualNumber R) :
    (TrivSqZeroExt.fstHom R R R).toRingHom.comp q.toRingHom = p.toRingHom ↔
      ∀ a ∈ figureKernel p, q a ∈ RingHom.ker (TrivSqZeroExt.fstHom R R R).toRingHom := by
  constructor
  · intro hq a ha; exact tangentToFigure_maps_ker ⟨q, hq⟩ ha
  · intro hker
    refine RingHom.ext fun a ↦ ?_
    obtain ⟨k, hk⟩ := hrange a
    have hmem : a - algebraMap K A k ∈ figureKernel p := by
      rw [mem_figureKernel_iff, map_sub, AlgHom.commutes, hk, sub_self]
    have h0 := hker (a - algebraMap K A k) hmem
    change (q (a - algebraMap K A k)).fst = 0 at h0
    rw [map_sub, AlgHom.commutes, TrivSqZeroExt.fst_sub, TrivSqZeroExt.algebraMap_eq_inl' K R R,
      TrivSqZeroExt.fst_inl, hk, sub_eq_zero] at h0
    exact h0

/-- Equivalence between $\mathrm{fst} \circ q = p$ and $q(\mathrm{Ker}(p)) \subseteq (\delta)$
whenever $K \to R$ is surjective (in particular, for $K$-points $R = K$). -/
theorem mem_tangentToFigure_iff_maps_ker_of_surjective {K A R : Type*} [CommRing K] [CommRing A]
    [CommRing R] [Algebra K A] [Algebra K R] {p : Figure K A R}
    (hsurj : Function.Surjective (algebraMap K R)) (q : A →ₐ[K] DualNumber R) :
    (TrivSqZeroExt.fstHom R R R).toRingHom.comp q.toRingHom = p.toRingHom ↔
      ∀ a ∈ figureKernel p, q a ∈ RingHom.ker (TrivSqZeroExt.fstHom R R R).toRingHom :=
  mem_tangentToFigure_iff_maps_ker_of_range (fun a ↦ hsurj (p a)) q

/-- For $K$-points ($R = K$), $\mathrm{fst} \circ q = p$ is equivalent to
$q(\mathrm{Ker}(p)) \subseteq (\delta)$. -/
theorem mem_tangentToFigure_iff_maps_ker {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {p : Figure K A K} (q : A →ₐ[K] DualNumber K) :
    (TrivSqZeroExt.fstHom K K K).toRingHom.comp q.toRingHom = p.toRingHom ↔
      ∀ a ∈ figureKernel p, q a ∈ RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom :=
  mem_tangentToFigure_iff_maps_ker_of_surjective Function.surjective_id q

/-- Counterexample showing that `Function.Surjective p` alone is insufficient for
`mem_tangentToFigure_iff_maps_ker_of_range` when `R ≠ K`. -/
theorem exists_maps_ker_ne_of_proj_surjective :
    let p : Figure ℝ (PertRing 1 2 ℝ) (PertRing 1 1 ℝ) :=
      PertRing.proj (n := 1) (K := ℝ) (Nat.le_succ 1)
    Function.Surjective p ∧
      ∃ q : PertRing 1 2 ℝ →ₐ[ℝ] DualNumber (PertRing 1 1 ℝ),
        (∀ a ∈ figureKernel p,
          q a ∈ RingHom.ker (TrivSqZeroExt.fstHom (PertRing 1 1 ℝ) (PertRing 1 1 ℝ)
            (PertRing 1 1 ℝ)).toRingHom) ∧
          ((PertRing.aug (n := 1) (k := 1) (K := ℝ)).toRingHom.comp
            (TrivSqZeroExt.fstHom (PertRing 1 1 ℝ) (PertRing 1 1 ℝ)
              (PertRing 1 1 ℝ)).toRingHom).comp q.toRingHom =
            (PertRing.aug (n := 1) (k := 2) (K := ℝ)).toRingHom ∧
          (TrivSqZeroExt.fstHom (PertRing 1 1 ℝ) (PertRing 1 1 ℝ)
            (PertRing 1 1 ℝ)).toRingHom.comp q.toRingHom ≠ p.toRingHom := by
  let p : Figure ℝ (PertRing 1 2 ℝ) (PertRing 1 1 ℝ) :=
    PertRing.proj (n := 1) (K := ℝ) (Nat.le_succ 1)
  refine ⟨PertRing.proj_surjective (Nat.le_succ 1), ?_⟩
  let v : Fin 1 → DualNumber (PertRing 1 1 ℝ) :=
    fun _ ↦ TrivSqZeroExt.inl ((2 : ℝ) • PertRing.lam 0)
  have hv : ∀ g : Fin 3 → Fin 1, (∏ i : Fin 3, v (g i)) = 0 := fun g ↦ by
    have h2 : ((2 : ℝ) • (PertRing.lam 0 : PertRing 1 1 ℝ)) ^ 2 = 0 := by
      rw [smul_pow, PertRing.pow_lam_eq_zero, smul_zero]
    rw [Fin.prod_univ_three]; dsimp only [v]
    rw [← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul, ← sq, h2, zero_mul,
      TrivSqZeroExt.inl_zero]
  let q : PertRing 1 2 ℝ →ₐ[ℝ] DualNumber (PertRing 1 1 ℝ) := PertRing.lift v hv
  refine ⟨q, fun a ha ↦ ?_, ?_, fun heq ↦ ?_⟩
  · let := Fintype.ofFinite { d : Fin 1 →₀ ℕ // d.sum (fun _ e ↦ e) ≤ 2 }
    have hbasis_ker : ∀ b : { d : Fin 1 →₀ ℕ // d.sum (fun _ e ↦ e) ≤ 2 },
        (PertRing.basis 1 2 ℝ).repr a b • q (PertRing.basis 1 2 ℝ b) = 0 := by
      intro b
      by_cases hdeg2 : b.1.sum (fun _ e ↦ e) = 2
      · have hb0 : b.1 0 = 2 := by simpa [Finsupp.sum_fintype] using hdeg2
        have hq0 : q (PertRing.basis 1 2 ℝ b) = 0 := by
          rw [PertRing.basis_eq_prod_lam, Fin.prod_univ_one, hb0, map_pow, PertRing.lift_lam]
          dsimp only [v]
          rw [sq, ← TrivSqZeroExt.inl_mul, smul_mul_smul_comm,
            ← sq (PertRing.lam 0 : PertRing 1 1 ℝ), PertRing.pow_lam_eq_zero, smul_zero,
            TrivSqZeroExt.inl_zero]
        rw [hq0, smul_zero]
      · have hle1 : b.1.sum (fun _ e ↦ e) ≤ 1 := by have := b.2; omega
        let b₁ : { d : Fin 1 →₀ ℕ // d.sum (fun _ e ↦ e) ≤ 1 } := ⟨b.1, hle1⟩
        have hpb : p (PertRing.basis 1 2 ℝ b) = PertRing.basis 1 1 ℝ b₁ := by
          rw [PertRing.basis_eq_prod_lam, PertRing.basis_eq_prod_lam, map_prod]; simp [p, b₁]
        have hp_zero : p a = 0 := ha
        conv_lhs at hp_zero => rw [← (PertRing.basis 1 2 ℝ).sum_repr a, map_sum]
        have h1 := congrArg (PertRing.coeff b₁.1) hp_zero
        rw [PertRing.coeff_sum, PertRing.coeff_zero, Finset.sum_eq_single b] at h1
        · rw [map_smul, hpb, PertRing.coeff_smul, PertRing.coeff_basis_self, mul_one] at h1
          rw [h1, zero_smul]
        · intro b' _ hb'
          rw [map_smul, PertRing.coeff_smul]
          by_cases hb'le : b'.1.sum (fun _ e ↦ e) ≤ 1
          · let b'₁ : { d : Fin 1 →₀ ℕ // d.sum (fun _ e ↦ e) ≤ 1 } := ⟨b'.1, hb'le⟩
            have hpb' : p (PertRing.basis 1 2 ℝ b') = PertRing.basis 1 1 ℝ b'₁ := by
              rw [PertRing.basis_eq_prod_lam, PertRing.basis_eq_prod_lam, map_prod]
              simp [p, b'₁]
            have hne1 : b₁.1 ≠ b'₁.1 := fun h ↦ hb' (Subtype.ext h.symm)
            rw [hpb', PertRing.coeff_basis_ne hne1, mul_zero]
          · have hdeg'2 : b'.1.sum (fun _ e ↦ e) = 2 := by have := b'.2; omega
            have hb'0 : b'.1 0 = 2 := by simpa [Finsupp.sum_fintype] using hdeg'2
            have hpb' : p (PertRing.basis 1 2 ℝ b') = 0 := by
              rw [PertRing.basis_eq_prod_lam, map_prod]
              simp [p, hb'0, PertRing.pow_lam_eq_zero]
            rw [hpb', PertRing.coeff_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ b) hmem
    have hqa : q a = 0 := by
      conv_lhs => rw [← (PertRing.basis 1 2 ℝ).sum_repr a, map_sum]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [map_smul, hbasis_ker b]
    rw [hqa, RingHom.mem_ker, map_zero]
  · let fstℝ : DualNumber (PertRing 1 1 ℝ) →ₐ[ℝ] PertRing 1 1 ℝ :=
      { (TrivSqZeroExt.fstHom (PertRing 1 1 ℝ) (PertRing 1 1 ℝ)
          (PertRing 1 1 ℝ)).toRingHom with
        commutes' := fun _ ↦ rfl }
    change (((PertRing.aug (n := 1) (k := 1) (K := ℝ)).comp fstℝ).comp q).toRingHom =
      (PertRing.aug (n := 1) (k := 2) (K := ℝ)).toRingHom
    refine congrArg AlgHom.toRingHom (PertRing.algHom_ext fun α ↦ ?_)
    simp [fstℝ, q, v, PertRing.aug_lam]
  · have h1 := RingHom.congr_fun heq (PertRing.lam 0)
    change (q (PertRing.lam 0)).fst = p (PertRing.lam 0) at h1
    simp only [q, PertRing.lift_lam, v, TrivSqZeroExt.fst_inl, p, PertRing.proj_lam] at h1
    have h2 := congrArg (PertRing.coeff (Finsupp.single 0 1)) h1
    simp only [PertRing.coeff_smul, PertRing.coeff_lam, le_refl, and_self, ↓reduceIte,
      mul_one] at h2
    norm_num at h2

/-! ### Section 3: Pullback Endomorphisms and the $\gamma_g$-Structure -/

/-- Contravariant pullback endomorphism $g^* : T_p \to_R T_p$ induced by a $p$-preserving
endomorphism $g : A \to_K A$ with $p \circ g = p$. -/
def tangentEndoOfFigure {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) (g : A →ₐ[K] A) (hg : p.comp g = p) :
    Module.End R (TangentToFigure K A R p) where
  toFun q := ⟨q.toAlgHom.comp g, RingHom.ext fun a ↦ by
    change (q.toAlgHom (g a)).fst = p a
    rw [TangentToFigure.fst_apply]
    exact AlgHom.congr_fun hg a⟩
  map_add' _ _ := TangentToFigure.ext_snd fun _ ↦ rfl
  map_smul' _ _ := TangentToFigure.ext_snd fun _ ↦ rfl

@[simp]
theorem tangentEndoOfFigure_apply_snd {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) (g : A →ₐ[K] A) (hg : p.comp g = p)
    (q : TangentToFigure K A R p) (a : A) :
    ((tangentEndoOfFigure p g hg q).toAlgHom a).snd = (q.toAlgHom (g a)).snd :=
  rfl

@[simp]
theorem tangentEndoOfFigure_id {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) :
    tangentEndoOfFigure p (AlgHom.id K A) (AlgHom.comp_id p) = LinearMap.id := by
  ext1 q; exact TangentToFigure.ext_snd fun _ ↦ rfl

/-- Contravariant functoriality $(g_1 \circ g_2)^* = g_2^* \circ g_1^*$ for $p$-preserving
endomorphisms. -/
theorem tangentEndoOfFigure_comp {K A R : Type*} [CommRing K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (p : Figure K A R) (g₁ g₂ : A →ₐ[K] A)
    (hg₁ : p.comp g₁ = p) (hg₂ : p.comp g₂ = p) :
    tangentEndoOfFigure p (g₁.comp g₂) (by rw [← AlgHom.comp_assoc, hg₁, hg₂]) =
      (tangentEndoOfFigure p g₂ hg₂).comp (tangentEndoOfFigure p g₁ hg₁) := by
  ext1 q; exact TangentToFigure.ext_snd fun _ ↦ rfl

/-- The $\gamma_g$-structure $\gamma_g = \left.\frac{d}{dt}\right|_{t=0} (g_t)^* \in
\mathrm{End}_R(T_p)$. -/
def gammaStructure {K A R ι : Type*} [NontriviallyNormedField K] [CommRing A] [CommRing R]
    [Algebra K A] [Algebra K R] (B : Module.Basis ι K R) [Finite ι] (p : Figure K A R)
    (g : K → (A →ₐ[K] A)) (hg : ∀ t, p.comp (g t) = p)
    (hdiff : ∀ (q : TangentToFigure K A R p) (a : A) (i : ι),
      DifferentiableAt K (fun t ↦ B.repr ((q.toAlgHom (g t a)).snd) i) 0) :
    Module.End R (TangentToFigure K A R p) where
  toFun q := TangentToFigure.mkOfDerivation p
    (fun a ↦ linearDerivAtZero B (fun t ↦ (q.toAlgHom (g t a)).snd))
    (fun a b ↦ by
      simp only [map_add, TrivSqZeroExt.snd_add]
      exact linearDerivAtZero_add B (hdiff q a) (hdiff q b))
    (fun k a ↦ by
      simp only [map_smul, TrivSqZeroExt.snd_smul]
      exact linearDerivAtZero_const_smul B k (hdiff q a))
    (by simp)
    (fun a b ↦ by
      have hprod : (fun t ↦ (q.toAlgHom (g t (a * b))).snd) =
          fun t ↦ p a * (q.toAlgHom (g t b)).snd + p b * (q.toAlgHom (g t a)).snd :=
        funext fun t ↦ by
          have hpa : p (g t a) = p a := AlgHom.congr_fun (hg t) a
          have hpb : p (g t b) = p b := AlgHom.congr_fun (hg t) b
          rw [map_mul, map_mul q.toAlgHom, DualNumber.snd_mul, TangentToFigure.fst_apply,
            TangentToFigure.fst_apply, hpa, hpb, mul_comm (q.toAlgHom (g t a)).snd, add_comm]
      have hmul_diff : ∀ (r : R) (c : A),
          (∀ i, DifferentiableAt K (fun t ↦ B.repr ((q.toAlgHom (g t c)).snd) i) 0) →
          ∀ i, DifferentiableAt K (fun t ↦ B.repr (r * (q.toAlgHom (g t c)).snd) i) 0 :=
        fun r c hc i ↦ by
          let := Fintype.ofFinite ι
          have hexp : (fun t ↦ B.repr (r * (q.toAlgHom (g t c)).snd) i) = fun t ↦ ∑ j : ι,
                B.repr ((q.toAlgHom (g t c)).snd) j * B.repr (r * B j) i :=
            funext fun t ↦ by
              have hx := B.sum_repr ((q.toAlgHom (g t c)).snd)
              conv_lhs => rw [← hx]
              simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, finsupp_sum_apply,
                Finsupp.smul_apply, smul_eq_mul]
          rw [hexp]; exact DifferentiableAt.fun_sum fun j _ ↦ (hc j).mul_const _
      rw [hprod, linearDerivAtZero_add B (hmul_diff (p a) b (hdiff q b))
        (hmul_diff (p b) a (hdiff q a))]
      congr 1
      · exact linearDerivAtZero_comp_linearMap B B (LinearMap.mul K R (p a)) (hdiff q b)
      · exact linearDerivAtZero_comp_linearMap B B (LinearMap.mul K R (p b)) (hdiff q a))
  map_add' q₁ q₂ := TangentToFigure.ext_snd fun a ↦
    linearDerivAtZero_add B (hdiff q₁ a) (hdiff q₂ a)
  map_smul' r q := TangentToFigure.ext_snd fun a ↦
    linearDerivAtZero_comp_linearMap B B (LinearMap.mul K R r) (hdiff q a)

@[simp]
theorem gammaStructure_apply_snd {K A R ι : Type*} [NontriviallyNormedField K] [CommRing A]
    [CommRing R] [Algebra K A] [Algebra K R] (B : Module.Basis ι K R) [Finite ι]
    (p : Figure K A R) (g : K → (A →ₐ[K] A)) (hg : ∀ t, p.comp (g t) = p)
    (hdiff : ∀ (q : TangentToFigure K A R p) (a : A) (i : ι),
      DifferentiableAt K (fun t ↦ B.repr ((q.toAlgHom (g t a)).snd) i) 0)
    (q : TangentToFigure K A R p) (a : A) :
    ((gammaStructure B p g hg hdiff q).toAlgHom a).snd =
      linearDerivAtZero B (fun t ↦ (q.toAlgHom (g t a)).snd) :=
  rfl

end Papers.arxiv_2504_12479
