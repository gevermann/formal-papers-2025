module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Chtioui, M. Elhamdadi, S. Mabrouk, and
   A. Makhlouf, "Rota-Baxter type operators on trusses and derived structures", arXiv:2504.19293,
   https://arxiv.org/abs/2504.19293. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Truss.Heap
public import PaperLib.Algebra.NonAssociative.Truss.Absorber
public import PaperLib.Algebra.NonAssociative.Truss.Product
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Examples, and Classifications (`arXiv:2504.19293`, Section 2)

Formalization of Section 2 of Chtioui, Elhamdadi, Mabrouk, and Makhlouf (`arXiv:2504.19293`):
bridges for heaps, retracts, absorbers, the ring--truss correspondence, and product trusses from
`PaperLib.Algebra.Truss.{Heap,Absorber,Product}`, plus all Section 2 examples, classifications on
$\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$, and source discrepancies.

## Main declarations

- Section 2 bridges: `oddInt_retract_add`, `oddInt_retract_neg`, `constTrussHom`,
  `eval_comp_constTrussHom`, `ringTruss_roundtrip_eq`, `ringTrussSemidirect`,
  `ringTrussSemidirect_mul`, `ringTruss_one_central`, `ringTrussTwistedOne`,
  `ringTrussTwistedOne_mul`, `section2_foundational_bridges`, `AdditiveHeapTruss`.
- Klein four-group $V_4$: `v4Table`, `v4Table_zero_left`, `v4Table_not_left_distrib`,
  `not_isTrussMul_v4Table`, `v4ValidMul`, `isTrussMul_v4ValidMul`, `v4ValidTruss`,
  `v4ValidMul_not_comm`, `v4ValidMul_nontrivial`.
- Idempotent matrices: `idempotentMatrixMul`, `isTrussMul_idempotentMatrixMul`,
  `IdempotentMatrixTruss`, `idempotentMatrixTruss_fin2_int_example`.
- Non-commutative $\mathbb{Z}$: `leftProjIntMul`, `rightProjIntMul`,
  `isTrussMul_leftProjIntMul`, `isTrussMul_rightProjIntMul`, `not_comm_leftProjIntMul`,
  `not_comm_rightProjIntMul`, `LeftProjIntTruss`, `RightProjIntTruss`,
  `not_nonempty_trussEquiv_left_right_proj`.
- Commutative $\mathbb{Z}$: `intAffineMul`, `isTrussMul_intAffineMul_iff`, `IntAffineTruss`,
  `intAffineFamily`, `isTrussMul_intAffineFamily`, `int_comm_truss_classification`,
  `intAffineEquivZeroToConst`, `intAffineEquivAddToAddConst`, `intAffineEquivMulToMulAdd`.
- $\mathbb{Z}/2\mathbb{Z}$: `mkZMod2Table`, `zmod2Table1`..`zmod2Table8`, `ZMod2Truss1`..
  `ZMod2Truss8`, `zmod2Truss6Equiv2`, `zmod2Truss7Equiv3`, `zmod2Truss8Equiv1`,
  `not_nonempty_trussEquiv_zmod2_12`..`not_nonempty_trussEquiv_zmod2_45`,
  `zmod2_truss_classification`.

## Source correspondence

`main.tex` (Section 2, lines 260--575):
- Heaps, retracts, `Empty`, `PUnit`, `AbelianHeap.OddInt`, `Pi.instTruss`, absorbers,
  ring--truss correspondence, heap interchange, semidirect product $T \ltimes T$, and central
  twisted product $T \bowtie_e T$: `Section2Bridges`.
- Klein four-group $V_4$ (lines 376--390): `v4Table`, `v4Table_not_left_distrib`,
  `not_isTrussMul_v4Table`, `v4ValidTruss`.
- $R^n$ with idempotent matrix $e$ (lines 393--405): `idempotentMatrixMul`,
  `isTrussMul_idempotentMatrixMul`, `IdempotentMatrixTruss`.
- Non-commutative trusses on $\mathbb{Z}$ (lines 407--416): `leftProjIntMul`, `rightProjIntMul`,
  `LeftProjIntTruss`, `RightProjIntTruss`.
- Commutative trusses on $\mathbb{Z}$ (lines 417--436): `intAffineMul`,
  `isTrussMul_intAffineMul_iff`, `IntAffineTruss`, `intAffineFamily`,
  `int_comm_truss_classification`, `intAffineEquivZeroToConst`, `intAffineEquivAddToAddConst`,
  `intAffineEquivMulToMulAdd`.
- Classification on $\mathbb{Z}_2$ (lines 437--515): `zmod2Table1`..`zmod2Table8`,
  `ZMod2Truss1`..`ZMod2Truss8`, `zmod2Truss6Equiv2`..`zmod2Truss8Equiv1`,
  `not_nonempty_trussEquiv_zmod2_12`..`not_nonempty_trussEquiv_zmod2_45`,
  `zmod2_truss_classification`.

## Formalization Notes

- **$V_4$ example** (`main.tex` lines 376--390): fails left distributivity at $(0, 0, a, b)$
  regardless of `(a+b) \cdot (a+b)` (written `a\,b`), since
  $0 \cdot [0, a, b]_+ = a \neq b = [0 \cdot 0, 0 \cdot a, 0 \cdot b]_+$.
- **Commutative trusses on $\mathbb{Z}$** (`main.tex` lines 417--436):
  (1a) at $a = 0$ is isomorphic to (2a) ($m \cdot n = c$) via $m \mapsto m + c$; (1b) at $a = 0$
  is isomorphic to (2b) ($m \cdot n = m + n + c$) via $m \mapsto m - c$; and $m \cdot n = mn$
  is isomorphic to (1b) at $a = 1$ via $m \mapsto m - 1$.
- **Semidirect bracket typo** (`main.tex` line 542): third input `(c, y)` in
  $\Courant{(a,x),(b,y),(c,y)}=([a,b,c],[x,y,z])$ is a typo for `(c, z)`.
-/

@[expose] public section

open PaperLib
open scoped AbelianHeap

namespace Papers.arxiv_2504_19293

section Section2Bridges

/-- In the basepoint retract of `AbelianHeap.OddInt` at $1$, group addition satisfies
$(2m + 1) +_1 (2n + 1) = 2(m + n) + 1$. -/
theorem oddInt_retract_add (m n : ℤ) :
    (AbelianHeap.toRetract AbelianHeap.OddInt.one (AbelianHeap.OddInt.of m) +
        AbelianHeap.toRetract AbelianHeap.OddInt.one (AbelianHeap.OddInt.of n)) =
      AbelianHeap.toRetract AbelianHeap.OddInt.one (AbelianHeap.OddInt.of (m + n)) := by
  apply AbelianHeap.Retract.ext
  rw [AbelianHeap.ofRetract_add, AbelianHeap.ofRetract_toRetract,
    AbelianHeap.ofRetract_toRetract, AbelianHeap.ofRetract_toRetract,
    ← AbelianHeap.OddInt.of_zero, AbelianHeap.OddInt.of_bracket]
  congr 1; omega

/-- In the basepoint retract of `AbelianHeap.OddInt` at $1$, group negation satisfies
$-_1(2m + 1) = 2(-m) + 1$. -/
theorem oddInt_retract_neg (m : ℤ) :
    -AbelianHeap.toRetract AbelianHeap.OddInt.one (AbelianHeap.OddInt.of m) =
      AbelianHeap.toRetract AbelianHeap.OddInt.one (AbelianHeap.OddInt.of (-m)) := by
  apply AbelianHeap.Retract.ext
  rw [AbelianHeap.ofRetract_neg, AbelianHeap.ofRetract_toRetract,
    AbelianHeap.ofRetract_toRetract, ← AbelianHeap.OddInt.of_zero, AbelianHeap.OddInt.of_bracket]
  congr 1; omega

/-- Constant-function truss homomorphism $T \to (X \to T)$ sending $t \in T$ to $x \mapsto t$. -/
def constTrussHom (X T : Type*) [Truss T] : TrussHom T (X → T) := TrussHom.pi fun _ ↦ .id T
@[simp, grind =] theorem constTrussHom_apply (X T : Type*) [Truss T] (t : T) (x : X) :
    constTrussHom X T t x = t := rfl
/-- Evaluating a constant function in the function truss $T^X$ at $x \in X$ recovers `id` $T$. -/
theorem eval_comp_constTrussHom (X T : Type*) [Truss T] (x : X) :
    (TrussHom.eval (fun _ : X ↦ T) x).comp (constTrussHom X T) = TrussHom.id T :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Coherence of the ring--truss correspondence on a non-unital ring $R$: lifting
`RingTruss.ringEquiv` $R$ to trusses coincides with `AbsorberRing.trussEquiv`. -/
theorem ringTruss_roundtrip_eq (R : Type*) [NonUnitalRing R] :
    (RingTruss.ringEquiv R).toRingTrussEquiv =
      (AbsorberRing.trussEquiv :
        TrussEquiv (RingTruss (AbsorberRing (RingTruss R) (RingTruss.ofRing 0)
          (RingTruss.isAbsorber_zero R))) (RingTruss R)) :=
  TrussEquiv.ext fun _ ↦ rfl

/-- Specialization of the absorber semidirect product $T \ltimes T$ to `RingTruss` $R$ at $0$. -/
abbrev ringTrussSemidirect (R : Type*) [NonUnitalRing R] : Type _ :=
  Truss.Semidirect (RingTruss R) (RingTruss.ofRing 0) (RingTruss.isAbsorber_zero R)

/-- Explicit multiplication on `ringTrussSemidirect` $R$: $(a, x) \odot (b, y) = (ab, ay + xb)$. -/
theorem ringTrussSemidirect_mul {R : Type*} [NonUnitalRing R] (a x b y : R) :
    (Truss.Semidirect.of (RingTruss.ofRing a, RingTruss.ofRing x) : ringTrussSemidirect R) *
        Truss.Semidirect.of (RingTruss.ofRing b, RingTruss.ofRing y) =
      Truss.Semidirect.of (RingTruss.ofRing (a * b), RingTruss.ofRing (a * y + x * b)) := by
  rw [Truss.Semidirect.mk_mul_mk]; congr 1; ext <;> simp

/-- The multiplicative identity $1$ is central in `RingTruss` $R$ for any unital ring $R$. -/
theorem ringTruss_one_central (R : Type*) [Ring R] (x : RingTruss R) :
    RingTruss.ofRing (1 : R) * x = x * RingTruss.ofRing (1 : R) := by apply RingTruss.ext; simp

/-- Specialization of the central twisted product $T \bowtie_e T$ to `RingTruss` $R$ at $e = 1$. -/
abbrev ringTrussTwistedOne (R : Type*) [Ring R] : Type _ :=
  Truss.TwistedProd (RingTruss R) (RingTruss.ofRing 1) (ringTruss_one_central R)

/-- Explicit multiplication on `ringTrussTwistedOne` $R$:
$(a, x) \boxdot_1 (b, y) = (ab, ay - xy + xb)$. -/
theorem ringTrussTwistedOne_mul {R : Type*} [Ring R] (a x b y : R) :
    (Truss.TwistedProd.of (RingTruss.ofRing a, RingTruss.ofRing x) : ringTrussTwistedOne R) *
        Truss.TwistedProd.of (RingTruss.ofRing b, RingTruss.ofRing y) =
      Truss.TwistedProd.of
        (RingTruss.ofRing (a * b), RingTruss.ofRing (a * y - x * y + x * b)) := by
  rw [Truss.TwistedProd.mk_mul_mk]; congr 1; ext <;> simp

/-- Section 2 foundational bridges: empty and terminal heaps, additive-group retract equivalence,
$3 \times 3$ interchange, basepoint retract isomorphism, and semidirect--twisted isomorphism. -/
theorem section2_foundational_bridges (H : Type*) [AbelianHeap H] (e₁ e₂ : H)
    {G : Type*} [AddCommGroup G] (eG : AdditiveHeap G)
    {T : Type*} [Truss T] {e : T} (he : Truss.IsAbsorber e) :
    IsEmpty Empty ∧ (∀ f : HeapHom H PUnit, f = HeapHom.toPUnit H) ∧
      Nonempty (AbelianHeap.Retract eG ≃+ G) ∧
      (∀ x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ z₃ : H,
        ⦃⦃x₁, x₂, x₃⦄, ⦃y₁, y₂, y₃⦄, ⦃z₁, z₂, z₃⦄⦄ =
          ⦃⦃x₁, y₁, z₁⦄, ⦃x₂, y₂, z₂⦄, ⦃x₃, y₃, z₃⦄⦄) ∧
      Nonempty (AbelianHeap.Retract e₁ ≃+ AbelianHeap.Retract e₂) ∧
      Nonempty (TrussEquiv (Truss.Semidirect T e he) (Truss.TwistedProd T e he.mul_comm)) :=
  ⟨inferInstance, HeapHom.toPUnit_unique, ⟨AdditiveHeap.retractAddEquiv G eG⟩,
    AbelianHeap.interchange, ⟨AbelianHeap.retractAddEquiv e₁ e₂⟩,
    ⟨Truss.Semidirect.equivTwistedProd⟩⟩

/-- Bundled truss wrapper around an abelian group $G$ with `IsTrussMul mul` on
`AdditiveHeap` $G$. -/
@[ext] structure AdditiveHeapTruss (G : Type*) [AddCommGroup G]
    (mul : AdditiveHeap G → AdditiveHeap G → AdditiveHeap G) (hmul : IsTrussMul mul) where
  /-- Wrap an element of $G$ into `AdditiveHeapTruss`. -/
  of ::
  /-- Underlying element of $G$. -/
  val : G

namespace AdditiveHeapTruss
section
variable {G : Type*} [AddCommGroup G] {mul : AdditiveHeap G → AdditiveHeap G → AdditiveHeap G}
  {hmul : IsTrussMul mul}
/-- `AdditiveHeapTruss` is inhabited by $0$. -/
instance instInhabited : Inhabited (AdditiveHeapTruss G mul hmul) := ⟨of 0⟩
/-- Canonical abelian heap instance on `AdditiveHeapTruss`. -/
instance instAbelianHeap : AbelianHeap (AdditiveHeapTruss G mul hmul) where
  heapOp a b c := of (a.val - b.val + c.val)
  heapOp_assoc _ _ _ _ _ := AdditiveHeapTruss.ext (by dsimp; abel)
  heapOp_self_left _ _ := AdditiveHeapTruss.ext (by dsimp; abel)
  heapOp_self_right _ _ := AdditiveHeapTruss.ext (by dsimp; abel)
  heapOp_comm _ _ _ := AdditiveHeapTruss.ext (by dsimp; abel)
@[simp, grind =] theorem val_bracket (a b c : AdditiveHeapTruss G mul hmul) :
    (⦃a, b, c⦄).val = a.val - b.val + c.val := rfl
@[simp, grind =] theorem of_bracket (a b c : G) :
    ⦃of (mul := mul) (hmul := hmul) a, of b, of c⦄ = of (a - b + c) := rfl
/-- Canonical truss instance on `AdditiveHeapTruss`. -/
instance instTruss : Truss (AdditiveHeapTruss G mul hmul) where
  toAbelianHeap := instAbelianHeap
  mul a b := of (mul (.ofAdd a.val) (.ofAdd b.val)).val
  mul_assoc a b c := AdditiveHeapTruss.ext (congrArg AdditiveHeap.val
    (hmul.mul_assoc (.ofAdd a.val) (.ofAdd b.val) (.ofAdd c.val)))
  mul_heapOp a b c d := AdditiveHeapTruss.ext (congrArg AdditiveHeap.val
    (hmul.mul_bracket (.ofAdd a.val) (.ofAdd b.val) (.ofAdd c.val) (.ofAdd d.val)))
  heapOp_mul a b c d := AdditiveHeapTruss.ext (congrArg AdditiveHeap.val
    (hmul.bracket_mul (.ofAdd a.val) (.ofAdd b.val) (.ofAdd c.val) (.ofAdd d.val)))
@[simp, grind =] theorem val_mul (a b : AdditiveHeapTruss G mul hmul) :
    (a * b).val = (mul (.ofAdd a.val) (.ofAdd b.val)).val := rfl
@[simp, grind =] theorem of_mul (a b : G) :
    of (mul := mul) (hmul := hmul) a * of b = of (mul (.ofAdd a) (.ofAdd b)).val := rfl
end

/-- Construct a `TrussEquiv` between two `AdditiveHeapTruss` structures over $G$ from mutually
inverse heap-preserving maps `f` and `g` compatible with `m₁` and `m₂`. -/
def mkEquiv {G : Type*} [AddCommGroup G]
    {m₁ m₂ : AdditiveHeap G → AdditiveHeap G → AdditiveHeap G}
    {h₁ : IsTrussMul m₁} {h₂ : IsTrussMul m₂}
    (f g : G → G) (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y)
    (hbr : ∀ x y z, f (x - y + z) = f x - f y + f z)
    (hmul : ∀ a b, f (m₁ (.ofAdd a) (.ofAdd b)).val =
      (m₂ (.ofAdd (f a)) (.ofAdd (f b))).val) :
    TrussEquiv (AdditiveHeapTruss G m₁ h₁) (AdditiveHeapTruss G m₂ h₂) where
  toFun x := of (f x.val); invFun y := of (g y.val)
  left_inv x := AdditiveHeapTruss.ext (hl x.val); right_inv y := AdditiveHeapTruss.ext (hr y.val)
  map_heapOp' x y z := AdditiveHeapTruss.ext (hbr x.val y.val z.val)
  map_mul' a b := AdditiveHeapTruss.ext (hmul a.val b.val)

/-- Canonical `TrussEquiv` from `Truss.ofMul mul hmul` to `AdditiveHeapTruss G m₀ hm`. -/
def ofMulEquiv {G : Type*} [AddCommGroup G]
    {m₀ : AdditiveHeap G → AdditiveHeap G → AdditiveHeap G} {hm : IsTrussMul m₀}
    (mul : AdditiveHeap G → AdditiveHeap G → AdditiveHeap G)
    (hmul : IsTrussMul mul) (heq : mul = m₀) :
    @TrussEquiv (AdditiveHeap G) (AdditiveHeapTruss G m₀ hm)
      (Truss.ofMul mul hmul) inferInstance :=
  @TrussEquiv.mk (AdditiveHeap G) (AdditiveHeapTruss G m₀ hm) (Truss.ofMul mul hmul) inferInstance
    { toFun x := of x.val, invFun y := .ofAdd y.val,
      left_inv _ := rfl, right_inv _ := rfl }
    (fun _ _ _ ↦ rfl)
    (fun x y ↦ AdditiveHeapTruss.ext (congrArg AdditiveHeap.val
      ((Truss.ofMul_mul mul hmul x y).trans (congrFun (congrFun heq x) y))))
end AdditiveHeapTruss
end Section2Bridges

section KleinFourGroup
/-- Row lookup helper for the $V_4$ multiplication table. -/
def v4Row (c0 c1 c2 c3 y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if y = (0, 0) then c0 else if y = (1, 0) then c1 else if y = (0, 1) then c2 else c3

/-- Multiplication table on $V_4 = \mathbb{Z}_2 \times \mathbb{Z}_2$ (with $0 = (0,0)$, $a = (1,0)$,
$b = (0,1)$, $a + b = (1,1)$) parameterized by `last` for $(a + b) \cdot (a + b)$. -/
def v4Table (last x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if x = (0, 0) then v4Row (0, 0) (0, 0) (0, 1) (1, 0) y
  else if x = (1, 0) then v4Row (1, 0) (1, 0) (1, 1) (0, 0) y
  else if x = (0, 1) then v4Row (0, 1) (0, 1) (0, 0) (1, 1) y
  else v4Row (1, 1) (1, 1) (1, 1) last y

/-- Definitional unfolding of `v4Table` on the $0$-row. -/
theorem v4Table_zero_left (last y : ZMod 2 × ZMod 2) :
    v4Table last (0, 0) y = if y = (0, 0) then (0, 0) else if y = (1, 0) then (0, 0)
      else if y = (0, 1) then (0, 1) else (1, 0) := rfl

/-- Direct failure of left distributivity for `v4Table` at $(0, 0, a, b)$ for every `last` in
$V_4$: $0 \cdot [0, a, b]_+ = a \neq b = [0 \cdot 0, 0 \cdot a, 0 \cdot b]_+$. -/
theorem v4Table_not_left_distrib (last : ZMod 2 × ZMod 2) :
    let mul := fun x y : AdditiveHeap (ZMod 2 × ZMod 2) ↦
      AdditiveHeap.ofAdd (v4Table last x.val y.val)
    let v0 : AdditiveHeap (ZMod 2 × ZMod 2) := .ofAdd (0, 0)
    let va : AdditiveHeap (ZMod 2 × ZMod 2) := .ofAdd (1, 0)
    let vb : AdditiveHeap (ZMod 2 × ZMod 2) := .ofAdd (0, 1)
    mul v0 ⦃v0, va, vb⦄ ≠ ⦃mul v0 v0, mul v0 va, mul v0 vb⦄ := by
  intro mul v0 va vb h; have hv := congrArg AdditiveHeap.val h
  simp only [mul, v0, va, vb, AdditiveHeap.ofAdd_bracket, v4Table_zero_left] at hv
  revert hv; decide

/-- For every `last ∈ ZMod 2 × ZMod 2`, `v4Table last` fails to define a truss on
`AdditiveHeap (ZMod 2 × ZMod 2)`. -/
theorem not_isTrussMul_v4Table (last : ZMod 2 × ZMod 2) :
    ¬ IsTrussMul (T := AdditiveHeap (ZMod 2 × ZMod 2))
      (fun x y ↦ AdditiveHeap.ofAdd (v4Table last x.val y.val)) := fun h ↦
  v4Table_not_left_distrib last
    (h.mul_bracket (.ofAdd (0, 0)) (.ofAdd (0, 0)) (.ofAdd (1, 0)) (.ofAdd (0, 1)))

/-- Valid non-commutative multiplication $(x_1, x_2) \cdot (y_1, y_2) := (x_1, x_2 + y_2)$ on
`AdditiveHeap (ZMod 2 × ZMod 2)`. -/
def v4ValidMul (x y : AdditiveHeap (ZMod 2 × ZMod 2)) : AdditiveHeap (ZMod 2 × ZMod 2) :=
  .ofAdd (x.val.1, x.val.2 + y.val.2)
/-- Definitional unfolding of `v4ValidMul`. -/
theorem v4ValidMul_def (x y : AdditiveHeap (ZMod 2 × ZMod 2)) :
    v4ValidMul x y = .ofAdd (x.val.1, x.val.2 + y.val.2) := rfl
@[simp, grind =] theorem v4ValidMul_val (x y : AdditiveHeap (ZMod 2 × ZMod 2)) :
    (v4ValidMul x y).val = (x.val.1, x.val.2 + y.val.2) := rfl

private theorem zmod2_add_bracket (a b c d : ZMod 2) :
    a + (b - c + d) = (a + b) - (a + c) + (a + d) := by revert a b c d; decide

/-- `v4ValidMul` is a truss multiplication on `AdditiveHeap (ZMod 2 × ZMod 2)`. -/
theorem isTrussMul_v4ValidMul : IsTrussMul v4ValidMul := by
  refine ⟨fun a b c ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · apply AdditiveHeap.ext; ext <;> simp [add_assoc]
  · apply AdditiveHeap.ext; ext <;> simp [zmod2_add_bracket]
  · apply AdditiveHeap.ext; ext <;> simp; abel

/-- A valid nontrivial, non-commutative truss structure on `AdditiveHeap (ZMod 2 × ZMod 2)`. -/
@[instance_reducible] def v4ValidTruss : Truss (AdditiveHeap (ZMod 2 × ZMod 2)) :=
  Truss.ofMul v4ValidMul isTrussMul_v4ValidMul

/-- `v4ValidTruss` is non-commutative. -/
theorem v4ValidMul_not_comm : ¬ ∀ x y : AdditiveHeap (ZMod 2 × ZMod 2),
    v4ValidMul x y = v4ValidMul y x := fun h ↦
  absurd (congrArg AdditiveHeap.val (h (.ofAdd (1, 0)) (.ofAdd (0, 1)))) (by decide)

/-- `v4ValidTruss` has non-constant (nontrivial) multiplication. -/
theorem v4ValidMul_nontrivial : ∃ x y z w : AdditiveHeap (ZMod 2 × ZMod 2),
    @HMul.hMul _ _ _ (@instHMul _ v4ValidTruss.toMul) x y ≠
      @HMul.hMul _ _ _ (@instHMul _ v4ValidTruss.toMul) z w :=
  ⟨.ofAdd (0, 0), .ofAdd (0, 0), .ofAdd (0, 0), .ofAdd (0, 1),
    fun h ↦ absurd (congrArg AdditiveHeap.val h) (by decide)⟩

end KleinFourGroup

section IdempotentMatrix

/-- Multiplication on `AdditiveHeap (n → R)` induced by an $n \times n$ matrix $e \in M_n(R)$:
$x \cdot y := x + y e$ (via `Matrix.vecMul`). -/
def idempotentMatrixMul {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (e : Matrix n n R) (x y : AdditiveHeap (n → R)) : AdditiveHeap (n → R) :=
  .ofAdd (x.val + Matrix.vecMul y.val e)
/-- Definitional unfolding of `idempotentMatrixMul`. -/
theorem idempotentMatrixMul_def {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (e : Matrix n n R) (x y : AdditiveHeap (n → R)) :
    idempotentMatrixMul e x y = .ofAdd (x.val + Matrix.vecMul y.val e) := rfl
@[simp, grind =] theorem idempotentMatrixMul_val {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (e : Matrix n n R) (x y : AdditiveHeap (n → R)) :
    (idempotentMatrixMul e x y).val = x.val + Matrix.vecMul y.val e := rfl

/-- When $e \in M_n(R)$ is idempotent ($e^2 = e$), `idempotentMatrixMul e` satisfies
`IsTrussMul` on `AdditiveHeap (n → R)`. -/
theorem isTrussMul_idempotentMatrixMul {R : Type*} [Ring R] {n : Type*} [Fintype n]
    {e : Matrix n n R} (he : e * e = e) : IsTrussMul (idempotentMatrixMul e) := by
  refine ⟨fun a b c ↦ ?_, fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · apply AdditiveHeap.ext
    simp only [idempotentMatrixMul_val, Matrix.add_vecMul, Matrix.vecMul_vecMul, he]; abel
  · apply AdditiveHeap.ext
    simp only [idempotentMatrixMul_val, AdditiveHeap.val_bracket,
      Matrix.add_vecMul, Matrix.sub_vecMul]; abel
  · apply AdditiveHeap.ext; simp only [idempotentMatrixMul_val, AdditiveHeap.val_bracket]; abel

/-- Bundled truss structure on $R^n$ with heap bracket $[x, y, z] = x - y + z$ and multiplication
$x \cdot y = x + y e$ induced by an idempotent matrix $e \in M_n(R)$ ($e^2 = e$). -/
@[ext] structure IdempotentMatrixTruss (R : Type*) [Ring R] (n : Type*) [Fintype n]
    (e : Matrix n n R) (he : e * e = e) where
  /-- Wrap a vector $v : n \to R$ into `IdempotentMatrixTruss`. -/
  of ::
  /-- Extract the underlying vector in $n \to R$. -/
  val : n → R

namespace IdempotentMatrixTruss
/-- Canonical bijection between `IdempotentMatrixTruss` and $n \to R$. -/
def equiv (R : Type*) [Ring R] (n : Type*) [Fintype n] (e : Matrix n n R) (he : e * e = e) :
    IdempotentMatrixTruss R n e he ≃ (n → R) := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

section
variable {R : Type*} [Ring R] {n : Type*} [Fintype n] {e : Matrix n n R} {he : e * e = e}
@[simp, grind =] theorem equiv_apply (x : IdempotentMatrixTruss R n e he) :
    equiv R n e he x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply (v : n → R) : (equiv R n e he).symm v = of v := rfl
/-- `IdempotentMatrixTruss` is inhabited by the zero vector. -/
instance instInhabited : Inhabited (IdempotentMatrixTruss R n e he) := ⟨of 0⟩
/-- Canonical abelian heap instance on `IdempotentMatrixTruss`. -/
instance instAbelianHeap : AbelianHeap (IdempotentMatrixTruss R n e he) where
  heapOp a b c := of (a.val - b.val + c.val)
  heapOp_assoc _ _ _ _ _ := IdempotentMatrixTruss.ext (by dsimp; abel)
  heapOp_self_left _ _ := IdempotentMatrixTruss.ext (by dsimp; abel)
  heapOp_self_right _ _ := IdempotentMatrixTruss.ext (by dsimp; abel)
  heapOp_comm _ _ _ := IdempotentMatrixTruss.ext (by dsimp; abel)
@[simp, grind =] theorem val_bracket (a b c : IdempotentMatrixTruss R n e he) :
    (⦃a, b, c⦄).val = a.val - b.val + c.val := rfl
@[simp, grind =] theorem of_bracket (a b c : n → R) :
    ⦃of (e := e) (he := he) a, of b, of c⦄ = of (a - b + c) := rfl
/-- Canonical truss instance on `IdempotentMatrixTruss`. -/
instance instTruss : Truss (IdempotentMatrixTruss R n e he) where
  toAbelianHeap := instAbelianHeap
  mul a b := of (a.val + Matrix.vecMul b.val e)
  mul_assoc a b c := IdempotentMatrixTruss.ext (congrArg AdditiveHeap.val
    ((isTrussMul_idempotentMatrixMul he).mul_assoc (.ofAdd a.val) (.ofAdd b.val) (.ofAdd c.val)))
  mul_heapOp a b c d := IdempotentMatrixTruss.ext (congrArg AdditiveHeap.val
    ((isTrussMul_idempotentMatrixMul he).mul_bracket
      (.ofAdd a.val) (.ofAdd b.val) (.ofAdd c.val) (.ofAdd d.val)))
  heapOp_mul a b c d := IdempotentMatrixTruss.ext (congrArg AdditiveHeap.val
    ((isTrussMul_idempotentMatrixMul he).bracket_mul
      (.ofAdd a.val) (.ofAdd b.val) (.ofAdd c.val) (.ofAdd d.val)))
@[simp, grind =] theorem val_mul (a b : IdempotentMatrixTruss R n e he) :
    (a * b).val = a.val + Matrix.vecMul b.val e := rfl
@[simp, grind =] theorem of_mul (a b : n → R) :
    of (e := e) (he := he) a * of b = of (a + Matrix.vecMul b e) := rfl
end
end IdempotentMatrixTruss

/-- Concrete non-degenerate `IdempotentMatrixTruss` over $\mathbb{Z}^2$ induced by $E_{11}$. -/
theorem idempotentMatrixTruss_fin2_int_example :
    ∃ he : (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.single 0 0 1 = Matrix.single 0 0 1,
      (IdempotentMatrixTruss.of (e := Matrix.single 0 0 (1 : ℤ)) (he := he)
          (fun i : Fin 2 ↦ (i.val : ℤ)) *
        IdempotentMatrixTruss.of (fun i : Fin 2 ↦ (i.val : ℤ) + 1)).val 0 = 1 := by
  have he : (Matrix.single 0 0 (1 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, one_mul]
  refine ⟨he, ?_⟩
  simp only [IdempotentMatrixTruss.of_mul, Pi.add_apply, Matrix.vecMul_apply_eq_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

end IdempotentMatrix

section NonCommIntTrusses

/-- Left-projection multiplication $m \cdot n = m$ on `AdditiveHeap` $\mathbb{Z}$. -/
def leftProjIntMul (m _ : AdditiveHeap ℤ) : AdditiveHeap ℤ := m
/-- Right-projection multiplication $m \cdot n = n$ on `AdditiveHeap` $\mathbb{Z}$. -/
def rightProjIntMul (_ n : AdditiveHeap ℤ) : AdditiveHeap ℤ := n
@[simp, grind =] theorem leftProjIntMul_apply (m n : AdditiveHeap ℤ) :
    leftProjIntMul m n = m := rfl
@[simp, grind =] theorem rightProjIntMul_apply (m n : AdditiveHeap ℤ) :
    rightProjIntMul m n = n := rfl

/-- Left-projection multiplication on `AdditiveHeap` $\mathbb{Z}$ satisfies `IsTrussMul`. -/
theorem isTrussMul_leftProjIntMul : IsTrussMul leftProjIntMul :=
  ⟨fun _ _ _ ↦ rfl, fun a _ _ _ ↦ (AbelianHeap.bracket_self a).symm, fun _ _ _ _ ↦ rfl⟩
/-- Right-projection multiplication on `AdditiveHeap` $\mathbb{Z}$ satisfies `IsTrussMul`. -/
theorem isTrussMul_rightProjIntMul : IsTrussMul rightProjIntMul := isTrussMul_leftProjIntMul.op

/-- Left-projection multiplication on `AdditiveHeap` $\mathbb{Z}$ is non-commutative. -/
theorem not_comm_leftProjIntMul :
    ¬ ∀ m n : AdditiveHeap ℤ, leftProjIntMul m n = leftProjIntMul n m := fun h ↦
  absurd (congrArg AdditiveHeap.val (h (.ofAdd 0) (.ofAdd 1))) (by decide)

/-- Right-projection multiplication on `AdditiveHeap` $\mathbb{Z}$ is non-commutative. -/
theorem not_comm_rightProjIntMul :
    ¬ ∀ m n : AdditiveHeap ℤ, rightProjIntMul m n = rightProjIntMul n m := fun h ↦
  absurd (congrArg AdditiveHeap.val (h (.ofAdd 0) (.ofAdd 1))) (by decide)

/-- Bundled truss on $\mathbb{Z}$ with $[l, m, n]_+ = l - m + n$ and $m \cdot n = m$. -/
abbrev LeftProjIntTruss : Type := AdditiveHeapTruss ℤ leftProjIntMul isTrussMul_leftProjIntMul
/-- Bundled truss on $\mathbb{Z}$ with $[l, m, n]_+ = l - m + n$ and $m \cdot n = n$. -/
abbrev RightProjIntTruss : Type := AdditiveHeapTruss ℤ rightProjIntMul isTrussMul_rightProjIntMul

/-- `LeftProjIntTruss` and `RightProjIntTruss` are not isomorphic as trusses. -/
theorem not_nonempty_trussEquiv_left_right_proj :
    ¬ Nonempty (TrussEquiv LeftProjIntTruss RightProjIntTruss) := by
  rintro ⟨φ⟩
  have hmul' := map_mul φ
    (AdditiveHeapTruss.of (mul := leftProjIntMul) (hmul := isTrussMul_leftProjIntMul) 0)
    (AdditiveHeapTruss.of 1)
  rw [AdditiveHeapTruss.of_mul, leftProjIntMul_apply] at hmul'
  have hR (x y : RightProjIntTruss) : x * y = y := AdditiveHeapTruss.ext rfl
  rw [hR] at hmul'
  exact absurd (congrArg AdditiveHeapTruss.val (φ.injective hmul')) (by decide)

end NonCommIntTrusses

section CommIntTrusses

/-- Parametric affine-bilinear multiplication on `AdditiveHeap` $\mathbb{Z}$:
$m \cdot n = a m n + b(m + n) + c$. -/
def intAffineMul (a b c : ℤ) (m n : AdditiveHeap ℤ) : AdditiveHeap ℤ :=
  .ofAdd (a * m.val * n.val + b * (m.val + n.val) + c)
/-- Definitional unfolding of `intAffineMul`. -/
theorem intAffineMul_def (a b c : ℤ) (m n : AdditiveHeap ℤ) :
    intAffineMul a b c m n = .ofAdd (a * m.val * n.val + b * (m.val + n.val) + c) := rfl
@[simp, grind =] theorem intAffineMul_val (a b c : ℤ) (m n : AdditiveHeap ℤ) :
    (intAffineMul a b c m n).val = a * m.val * n.val + b * (m.val + n.val) + c := rfl

/-- `intAffineMul a b c` is always commutative. -/
theorem intAffineMul_comm (a b c : ℤ) (m n : AdditiveHeap ℤ) :
    intAffineMul a b c m n = intAffineMul a b c n m :=
  AdditiveHeap.ext (by simp only [intAffineMul_val]; ring)

/-- `intAffineMul a b c` is a truss multiplication on `AdditiveHeap` $\mathbb{Z}$ if and only if
$a c = b(b - 1)$. -/
theorem isTrussMul_intAffineMul_iff (a b c : ℤ) :
    IsTrussMul (intAffineMul a b c) ↔ a * c = b * (b - 1) := by
  rw [isTrussMul_iff]; constructor
  · rintro ⟨hass, -, -⟩
    have hv := congrArg AdditiveHeap.val (hass (.ofAdd 0) (.ofAdd 0) (.ofAdd 1))
    simp only [intAffineMul_val, mul_zero, zero_mul, add_zero, zero_add, mul_one] at hv
    have hdiff : a * c - b * (b - 1) = (a * c + b * (c + 1) + c) - (b * (b + c) + c) := by ring
    rw [hv, sub_self] at hdiff; omega
  · intro hac
    refine ⟨fun x y z ↦ ?_,
      fun x y z w ↦ AdditiveHeap.ext (by
        simp only [intAffineMul_val, AdditiveHeap.val_bracket]; ring),
      fun x y z w ↦ AdditiveHeap.ext (by
        simp only [intAffineMul_val, AdditiveHeap.val_bracket]; ring)⟩
    apply AdditiveHeap.ext; simp only [intAffineMul_val]
    calc a * (a * x.val * y.val + b * (x.val + y.val) + c) * z.val +
          b * (a * x.val * y.val + b * (x.val + y.val) + c + z.val) + c
        = a ^ 2 * x.val * y.val * z.val + a * b * (x.val * y.val + x.val * z.val +
            y.val * z.val) + b ^ 2 * (x.val + y.val) + z.val * (a * c) + b * z.val +
            b * c + c := by ring
      _ = a ^ 2 * x.val * y.val * z.val + a * b * (x.val * y.val + x.val * z.val +
            y.val * z.val) + b ^ 2 * (y.val + z.val) + x.val * (a * c) + b * x.val +
            b * c + c := by rw [hac]; ring
      _ = a * x.val * (a * y.val * z.val + b * (y.val + z.val) + c) +
            b * (x.val + (a * y.val * z.val + b * (y.val + z.val) + c)) + c := by ring

/-- Bundled commutative truss on $\mathbb{Z}$ with heap bracket $[l, m, n]_+ = l - m + n$ and
multiplication $m \cdot n = a m n + b(m + n) + c$ where $a c = b(b - 1)$. -/
abbrev IntAffineTruss (a b c : ℤ) (h : a * c = b * (b - 1)) : Type :=
  AdditiveHeapTruss ℤ (intAffineMul a b c) ((isTrussMul_intAffineMul_iff a b c).2 h)

/-- Multiplication in `IntAffineTruss` is commutative. -/
theorem IntAffineTruss.mul_comm {a b c : ℤ} {h : a * c = b * (b - 1)}
    (m n : IntAffineTruss a b c h) : m * n = n * m :=
  AdditiveHeapTruss.ext (by simp only [AdditiveHeapTruss.val_mul, intAffineMul_val]; ring)

/-- The five parameter subfamilies of commutative trusses on `AdditiveHeap` $\mathbb{Z}$
(subcases (1a), (1b), (2a), (2b), and (3)). -/
def intAffineFamily : Set (ℤ × ℤ × ℤ) :=
  {p | (∃ a : ℕ, a ≠ 1 ∧ p = ((a : ℤ), 0, 0)) ∨ (∃ a : ℕ, p = ((a : ℤ), 1, 0)) ∨
    (∃ c : ℕ, c ≠ 0 ∧ p = (0, 0, (c : ℤ))) ∨ (∃ c : ℕ, c ≠ 0 ∧ p = (0, 1, (c : ℤ))) ∨
    (∃ a b c : ℕ, 3 ≤ a ∧ 2 ≤ b ∧ b ≤ a - 1 ∧ c ≠ 0 ∧
      (a : ℤ) * (c : ℤ) = (b : ℤ) * ((b : ℤ) - 1) ∧ p = ((a : ℤ), (b : ℤ), (c : ℤ)))}

/-- Every triple $(a, b, c)$ in `intAffineFamily` defines a commutative truss multiplication
`intAffineMul a b c` on `AdditiveHeap` $\mathbb{Z}$. -/
theorem isTrussMul_intAffineFamily {a b c : ℤ} (hp : (a, b, c) ∈ intAffineFamily) :
    IsTrussMul (intAffineMul a b c) ∧
      ∀ m n : AdditiveHeap ℤ, intAffineMul a b c m n = intAffineMul a b c n m := by
  refine ⟨(isTrussMul_intAffineMul_iff a b c).2 ?_, intAffineMul_comm a b c⟩
  rcases hp with ⟨n, -, h⟩ | ⟨n, h⟩ | ⟨k, -, h⟩ | ⟨k, -, h⟩ | ⟨n, m, k, -, -, -, -, hmk, h⟩
  all_goals
    rcases Prod.ext_iff.1 h with ⟨ha, hbc⟩; rcases Prod.ext_iff.1 hbc with ⟨hb, hc⟩; subst ha hb hc
  · simp
  · simp
  · simp
  · simp
  · exact hmk

private theorem isHeapHom_int_affine (f : AdditiveHeap ℤ → AdditiveHeap ℤ)
    (hf : IsHeapHom f) (x : ℤ) :
    (f (.ofAdd x)).val = ((f (.ofAdd 1)).val - (f (.ofAdd 0)).val) * x + (f (.ofAdd 0)).val := by
  let g : ℤ → ℤ := fun u ↦ (f (.ofAdd u)).val - (f (.ofAdd 0)).val
  have hg_add : ∀ u v : ℤ, g (u + v) = g u + g v := fun u v ↦ by
    have hbr := congrArg AdditiveHeap.val (hf (.ofAdd u) (.ofAdd 0) (.ofAdd v))
    simp only [AdditiveHeap.ofAdd_bracket, sub_zero, AdditiveHeap.val_bracket] at hbr
    dsimp [g]; omega
  have hg_zero : g 0 = 0 := by have h0 := hg_add 0 0; rw [add_zero] at h0; omega
  have hg_neg : ∀ u : ℤ, g (-u) = -g u := fun u ↦ by
    have h0 := hg_add u (-u); rw [add_neg_cancel, hg_zero] at h0; omega
  have hg_mul : ∀ u : ℤ, g u = g 1 * u := fun u ↦ by
    induction u using Int.induction_on with
    | zero => simp [hg_zero]
    | succ k ih => rw [hg_add, ih]; ring
    | pred k ih => rw [show (-k : ℤ) - 1 = (-k : ℤ) + (-1) by ring, hg_add, ih, hg_neg]; ring
  have hx := hg_mul x; dsimp [g] at hx; omega

private theorem isTrussMul_int_comm_eq_affine
    (mul : AdditiveHeap ℤ → AdditiveHeap ℤ → AdditiveHeap ℤ)
    (hmul : IsTrussMul mul) (hcomm : ∀ x y, mul x y = mul y x) :
    ∃ a b c : ℤ, mul = intAffineMul a b c ∧ a * c = b * (b - 1) := by
  let f : ℤ → ℤ → ℤ := fun m n ↦ (mul (.ofAdd m) (.ofAdd n)).val
  let a := f 1 1 - f 0 1 - f 1 0 + f 0 0; let b := f 1 0 - f 0 0; let c := f 0 0
  have hf10_01 : (mul (.ofAdd 1) (.ofAdd 0)).val = (mul (.ofAdd 0) (.ofAdd 1)).val :=
    congrArg AdditiveHeap.val (hcomm (.ofAdd 1) (.ofAdd 0))
  have hmul_eq : mul = intAffineMul a b c := by
    funext m n; apply AdditiveHeap.ext
    have hmn := isHeapHom_int_affine (fun z ↦ mul (.ofAdd m.val) z)
      (fun x y z ↦ hmul.mul_bracket (.ofAdd m.val) x y z) n.val
    have hm0 := isHeapHom_int_affine (fun z ↦ mul z (.ofAdd 0))
      (fun x y z ↦ hmul.bracket_mul x y z (.ofAdd 0)) m.val
    have hm1 := isHeapHom_int_affine (fun z ↦ mul z (.ofAdd 1))
      (fun x y z ↦ hmul.bracket_mul x y z (.ofAdd 1)) m.val
    change (mul (.ofAdd m.val) (.ofAdd n.val)).val = _
    simp only [intAffineMul_val]; rw [hmn, hm0, hm1]; dsimp [a, b, c, f]; rw [hf10_01]; ring
  refine ⟨a, b, c, hmul_eq, ?_⟩; rw [← isTrussMul_intAffineMul_iff, ← hmul_eq]; exact hmul

private def intAffineCastEquiv {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    {h₁ : a₁ * c₁ = b₁ * (b₁ - 1)} {h₂ : a₂ * c₂ = b₂ * (b₂ - 1)}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    TrussEquiv (IntAffineTruss a₁ b₁ c₁ h₁) (IntAffineTruss a₂ b₂ c₂ h₂) :=
  AdditiveHeapTruss.mkEquiv id id (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ by simp only [intAffineMul_val, id_eq, ha, hb, hc])

private def intAffineNegEquiv {a b c : ℤ} (h : a * c = b * (b - 1)) :
    TrussEquiv (IntAffineTruss a b c h) (IntAffineTruss (-a) b (-c) (by rw [neg_mul_neg, h])) :=
  AdditiveHeapTruss.mkEquiv (-·) (-·) (fun x ↦ by omega) (fun y ↦ by omega)
    (fun _ _ _ ↦ by ring) (fun _ _ ↦ by simp only [intAffineMul_val]; ring)

private theorem intAffineShift_cond {a b c k : ℤ} (h : a * c = b * (b - 1)) :
    a * (a * k ^ 2 - 2 * b * k + c + k) = (b - a * k) * (b - a * k - 1) := by
  calc a * (a * k ^ 2 - 2 * b * k + c + k) = a ^ 2 * k ^ 2 - 2 * a * b * k + a * k + a * c := by
        ring
    _ = a ^ 2 * k ^ 2 - 2 * a * b * k + a * k + b * (b - 1) := by rw [h]
    _ = (b - a * k) * (b - a * k - 1) := by ring

private def intAffineShiftEquiv {a b c : ℤ} (h : a * c = b * (b - 1)) (k : ℤ) :
    TrussEquiv (IntAffineTruss a b c h)
      (IntAffineTruss a (b - a * k) (a * k ^ 2 - 2 * b * k + c + k) (intAffineShift_cond h)) :=
  AdditiveHeapTruss.mkEquiv (· + k) (· - k) (fun x ↦ by omega) (fun y ↦ by omega)
    (fun _ _ _ ↦ by ring) (fun _ _ ↦ by simp only [intAffineMul_val]; ring)

private theorem intAffine_classify_nonneg {a b c : ℤ} (ha : 0 ≤ a) (h : a * c = b * (b - 1)) :
    ∃ (a' b' c' : ℤ) (h' : a' * c' = b' * (b' - 1)), (a', b', c') ∈ intAffineFamily ∧
      Nonempty (TrussEquiv (IntAffineTruss a b c h) (IntAffineTruss a' b' c' h')) := by
  by_cases ha0 : a = 0
  · subst ha0; have h0 : b = 0 ∨ b - 1 = 0 := by simpa using h.symm
    rcases h0 with rfl | hb
    · refine ⟨0, 0, 0, by decide, Or.inl ⟨0, by decide, rfl⟩,
        ⟨(intAffineShiftEquiv h (-c)).trans (intAffineCastEquiv rfl (by ring) (by ring))⟩⟩
    · have rfl_b : b = 1 := by omega
      subst rfl_b; refine ⟨0, 1, 0, by decide, Or.inr (Or.inl ⟨0, rfl⟩),
        ⟨(intAffineShiftEquiv h c).trans (intAffineCastEquiv rfl (by ring) (by ring))⟩⟩
  · by_cases ha1 : a = 1
    · subst ha1; have hc_eq : c = b * (b - 1) := by simpa using h
      refine ⟨1, 1, 0, by decide, Or.inr (Or.inl ⟨1, rfl⟩),
        ⟨(intAffineShiftEquiv h (b - 1)).trans
          (intAffineCastEquiv rfl (by ring) (by rw [hc_eq]; ring))⟩⟩
    · have ha2 : 2 ≤ a := by omega
      let k := b / a; let b' := b - a * k; let c' := a * k ^ 2 - 2 * b * k + c + k
      have hb'_mod : b' = b % a := (Int.emod_def b a).symm
      have hb'_nn : 0 ≤ b' := by rw [hb'_mod]; exact Int.emod_nonneg b (by omega)
      have hb'_lt : b' < a := by rw [hb'_mod]; exact Int.emod_lt_of_pos b (by omega)
      have h' : a * c' = b' * (b' - 1) := intAffineShift_cond h; have heq := intAffineShiftEquiv h k
      by_cases hb'0 : b' = 0
      · have hc'0 : c' = 0 := (mul_eq_zero.1 (by rw [h', hb'0]; ring)).resolve_left (by omega)
        refine ⟨a, 0, 0, by ring, Or.inl ⟨a.toNat, by omega, ?_⟩,
          ⟨heq.trans (intAffineCastEquiv rfl hb'0 hc'0)⟩⟩; simp [Int.toNat_of_nonneg ha]
      · by_cases hb'1 : b' = 1
        · have hc'0 : c' = 0 := (mul_eq_zero.1 (by rw [h', hb'1]; ring)).resolve_left (by omega)
          refine ⟨a, 1, 0, by ring, Or.inr (Or.inl ⟨a.toNat, ?_⟩),
            ⟨heq.trans (intAffineCastEquiv rfl hb'1 hc'0)⟩⟩; simp [Int.toNat_of_nonneg ha]
        · have hb'2 : 2 ≤ b' := by omega
          have hpos : 0 < a * c' := by rw [h']; exact mul_pos (by omega) (by omega)
          have hc'_pos : 0 < c' := by
            by_contra hc_le; have hle : c' ≤ 0 := by omega
            have hnp : a * c' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha hle; omega
          refine ⟨a, b', c', h', Or.inr (Or.inr (Or.inr (Or.inr
            ⟨a.toNat, b'.toNat, c'.toNat, by omega, by omega, by omega, by omega, ?_, ?_⟩))),
            ⟨heq⟩⟩ <;> simp [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb'_nn,
              Int.toNat_of_nonneg (le_of_lt hc'_pos), h']

/-- Full classification of commutative truss structures on `AdditiveHeap` $\mathbb{Z}$: every
commutative `IsTrussMul` on `AdditiveHeap` $\mathbb{Z}$ is isomorphic to `IntAffineTruss a b c h`
for some $(a, b, c)$ in `intAffineFamily`. -/
theorem int_comm_truss_classification
    (mul : AdditiveHeap ℤ → AdditiveHeap ℤ → AdditiveHeap ℤ)
    (hmul : IsTrussMul mul) (hcomm : ∀ x y, mul x y = mul y x) :
    ∃ (a b c : ℤ) (h : a * c = b * (b - 1)), (a, b, c) ∈ intAffineFamily ∧
      Nonempty (@TrussEquiv (AdditiveHeap ℤ) (IntAffineTruss a b c h)
        (Truss.ofMul mul hmul) inferInstance) := by
  obtain ⟨a₀, b₀, c₀, hmul_eq, h₀⟩ := isTrussMul_int_comm_eq_affine mul hmul hcomm
  let toAff : @TrussEquiv (AdditiveHeap ℤ) (IntAffineTruss a₀ b₀ c₀ h₀)
      (Truss.ofMul mul hmul) inferInstance :=
    AdditiveHeapTruss.ofMulEquiv mul hmul hmul_eq
  by_cases ha : 0 ≤ a₀
  · obtain ⟨a', b', c', h', hmem, ⟨φ⟩⟩ := intAffine_classify_nonneg ha h₀
    exact ⟨a', b', c', h', hmem,
      ⟨@TrussEquiv.trans _ _ _ (Truss.ofMul mul hmul) inferInstance inferInstance toAff φ⟩⟩
  · have ha_neg : 0 ≤ -a₀ := by omega
    obtain ⟨a', b', c', h', hmem, ⟨φ⟩⟩ :=
      intAffine_classify_nonneg ha_neg (by rw [neg_mul_neg, h₀])
    exact ⟨a', b', c', h', hmem,
      ⟨@TrussEquiv.trans _ _ _ (Truss.ofMul mul hmul) inferInstance inferInstance
        toAff ((intAffineNegEquiv h₀).trans φ)⟩⟩

/-- Explicit truss isomorphism between case (1a) at $a = 0$ ($m \cdot n = 0$) and case (2a)
($m \cdot n = c$, in particular $c > 0$), given by $m \mapsto m + c$. -/
def intAffineEquivZeroToConst (c : ℤ) :
    TrussEquiv (IntAffineTruss 0 0 0 (by decide)) (IntAffineTruss 0 0 c (by simp)) :=
  AdditiveHeapTruss.mkEquiv (· + c) (· - c) (fun x ↦ by omega) (fun y ↦ by omega)
    (fun _ _ _ ↦ by ring) (fun _ _ ↦ by simp only [intAffineMul_val]; ring)
@[simp, grind =] theorem intAffineEquivZeroToConst_apply (c : ℤ)
    (x : IntAffineTruss 0 0 0 (by decide)) :
    intAffineEquivZeroToConst c x = AdditiveHeapTruss.of (x.val + c) := rfl

/-- Explicit truss isomorphism between case (1b) at $a = 0$ ($m \cdot n = m + n$) and case (2b)
($m \cdot n = m + n + c$, in particular $c > 0$), given by $m \mapsto m - c$. -/
def intAffineEquivAddToAddConst (c : ℤ) :
    TrussEquiv (IntAffineTruss 0 1 0 (by decide)) (IntAffineTruss 0 1 c (by simp)) :=
  AdditiveHeapTruss.mkEquiv (· - c) (· + c) (fun x ↦ by omega) (fun y ↦ by omega)
    (fun _ _ _ ↦ by ring) (fun _ _ ↦ by simp only [intAffineMul_val]; ring)
@[simp, grind =] theorem intAffineEquivAddToAddConst_apply (c : ℤ)
    (x : IntAffineTruss 0 1 0 (by decide)) :
    intAffineEquivAddToAddConst c x = AdditiveHeapTruss.of (x.val - c) := rfl

/-- Explicit truss isomorphism between $m \cdot n = m n$ (the $a = 1$ case excluded from (1a)) and
$m \cdot n = m n + m + n$ (case (1b) at $a = 1$), given by $m \mapsto m - 1$. -/
def intAffineEquivMulToMulAdd :
    TrussEquiv (IntAffineTruss 1 0 0 (by decide)) (IntAffineTruss 1 1 0 (by decide)) :=
  AdditiveHeapTruss.mkEquiv (· - 1) (· + 1) (fun x ↦ by omega) (fun y ↦ by omega)
    (fun _ _ _ ↦ by ring) (fun _ _ ↦ by simp only [intAffineMul_val]; ring)
@[simp, grind =] theorem intAffineEquivMulToMulAdd_apply
    (x : IntAffineTruss 1 0 0 (by decide)) :
    intAffineEquivMulToMulAdd x = AdditiveHeapTruss.of (x.val - 1) := rfl
end CommIntTrusses

section ZMod2Classification

/-- Cayley table multiplication on `AdditiveHeap (ZMod 2)` with entries
$0 \cdot 0 = c_{00}$, $0 \cdot 1 = c_{01}$, $1 \cdot 0 = c_{10}$, $1 \cdot 1 = c_{11}$. -/
def mkZMod2Table (c00 c01 c10 c11 : ZMod 2) (x y : AdditiveHeap (ZMod 2)) :
    AdditiveHeap (ZMod 2) :=
  .ofAdd
    (if x.val = 0 then (if y.val = 0 then c00 else c01) else (if y.val = 0 then c10 else c11))
@[simp, grind =] theorem mkZMod2Table_val (c00 c01 c10 c11 : ZMod 2)
    (x y : AdditiveHeap (ZMod 2)) :
    (mkZMod2Table c00 c01 c10 c11 x y).val =
      if x.val = 0 then (if y.val = 0 then c00 else c01) else (if y.val = 0 then c10 else c11) :=
  rfl

/-- Table (1) on $\mathbb{Z}_2$: constant zero multiplication. -/
def zmod2Table1 := mkZMod2Table 0 0 0 0
/-- Table (2) on $\mathbb{Z}_2$: addition $x + y$ in $\mathbb{Z}_2$. -/
def zmod2Table2 := mkZMod2Table 0 1 1 0
/-- Table (3) on $\mathbb{Z}_2$: standard multiplication $x y$ in $\mathbb{Z}_2$. -/
def zmod2Table3 := mkZMod2Table 0 0 0 1
/-- Table (4) on $\mathbb{Z}_2$: left projection $x \cdot y = x$. -/
def zmod2Table4 := mkZMod2Table 0 0 1 1
/-- Table (5) on $\mathbb{Z}_2$: right projection $x \cdot y = y$. -/
def zmod2Table5 := mkZMod2Table 0 1 0 1
/-- Table (6) on $\mathbb{Z}_2$: shifted addition $x + y + 1$. -/
def zmod2Table6 := mkZMod2Table 1 0 0 1
/-- Table (7) on $\mathbb{Z}_2$: Boolean join $x y + x + y$. -/
def zmod2Table7 := mkZMod2Table 0 1 1 1
/-- Table (8) on $\mathbb{Z}_2$: constant one multiplication. -/
def zmod2Table8 := mkZMod2Table 1 1 1 1

private theorem isHeapHom_zmod2 (f : ZMod 2 → ZMod 2) (a b c : ZMod 2) :
    f (a - b + c) = f a - f b + f c := by
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hbc : b = c
    · subst hbc; simp
    · have hac : a = c := by revert a b c; decide
      have houter : ∀ x y : ZMod 2, x - y + x = y := by decide
      subst hac; rw [houter, houter]

private theorem zmod2_assoc (c00 c01 c10 c11 : ZMod 2)
    (h : ∀ x y z : ZMod 2,
      (mkZMod2Table c00 c01 c10 c11
        (mkZMod2Table c00 c01 c10 c11 (.ofAdd x) (.ofAdd y)) (.ofAdd z)).val =
      (mkZMod2Table c00 c01 c10 c11 (.ofAdd x)
        (mkZMod2Table c00 c01 c10 c11 (.ofAdd y) (.ofAdd z))).val) :
    IsTrussMul (mkZMod2Table c00 c01 c10 c11) := by
  refine ⟨fun x y z ↦ AdditiveHeap.ext (h x.val y.val z.val), fun a b c d ↦ ?_, fun a b c d ↦ ?_⟩
  · apply AdditiveHeap.ext; simp only [AdditiveHeap.val_bracket]
    exact isHeapHom_zmod2 (fun z ↦ (mkZMod2Table c00 c01 c10 c11 a (.ofAdd z)).val)
      b.val c.val d.val
  · apply AdditiveHeap.ext; simp only [AdditiveHeap.val_bracket]
    exact isHeapHom_zmod2 (fun z ↦ (mkZMod2Table c00 c01 c10 c11 (.ofAdd z) d).val)
      a.val b.val c.val

/-- Table (1) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table1 : IsTrussMul zmod2Table1 := zmod2_assoc 0 0 0 0 (by decide)
/-- Table (2) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table2 : IsTrussMul zmod2Table2 := zmod2_assoc 0 1 1 0 (by decide)
/-- Table (3) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table3 : IsTrussMul zmod2Table3 := zmod2_assoc 0 0 0 1 (by decide)
/-- Table (4) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table4 : IsTrussMul zmod2Table4 := zmod2_assoc 0 0 1 1 (by decide)
/-- Table (5) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table5 : IsTrussMul zmod2Table5 := zmod2_assoc 0 1 0 1 (by decide)
/-- Table (6) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table6 : IsTrussMul zmod2Table6 := zmod2_assoc 1 0 0 1 (by decide)
/-- Table (7) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table7 : IsTrussMul zmod2Table7 := zmod2_assoc 0 1 1 1 (by decide)
/-- Table (8) defines a truss multiplication on `AdditiveHeap (ZMod 2)`. -/
theorem isTrussMul_zmod2Table8 : IsTrussMul zmod2Table8 := zmod2_assoc 1 1 1 1 (by decide)

/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (1). -/
abbrev ZMod2Truss1 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table1 isTrussMul_zmod2Table1
/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (2). -/
abbrev ZMod2Truss2 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table2 isTrussMul_zmod2Table2
/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (3). -/
abbrev ZMod2Truss3 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table3 isTrussMul_zmod2Table3
/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (4). -/
abbrev ZMod2Truss4 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table4 isTrussMul_zmod2Table4
/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (5). -/
abbrev ZMod2Truss5 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table5 isTrussMul_zmod2Table5
/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (6). -/
abbrev ZMod2Truss6 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table6 isTrussMul_zmod2Table6
/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (7). -/
abbrev ZMod2Truss7 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table7 isTrussMul_zmod2Table7
/-- Bundled truss on $\mathbb{Z}_2$ for Cayley table (8). -/
abbrev ZMod2Truss8 : Type := AdditiveHeapTruss (ZMod 2) zmod2Table8 isTrussMul_zmod2Table8

/-- Construct a truss isomorphism between `AdditiveHeapTruss (ZMod 2) m₁ h₁` and
`AdditiveHeapTruss (ZMod 2) m₂ h₂` via the involution $x \mapsto x + 1$ on $\mathbb{Z}_2$. -/
def zmod2FlipEquiv
    {m₁ m₂ : AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2)}
    {h₁ : IsTrussMul m₁} {h₂ : IsTrussMul m₂}
    (hm : ∀ a b : ZMod 2, (m₁ (.ofAdd a) (.ofAdd b)).val + 1 =
      (m₂ (.ofAdd (a + 1)) (.ofAdd (b + 1))).val) :
    TrussEquiv (AdditiveHeapTruss (ZMod 2) m₁ h₁) (AdditiveHeapTruss (ZMod 2) m₂ h₂) :=
  AdditiveHeapTruss.mkEquiv (· + 1) (· + 1)
    (by decide) (by decide) (by decide) hm

/-- Truss isomorphism $(6) \simeq (2)$ via $x \mapsto x + 1$. -/
def zmod2Truss6Equiv2 : TrussEquiv ZMod2Truss6 ZMod2Truss2 := zmod2FlipEquiv (by decide)
/-- Truss isomorphism $(7) \simeq (3)$ via $x \mapsto x + 1$. -/
def zmod2Truss7Equiv3 : TrussEquiv ZMod2Truss7 ZMod2Truss3 := zmod2FlipEquiv (by decide)
/-- Truss isomorphism $(8) \simeq (1)$ via $x \mapsto x + 1$. -/
def zmod2Truss8Equiv1 : TrussEquiv ZMod2Truss8 ZMod2Truss1 := zmod2FlipEquiv (by decide)

@[simp, grind =] theorem zmod2Truss6Equiv2_apply (x : ZMod2Truss6) :
    zmod2Truss6Equiv2 x = AdditiveHeapTruss.of (x.val + 1) := rfl
@[simp, grind =] theorem zmod2Truss7Equiv3_apply (x : ZMod2Truss7) :
    zmod2Truss7Equiv3 x = AdditiveHeapTruss.of (x.val + 1) := rfl
@[simp, grind =] theorem zmod2Truss8Equiv1_apply (x : ZMod2Truss8) :
    zmod2Truss8Equiv1 x = AdditiveHeapTruss.of (x.val + 1) := rfl

private theorem zmod2_not_trussEquiv
    {m₁ m₂ : AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2)}
    {h₁ : IsTrussMul m₁} {h₂ : IsTrussMul m₂}
    (hid : ¬ ∀ a b : ZMod 2, (m₁ (.ofAdd a) (.ofAdd b)).val = (m₂ (.ofAdd a) (.ofAdd b)).val)
    (hflip : ¬ ∀ a b : ZMod 2,
      (m₁ (.ofAdd a) (.ofAdd b)).val + 1 = (m₂ (.ofAdd (a + 1)) (.ofAdd (b + 1))).val) :
    ¬ Nonempty (TrussEquiv (AdditiveHeapTruss (ZMod 2) m₁ h₁)
      (AdditiveHeapTruss (ZMod 2) m₂ h₂)) := by
  rintro ⟨φ⟩
  have hne : (φ (AdditiveHeapTruss.of 0)).val ≠ (φ (AdditiveHeapTruss.of 1)).val := fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (congrArg AdditiveHeapTruss.val
      (φ.injective (AdditiveHeapTruss.ext h)))
  have hz : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  rcases hz (φ (AdditiveHeapTruss.of 0)).val with h0 | h0 <;>
    rcases hz (φ (AdditiveHeapTruss.of 1)).val with h1 | h1
  · exact hne (h0.trans h1.symm)
  · refine hid fun a b ↦ ?_
    have hφ : ∀ u : ZMod 2, (φ (AdditiveHeapTruss.of u)).val = u := fun u ↦ by
      rcases hz u with rfl | rfl <;> assumption
    have hm := congrArg AdditiveHeapTruss.val
      (map_mul φ (AdditiveHeapTruss.of a) (AdditiveHeapTruss.of b))
    simp only [AdditiveHeapTruss.of_mul, AdditiveHeapTruss.val_mul] at hm
    rw [hφ, hφ a, hφ b] at hm; exact hm
  · refine hflip fun a b ↦ ?_
    have hφ : ∀ u : ZMod 2, (φ (AdditiveHeapTruss.of u)).val = u + 1 := fun u ↦ by
      rcases hz u with rfl | rfl <;> [exact h0; exact h1.trans (by decide)]
    have hm := congrArg AdditiveHeapTruss.val
      (map_mul φ (AdditiveHeapTruss.of a) (AdditiveHeapTruss.of b))
    simp only [AdditiveHeapTruss.of_mul, AdditiveHeapTruss.val_mul] at hm
    rw [hφ, hφ a, hφ b] at hm; exact hm
  · exact hne (h0.trans h1.symm)

/-- Tables (1) and (2) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_12 : ¬ Nonempty (TrussEquiv ZMod2Truss1 ZMod2Truss2) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (1) and (3) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_13 : ¬ Nonempty (TrussEquiv ZMod2Truss1 ZMod2Truss3) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (1) and (4) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_14 : ¬ Nonempty (TrussEquiv ZMod2Truss1 ZMod2Truss4) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (1) and (5) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_15 : ¬ Nonempty (TrussEquiv ZMod2Truss1 ZMod2Truss5) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (2) and (3) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_23 : ¬ Nonempty (TrussEquiv ZMod2Truss2 ZMod2Truss3) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (2) and (4) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_24 : ¬ Nonempty (TrussEquiv ZMod2Truss2 ZMod2Truss4) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (2) and (5) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_25 : ¬ Nonempty (TrussEquiv ZMod2Truss2 ZMod2Truss5) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (3) and (4) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_34 : ¬ Nonempty (TrussEquiv ZMod2Truss3 ZMod2Truss4) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (3) and (5) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_35 : ¬ Nonempty (TrussEquiv ZMod2Truss3 ZMod2Truss5) :=
  zmod2_not_trussEquiv (by decide) (by decide)
/-- Tables (4) and (5) on $\mathbb{Z}_2$ are non-isomorphic. -/
theorem not_nonempty_trussEquiv_zmod2_45 : ¬ Nonempty (TrussEquiv ZMod2Truss4 ZMod2Truss5) :=
  zmod2_not_trussEquiv (by decide) (by decide)

private def zmod2TableEquivTo
    {m₀ : AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2)}
    {hm : IsTrussMul m₀} {T₃ : Type} [Truss T₃]
    (mul : AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2))
    (hmul : IsTrussMul mul) (heq : mul = m₀)
    (φ₂ : TrussEquiv (AdditiveHeapTruss (ZMod 2) m₀ hm) T₃) :
    @TrussEquiv (AdditiveHeap (ZMod 2)) T₃ (Truss.ofMul mul hmul) inferInstance :=
  @TrussEquiv.trans _ _ _ (Truss.ofMul mul hmul) inferInstance inferInstance
    (AdditiveHeapTruss.ofMulEquiv mul hmul heq) φ₂

private theorem zmod2_assoc_table_cases (t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (hass : ∀ x y z : ZMod 2,
      (mkZMod2Table t.1 t.2.1 t.2.2.1 t.2.2.2
        (mkZMod2Table t.1 t.2.1 t.2.2.1 t.2.2.2 (.ofAdd x) (.ofAdd y)) (.ofAdd z)).val =
      (mkZMod2Table t.1 t.2.1 t.2.2.1 t.2.2.2 (.ofAdd x)
        (mkZMod2Table t.1 t.2.1 t.2.2.1 t.2.2.2 (.ofAdd y) (.ofAdd z))).val) :
    t = (0, 0, 0, 0) ∨ t = (0, 1, 1, 0) ∨ t = (0, 0, 0, 1) ∨ t = (0, 0, 1, 1) ∨
      t = (0, 1, 0, 1) ∨ t = (1, 0, 0, 1) ∨ t = (0, 1, 1, 1) ∨ t = (1, 1, 1, 1) := by
  revert t hass; decide

/-- Exhaustive classification of trusses on $\mathbb{Z}_2$: every truss multiplication `mul` on
`AdditiveHeap (ZMod 2)` yields a truss isomorphic to one of `ZMod2Truss1`--`ZMod2Truss5`. -/
theorem zmod2_truss_classification
    (mul : AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2) → AdditiveHeap (ZMod 2))
    (hmul : IsTrussMul mul) :
    Nonempty (@TrussEquiv (AdditiveHeap (ZMod 2)) ZMod2Truss1
      (Truss.ofMul mul hmul) inferInstance) ∨
    Nonempty (@TrussEquiv (AdditiveHeap (ZMod 2)) ZMod2Truss2
      (Truss.ofMul mul hmul) inferInstance) ∨
    Nonempty (@TrussEquiv (AdditiveHeap (ZMod 2)) ZMod2Truss3
      (Truss.ofMul mul hmul) inferInstance) ∨
    Nonempty (@TrussEquiv (AdditiveHeap (ZMod 2)) ZMod2Truss4
      (Truss.ofMul mul hmul) inferInstance) ∨
    Nonempty (@TrussEquiv (AdditiveHeap (ZMod 2)) ZMod2Truss5
      (Truss.ofMul mul hmul) inferInstance) := by
  let c00 := (mul (.ofAdd 0) (.ofAdd 0)).val
  let c01 := (mul (.ofAdd 0) (.ofAdd 1)).val
  let c10 := (mul (.ofAdd 1) (.ofAdd 0)).val
  let c11 := (mul (.ofAdd 1) (.ofAdd 1)).val
  have heq : mul = mkZMod2Table c00 c01 c10 c11 := by
    funext ⟨x⟩ ⟨y⟩; apply AdditiveHeap.ext
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    have hy : y = 0 ∨ y = 1 := by revert y; decide
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
  have hass : ∀ x y z : ZMod 2,
      (mkZMod2Table c00 c01 c10 c11
        (mkZMod2Table c00 c01 c10 c11 (.ofAdd x) (.ofAdd y)) (.ofAdd z)).val =
      (mkZMod2Table c00 c01 c10 c11 (.ofAdd x)
        (mkZMod2Table c00 c01 c10 c11 (.ofAdd y) (.ofAdd z))).val := by
    intro x y z; have hmul_ass := congrArg AdditiveHeap.val
      (hmul.mul_assoc (.ofAdd x) (.ofAdd y) (.ofAdd z))
    simpa only [heq] using hmul_ass
  rcases zmod2_assoc_table_cases (c00, c01, c10, c11) hass with
    h | h | h | h | h | h | h | h
  all_goals
    rcases Prod.ext_iff.1 h with ⟨h00, hrest1⟩; rcases Prod.ext_iff.1 hrest1 with ⟨h01, hrest2⟩
    rcases Prod.ext_iff.1 hrest2 with ⟨h10, h11⟩; dsimp at h00 h01 h10 h11
    rw [h00, h01, h10, h11] at heq
  · exact Or.inl ⟨zmod2TableEquivTo mul hmul heq (TrussEquiv.refl ZMod2Truss1)⟩
  · exact Or.inr (Or.inl ⟨zmod2TableEquivTo mul hmul heq (TrussEquiv.refl ZMod2Truss2)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨zmod2TableEquivTo mul hmul heq (TrussEquiv.refl ZMod2Truss3)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨zmod2TableEquivTo mul hmul heq (TrussEquiv.refl ZMod2Truss4)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨zmod2TableEquivTo mul hmul heq (TrussEquiv.refl ZMod2Truss5)⟩)))
  · exact Or.inr (Or.inl ⟨zmod2TableEquivTo mul hmul heq zmod2Truss6Equiv2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨zmod2TableEquivTo mul hmul heq zmod2Truss7Equiv3⟩))
  · exact Or.inl ⟨zmod2TableEquivTo mul hmul heq zmod2Truss8Equiv1⟩

end ZMod2Classification

end Papers.arxiv_2504_19293
