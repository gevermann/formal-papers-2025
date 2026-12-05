module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDPrime

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.OrderOfElement

/-!
# Example 9: Coulter–Matthews Weakly Regular Bent Function and Ternary Code

This module formalizes Example 9 of `main.tex` (Section 4,
lines 1423–1425):

1. **Coulter–Matthews Bent Function (`isRF_coulterMatthews_three_four`)**:
   Over any finite field $\mathbb{F}_{3^4}$, the Coulter–Matthews function
   $f(x) = \mathrm{Tr}_1^4(x^{(3^5 + 1)/2}) = \mathrm{Tr}_1^4(x^{122})$ belongs to the class
   $\mathcal{RF}$ of weakly regular bent functions with sign $\varepsilon_f = -1$ and quadratic
   dual $f^*$ ($f^*(cx) = c^2 f^*(x)$ for $c \in \mathbb{F}_3^*$). The proof constructs an
   explicit model $\mathbb{F}_3[t]/(t^4 + t + 2)$ of $\mathbb{F}_{81}$, reduces the Walsh
   transform evaluation to $14$ orbits under $\{\pm 1\}$ and Frobenius $x \mapsto x^3$, and
   transfers the result to any $\mathbb{F}_{3^4}$ via `FiniteField.algEquivOfCardEq`.
2. **Example 9 Code Parameters (`example9_code_parameters`)**:
   For $p = 3$, $\ell = 5$, $k = 1$, $i = 5$ ($e = \phi(5) = 4$), $\mathcal{C}_{D'}$ is a
   5-weight ternary $[2420, 8, 1458]$ linear code with weight enumerator
   $1 + 20 z^{1458} + 2400 z^{1584} + 1680 z^{1620} + 2400 z^{1638} + 60 z^{1692}$.

## Source correspondence

* `main.tex`: Section 4, Example 9 (lines 1423–1425).

## Formalization notes

* Example 9 ($k = 1$) has $5$ nonzero weights (because the Table 5 frequency factor
  $\ell^{k-1} - 1 = 0$ vanishes at $k = 1$), matching `Th2(4)` (`main.tex:1320`,
  `"at most six-weight"`) while refining the 6-weight summary wording in the Abstract
  (`main.tex:123`), Introduction (`main.tex:183`), Table 7 (`main.tex:270`), and Concluding
  remarks (`main.tex:1430`).
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Explicit Model of `GF(81) = F_3[t] / (t^4 + t + 2)` -/

section GF81Model

/-- Concrete 4-tuple representation of $\mathbb{F}_{81} \cong \mathbb{F}_3[t]/(t^4 + t + 2)$,
where $t^4 = 1 - t$ in $\mathbb{F}_3$. -/
private structure GF81 where
  a0 : ZMod 3
  a1 : ZMod 3
  a2 : ZMod 3
  a3 : ZMod 3
deriving DecidableEq

private lemma gf81_ext {x y : GF81} (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1)
    (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; simp_all

private def gf81Zero : GF81 := ⟨0, 0, 0, 0⟩
private def gf81One : GF81 := ⟨1, 0, 0, 0⟩
private def gf81Add (x y : GF81) : GF81 := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩
private def gf81Neg (x : GF81) : GF81 := ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩
private def gf81Sub (x y : GF81) : GF81 := ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩

private def gf81Mul (x y : GF81) : GF81 :=
  let c0 := x.a0 * y.a0
  let c1 := x.a0 * y.a1 + x.a1 * y.a0
  let c2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0
  let c3 := x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0
  let c4 := x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1
  let c5 := x.a2 * y.a3 + x.a3 * y.a2
  let c6 := x.a3 * y.a3
  ⟨c0 + c4, c1 - c4 + c5, c2 - c5 + c6, c3 - c6⟩

private def gf81Inv (x : GF81) : GF81 :=
  if x = gf81Zero then gf81Zero
  else
    let x2 := gf81Mul x x
    let x4 := gf81Mul x2 x2
    let x8 := gf81Mul x4 x4
    let x16 := gf81Mul x8 x8
    let x32 := gf81Mul x16 x16
    let x64 := gf81Mul x32 x32
    gf81Mul (gf81Mul (gf81Mul (gf81Mul x64 x8) x4) x2) x

private instance instZeroGF81 : Zero GF81 := ⟨gf81Zero⟩
private instance instOneGF81 : One GF81 := ⟨gf81One⟩
private instance instAddGF81 : Add GF81 := ⟨gf81Add⟩
private instance instNegGF81 : Neg GF81 := ⟨gf81Neg⟩
private instance instSubGF81 : Sub GF81 := ⟨gf81Sub⟩
private instance instMulGF81 : Mul GF81 := ⟨gf81Mul⟩

private lemma gf81_zero_def : (0 : GF81) = gf81Zero := rfl
private lemma gf81_one_def : (1 : GF81) = gf81One := rfl
private lemma gf81_add_def (x y : GF81) : x + y = gf81Add x y := rfl
private lemma gf81_neg_def (x : GF81) : -x = gf81Neg x := rfl
private lemma gf81_sub_def (x y : GF81) : x - y = gf81Sub x y := rfl
private lemma gf81_mul_def (x y : GF81) : x * y = gf81Mul x y := rfl

private def gf81Equiv : GF81 ≃ ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a0, x.a1, x.a2, x.a3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeGF81 : Fintype GF81 := Fintype.ofEquiv _ gf81Equiv.symm

private lemma gf81_card : Fintype.card GF81 = 3 ^ 4 := by
  rw [Fintype.card_congr gf81Equiv]
  decide

/-- Complete duplicate-free enumeration of all 81 elements of `GF81`. -/
private def gf81List : List GF81 :=
  ([0, 1, 2] : List (ZMod 3)).flatMap fun a0 ↦
  ([0, 1, 2] : List (ZMod 3)).flatMap fun a1 ↦
  ([0, 1, 2] : List (ZMod 3)).flatMap fun a2 ↦
  ([0, 1, 2] : List (ZMod 3)).map fun a3 ↦ ⟨a0, a1, a2, a3⟩

private lemma gf81List_nodup : gf81List.Nodup := by decide

private lemma mem_zmod3_list (a : ZMod 3) : a ∈ ([0, 1, 2] : List (ZMod 3)) := by
  fin_cases a
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

private lemma mem_gf81List (x : GF81) : x ∈ gf81List := by
  rcases x with ⟨a0, a1, a2, a3⟩
  simp only [gf81List, List.mem_flatMap, List.mem_map]
  exact ⟨a0, mem_zmod3_list a0, a1, mem_zmod3_list a1, a2, mem_zmod3_list a2,
    a3, mem_zmod3_list a3, rfl⟩

private lemma gf81_forall {P : GF81 → Prop} [DecidablePred P]
    (h : gf81List.all (fun y ↦ decide (P y)) = true) (y : GF81) : P y :=
  of_decide_eq_true (List.all_eq_true.mp h y (mem_gf81List y))

private lemma gf81Mul_inv_cancel (x : GF81) (hx : x ≠ gf81Zero) :
    gf81Mul x (gf81Inv x) = gf81One := by
  have h : ∀ y : GF81, y = gf81Zero ∨ gf81Mul y (gf81Inv y) = gf81One :=
    gf81_forall (by decide)
  exact (h x).resolve_left hx

private instance instCommRingGF81 : CommRing GF81 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; rcases c with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_add_def, gf81Add] <;> ring
  zero_add a := by
    rcases a with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_add_def, gf81_zero_def, gf81Add, gf81Zero] <;> ring
  add_zero a := by
    rcases a with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_add_def, gf81_zero_def, gf81Add, gf81Zero] <;> ring
  add_comm a b := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_add_def, gf81Add] <;> ring
  neg_add_cancel a := by
    rcases a with ⟨_, _, _, _⟩
    apply gf81_ext <;>
      simp only [gf81_add_def, gf81_neg_def, gf81_zero_def, gf81Add, gf81Neg, gf81Zero] <;> ring
  sub_eq_add_neg a b := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
    apply gf81_ext <;>
      simp only [gf81_sub_def, gf81_add_def, gf81_neg_def, gf81Sub, gf81Add, gf81Neg] <;> ring
  mul_assoc a b c := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; rcases c with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81Mul] <;> ring
  one_mul a := by
    rcases a with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81_one_def, gf81Mul, gf81One] <;> ring
  mul_one a := by
    rcases a with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81_one_def, gf81Mul, gf81One] <;> ring
  mul_comm a b := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81Mul] <;> ring
  left_distrib a b c := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; rcases c with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81_add_def, gf81Mul, gf81Add] <;> ring
  right_distrib a b c := by
    rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; rcases c with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81_add_def, gf81Mul, gf81Add] <;> ring
  zero_mul a := by
    rcases a with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81_zero_def, gf81Mul, gf81Zero] <;> ring
  mul_zero a := by
    rcases a with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81_zero_def, gf81Mul, gf81Zero] <;> ring

private instance instFieldGF81 : Field GF81 where
  inv := gf81Inv
  inv_zero := by change gf81Inv gf81Zero = gf81Zero; simp [gf81Inv]
  mul_inv_cancel a ha := gf81Mul_inv_cancel a ha
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

private instance instSMulZMod3GF81 : SMul (ZMod 3) GF81 where
  smul c x := ⟨c * x.a0, c * x.a1, c * x.a2, c * x.a3⟩

private instance instAlgebraZMod3GF81 : Algebra (ZMod 3) GF81 where
  algebraMap :=
    { toFun := fun c ↦ ⟨c, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b ↦ by
        apply gf81_ext <;> simp only [gf81_mul_def, gf81Mul] <;> ring
      map_zero' := rfl
      map_add' := fun a b ↦ by
        apply gf81_ext <;> simp only [gf81_add_def, gf81Add] <;> ring }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by
    change c • x = (⟨c, 0, 0, 0⟩ : GF81) * x
    rcases x with ⟨_, _, _, _⟩
    apply gf81_ext <;> simp only [gf81_mul_def, gf81Mul] <;>
      dsimp only [HSMul.hSMul, SMul.smul] <;> ring

private lemma gf81_finrank : Module.finrank (ZMod 3) GF81 = 4 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := FiniteField.pow_finrank_eq_card 3 GF81
  rw [gf81_card] at h
  exact Nat.pow_right_injective (by decide : 1 < 3) h

/-- Explicit Frobenius endomorphism $x \mapsto x^3$ on `GF81`. -/
private def gf81Frob (x : GF81) : GF81 :=
  ⟨x.a0, x.a3, x.a2 + x.a3, x.a1 - x.a2 + x.a3⟩

private lemma gf81_pow_three (x : GF81) : x ^ 3 = gf81Frob x := by
  have h : ∀ y : GF81, y * y * y = gf81Frob y := gf81_forall (by decide)
  simpa [pow_succ, pow_zero, one_mul] using h x

private lemma gf81_frob_mul (x y : GF81) : gf81Frob (x * y) = gf81Frob x * gf81Frob y := by
  rw [← gf81_pow_three, ← gf81_pow_three, ← gf81_pow_three, mul_pow]

private lemma gf81_frob_iter4 (x : GF81) : gf81Frob (gf81Frob (gf81Frob (gf81Frob x))) = x :=
  (gf81_forall (P := fun y ↦ gf81Frob (gf81Frob (gf81Frob (gf81Frob y))) = y) (by decide)) x

private lemma gf81_trace_eq (x : GF81) : Algebra.trace (ZMod 3) GF81 x = x.a0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply (algebraMap (ZMod 3) GF81).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, gf81_finrank]
  have hcard3 : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [pow_zero, pow_one]
  have h9 : x ^ (3 ^ 2) = gf81Frob (gf81Frob x) := by
    rw [show (3 : ℕ) ^ 2 = 3 * 3 by decide, pow_mul, gf81_pow_three, gf81_pow_three]
  have h27 : x ^ (3 ^ 3) = gf81Frob (gf81Frob (gf81Frob x)) := by
    rw [show (3 : ℕ) ^ 3 = 3 * 3 * 3 by decide, pow_mul, pow_mul, gf81_pow_three, gf81_pow_three,
      gf81_pow_three]
  rw [gf81_pow_three, h9, h27]
  have hsum : ∀ y : GF81,
      y + gf81Frob y + gf81Frob (gf81Frob y) + gf81Frob (gf81Frob (gf81Frob y)) =
        algebraMap (ZMod 3) GF81 y.a0 := gf81_forall (by decide)
  exact hsum x

/-- Fast 14th power on `GF81` (5 multiplications). -/
private def gf81Pow14 (x : GF81) : GF81 :=
  let x2 := gf81Mul x x
  let x4 := gf81Mul x2 x2
  let x6 := gf81Mul x4 x2
  let x12 := gf81Mul x6 x6
  gf81Mul x12 x2

private lemma gf81Pow14_eq (x : GF81) : gf81Pow14 x = x ^ 14 := by
  change gf81Mul (gf81Mul (gf81Mul (gf81Mul (gf81Mul x x) (gf81Mul x x)) (gf81Mul x x))
    (gf81Mul (gf81Mul (gf81Mul x x) (gf81Mul x x)) (gf81Mul x x))) (gf81Mul x x) = x ^ 14
  change ((x * x) * (x * x) * (x * x)) * ((x * x) * (x * x) * (x * x)) * (x * x) = x ^ 14
  ring

/-- Concrete Coulter–Matthews bent function
$f_0(x) = \mathrm{Tr}_1^4(x^{14}) = \mathrm{Tr}_1^4(x^{122})$. -/
private def f0 (x : GF81) : ZMod 3 := (gf81Pow14 x).a0

private lemma trace_pow122_eq_f0 (x : GF81) :
    Algebra.trace (ZMod 3) GF81 (x ^ ((3 ^ 5 + 1) / 2)) = f0 x := by
  have h81 : x ^ 81 = x := by
    simpa [gf81_card] using FiniteField.pow_card x
  have h122 : x ^ ((3 ^ 5 + 1) / 2) = gf81Frob (gf81Pow14 x) := by
    rw [show (3 ^ 5 + 1) / 2 = 81 + 41 by decide, pow_add, h81,
      show x * x ^ 41 = x ^ 42 by ring,
      show (42 : ℕ) = 14 * 3 by decide, pow_mul, ← gf81Pow14_eq, gf81_pow_three]
  rw [h122, gf81_trace_eq]
  rfl

private lemma f0_neg (x : GF81) : f0 (-x) = f0 x :=
  (gf81_forall (P := fun y ↦ f0 (-y) = f0 y) (by decide)) x

private lemma f0_frob (x : GF81) : f0 (gf81Frob x) = f0 x :=
  (gf81_forall (P := fun y ↦ f0 (gf81Frob y) = f0 y) (by decide)) x

/-- Lexicographic key in `{0, ..., 80}` used to pick canonical orbit representatives. -/
private def orbitKey (x : GF81) : ℕ :=
  x.a0.val * 27 + x.a1.val * 9 + x.a2.val * 3 + x.a3.val

private def minKey (x y : GF81) : GF81 :=
  if orbitKey x ≤ orbitKey y then x else y

/-- Canonical representative of `x` under the 8-element symmetry group `⟨-1, frob⟩`. -/
private def orbitRep (x : GF81) : GF81 :=
  let f1 := gf81Frob x
  let f2 := gf81Frob f1
  let f3 := gf81Frob f2
  minKey (minKey (minKey x (gf81Neg x)) (minKey f1 (gf81Neg f1)))
    (minKey (minKey f2 (gf81Neg f2)) (minKey f3 (gf81Neg f3)))

/-- Explicit dual values on the 14 canonical orbit representatives of `GF81`. -/
private def fStarRep (r : GF81) : ZMod 3 :=
  match r.a0.val, r.a1.val, r.a2.val, r.a3.val with
  | 0, 0, 1, 0 => 2
  | 0, 1, 0, 1 => 2
  | 1, 0, 0, 0 => 2
  | 1, 0, 0, 1 => 2
  | 1, 0, 1, 0 => 2
  | 0, 0, 1, 1 => 1
  | 0, 1, 2, 2 => 1
  | 1, 0, 0, 2 => 1
  | 1, 0, 1, 1 => 1
  | 1, 0, 2, 0 => 1
  | _, _, _, _ => 0

/-- Concrete dual function $f^*_0 : \mathbb{F}_{81} \to \mathbb{F}_3$. -/
private def fStar0 (lam : GF81) : ZMod 3 := fStarRep (orbitRep lam)

private lemma fStar0_neg (lam : GF81) : fStar0 (-lam) = fStar0 lam :=
  (gf81_forall (P := fun y ↦ fStar0 (-y) = fStar0 y) (by decide)) lam

private lemma fStar0_frob (lam : GF81) : fStar0 (gf81Frob lam) = fStar0 lam :=
  (gf81_forall (P := fun y ↦ fStar0 (gf81Frob y) = fStar0 y) (by decide)) lam

/-- The 14 canonical orbit representatives of `GF81` under `⟨-1, frob⟩`. -/
private def orbitReps : List GF81 :=
  [⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 1, 0, 1⟩, ⟨0, 1, 2, 2⟩,
   ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, 1⟩, ⟨1, 0, 0, 2⟩, ⟨1, 0, 1, 0⟩, ⟨1, 0, 1, 1⟩, ⟨1, 0, 2, 0⟩,
   ⟨1, 1, 0, 1⟩, ⟨1, 1, 2, 2⟩]

private lemma orbitRep_mem (lam : GF81) : orbitRep lam ∈ orbitReps :=
  (gf81_forall (P := fun y ↦ orbitRep y ∈ orbitReps) (by decide)) lam

private lemma exists_orbit_eq (lam : GF81) :
    let r := orbitRep lam
    lam = r ∨ lam = -r ∨ lam = gf81Frob r ∨ lam = -gf81Frob r ∨
      lam = gf81Frob (gf81Frob r) ∨ lam = -gf81Frob (gf81Frob r) ∨
      lam = gf81Frob (gf81Frob (gf81Frob r)) ∨ lam = -gf81Frob (gf81Frob (gf81Frob r)) :=
  (gf81_forall (P := fun y ↦
    let r := orbitRep y
    y = r ∨ y = -r ∨ y = gf81Frob r ∨ y = -gf81Frob r ∨
      y = gf81Frob (gf81Frob r) ∨ y = -gf81Frob (gf81Frob r) ∨
      y = gf81Frob (gf81Frob (gf81Frob r)) ∨ y = -gf81Frob (gf81Frob (gf81Frob r))) (by decide)) lam

/-- Explicit lookup table of `f0 x` indexed by `orbitKey x ∈ Fin 81`. -/
private def f0Table : Vector (ZMod 3) 81 :=
  #v[0, 0, 0, 1, 2, 1, 1, 1, 2, 0, 1, 1, 1, 0, 1, 2, 0, 2, 0, 1, 1, 2, 2, 0, 1, 1, 0,
     1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 0, 1, 2, 2, 0, 2, 2, 0, 1, 2, 0, 2, 0, 1, 1, 0, 1,
     1, 1, 2, 1, 2, 1, 2, 2, 2, 1, 0, 2, 1, 1, 0, 2, 1, 0, 2, 1, 0, 2, 0, 2, 2, 0, 2]

private lemma f0_eq_table (x : GF81) : f0 x = f0Table[orbitKey x]! :=
  (gf81_forall (P := fun y ↦ f0 y = f0Table[orbitKey y]!) (by decide)) x

/-- Fast dot-product formula for the trace `(r * x).a0` in `GF81`. -/
private def gf81TrMul (r x : GF81) : ZMod 3 :=
  r.a0 * x.a0 + r.a1 * x.a3 + r.a2 * x.a2 + r.a3 * x.a1

private lemma gf81TrMul_eq (r x : GF81) : gf81TrMul r x = (r * x).a0 := by
  change r.a0 * x.a0 + r.a1 * x.a3 + r.a2 * x.a2 + r.a3 * x.a1 =
    r.a0 * x.a0 + (r.a1 * x.a3 + r.a2 * x.a2 + r.a3 * x.a1)
  ring

/-- Single-pass fiber counter for `f0 x - (r * x).a0 ∈ ZMod 3` over a list of `(x, f0 x)` pairs. -/
private def countTriplePairs (r : GF81) : List (GF81 × ZMod 3) → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | (x, fx) :: xs =>
    let t := countTriplePairs r xs
    match (fx - gf81TrMul r x).val with
    | 0 => (t.1 + 1, t.2.1, t.2.2)
    | 1 => (t.1, t.2.1 + 1, t.2.2)
    | _ => (t.1, t.2.1, t.2.2 + 1)

private def expectedTriple (v : ZMod 3) : ℕ × ℕ × ℕ :=
  match v.val with
  | 0 => (21, 30, 30)
  | 1 => (30, 21, 30)
  | _ => (30, 30, 21)

private lemma countTriplePairs_eq (r : GF81) (l : List GF81) :
    countTriplePairs r (l.map fun x ↦ (x, f0Table[orbitKey x]!)) =
      (l.countP (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x = 0)),
       l.countP (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x = 1)),
       l.countP (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x = 2))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, countTriplePairs, ih, List.countP_cons]
    generalize f0Table[orbitKey x]! - gf81TrMul r x = d
    fin_cases d <;> rfl

private lemma countTriple_orbitReps :
    let pairs := gf81List.map fun x ↦ (x, f0Table[orbitKey x]!)
    orbitReps.all (fun r ↦ decide (countTriplePairs r pairs = expectedTriple (fStarRep r))) =
      true := by
  decide

private lemma card_filter_gf81_rep {r : GF81} (hr : r ∈ orbitReps) (c : ZMod 3) :
    #{x : GF81 | f0 x - (r * x).a0 = c} = if c = fStar0 r then 21 else 30 := by
  have hall := List.all_eq_true.mp countTriple_orbitReps r hr
  have ht : countTriplePairs r (gf81List.map fun x ↦ (x, f0Table[orbitKey x]!)) =
      expectedTriple (fStarRep r) := of_decide_eq_true hall
  rw [countTriplePairs_eq] at ht
  have hrep : orbitRep r = r := by
    have h : ∀ y ∈ orbitReps, orbitRep y = y := by decide
    exact h r hr
  have hfstar : fStar0 r = fStarRep r := by rw [fStar0, hrep]
  have hcard_countP : ∀ a : ZMod 3,
      #{x : GF81 | f0 x - (r * x).a0 = a} =
        gf81List.countP (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x = a)) := fun a ↦ by
    have hlist : (gf81List.filter (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x =
      a))).toFinset =
        Finset.univ.filter (fun x : GF81 ↦ f0 x - (r * x).a0 = a) := by
      ext x
      simp [mem_gf81List x, f0_eq_table x, gf81TrMul_eq]
    rw [← hlist, List.toFinset_card_of_nodup (gf81List_nodup.filter _),
      List.countP_eq_length_filter]
  rw [hcard_countP c, hfstar]
  have h0 : gf81List.countP (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x = 0)) =
      (expectedTriple (fStarRep r)).1 := congrArg Prod.fst ht
  have h1 : gf81List.countP (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x = 1)) =
      (expectedTriple (fStarRep r)).2.1 := congrArg (fun p ↦ p.2.1) ht
  have h2 : gf81List.countP (fun x ↦ decide (f0Table[orbitKey x]! - gf81TrMul r x = 2)) =
      (expectedTriple (fStarRep r)).2.2 := congrArg (fun p ↦ p.2.2) ht
  generalize fStarRep r = v at h0 h1 h2 ⊢
  fin_cases c <;> fin_cases v
  · exact h0
  · exact h0
  · exact h0
  · exact h1
  · exact h1
  · exact h1
  · exact h2
  · exact h2
  · exact h2

private lemma sum_zmod3_stdAddChar : ∑ c : ZMod 3, ZMod.stdAddChar c = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [AddChar.mulShift_apply] using
    AddChar.sum_mulShift (1 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)

private lemma sqrtPStar_three_pow_four : sqrtPStar 3 ^ 4 = (9 : ℂ) := by
  rw [sqrtPStar_even_pow (by decide : Even 4), show 4 / 2 = 2 by decide, pStar_def]
  norm_num

private lemma walshTransform_f0_rep {r : GF81} (hr : r ∈ orbitReps) :
    walshTransform 3 f0 r =
      ((-1 : ℤ) : ℂ) * sqrtPStar 3 ^ Module.finrank (ZMod 3) GF81 *
        ZMod.stdAddChar (fStar0 r) := by
  rw [walshTransform_def, gf81_finrank, sqrtPStar_three_pow_four]
  simp_rw [gf81_trace_eq]
  have hpart :
      ∑ x : GF81, ZMod.stdAddChar (f0 x - (r * x).a0) =
        ∑ c : ZMod 3, (#{x : GF81 | f0 x - (r * x).a0 = c} : ℂ) * ZMod.stdAddChar c := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : GF81 ↦ f0 x - (r * x).a0) (fun _ _ ↦ Finset.mem_univ _)
      (fun x : GF81 ↦ ZMod.stdAddChar (f0 x - (r * x).a0))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h1 :
        (∑ x ∈ Finset.univ.filter (fun x : GF81 ↦ f0 x - (r * x).a0 = c),
          ZMod.stdAddChar (f0 x - (r * x).a0)) =
        ∑ _ ∈ Finset.univ.filter (fun x : GF81 ↦ f0 x - (r * x).a0 = c),
          ZMod.stdAddChar c :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hpart]
  have hrew : ∀ c : ZMod 3,
      (#{x : GF81 | f0 x - (r * x).a0 = c} : ℂ) * ZMod.stdAddChar c =
        (30 : ℂ) * ZMod.stdAddChar c +
          if c = fStar0 r then (-9 : ℂ) * ZMod.stdAddChar c else 0 := fun c ↦ by
    rw [card_filter_gf81_rep hr c]
    split_ifs <;> push_cast <;> ring
  simp_rw [hrew]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_zmod3_stdAddChar, mul_zero, zero_add,
    Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h)]
  push_cast
  ring

private lemma walshTransform_f0_neg (lam : GF81) :
    walshTransform 3 f0 (-lam) = walshTransform 3 f0 lam := by
  rw [walshTransform_def, walshTransform_def]
  refine Fintype.sum_equiv (Equiv.neg GF81) _ _ fun x ↦ ?_
  simp only [Equiv.neg_apply, f0_neg, neg_mul, mul_neg]

private lemma walshTransform_f0_frob (lam : GF81) :
    walshTransform 3 f0 (gf81Frob lam) = walshTransform 3 f0 lam := by
  rw [walshTransform_def, walshTransform_def]
  let eF : GF81 ≃ GF81 :=
    { toFun := gf81Frob
      invFun := fun x ↦ gf81Frob (gf81Frob (gf81Frob x))
      left_inv := gf81_frob_iter4
      right_inv := fun x ↦ by simpa using gf81_frob_iter4 x }
  refine (Fintype.sum_equiv eF _ _ fun x ↦ ?_).symm
  simp only [eF, Equiv.coe_fn_mk, f0_frob, ← gf81_frob_mul, gf81_trace_eq]
  rfl

private lemma walshTransform_f0 (lam : GF81) :
    walshTransform 3 f0 lam =
      ((-1 : ℤ) : ℂ) * sqrtPStar 3 ^ Module.finrank (ZMod 3) GF81 *
        ZMod.stdAddChar (fStar0 lam) := by
  have hr := orbitRep_mem lam
  have hbase := walshTransform_f0_rep hr
  rcases exists_orbit_eq lam with h | h | h | h | h | h | h | h
  · rwa [h]
  · rw [h, walshTransform_f0_neg, fStar0_neg]; exact hbase
  · rw [h, walshTransform_f0_frob, fStar0_frob]; exact hbase
  · rw [h, walshTransform_f0_neg, walshTransform_f0_frob, fStar0_neg, fStar0_frob]; exact hbase
  · rw [h, walshTransform_f0_frob, walshTransform_f0_frob, fStar0_frob, fStar0_frob]; exact hbase
  · rw [h, walshTransform_f0_neg, walshTransform_f0_frob, walshTransform_f0_frob, fStar0_neg,
      fStar0_frob, fStar0_frob]; exact hbase
  · rw [h, walshTransform_f0_frob, walshTransform_f0_frob, walshTransform_f0_frob, fStar0_frob,
      fStar0_frob, fStar0_frob]; exact hbase
  · rw [h, walshTransform_f0_neg, walshTransform_f0_frob, walshTransform_f0_frob,
      walshTransform_f0_frob, fStar0_neg, fStar0_frob, fStar0_frob, fStar0_frob]; exact hbase

private lemma zmod3_ne_zero_cases (c : ZMod 3) (hc : c ≠ 0) : c = 1 ∨ c = -1 := by
  fin_cases c
  · exact absurd rfl hc
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isQuadraticDual_fStar0 : IsQuadraticDual 3 fStar0 := by
  rw [isQuadraticDual_def]
  intro c hc x
  rcases zmod3_ne_zero_cases c hc with rfl | rfl
  · simp
  · rw [neg_one_smul, fStar0_neg]; simp

end GF81Model

/-! ### 2. Coulter–Matthews Weakly Regular Bent Function over Any `F_{3^4}` -/

section CoulterMatthews

/-- Over any finite field $\mathbb{F}_{3^4}$, the Coulter–Matthews function
$f(x) = \mathrm{Tr}_1^4(x^{(3^5 + 1)/2})$ is a weakly regular bent function in $\mathcal{RF}$
with sign $\varepsilon_f = -1$ and quadratic dual $f^*$ (`main.tex:1423–1425`). -/
theorem isRF_coulterMatthews_three_four {Fq : Type*} [Field Fq] [Fintype Fq]
    [Algebra (ZMod 3) Fq] (hcard : Fintype.card Fq = 3 ^ 4) :
    ∃ fStar : Fq → ZMod 3,
      IsRF 3 (fun x : Fq ↦ Algebra.trace (ZMod 3) Fq (x ^ ((3 ^ 5 + 1) / 2))) fStar (-1) ∧
      IsQuadraticDual 3 fStar := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e : GF81 ≃ₐ[ZMod 3] Fq := FiniteField.algEquivOfCardEq 3 (gf81_card.trans hcard.symm)
  have htr : ∀ x : GF81, Algebra.trace (ZMod 3) Fq (e x) = Algebra.trace (ZMod 3) GF81 x := by
    intro x
    apply (algebraMap (ZMod 3) Fq).injective
    rw [FiniteField.algebraMap_trace_eq_sum_pow, ← e.commutes,
      FiniteField.algebraMap_trace_eq_sum_pow, e.toLinearEquiv.finrank_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_pow e x _).symm
  have hf_comp : ∀ x : GF81,
      Algebra.trace (ZMod 3) Fq ((e x) ^ ((3 ^ 5 + 1) / 2)) = f0 x := fun x ↦ by
    rw [← map_pow, htr, trace_pow122_eq_f0]
  refine ⟨fun lam ↦ fStar0 (e.symm lam), ?_, ?_⟩
  · rw [isRF_def, isWeaklyRegularBent_def]
    refine ⟨⟨Or.inr rfl, fun lam ↦ ?_⟩, ?_, 2, by decide, even_two, by decide, fun c hc y ↦ ?_⟩
    · rw [walshTransform_def]
      have hsum :
          ∑ y : Fq, ZMod.stdAddChar
              (Algebra.trace (ZMod 3) Fq (y ^ ((3 ^ 5 + 1) / 2)) -
                Algebra.trace (ZMod 3) Fq (lam * y)) =
            walshTransform 3 f0 (e.symm lam) := by
        rw [walshTransform_def]
        refine (Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_).symm
        change ZMod.stdAddChar (f0 x - Algebra.trace (ZMod 3) GF81 (e.symm lam * x)) =
          ZMod.stdAddChar (Algebra.trace (ZMod 3) Fq ((e x) ^ ((3 ^ 5 + 1) / 2)) -
            Algebra.trace (ZMod 3) Fq (lam * e x))
        rw [hf_comp x, ← htr (e.symm lam * x), map_mul, e.apply_symm_apply]
      rw [hsum, walshTransform_f0, e.toLinearEquiv.finrank_eq]
    · have : ((0 : Fq) ^ ((3 ^ 5 + 1) / 2)) = 0 := zero_pow (by decide)
      rw [this, map_zero]
    · rcases zmod3_ne_zero_cases c hc with rfl | rfl
      · simp
      · have hev : Even ((3 ^ 5 + 1) / 2) := by decide
        rw [neg_one_smul, hev.neg_pow]
        simp
  · rw [isQuadraticDual_def]
    intro c hc y
    have hq := (isQuadraticDual_def 3 fStar0).mp isQuadraticDual_fStar0 c hc (e.symm y)
    simpa [map_smul] using hq

end CoulterMatthews

/-! ### 3. Minimum Distance Assembly and Example 9 Code Parameters -/

section Example9Code

private lemma hammingMinDist_of_weightDistribution_fin {ι R : Type*} [Fintype ι] [AddGroup R]
    [Finite R] [DecidableEq R] (E : AddSubgroup (ι → R)) {n : ℕ} (hn : 0 < n)
    (wFun fFun : Fin n → ℕ)
    (hw : ∀ w : ℕ, (E : Set (ι → R)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0)
    (hw_pos : 0 < wFun ⟨0, hn⟩) (hf_pos : 0 < fFun ⟨0, hn⟩)
    (hmono : ∀ i : Fin n, wFun ⟨0, hn⟩ ≤ wFun i) :
    (E : Set (ι → R)).hammingMinDist = wFun ⟨0, hn⟩ := by
  rw [Set.hammingMinDist_eq_sInf_weightDistribution (Set.toFinite _)]
  have hmem : wFun ⟨0, hn⟩ ∈ {w | 0 < w ∧ (E : Set (ι → R)).weightDistribution w ≠ 0} := by
    refine ⟨hw_pos, ?_⟩
    rw [hw (wFun ⟨0, hn⟩)]
    have hle : fFun ⟨0, hn⟩ ≤ ∑ i : Fin n, if wFun ⟨0, hn⟩ = wFun i then fFun i else 0 :=
      (Finset.single_le_sum (fun i _ ↦ by split_ifs <;> omega)
        (Finset.mem_univ ⟨0, hn⟩)).trans' (by simp)
    omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun w ⟨hw0, hwne⟩ ↦ ?_)
  rw [hw w, ite_eq_right_iff.mpr (fun h ↦ absurd h hw0.ne'), zero_add] at hwne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwne
  have heq : w = wFun i := by by_contra h'; simp [h'] at hi
  exact heq ▸ hmono i

private lemma weightDistribution_of_weightPolynomial_fin {ι R : Type*} [Fintype ι] [Zero R]
    [DecidableEq R] (C : Set (ι → R)) {n : ℕ} (wFun fFun : Fin n → ℕ)
    (hpoly : C.weightPolynomial = 1 + ∑ i : Fin n, fFun i • Polynomial.X ^ wFun i) (w : ℕ) :
    C.weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0 := by
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff w) hpoly
  rw [Set.coeff_weightPolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_one] at hcoeff
  simp_rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  exact_mod_cast (by
    simpa [mul_ite, mul_one, mul_zero, ← ite_and, eq_comm] using hcoeff :
    ((C.weightDistribution w : ℕ) : ℤ) =
      (((if w = 0 then 1 else 0) + ∑ i : Fin n, (if w = wFun i then fFun i else 0) : ℕ) : ℤ))

private lemma code_summary_of_weightPolynomial_fin {ι R : Type*} [Fintype ι] [Field R]
    [Finite R] [DecidableEq R] (C : TauCeti.LinearCode R ι) {n : ℕ} (hn : 0 < n)
    (wFun fFun : Fin n → ℕ)
    (hpoly : (C : Set (ι → R)).weightPolynomial =
      1 + ∑ i : Fin n, fFun i • Polynomial.X ^ wFun i)
    (hw_pos : ∀ i : Fin n, 0 < wFun i) (hw_le : ∀ i : Fin n, wFun i ≤ Fintype.card ι)
    (hf_pos : ∀ i : Fin n, 0 < fFun i) (hmono : ∀ i : Fin n, wFun ⟨0, hn⟩ ≤ wFun i)
    (hinj : Function.Injective wFun) :
    (C : Set (ι → R)).hammingMinDist = wFun ⟨0, hn⟩ ∧
      (C : Set (ι → R)).weightEnumerator = MvPolynomial.X 0 ^ Fintype.card ι +
        ∑ i : Fin n, fFun i •
          (MvPolynomial.X 0 ^ (Fintype.card ι - wFun i) * MvPolynomial.X 1 ^ wFun i) ∧
      #{w ∈ Finset.Icc 1 (Fintype.card ι) | (C : Set (ι → R)).weightDistribution w ≠ 0} = n := by
  have hw := weightDistribution_of_weightPolynomial_fin (C : Set (ι → R)) wFun fFun hpoly
  refine ⟨hammingMinDist_of_weightDistribution_fin C.toAddSubgroup hn wFun fFun hw
      (hw_pos ⟨0, hn⟩) (hf_pos ⟨0, hn⟩) hmono,
    weightEnumerator_of_weightPolynomial (C : Set (ι → R)) Finset.univ wFun fFun hpoly, ?_⟩
  exact (card_nonzero_weights_of_distinct (C : Set (ι → R)) (Fintype.card ι) Finset.univ
    wFun fFun hw (fun i _ ↦ hw_pos i) (fun i _ ↦ hw_le i) (fun i _ ↦ hf_pos i)
    (fun _ _ _ _ h ↦ hinj h)).trans (by simp)

private lemma sum_fin_five {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma orderOf_three_zmod_ten : orderOf (3 : ZMod (2 * 5 ^ 1)) = eTot 5 1 := by
  have he : eTot 5 1 = 4 := by rw [eTot_def]; decide
  rw [he, orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨by decide, fun m hm1 hm0 ↦ ?_⟩
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;> decide

/-- Example 9 (`main.tex:1423–1425`): for $p = 3$, $\ell = 5$, $k = 1$, $i = 5$, and the
Coulter–Matthews bent function $f(x) = \mathrm{Tr}_1^4(x^{(3^5 + 1)/2})$ over $\mathbb{F}_{3^4}$,
$\mathcal{C}_{D'}$ is a 5-weight ternary $[2420, 8, 1458]$ linear code with weight enumerator
$1 + 20 z^{1458} + 2400 z^{1584} + 1680 z^{1620} + 2400 z^{1638} + 60 z^{1692}$. -/
theorem example9_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 3) Fq] (hcard : Fintype.card Fq = 3 ^ 4) :
    let f : Fq → ZMod 3 := fun x ↦ Algebra.trace (ZMod 3) Fq (x ^ ((3 ^ 5 + 1) / 2))
    (definingSetD2 3 5 1 (Fq := Fq) f).card = 2420 ∧
      Module.finrank (ZMod 3) (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f)) = 8 ∧
      (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).hammingMinDist = 1458 ∧
      (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).weightPolynomial =
        1 + 20 • Polynomial.X ^ 1458 + 2400 • Polynomial.X ^ 1584 +
          1680 • Polynomial.X ^ 1620 + 2400 • Polynomial.X ^ 1638 +
          60 • Polynomial.X ^ 1692 ∧
      (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).weightEnumerator =
        MvPolynomial.X 0 ^ 2420 +
          20 • (MvPolynomial.X 0 ^ 962 * MvPolynomial.X 1 ^ 1458) +
          2400 • (MvPolynomial.X 0 ^ 836 * MvPolynomial.X 1 ^ 1584) +
          1680 • (MvPolynomial.X 0 ^ 800 * MvPolynomial.X 1 ^ 1620) +
          2400 • (MvPolynomial.X 0 ^ 782 * MvPolynomial.X 1 ^ 1638) +
          60 • (MvPolynomial.X 0 ^ 728 * MvPolynomial.X 1 ^ 1692) ∧
      #{w ∈ Finset.Icc 1 2420 |
          (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
            Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).weightDistribution w ≠ 0} = 5 := by
  intro f
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hchar3 : CharP Fq 3 := (Algebra.charP_iff (ZMod 3) Fq 3).mp inferInstance
  have hℓ : Nat.Prime 5 := by decide
  have he4 : eTot 5 1 = 4 := by rw [eTot_def]; decide
  have hcard' : Fintype.card Fq = 3 ^ eTot 5 1 := hcard.trans (by rw [he4])
  obtain ⟨fStar, hf, hfq⟩ := isRF_coulterMatthews_three_four hcard
  have hlen : (definingSetD2 3 5 1 (Fq := Fq) f).card = 2420 := by
    have hZ := card_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_three_zmod_ten hcard' hf
    rw [spsDivP_def, expN_def, eHalf_def, eTot_def] at hZ
    exact Nat.cast_injective (R := ℤ) (hZ.trans (by decide))
  have hdim : Module.finrank (ZMod 3) (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f)) = 8 := by
    rw [finrank_tracePairCode_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_three_zmod_ten hcard' hf hfq, he4]
  have hpoly_raw := weightPolynomial_definingSetD2_case4 (by decide) hℓ (by decide) (by decide)
    one_pos orderOf_three_zmod_ten hcard' hf hfq (by decide) (by decide)
  have hwf : ∀ i : Fin 6, (case4Weight 3 5 1 (-1) i, case4Freq 3 5 1 (-1) i) =
      (![(1458, 20), (1620, 1680), (1674, 0), (1692, 60), (1638, 2400), (1584, 2400)] i) := by
    intro i
    simp only [case4Weight_apply, case4Freq_apply, case4WeightInt_apply, case4FreqInt_apply,
      case4FStarZeroWeight_def, case4DeltaZeroWeight_def, case4NonzeroWeight_def,
      baseWeightD2_def, case3M1_def, case3M2_def, spsDivP_def, sParam_def, expN_def, eHalf_def,
      eTot_def]
    fin_cases i <;> decide
  have hw_i (i : Fin 6) : case4Weight 3 5 1 (-1) i =
      (![(1458, 20), (1620, 1680), (1674, 0), (1692, 60), (1638, 2400), (1584, 2400)] i).1 :=
    congrArg Prod.fst (hwf i)
  have hf_i (i : Fin 6) : case4Freq 3 5 1 (-1) i =
      (![(1458, 20), (1620, 1680), (1674, 0), (1692, 60), (1638, 2400), (1584, 2400)] i).2 :=
    congrArg Prod.snd (hwf i)
  have hpoly : (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
      Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).weightPolynomial =
      1 + 20 • Polynomial.X ^ 1458 + 2400 • Polynomial.X ^ 1584 +
        1680 • Polynomial.X ^ 1620 + 2400 • Polynomial.X ^ 1638 +
        60 • Polynomial.X ^ 1692 := by
    rw [hpoly_raw]
    simp_rw [hw_i, hf_i]
    simp only [Fin.sum_univ_succ, Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  let wts : Fin 5 → ℕ := ![1458, 1584, 1620, 1638, 1692]
  let frs : Fin 5 → ℕ := ![20, 2400, 1680, 2400, 60]
  have hpoly_fin : (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f) :
      Set (↥(definingSetD2 3 5 1 (Fq := Fq) f) → ZMod 3)).weightPolynomial =
      1 + ∑ i : Fin 5, frs i • Polynomial.X ^ wts i := by
    rw [hpoly, sum_fin_five]; simp [wts, frs, add_assoc]
  have hfc : Fintype.card ↥(definingSetD2 3 5 1 (Fq := Fq) f) = 2420 := by
    rw [Fintype.card_coe, hlen]
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_weightPolynomial_fin
    (tracePairCode 3 (definingSetD2 3 5 1 (Fq := Fq) f)) (by omega : 0 < 5)
    wts frs hpoly_fin (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by rw [hfc]; fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> simp [wts])
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp [wts] at h ⊢)
  rw [hfc] at henum hcnt
  rw [sum_fin_five] at henum
  exact ⟨hlen, hdim, hd, hpoly, by simpa [wts, frs, add_assoc] using henum, hcnt⟩

end Example9Code

end Papers.arxiv_2510_25578
