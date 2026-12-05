module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, Shahriyar Roshan-Zamir, "On
   the algebraic properties of the Böröczky configuration", arXiv:2510.17029,
   https://arxiv.org/abs/2510.17029. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2510.17029/README.md.
-/

public import Papers.arxiv_2510_17029.ElliptifiedIncidence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic and Mod-31 Invertibility Certificates for the Elliptified Böröczky Ideal

This module provides the exact `E6Int` polynomial-evaluation helpers, exact vanishing and
$S_3$-action certificates, and pure natural-number modulo-$31$ matrix-inverse certificates used
by `ElliptifiedContainment` to determine the graded pieces of the defining ideal $I_{E6}$ in
degrees $\le 10$ and prove $I_{E6}^{(3)} \not\subseteq I_{E6}^2$.

All results are proved under standard Lean axioms.

## Main declarations

* `evalMonE6`, `evalSymE6`, `evalAltE6`, `evalWpE6`, `evalG0E6`, `evalGE6`, `evalLineProdE6`,
  `evalA5E6`, `eval18Mon2`.
* `evalG0E6_tripleRaw_eq_zero`.
* `lineRenameCyc`, `lineRenameCyc_bijective`, `lineRenameCyc_spec`, `lineRenameSwp`,
  `lineRenameSwp_bijective`, `lineRenameSwpScalar`, `lineRenameSwp_spec`,
  `prod_lineRenameSwpScalar`.
* `exists_deg7Sym_det_ne_zero`, `exists_deg7Alt_det_ne_zero`, `exists_deg7Wp_det_ne_zero`,
  `exists_deg8Sym_det_ne_zero`, `exists_deg8Alt_det_ne_zero`, `exists_deg8Wp_det_ne_zero`,
  `exists_deg9Sym_det_ne_zero`, `exists_deg9Alt_det_ne_zero`, `exists_deg9Wp_det_ne_zero`,
  `exists_deg10Sym_det_ne_zero`, `exists_deg10Alt_det_ne_zero`, `exists_deg10Wp_det_ne_zero`,
  `exists_eval18_det_ne_zero`, `exists_alt5_det_ne_zero`.

## Source correspondence

Supports the ideal-membership and containment-failure computations in Section 5
(`main.tex:762–766`) and Appendix A (`main.tex:834–841`) of
`main.tex` (`arXiv:2510.17029`).
-/

public section

namespace Papers.arxiv_2510_17029

/-! ### 1. Exact `E6Int` evaluation functions -/

/-- Monomial evaluation $v_0^a v_1^b v_2^c$ in `E6Int`. -/
def evalMonE6 (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) : E6Int :=
  v 0 ^ m.1 * v 1 ^ m.2.1 * v 2 ^ m.2.2

lemma evalMonE6_def (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    evalMonE6 v m = v 0 ^ m.1 * v 1 ^ m.2.1 * v 2 ^ m.2.2 := by unfold evalMonE6; rfl

/-- Symmetric $S_3$-projector evaluation of a monomial at `v` in `E6Int`. -/
def evalSymE6 (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) : E6Int :=
  evalMonE6 (s3VecAction 1 v) m +
    evalMonE6 (s3VecAction cycPerm v) m +
    evalMonE6 (s3VecAction (cycPerm * cycPerm) v) m +
    evalMonE6 (s3VecAction swap02Perm v) m +
    evalMonE6 (s3VecAction (cycPerm * swap02Perm) v) m +
    evalMonE6 (s3VecAction (cycPerm * cycPerm * swap02Perm) v) m

lemma evalSymE6_def (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    evalSymE6 v m =
      evalMonE6 (s3VecAction 1 v) m +
        evalMonE6 (s3VecAction cycPerm v) m +
        evalMonE6 (s3VecAction (cycPerm * cycPerm) v) m +
        evalMonE6 (s3VecAction swap02Perm v) m +
        evalMonE6 (s3VecAction (cycPerm * swap02Perm) v) m +
        evalMonE6 (s3VecAction (cycPerm * cycPerm * swap02Perm) v) m := by unfold evalSymE6; rfl

/-- Alternating $S_3$-projector evaluation of a monomial at `v` in `E6Int`. -/
def evalAltE6 (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) : E6Int :=
  (evalMonE6 (s3VecAction 1 v) m +
      evalMonE6 (s3VecAction cycPerm v) m +
      evalMonE6 (s3VecAction (cycPerm * cycPerm) v) m) -
    (evalMonE6 (s3VecAction swap02Perm v) m +
      evalMonE6 (s3VecAction (cycPerm * swap02Perm) v) m +
      evalMonE6 (s3VecAction (cycPerm * cycPerm * swap02Perm) v) m)

lemma evalAltE6_def (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    evalAltE6 v m =
      (evalMonE6 (s3VecAction 1 v) m +
          evalMonE6 (s3VecAction cycPerm v) m +
          evalMonE6 (s3VecAction (cycPerm * cycPerm) v) m) -
        (evalMonE6 (s3VecAction swap02Perm v) m +
          evalMonE6 (s3VecAction (cycPerm * swap02Perm) v) m +
          evalMonE6 (s3VecAction (cycPerm * cycPerm * swap02Perm) v) m) := by unfold evalAltE6; rfl

/-- Standard-representation $W_+$-projector evaluation of a monomial at `v` in `E6Int`. -/
def evalWpE6 (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) : E6Int :=
  2 * (evalMonE6 (s3VecAction 1 v) m + evalMonE6 (s3VecAction swap02Perm v) m) -
    (evalMonE6 (s3VecAction cycPerm v) m +
      evalMonE6 (s3VecAction (cycPerm * swap02Perm) v) m +
      evalMonE6 (s3VecAction (cycPerm * cycPerm) v) m +
      evalMonE6 (s3VecAction (cycPerm * cycPerm * swap02Perm) v) m)

lemma evalWpE6_def (v : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    evalWpE6 v m =
      2 * (evalMonE6 (s3VecAction 1 v) m + evalMonE6 (s3VecAction swap02Perm v) m) -
        (evalMonE6 (s3VecAction cycPerm v) m +
          evalMonE6 (s3VecAction (cycPerm * swap02Perm) v) m +
          evalMonE6 (s3VecAction (cycPerm * cycPerm) v) m +
          evalMonE6 (s3VecAction (cycPerm * cycPerm * swap02Perm) v) m) := by unfold evalWpE6; rfl

/-- Evaluation of the degree-$8$ generator $g_0$ at `v` in `E6Int`. -/
def evalG0E6 (v : Fin 3 → E6Int) : E6Int :=
  let x := v 0
  let y := v 1
  let z := v 2
  (y ^ 3 - z ^ 3) *
    (4 * x ^ 5 - 7 * s2Int * tInt * x ^ 3 * y * z + x ^ 2 * (y ^ 3 + z ^ 3) +
      6 * (sInt + sInt * tInt) * x * y ^ 2 * z ^ 2 - s2Int * tInt * y * z * (y ^ 3 + z ^ 3))

lemma evalG0E6_def (v : Fin 3 → E6Int) :
    evalG0E6 v =
      (v 1 ^ 3 - v 2 ^ 3) *
        (4 * v 0 ^ 5 - 7 * s2Int * tInt * v 0 ^ 3 * v 1 * v 2 +
          v 0 ^ 2 * (v 1 ^ 3 + v 2 ^ 3) +
          6 * (sInt + sInt * tInt) * v 0 * v 1 ^ 2 * v 2 ^ 2 -
          s2Int * tInt * v 1 * v 2 * (v 1 ^ 3 + v 2 ^ 3)) := by unfold evalG0E6; rfl

/-- Evaluation of the $j$-th cyclic degree-$8$ generator $g_j$ at `v` in `E6Int`. -/
def evalGE6 (j : Fin 3) (v : Fin 3 → E6Int) : E6Int :=
  match j.val with
  | 0 => evalG0E6 v
  | 1 => evalG0E6 (s3VecAction cycPerm v)
  | _ => evalG0E6 (s3VecAction (cycPerm * cycPerm) v)

lemma evalGE6_zero (v : Fin 3 → E6Int) : evalGE6 0 v = evalG0E6 v := by unfold evalGE6; rfl
lemma evalGE6_one (v : Fin 3 → E6Int) : evalGE6 1 v = evalG0E6 (s3VecAction cycPerm v) := by
  unfold evalGE6; rfl
lemma evalGE6_two (v : Fin 3 → E6Int) :
    evalGE6 2 v = evalG0E6 (s3VecAction (cycPerm * cycPerm) v) := by unfold evalGE6; rfl

/-- Evaluation of the product of the $18$ unique lines of $\mathcal{L}$ at `v` in `E6Int`. -/
def evalLineProdE6 (v : Fin 3 → E6Int) : E6Int :=
  ∏ k : Fin 18, e6Dot (e6UniqueLineRaw k) v

lemma evalLineProdE6_def (v : Fin 3 → E6Int) :
    evalLineProdE6 v = ∏ k : Fin 18, e6Dot (e6UniqueLineRaw k) v := by unfold evalLineProdE6; rfl

/-- Evaluation of the $5$ alternating degree-$18$ forms $(A_1, A_2, A_3, A_4, F)$ at `v` in
`E6Int`. -/
def evalA5E6 (k : Fin 5) (v : Fin 3 → E6Int) : E6Int :=
  let x := v 0
  let y := v 1
  let z := v 2
  let g0 := evalGE6 0 v
  let g1 := evalGE6 1 v
  let g2 := evalGE6 2 v
  match k.val with
  | 0 => (y ^ 2 - z ^ 2) * g0 ^ 2 + (z ^ 2 - x ^ 2) * g1 ^ 2 + (x ^ 2 - y ^ 2) * g2 ^ 2
  | 1 => x * (y - z) * g0 ^ 2 + y * (z - x) * g1 ^ 2 + z * (x - y) * g2 ^ 2
  | 2 => (y ^ 2 - z ^ 2) * g1 * g2 + (z ^ 2 - x ^ 2) * g2 * g0 + (x ^ 2 - y ^ 2) * g0 * g1
  | 3 => x * (y - z) * g1 * g2 + y * (z - x) * g2 * g0 + z * (x - y) * g0 * g1
  | _ => evalLineProdE6 v

lemma evalA5E6_zero (v : Fin 3 → E6Int) :
    evalA5E6 0 v =
      (v 1 ^ 2 - v 2 ^ 2) * evalGE6 0 v ^ 2 + (v 2 ^ 2 - v 0 ^ 2) * evalGE6 1 v ^ 2 +
        (v 0 ^ 2 - v 1 ^ 2) * evalGE6 2 v ^ 2 := by unfold evalA5E6; rfl

lemma evalA5E6_one (v : Fin 3 → E6Int) :
    evalA5E6 1 v =
      v 0 * (v 1 - v 2) * evalGE6 0 v ^ 2 + v 1 * (v 2 - v 0) * evalGE6 1 v ^ 2 +
        v 2 * (v 0 - v 1) * evalGE6 2 v ^ 2 := by unfold evalA5E6; rfl

lemma evalA5E6_two (v : Fin 3 → E6Int) :
    evalA5E6 2 v =
      (v 1 ^ 2 - v 2 ^ 2) * evalGE6 1 v * evalGE6 2 v +
        (v 2 ^ 2 - v 0 ^ 2) * evalGE6 2 v * evalGE6 0 v +
        (v 0 ^ 2 - v 1 ^ 2) * evalGE6 0 v * evalGE6 1 v := by unfold evalA5E6; rfl

lemma evalA5E6_three (v : Fin 3 → E6Int) :
    evalA5E6 3 v =
      v 0 * (v 1 - v 2) * evalGE6 1 v * evalGE6 2 v +
        v 1 * (v 2 - v 0) * evalGE6 2 v * evalGE6 0 v +
        v 2 * (v 0 - v 1) * evalGE6 0 v * evalGE6 1 v := by unfold evalA5E6; rfl

lemma evalA5E6_four (v : Fin 3 → E6Int) : evalA5E6 4 v = evalLineProdE6 v := by
  unfold evalA5E6; rfl

/-- The $6$ degree-$2$ monomials in the order used by the $18 \times 18$ linear-independence
certificate. -/
def eval18Mon2 (k : Fin 6) : ℕ × ℕ × ℕ :=
  match k.val with
  | 0 => (2, 0, 0)
  | 1 => (1, 1, 0)
  | 2 => (1, 0, 1)
  | 3 => (0, 2, 0)
  | 4 => (0, 1, 1)
  | _ => (0, 0, 2)

lemma eval18Mon2_apply (k : Fin 6) :
    eval18Mon2 k =
      match k.val with
      | 0 => (2, 0, 0)
      | 1 => (1, 1, 0)
      | 2 => (1, 0, 1)
      | 3 => (0, 2, 0)
      | 4 => (0, 1, 1)
      | _ => (0, 0, 2) := by unfold eval18Mon2; rfl

/-! ### 2. Exact `E6Int` vanishing of $g_0$ and $S_3$ action on the 18 lines -/

/-- The degree-$8$ generator $g_0$ vanishes identically on all $48$ triple points
`e6TripleRaw r` in `E6Int`. -/
theorem evalG0E6_tripleRaw_eq_zero : ∀ r : Fin 48, evalG0E6 (e6TripleRaw r) = 0 := by decide

/-- Induced permutation of `Fin 18` under `rename cycPerm` on `e6UniqueLineRaw`. -/
def lineRenameCyc : Fin 18 → Fin 18 :=
  finOfList (by decide : 0 < 18)
    [3, 4, 5, 6, 7, 8, 0, 1, 2, 13, 11, 14, 9, 12, 10, 17, 15, 16]

private def lineRenameCycInv : Fin 18 → Fin 18 :=
  finOfList (by decide : 0 < 18)
    [6, 7, 8, 0, 1, 2, 3, 4, 5, 12, 14, 10, 13, 9, 11, 16, 17, 15]

private lemma lineRenameCyc_leftInv : ∀ k : Fin 18, lineRenameCycInv (lineRenameCyc k) = k := by
  decide

private lemma lineRenameCyc_rightInv : ∀ k : Fin 18, lineRenameCyc (lineRenameCycInv k) = k := by
  decide

/-- `lineRenameCyc` is a bijection on `Fin 18`. -/
theorem lineRenameCyc_bijective : Function.Bijective lineRenameCyc :=
  Function.bijective_iff_has_inverse.mpr
    ⟨lineRenameCycInv, lineRenameCyc_leftInv, lineRenameCyc_rightInv⟩

/-- `cycPerm⁻¹` permutes the $18$ line vectors `e6UniqueLineRaw` with unit scalar factors. -/
theorem lineRenameCyc_spec :
    ∀ k : Fin 18, s3VecAction cycPerm⁻¹ (e6UniqueLineRaw k) =
      e6UniqueLineRaw (lineRenameCyc k) := by decide

/-- Induced involution of `Fin 18` under `rename swap02Perm` on `e6UniqueLineRaw`. -/
def lineRenameSwp : Fin 18 → Fin 18 :=
  finOfList (by decide : 0 < 18)
    [3, 5, 4, 0, 2, 1, 6, 8, 7, 14, 12, 13, 10, 11, 9, 17, 16, 15]

private lemma lineRenameSwp_invol : ∀ k : Fin 18, lineRenameSwp (lineRenameSwp k) = k := by decide

/-- `lineRenameSwp` is a bijection on `Fin 18`. -/
theorem lineRenameSwp_bijective : Function.Bijective lineRenameSwp :=
  Function.bijective_iff_has_inverse.mpr
    ⟨lineRenameSwp, lineRenameSwp_invol, lineRenameSwp_invol⟩

/-- Scalar factors in `E6Int` picked up by each line of $\mathcal{L}$ under `rename swap02Perm`. -/
def lineRenameSwpScalar (k : Fin 18) : E6Int :=
  match k.val with
  | 0 | 3 | 6 => -1
  | 1 | 4 | 7 => -tInt
  | 2 | 5 | 8 => -t2Int
  | _ => 1

/-- `swap02Perm⁻¹` permutes `e6UniqueLineRaw` up to `lineRenameSwpScalar`. -/
theorem lineRenameSwp_spec :
    ∀ k : Fin 18, s3VecAction swap02Perm⁻¹ (e6UniqueLineRaw k) =
      fun c ↦ lineRenameSwpScalar k * e6UniqueLineRaw (lineRenameSwp k) c := by decide

/-- The product of the $18$ swap scalar factors equals $-1$ in `E6Int`. -/
theorem prod_lineRenameSwpScalar : (∏ k : Fin 18, lineRenameSwpScalar k) = -1 := by decide

/-! ### 3. Pure `ℕ` mod-31 evaluation and matrix-invertibility machinery -/

private def pow31Nat (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => (a * pow31Nat a n) % 31

private def sub31Nat (a b : ℕ) : ℕ :=
  (a + 31 - b % 31) % 31

private def vec31 (v : Fin 3 → E6Int) : ℕ × ℕ × ℕ :=
  (e6Mod31Nat (v 0), e6Mod31Nat (v 1), e6Mod31Nat (v 2))

private def evalMon31 (v : ℕ × ℕ × ℕ) (m : ℕ × ℕ × ℕ) : ℕ :=
  ((pow31Nat v.1 m.1 * pow31Nat v.2.1 m.2.1) % 31 * pow31Nat v.2.2 m.2.2) % 31

private def evalSym31 (v : ℕ × ℕ × ℕ) (m : ℕ × ℕ × ℕ) : ℕ :=
  (evalMon31 v m +
    evalMon31 (v.2.1, v.2.2, v.1) m +
    evalMon31 (v.2.2, v.1, v.2.1) m +
    evalMon31 (v.2.2, v.2.1, v.1) m +
    evalMon31 (v.1, v.2.2, v.2.1) m +
    evalMon31 (v.2.1, v.1, v.2.2) m) % 31

private def evalAlt31 (v : ℕ × ℕ × ℕ) (m : ℕ × ℕ × ℕ) : ℕ :=
  sub31Nat
    (evalMon31 v m + evalMon31 (v.2.1, v.2.2, v.1) m + evalMon31 (v.2.2, v.1, v.2.1) m)
    (evalMon31 (v.2.2, v.2.1, v.1) m + evalMon31 (v.1, v.2.2, v.2.1) m +
      evalMon31 (v.2.1, v.1, v.2.2) m)

private def evalWp31 (v : ℕ × ℕ × ℕ) (m : ℕ × ℕ × ℕ) : ℕ :=
  sub31Nat
    (2 * (evalMon31 v m + evalMon31 (v.2.2, v.2.1, v.1) m))
    (evalMon31 (v.2.1, v.2.2, v.1) m + evalMon31 (v.1, v.2.2, v.2.1) m +
      evalMon31 (v.2.2, v.1, v.2.1) m + evalMon31 (v.2.1, v.1, v.2.2) m)

private def evalG031 (v : ℕ × ℕ × ℕ) : ℕ :=
  let x := v.1 % 31
  let y := v.2.1 % 31
  let z := v.2.2 % 31
  let x2 := (x * x) % 31
  let x3 := (x2 * x) % 31
  let x5 := (x3 * x2) % 31
  let y3 := pow31Nat y 3
  let z3 := pow31Nat z 3
  let yz := (y * z) % 31
  let y2z2 := (yz * yz) % 31
  let sum3 := (y3 + z3) % 31
  let pos := (4 * x5 + x2 * sum3 + 11 * ((x * y2z2) % 31)) % 31
  let neg := (2 * ((x3 * yz) % 31) + 18 * ((yz * sum3) % 31)) % 31
  (sub31Nat y3 z3 * sub31Nat pos neg) % 31

private def evalG31 (j : Fin 3) (v : ℕ × ℕ × ℕ) : ℕ :=
  match j.val with
  | 0 => evalG031 v
  | 1 => evalG031 (v.2.1, v.2.2, v.1)
  | _ => evalG031 (v.2.2, v.1, v.2.1)

private def evalLineProd31 (v : ℕ × ℕ × ℕ) : ℕ :=
  (List.finRange 18).foldl
    (fun acc k ↦
      let L := e6UniqueLineRaw k
      let d := (e6Mod31Nat (L 0) * v.1 + e6Mod31Nat (L 1) * v.2.1 +
        e6Mod31Nat (L 2) * v.2.2) % 31
      (acc * d) % 31) 1

private def evalA531 (k : Fin 5) (v : ℕ × ℕ × ℕ) : ℕ :=
  let x := v.1 % 31
  let y := v.2.1 % 31
  let z := v.2.2 % 31
  let x2 := (x * x) % 31
  let y2 := (y * y) % 31
  let z2 := (z * z) % 31
  let g0 := evalG31 0 v
  let g1 := evalG31 1 v
  let g2 := evalG31 2 v
  match k.val with
  | 0 =>
    (sub31Nat y2 z2 * ((g0 * g0) % 31) + sub31Nat z2 x2 * ((g1 * g1) % 31) +
      sub31Nat x2 y2 * ((g2 * g2) % 31)) % 31
  | 1 =>
    (((x * sub31Nat y z) % 31) * ((g0 * g0) % 31) +
      ((y * sub31Nat z x) % 31) * ((g1 * g1) % 31) +
      ((z * sub31Nat x y) % 31) * ((g2 * g2) % 31)) % 31
  | 2 =>
    (sub31Nat y2 z2 * ((g1 * g2) % 31) + sub31Nat z2 x2 * ((g2 * g0) % 31) +
      sub31Nat x2 y2 * ((g0 * g1) % 31)) % 31
  | 3 =>
    (((x * sub31Nat y z) % 31) * ((g1 * g2) % 31) +
      ((y * sub31Nat z x) % 31) * ((g2 * g0) % 31) +
      ((z * sub31Nat x y) % 31) * ((g0 * g1) % 31)) % 31
  | _ => evalLineProd31 v

private lemma natCast_mod31 (a : ℕ) : ((a % 31 : ℕ) : ZMod 31) = (a : ZMod 31) := by
  have h31 : (31 : ZMod 31) = 0 := by decide
  have hdiv : a = 31 * (a / 31) + a % 31 := (Nat.div_add_mod a 31).symm
  conv_rhs => rw [hdiv]
  push_cast
  rw [h31, zero_mul, zero_add]

private lemma natCast_e6Mod31Nat' (a : E6Int) : (e6Mod31Nat a : ZMod 31) = e6Mod31 a := by
  rw [← e6Mod31_val_eq_nat, ZMod.natCast_zmod_val]

private lemma natCast_pow31Nat (a : ℕ) : ∀ n : ℕ, (pow31Nat a n : ZMod 31) = (a : ZMod 31) ^ n
  | 0 => by simp [pow31Nat]
  | n + 1 => by
    simp only [pow31Nat, natCast_mod31, Nat.cast_mul, natCast_pow31Nat a n, pow_succ']

private lemma natCast_sub31Nat (a b : ℕ) :
    (sub31Nat a b : ZMod 31) = (a : ZMod 31) - (b : ZMod 31) := by
  unfold sub31Nat
  have hle : b % 31 ≤ a + 31 := by omega
  have h31 : ((31 : ℕ) : ZMod 31) = 0 := by decide
  rw [natCast_mod31, Nat.cast_sub hle, Nat.cast_add, natCast_mod31, h31, add_zero]

private lemma s3Vec_one_0 (v : Fin 3 → E6Int) : s3VecAction 1 v 0 = v 0 := rfl
private lemma s3Vec_one_1 (v : Fin 3 → E6Int) : s3VecAction 1 v 1 = v 1 := rfl
private lemma s3Vec_one_2 (v : Fin 3 → E6Int) : s3VecAction 1 v 2 = v 2 := rfl
private lemma s3Vec_cyc_0 (v : Fin 3 → E6Int) : s3VecAction cycPerm v 0 = v 1 := rfl
private lemma s3Vec_cyc_1 (v : Fin 3 → E6Int) : s3VecAction cycPerm v 1 = v 2 := rfl
private lemma s3Vec_cyc_2 (v : Fin 3 → E6Int) : s3VecAction cycPerm v 2 = v 0 := rfl
private lemma s3Vec_cyc2_0 (v : Fin 3 → E6Int) : s3VecAction (cycPerm * cycPerm) v 0 = v 2 := rfl
private lemma s3Vec_cyc2_1 (v : Fin 3 → E6Int) : s3VecAction (cycPerm * cycPerm) v 1 = v 0 := rfl
private lemma s3Vec_cyc2_2 (v : Fin 3 → E6Int) : s3VecAction (cycPerm * cycPerm) v 2 = v 1 := rfl
private lemma s3Vec_swp_0 (v : Fin 3 → E6Int) : s3VecAction swap02Perm v 0 = v 2 := rfl
private lemma s3Vec_swp_1 (v : Fin 3 → E6Int) : s3VecAction swap02Perm v 1 = v 1 := rfl
private lemma s3Vec_swp_2 (v : Fin 3 → E6Int) : s3VecAction swap02Perm v 2 = v 0 := rfl
private lemma s3Vec_cswp_0 (v : Fin 3 → E6Int) :
    s3VecAction (cycPerm * swap02Perm) v 0 = v 0 := rfl
private lemma s3Vec_cswp_1 (v : Fin 3 → E6Int) :
    s3VecAction (cycPerm * swap02Perm) v 1 = v 2 := rfl
private lemma s3Vec_cswp_2 (v : Fin 3 → E6Int) :
    s3VecAction (cycPerm * swap02Perm) v 2 = v 1 := rfl
private lemma s3Vec_c2swp_0 (v : Fin 3 → E6Int) :
    s3VecAction (cycPerm * cycPerm * swap02Perm) v 0 = v 1 := rfl
private lemma s3Vec_c2swp_1 (v : Fin 3 → E6Int) :
    s3VecAction (cycPerm * cycPerm * swap02Perm) v 1 = v 0 := rfl
private lemma s3Vec_c2swp_2 (v : Fin 3 → E6Int) :
    s3VecAction (cycPerm * cycPerm * swap02Perm) v 2 = v 2 := rfl

private lemma e6Mod31_evalMonE6 {u : Fin 3 → E6Int} {v : ℕ × ℕ × ℕ}
    (h0 : e6Mod31 (u 0) = v.1) (h1 : e6Mod31 (u 1) = v.2.1) (h2 : e6Mod31 (u 2) = v.2.2)
    (m : ℕ × ℕ × ℕ) :
    e6Mod31 (evalMonE6 u m) = (evalMon31 v m : ZMod 31) := by
  simp only [evalMonE6_def, evalMon31, map_mul, map_pow, h0, h1, h2, natCast_mod31, Nat.cast_mul,
    natCast_pow31Nat]

private lemma e6Mod31_evalSymE6 (u : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    e6Mod31 (evalSymE6 u m) = (evalSym31 (vec31 u) m : ZMod 31) := by
  have h0 : e6Mod31 (u 0) = (vec31 u).1 := (natCast_e6Mod31Nat' (u 0)).symm
  have h1 : e6Mod31 (u 1) = (vec31 u).2.1 := (natCast_e6Mod31Nat' (u 1)).symm
  have h2 : e6Mod31 (u 2) = (vec31 u).2.2 := (natCast_e6Mod31Nat' (u 2)).symm
  simp only [evalSymE6_def, evalSym31, map_add, natCast_mod31, Nat.cast_add]
  rw [e6Mod31_evalMonE6 (v := vec31 u) (by simpa [s3Vec_one_0] using h0)
        (by simpa [s3Vec_one_1] using h1) (by simpa [s3Vec_one_2] using h2),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.1, (vec31 u).2.2, (vec31 u).1))
        (by simpa [s3Vec_cyc_0] using h1) (by simpa [s3Vec_cyc_1] using h2)
        (by simpa [s3Vec_cyc_2] using h0),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.2, (vec31 u).1, (vec31 u).2.1))
        (by simpa [s3Vec_cyc2_0] using h2) (by simpa [s3Vec_cyc2_1] using h0)
        (by simpa [s3Vec_cyc2_2] using h1),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.2, (vec31 u).2.1, (vec31 u).1))
        (by simpa [s3Vec_swp_0] using h2) (by simpa [s3Vec_swp_1] using h1)
        (by simpa [s3Vec_swp_2] using h0),
      e6Mod31_evalMonE6 (v := ((vec31 u).1, (vec31 u).2.2, (vec31 u).2.1))
        (by simpa [s3Vec_cswp_0] using h0) (by simpa [s3Vec_cswp_1] using h2)
        (by simpa [s3Vec_cswp_2] using h1),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.1, (vec31 u).1, (vec31 u).2.2))
        (by simpa [s3Vec_c2swp_0] using h1) (by simpa [s3Vec_c2swp_1] using h0)
        (by simpa [s3Vec_c2swp_2] using h2)]

private lemma e6Mod31_evalAltE6 (u : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    e6Mod31 (evalAltE6 u m) = (evalAlt31 (vec31 u) m : ZMod 31) := by
  have h0 : e6Mod31 (u 0) = (vec31 u).1 := (natCast_e6Mod31Nat' (u 0)).symm
  have h1 : e6Mod31 (u 1) = (vec31 u).2.1 := (natCast_e6Mod31Nat' (u 1)).symm
  have h2 : e6Mod31 (u 2) = (vec31 u).2.2 := (natCast_e6Mod31Nat' (u 2)).symm
  simp only [evalAltE6_def, evalAlt31, map_sub, map_add, natCast_sub31Nat, Nat.cast_add]
  rw [e6Mod31_evalMonE6 (v := vec31 u) (by simpa [s3Vec_one_0] using h0)
        (by simpa [s3Vec_one_1] using h1) (by simpa [s3Vec_one_2] using h2),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.1, (vec31 u).2.2, (vec31 u).1))
        (by simpa [s3Vec_cyc_0] using h1) (by simpa [s3Vec_cyc_1] using h2)
        (by simpa [s3Vec_cyc_2] using h0),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.2, (vec31 u).1, (vec31 u).2.1))
        (by simpa [s3Vec_cyc2_0] using h2) (by simpa [s3Vec_cyc2_1] using h0)
        (by simpa [s3Vec_cyc2_2] using h1),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.2, (vec31 u).2.1, (vec31 u).1))
        (by simpa [s3Vec_swp_0] using h2) (by simpa [s3Vec_swp_1] using h1)
        (by simpa [s3Vec_swp_2] using h0),
      e6Mod31_evalMonE6 (v := ((vec31 u).1, (vec31 u).2.2, (vec31 u).2.1))
        (by simpa [s3Vec_cswp_0] using h0) (by simpa [s3Vec_cswp_1] using h2)
        (by simpa [s3Vec_cswp_2] using h1),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.1, (vec31 u).1, (vec31 u).2.2))
        (by simpa [s3Vec_c2swp_0] using h1) (by simpa [s3Vec_c2swp_1] using h0)
        (by simpa [s3Vec_c2swp_2] using h2)]

private lemma e6Mod31_evalWpE6 (u : Fin 3 → E6Int) (m : ℕ × ℕ × ℕ) :
    e6Mod31 (evalWpE6 u m) = (evalWp31 (vec31 u) m : ZMod 31) := by
  have h0 : e6Mod31 (u 0) = (vec31 u).1 := (natCast_e6Mod31Nat' (u 0)).symm
  have h1 : e6Mod31 (u 1) = (vec31 u).2.1 := (natCast_e6Mod31Nat' (u 1)).symm
  have h2 : e6Mod31 (u 2) = (vec31 u).2.2 := (natCast_e6Mod31Nat' (u 2)).symm
  simp only [evalWpE6_def, evalWp31, map_sub, map_mul, map_add, map_ofNat, natCast_sub31Nat,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [e6Mod31_evalMonE6 (v := vec31 u) (by simpa [s3Vec_one_0] using h0)
        (by simpa [s3Vec_one_1] using h1) (by simpa [s3Vec_one_2] using h2),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.2, (vec31 u).2.1, (vec31 u).1))
        (by simpa [s3Vec_swp_0] using h2) (by simpa [s3Vec_swp_1] using h1)
        (by simpa [s3Vec_swp_2] using h0),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.1, (vec31 u).2.2, (vec31 u).1))
        (by simpa [s3Vec_cyc_0] using h1) (by simpa [s3Vec_cyc_1] using h2)
        (by simpa [s3Vec_cyc_2] using h0),
      e6Mod31_evalMonE6 (v := ((vec31 u).1, (vec31 u).2.2, (vec31 u).2.1))
        (by simpa [s3Vec_cswp_0] using h0) (by simpa [s3Vec_cswp_1] using h2)
        (by simpa [s3Vec_cswp_2] using h1),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.2, (vec31 u).1, (vec31 u).2.1))
        (by simpa [s3Vec_cyc2_0] using h2) (by simpa [s3Vec_cyc2_1] using h0)
        (by simpa [s3Vec_cyc2_2] using h1),
      e6Mod31_evalMonE6 (v := ((vec31 u).2.1, (vec31 u).1, (vec31 u).2.2))
        (by simpa [s3Vec_c2swp_0] using h1) (by simpa [s3Vec_c2swp_1] using h0)
        (by simpa [s3Vec_c2swp_2] using h2)]

private lemma e6Mod31_evalG0E6 {u : Fin 3 → E6Int} {v : ℕ × ℕ × ℕ}
    (h0 : e6Mod31 (u 0) = v.1) (h1 : e6Mod31 (u 1) = v.2.1) (h2 : e6Mod31 (u 2) = v.2.2) :
    e6Mod31 (evalG0E6 u) = (evalG031 v : ZMod 31) := by
  have hs2 : e6Mod31 s2Int = 16 := by rw [e6Mod31_apply]; decide
  have h7s2t : (7 : ZMod 31) * e6Mod31 s2Int * e6Mod31 tInt = 2 := by
    rw [hs2, e6Mod31_tInt]; decide
  have h6s : (6 : ZMod 31) * (e6Mod31 sInt + e6Mod31 sInt * e6Mod31 tInt) = 11 := by
    simp only [e6Mod31_sInt, e6Mod31_tInt]; decide
  have hs2t' : e6Mod31 s2Int * e6Mod31 tInt = 18 := by
    rw [hs2, e6Mod31_tInt]; decide
  simp only [evalG0E6_def, evalG031, map_mul, map_sub, map_add, map_pow, map_ofNat, h0, h1, h2,
    natCast_mod31, natCast_sub31Nat, natCast_pow31Nat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [h7s2t, h6s, hs2t']
  ring

private lemma e6Mod31_evalGE6 {u : Fin 3 → E6Int} {v : ℕ × ℕ × ℕ}
    (h0 : e6Mod31 (u 0) = v.1) (h1 : e6Mod31 (u 1) = v.2.1) (h2 : e6Mod31 (u 2) = v.2.2)
    (j : Fin 3) :
    e6Mod31 (evalGE6 j u) = (evalG31 j v : ZMod 31) := by
  fin_cases j
  · exact e6Mod31_evalG0E6 h0 h1 h2
  · exact e6Mod31_evalG0E6 (by simpa [s3Vec_cyc_0] using h1)
      (by simpa [s3Vec_cyc_1] using h2) (by simpa [s3Vec_cyc_2] using h0)
  · exact e6Mod31_evalG0E6 (by simpa [s3Vec_cyc2_0] using h2)
      (by simpa [s3Vec_cyc2_1] using h0) (by simpa [s3Vec_cyc2_2] using h1)

private lemma natCast_foldl_mul31 {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    ((l.foldl (fun acc k ↦ (acc * f k) % 31) init : ℕ) : ZMod 31) =
      (init : ZMod 31) * (l.map fun k ↦ (f k : ZMod 31)).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, natCast_mod31, Nat.cast_mul,
      mul_assoc]

private lemma e6Mod31_evalLineProdE6 {u : Fin 3 → E6Int} {v : ℕ × ℕ × ℕ}
    (h0 : e6Mod31 (u 0) = v.1) (h1 : e6Mod31 (u 1) = v.2.1) (h2 : e6Mod31 (u 2) = v.2.2) :
    e6Mod31 (evalLineProdE6 u) = (evalLineProd31 v : ZMod 31) := by
  rw [evalLineProdE6_def, map_prod, evalLineProd31, natCast_foldl_mul31, Nat.cast_one, one_mul]
  rw [← Fin.prod_univ_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  change e6Mod31 (e6UniqueLineRaw k 0 * u 0 + e6UniqueLineRaw k 1 * u 1 +
    e6UniqueLineRaw k 2 * u 2) = _
  simp only [map_add, map_mul, h0, h1, h2, natCast_mod31, Nat.cast_add, Nat.cast_mul,
    natCast_e6Mod31Nat']

private lemma e6Mod31_evalA5E6 {u : Fin 3 → E6Int} {v : ℕ × ℕ × ℕ}
    (h0 : e6Mod31 (u 0) = v.1) (h1 : e6Mod31 (u 1) = v.2.1) (h2 : e6Mod31 (u 2) = v.2.2)
    (k : Fin 5) :
    e6Mod31 (evalA5E6 k u) = (evalA531 k v : ZMod 31) := by
  have hg0 := e6Mod31_evalGE6 h0 h1 h2 0
  have hg1 := e6Mod31_evalGE6 h0 h1 h2 1
  have hg2 := e6Mod31_evalGE6 h0 h1 h2 2
  fin_cases k
  · dsimp only [evalA5E6, evalA531]
    simp only [map_add, map_mul, map_sub, map_pow, h0, h1, h2, hg0, hg1, hg2,
      natCast_mod31, natCast_sub31Nat, Nat.cast_add, Nat.cast_mul]; ring
  · dsimp only [evalA5E6, evalA531]
    simp only [map_add, map_mul, map_sub, map_pow, h0, h1, h2, hg0, hg1, hg2,
      natCast_mod31, natCast_sub31Nat, Nat.cast_add, Nat.cast_mul]; ring
  · dsimp only [evalA5E6, evalA531]
    simp only [map_add, map_mul, map_sub, map_pow, h0, h1, h2, hg0, hg1, hg2,
      natCast_mod31, natCast_sub31Nat, Nat.cast_add, Nat.cast_mul]; ring
  · dsimp only [evalA5E6, evalA531]
    simp only [map_add, map_mul, map_sub, h0, h1, h2, hg0, hg1, hg2,
      natCast_mod31, natCast_sub31Nat, Nat.cast_add, Nat.cast_mul]; ring
  · exact e6Mod31_evalLineProdE6 h0 h1 h2

private def dot31Aux (acc : ℕ) : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => dot31Aux ((acc + a * b) % 31) as bs
  | _, _ => acc

private def checkMatInv31 (n : ℕ) (M31 B31 : Fin n → Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i ↦
    let row := (List.finRange n).map (M31 i)
    (List.finRange n).all fun j ↦
      dot31Aux 0 row ((List.finRange n).map fun k ↦ B31 k j) == if i == j then 1 else 0

private def checkEvalMatInv31 {n : ℕ}
    (evalFn : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℕ)
    (pts : Fin n → ℕ × ℕ × ℕ) (mons : Fin n → ℕ × ℕ × ℕ)
    (B31 : Fin n → Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i ↦
    let v := pts i
    let row := (List.finRange n).map fun k ↦ evalFn v (mons k)
    (List.finRange n).all fun j ↦
      dot31Aux 0 row ((List.finRange n).map fun k ↦ B31 k j) == if i == j then 1 else 0

private lemma natCast_dot31Aux {α : Type*} (l : List α) (f g : α → ℕ) (acc : ℕ) :
    ((dot31Aux acc (l.map f) (l.map g) : ℕ) : ZMod 31) =
      (acc : ZMod 31) + (l.map fun k ↦ (f k : ZMod 31) * (g k : ZMod 31)).sum := by
  induction l generalizing acc with
  | nil => simp [dot31Aux]
  | cons a l ih =>
    simp only [List.map_cons, dot31Aux, List.sum_cons, ih, natCast_mod31, Nat.cast_add,
      Nat.cast_mul, add_assoc]

private lemma mat_mul_eq_one_of_checkMatInv31 {n : ℕ} (M31 B31 : Fin n → Fin n → ℕ)
    (h : checkMatInv31 n M31 B31 = true) :
    Matrix.of (fun i j : Fin n ↦ (M31 i j : ZMod 31)) *
      Matrix.of (fun i j : Fin n ↦ (B31 i j : ZMod 31)) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hi : i ∈ List.finRange n := List.mem_finRange i
  have hj : j ∈ List.finRange n := List.mem_finRange j
  have hall := (List.all_eq_true.mp h) i hi
  have hij := beq_iff_eq.mp ((List.all_eq_true.mp hall) j hj)
  have hsum : ∑ k : Fin n, (M31 i k : ZMod 31) * (B31 k j : ZMod 31) =
      ((dot31Aux 0 ((List.finRange n).map (M31 i))
        ((List.finRange n).map fun k ↦ B31 k j) : ℕ) : ZMod 31) := by
    rw [natCast_dot31Aux, Nat.cast_zero, zero_add, ← Fin.sum_univ_def]
  rw [hsum, hij]
  by_cases hEq : i = j <;> simp [hEq]

private lemma det_map_e6Lift_ne_zero_of_checkMatInv31 {K : Type*} [Field K] [CharZero K]
    {s t : K} (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) E6Int) (M31 B31 : Fin n → Fin n → ℕ)
    (hM : ∀ i j, e6Mod31 (M i j) = (M31 i j : ZMod 31))
    (hinv : checkMatInv31 n M31 B31 = true) :
    (M.map (e6Lift hs ht)).det ≠ 0 := by
  have hmul : M.map e6Mod31 * Matrix.of (fun i j : Fin n ↦ (B31 i j : ZMod 31)) = 1 := by
    have hEq : M.map e6Mod31 = Matrix.of (fun i j : Fin n ↦ (M31 i j : ZMod 31)) := by
      ext i j; exact hM i j
    rw [hEq]
    exact mat_mul_eq_one_of_checkMatInv31 M31 B31 hinv
  have hdet31 : (M.map e6Mod31).det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact (by decide : (0 : ZMod 31) ≠ 1) h1
  intro hdetK
  change ((e6Lift hs ht).mapMatrix M).det = 0 at hdetK
  rw [← RingHom.map_det] at hdetK
  have hdetE6 : M.det = 0 := e6Lift_injective hs ht (by simpa using hdetK)
  apply hdet31
  change (e6Mod31.mapMatrix M).det = 0
  rw [← RingHom.map_det, hdetE6, map_zero]

private def matOfLists {n : ℕ} (L : List (List ℕ)) (i j : Fin n) : ℕ :=
  (L.getD i.val []).getD j.val 0

private def pt48OfList {n : ℕ} (L : List ℕ) (i : Fin n) : Fin 48 :=
  ⟨(L.getD i.val 0) % 48, Nat.mod_lt _ (by decide)⟩

private def monOfList {n : ℕ} (L : List (ℕ × ℕ × ℕ)) (j : Fin n) : ℕ × ℕ × ℕ :=
  L.getD j.val (0, 0, 0)

private def intVec (p : ℕ × ℕ × ℕ) : Fin 3 → E6Int :=
  ![(p.1 : E6Int), (p.2.1 : E6Int), (p.2.2 : E6Int)]

private lemma exists_isotypic_det_ne_zero {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {n d : ℕ}
    (evalE6 : (Fin 3 → E6Int) → ℕ × ℕ × ℕ → E6Int)
    (eval31 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ℕ)
    (heval : ∀ u m, e6Mod31 (evalE6 u m) = (eval31 (vec31 u) m : ZMod 31))
    (ptsL : List ℕ) (monsL : List (ℕ × ℕ × ℕ)) (invL : List (List ℕ))
    (hdeg : ∀ j : Fin n,
      (monOfList monsL j).1 + (monOfList monsL j).2.1 + (monOfList monsL j).2.2 = d)
    (hcert : checkEvalMatInv31 eval31 (fun i : Fin n ↦ vec31 (e6TripleRaw (pt48OfList ptsL i)))
      (monOfList monsL) (matOfLists invL) = true) :
    ∃ (pts : Fin n → Fin 48) (mons : Fin n → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = d) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 := by
  refine ⟨pt48OfList ptsL, monOfList monsL, hdeg, ?_⟩
  let M : Matrix (Fin n) (Fin n) E6Int :=
    Matrix.of fun i j ↦ evalE6 (e6TripleRaw (pt48OfList ptsL i)) (monOfList monsL j)
  have hMmap : (Matrix.of fun i j ↦
      e6Lift hs ht (evalE6 (e6TripleRaw (pt48OfList ptsL i)) (monOfList monsL j))) =
      M.map (e6Lift hs ht) := by
    ext i j; rfl
  rw [hMmap]
  exact det_map_e6Lift_ne_zero_of_checkMatInv31 hs ht M
    (fun i j ↦ eval31 (vec31 (e6TripleRaw (pt48OfList ptsL i))) (monOfList monsL j))
    (matOfLists invL) (fun i j ↦ heval _ _) hcert

/-! ### 4. Precomputed mod-31 inverse certificate data and rank theorems -/

private def deg7SymPts : List ℕ :=
  [0, 3, 6, 9, 12, 15, 18, 24]
private def deg7SymMons : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 7), (0, 1, 6), (0, 2, 5), (0, 3, 4), (1, 1, 5), (1, 2, 4), (1, 3, 3), (2, 2, 3)]
private def deg7SymInv : List (List ℕ) :=
  [[0, 16, 0, 0, 0, 0, 0, 0],
   [22, 15, 28, 19, 23, 3, 9, 0],
   [29, 0, 11, 30, 3, 8, 16, 11],
   [21, 2, 26, 3, 9, 11, 1, 20],
   [26, 4, 8, 23, 18, 25, 25, 20],
   [24, 27, 14, 17, 13, 6, 6, 11],
   [7, 29, 25, 17, 30, 17, 21, 11],
   [21, 0, 12, 15, 28, 23, 15, 20]]

private def deg7AltPts : List ℕ :=
  [24, 30, 36, 42]
private def deg7AltMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 6), (0, 2, 5), (0, 3, 4), (1, 2, 4)]
private def deg7AltInv : List (List ℕ) :=
  [[22, 15, 4, 8],
   [30, 26, 5, 0],
   [8, 22, 28, 30],
   [2, 10, 13, 2]]

private def deg7WpPts : List ℕ :=
  [1, 3, 6, 9, 12, 15, 18, 21, 24, 25, 30, 31]
private def deg7WpMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 6), (0, 2, 5), (0, 3, 4), (0, 4, 3), (0, 5, 2), (0, 6, 1), (0, 7, 0), (1, 2, 4),
   (1, 4, 2), (1, 5, 1), (2, 3, 2), (3, 1, 3)]
private def deg7WpInv : List (List ℕ) :=
  [[24, 7, 13, 20, 5, 6, 27, 1, 12, 1, 29, 23],
   [9, 0, 13, 21, 14, 7, 5, 0, 0, 13, 0, 29],
   [5, 21, 7, 1, 23, 16, 25, 8, 30, 11, 3, 19],
   [10, 24, 2, 5, 27, 13, 30, 4, 7, 5, 5, 13],
   [2, 0, 22, 18, 17, 5, 4, 0, 7, 16, 26, 13],
   [12, 13, 30, 27, 10, 21, 30, 2, 6, 16, 30, 27],
   [0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [5, 25, 6, 0, 24, 9, 11, 8, 25, 13, 22, 6],
   [26, 11, 20, 0, 17, 11, 30, 16, 5, 7, 23, 15],
   [18, 27, 12, 17, 0, 12, 4, 0, 24, 6, 5, 17],
   [0, 0, 16, 27, 0, 6, 20, 0, 19, 30, 13, 21],
   [0, 2, 28, 11, 0, 15, 17, 0, 30, 23, 29, 18]]

private def deg8SymPts : List ℕ :=
  [0, 3, 6, 9, 12, 15, 18, 21, 24, 30]
private def deg8SymMons : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 8), (0, 1, 7), (0, 2, 6), (0, 3, 5), (0, 4, 4), (1, 1, 6), (1, 2, 5), (1, 3, 4),
   (2, 2, 4), (2, 3, 3)]
private def deg8SymInv : List (List ℕ) :=
  [[0, 16, 0, 0, 0, 0, 0, 0, 0, 0],
   [4, 21, 29, 12, 25, 4, 27, 1, 0, 0],
   [2, 15, 16, 19, 23, 20, 8, 0, 8, 20],
   [17, 2, 27, 8, 8, 9, 11, 0, 2, 3],
   [29, 22, 14, 19, 11, 9, 22, 4, 21, 8],
   [24, 14, 14, 10, 6, 10, 5, 30, 23, 11],
   [8, 13, 7, 18, 27, 25, 29, 8, 29, 28],
   [24, 5, 13, 12, 20, 8, 8, 27, 18, 12],
   [11, 18, 7, 30, 4, 6, 2, 23, 2, 3],
   [0, 29, 28, 27, 0, 2, 12, 0, 21, 8]]

private def deg8AltPts : List ℕ :=
  [24, 30, 36, 42]
private def deg8AltMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 7), (0, 2, 6), (0, 3, 5), (1, 2, 5)]
private def deg8AltInv : List (List ℕ) :=
  [[3, 15, 4, 17],
   [9, 24, 25, 24],
   [11, 21, 21, 28],
   [29, 21, 7, 12]]

private def deg8WpPts : List ℕ :=
  [1, 3, 6, 9, 12, 15, 18, 21, 24, 25, 30, 31, 36, 42]
private def deg8WpMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 7), (0, 2, 6), (0, 3, 5), (0, 5, 3), (0, 6, 2), (0, 7, 1), (0, 8, 0), (1, 2, 5),
   (1, 3, 4), (1, 4, 3), (1, 6, 1), (2, 4, 2), (3, 2, 3), (4, 0, 4)]
private def deg8WpInv : List (List ℕ) :=
  [[23, 4, 5, 9, 0, 23, 27, 30, 12, 25, 12, 22, 6, 28],
   [14, 21, 24, 9, 2, 17, 10, 13, 19, 8, 11, 0, 24, 13],
   [13, 9, 28, 3, 29, 4, 13, 11, 11, 21, 5, 20, 7, 11],
   [19, 18, 9, 21, 17, 8, 6, 21, 12, 8, 14, 14, 1, 21],
   [18, 10, 3, 12, 9, 3, 10, 26, 30, 30, 3, 12, 12, 26],
   [14, 0, 15, 18, 27, 10, 24, 0, 17, 6, 30, 9, 29, 0],
   [0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [16, 1, 14, 24, 18, 9, 6, 23, 23, 6, 11, 9, 13, 7],
   [1, 13, 8, 22, 19, 5, 15, 11, 21, 10, 2, 23, 25, 11],
   [17, 2, 23, 9, 10, 10, 17, 26, 9, 8, 1, 12, 16, 3],
   [19, 29, 12, 6, 29, 21, 29, 15, 3, 20, 27, 26, 2, 14],
   [10, 16, 30, 21, 9, 20, 3, 27, 27, 3, 21, 20, 22, 19],
   [0, 2, 15, 7, 0, 25, 11, 0, 5, 25, 10, 2, 0, 0],
   [9, 23, 8, 29, 17, 11, 21, 2, 26, 5, 8, 19, 14, 6]]

private def deg9SymPts : List ℕ :=
  [0, 1, 3, 6, 9, 12, 15, 18, 21, 24, 30]
private def deg9SymMons : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 9), (0, 1, 8), (0, 2, 7), (0, 3, 6), (0, 4, 5), (1, 1, 7), (1, 2, 6), (1, 3, 5),
   (1, 4, 4), (2, 2, 5), (3, 3, 3)]
private def deg9SymInv : List (List ℕ) :=
  [[0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0],
   [5, 23, 14, 9, 14, 5, 29, 15, 27, 11, 13],
   [1, 7, 10, 20, 18, 18, 12, 20, 6, 26, 16],
   [27, 23, 17, 15, 25, 0, 22, 13, 0, 13, 26],
   [15, 25, 3, 24, 1, 3, 14, 21, 8, 21, 12],
   [30, 29, 4, 15, 2, 0, 1, 17, 0, 2, 3],
   [15, 9, 26, 10, 24, 9, 16, 2, 28, 5, 15],
   [2, 22, 9, 30, 5, 27, 22, 4, 24, 30, 6],
   [28, 25, 27, 26, 0, 0, 30, 14, 0, 29, 28],
   [27, 23, 0, 2, 10, 0, 0, 0, 0, 0, 0],
   [0, 0, 29, 4, 25, 0, 9, 18, 0, 18, 5]]

private def deg9AltPts : List ℕ :=
  [1, 24, 30, 36, 42]
private def deg9AltMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 8), (0, 2, 7), (0, 4, 5), (1, 2, 6), (1, 3, 5)]
private def deg9AltInv : List (List ℕ) :=
  [[4, 7, 21, 16, 17],
   [8, 28, 5, 23, 10],
   [8, 5, 17, 22, 28],
   [15, 6, 1, 4, 5],
   [4, 21, 3, 19, 9]]

private def deg9WpPts : List ℕ :=
  [3, 6, 9, 12, 15, 18, 21, 24, 25, 30, 31, 36, 37, 42, 43]
private def deg9WpMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 8), (0, 2, 7), (0, 3, 6), (0, 4, 5), (0, 5, 4), (0, 6, 3), (0, 7, 2), (0, 8, 1),
   (0, 9, 0), (1, 2, 6), (1, 3, 5), (1, 5, 3), (1, 6, 2), (1, 7, 1), (2, 5, 2)]
private def deg9WpInv : List (List ℕ) :=
  [[0, 16, 18, 12, 19, 29, 5, 16, 2, 26, 12, 25, 3, 8, 14],
   [0, 3, 27, 9, 6, 16, 20, 13, 25, 21, 3, 8, 24, 14, 16],
   [10, 0, 0, 4, 14, 17, 21, 0, 17, 0, 14, 0, 27, 0, 9],
   [0, 17, 12, 20, 14, 28, 14, 18, 16, 16, 22, 29, 9, 5, 15],
   [0, 8, 10, 30, 13, 9, 10, 24, 3, 7, 8, 16, 23, 16, 28],
   [25, 0, 0, 26, 2, 21, 14, 0, 29, 0, 10, 0, 5, 0, 6],
   [0, 18, 20, 7, 9, 1, 14, 20, 30, 0, 16, 1, 4, 1, 13],
   [0, 13, 15, 4, 20, 18, 29, 4, 12, 2, 10, 1, 18, 21, 22],
   [15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 27, 25, 27, 10, 18, 10, 29, 4, 27, 7, 22, 9, 7, 8],
   [0, 13, 21, 13, 17, 9, 30, 0, 24, 7, 8, 4, 24, 23, 25],
   [0, 16, 19, 0, 24, 28, 26, 15, 4, 16, 22, 8, 4, 18, 30],
   [0, 20, 26, 26, 25, 18, 3, 23, 24, 4, 11, 20, 23, 22, 17],
   [13, 0, 0, 16, 12, 29, 24, 0, 19, 0, 2, 0, 15, 0, 28],
   [12, 0, 0, 28, 23, 22, 6, 0, 8, 0, 9, 0, 3, 0, 7]]

private def deg10SymPts : List ℕ :=
  [0, 3, 6, 9, 12, 15, 18, 21, 24, 30, 36, 42]
private def deg10SymMons : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 10), (0, 1, 9), (0, 2, 8), (0, 3, 7), (0, 4, 6), (0, 5, 5), (1, 1, 8), (1, 2, 7),
   (1, 3, 6), (1, 4, 5), (2, 2, 6), (2, 3, 5)]
private def deg10SymInv : List (List ℕ) :=
  [[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3, 15, 22, 17, 14, 23, 17, 28, 29, 10, 2, 12],
   [28, 0, 9, 12, 21, 24, 10, 17, 6, 15, 3, 25],
   [25, 11, 17, 12, 26, 13, 12, 11, 17, 26, 27, 15],
   [6, 18, 4, 1, 16, 18, 25, 1, 23, 15, 24, 15],
   [6, 0, 20, 25, 27, 12, 30, 6, 3, 14, 26, 7],
   [3, 18, 23, 23, 6, 19, 9, 15, 26, 24, 9, 8],
   [13, 13, 1, 13, 3, 7, 21, 23, 27, 21, 10, 26],
   [16, 2, 5, 9, 6, 8, 8, 22, 24, 11, 9, 20],
   [3, 0, 29, 4, 22, 5, 1, 24, 9, 17, 12, 28],
   [19, 19, 2, 13, 5, 15, 15, 10, 18, 0, 5, 8],
   [28, 12, 23, 26, 9, 11, 7, 29, 4, 2, 28, 22]]

private def deg10AltPts : List ℕ :=
  [24, 30, 36, 42]
private def deg10AltMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 9), (0, 2, 8), (0, 3, 7), (0, 4, 6)]
private def deg10AltInv : List (List ℕ) :=
  [[16, 18, 7, 6],
   [0, 0, 3, 28],
   [17, 5, 14, 27],
   [3, 13, 22, 16]]

private def deg10WpPts : List ℕ :=
  [1, 3, 6, 9, 12, 15, 18, 21, 24, 25, 30, 31, 36, 37, 42, 43]
private def deg10WpMons : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 9), (0, 2, 8), (0, 3, 7), (0, 4, 6), (0, 6, 4), (0, 7, 3), (0, 8, 2), (0, 9, 1),
   (0, 10, 0), (1, 2, 7), (1, 3, 6), (1, 4, 5), (1, 8, 1), (2, 3, 5), (2, 6, 2), (3, 4, 3)]
private def deg10WpInv : List (List ℕ) :=
  [[19, 16, 27, 0, 30, 0, 18, 2, 2, 28, 7, 3, 18, 13, 25, 2],
   [13, 0, 4, 15, 25, 22, 29, 26, 18, 17, 8, 1, 23, 19, 13, 18],
   [20, 27, 25, 2, 6, 0, 1, 23, 6, 21, 11, 17, 20, 5, 19, 0],
   [2, 15, 11, 24, 7, 11, 11, 27, 9, 4, 2, 24, 4, 5, 6, 15],
   [14, 4, 5, 27, 25, 8, 25, 5, 21, 1, 0, 22, 26, 20, 18, 16],
   [22, 18, 24, 23, 12, 26, 29, 14, 7, 0, 9, 19, 0, 23, 12, 18],
   [26, 0, 10, 27, 27, 24, 26, 5, 14, 27, 20, 18, 10, 21, 18, 13],
   [26, 0, 12, 24, 28, 24, 1, 20, 18, 21, 30, 8, 30, 30, 10, 21],
   [0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [21, 18, 17, 23, 17, 2, 25, 18, 25, 20, 18, 2, 0, 8, 19, 13],
   [11, 4, 6, 29, 23, 2, 16, 9, 9, 7, 8, 4, 27, 29, 3, 8],
   [17, 0, 15, 30, 26, 5, 8, 27, 21, 25, 30, 27, 1, 20, 10, 19],
   [13, 13, 14, 9, 27, 16, 10, 11, 1, 8, 28, 27, 16, 2, 17, 12],
   [13, 19, 10, 24, 7, 21, 17, 5, 11, 26, 29, 18, 3, 12, 19, 28],
   [1, 12, 11, 20, 19, 2, 26, 26, 5, 27, 16, 7, 29, 8, 12, 3],
   [18, 0, 2, 16, 23, 11, 10, 1, 9, 24, 22, 26, 14, 1, 13, 3]]

private def eval18PtsList : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 1), (1, 0, 2), (1, 0, 3), (1, 0, 4), (1, 0, 5), (1, 0, 6), (1, 1, 0), (1, 1, 2),
   (1, 1, 3), (1, 2, 0), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 2, 6), (1, 3, 0),
   (1, 3, 1), (1, 3, 2)]
private def eval18InvList : List (List ℕ) :=
  [[11, 16, 20, 6, 29, 24, 16, 23, 14, 24, 20, 22, 22, 19, 8, 30, 20, 10],
   [20, 8, 30, 4, 12, 24, 7, 6, 9, 17, 25, 0, 15, 16, 4, 29, 19, 23],
   [4, 27, 14, 19, 4, 29, 23, 12, 8, 29, 4, 23, 25, 4, 16, 17, 1, 16],
   [10, 15, 22, 12, 3, 30, 18, 3, 10, 30, 8, 28, 7, 14, 30, 13, 14, 8],
   [30, 2, 30, 24, 20, 10, 30, 24, 25, 16, 25, 5, 15, 7, 13, 13, 19, 25],
   [20, 8, 13, 10, 2, 19, 1, 23, 5, 26, 13, 5, 22, 28, 16, 20, 3, 17],
   [4, 25, 17, 25, 30, 21, 27, 19, 9, 23, 17, 28, 9, 22, 25, 14, 30, 15],
   [28, 14, 28, 19, 0, 3, 18, 23, 5, 15, 29, 5, 18, 20, 22, 19, 2, 30],
   [24, 28, 16, 2, 25, 30, 3, 3, 22, 2, 4, 23, 22, 13, 13, 16, 21, 26],
   [9, 0, 27, 9, 14, 23, 2, 21, 19, 2, 7, 17, 17, 7, 26, 8, 21, 27],
   [10, 1, 28, 10, 30, 9, 14, 25, 26, 12, 25, 5, 18, 29, 16, 14, 30, 15],
   [20, 8, 13, 10, 2, 19, 2, 5, 13, 26, 13, 5, 22, 28, 16, 20, 3, 17],
   [25, 11, 5, 27, 0, 1, 13, 30, 5, 6, 12, 7, 4, 8, 8, 17, 1, 16],
   [19, 1, 20, 20, 3, 5, 24, 19, 4, 10, 0, 13, 7, 11, 15, 0, 26, 3],
   [13, 0, 11, 29, 5, 27, 14, 27, 14, 17, 15, 1, 25, 12, 30, 15, 10, 5],
   [9, 15, 22, 12, 3, 30, 18, 3, 10, 30, 26, 28, 7, 14, 30, 13, 6, 8],
   [5, 9, 9, 8, 29, 29, 13, 11, 30, 23, 27, 23, 23, 12, 2, 11, 28, 14],
   [22, 9, 0, 10, 30, 13, 13, 1, 8, 25, 10, 11, 9, 0, 2, 4, 13, 22]]

private def alt5PtsList : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 1, 3), (1, 2, 3), (1, 2, 4), (1, 2, 6)]
private def alt5InvList : List (List ℕ) :=
  [[4, 14, 16, 3, 24],
   [4, 11, 10, 16, 7],
   [12, 9, 24, 11, 7],
   [22, 9, 4, 23, 9],
   [23, 2, 3, 15, 4]]

section RankCertificates

variable {K : Type*} [Field K] [CharZero K] {s t : K}
  (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0)

/-- Full-rank ($8 \times 8$) evaluation submatrix for symmetric degree-$7$ forms on
$\mathcal{B}_{E6}$. -/
theorem exists_deg7Sym_det_ne_zero :
    ∃ (pts : Fin 8 → Fin 48) (mons : Fin 8 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 7) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalSymE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalSymE6 evalSym31 e6Mod31_evalSymE6
    deg7SymPts deg7SymMons deg7SymInv (by decide) (by decide)

/-- Full-rank ($4 \times 4$) evaluation submatrix for alternating degree-$7$ forms on
$\mathcal{B}_{E6}$. -/
theorem exists_deg7Alt_det_ne_zero :
    ∃ (pts : Fin 4 → Fin 48) (mons : Fin 4 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 7) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalAltE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalAltE6 evalAlt31 e6Mod31_evalAltE6
    deg7AltPts deg7AltMons deg7AltInv (by decide) (by decide)

/-- Full-rank ($12 \times 12$) evaluation submatrix for $W_+$-projected degree-$7$ forms on
$\mathcal{B}_{E6}$. -/
theorem exists_deg7Wp_det_ne_zero :
    ∃ (pts : Fin 12 → Fin 48) (mons : Fin 12 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 7) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalWpE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalWpE6 evalWp31 e6Mod31_evalWpE6
    deg7WpPts deg7WpMons deg7WpInv (by decide) (by decide)

/-- Full-rank ($10 \times 10$) evaluation submatrix for symmetric degree-$8$ forms on
$\mathcal{B}_{E6}$. -/
theorem exists_deg8Sym_det_ne_zero :
    ∃ (pts : Fin 10 → Fin 48) (mons : Fin 10 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 8) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalSymE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalSymE6 evalSym31 e6Mod31_evalSymE6
    deg8SymPts deg8SymMons deg8SymInv (by decide) (by decide)

/-- Rank-$4$ evaluation submatrix for alternating degree-$8$ forms on $\mathcal{B}_{E6}$. -/
theorem exists_deg8Alt_det_ne_zero :
    ∃ (pts : Fin 4 → Fin 48) (mons : Fin 4 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 8) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalAltE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalAltE6 evalAlt31 e6Mod31_evalAltE6
    deg8AltPts deg8AltMons deg8AltInv (by decide) (by decide)

/-- Rank-$14$ evaluation submatrix for $W_+$-projected degree-$8$ forms on
$\mathcal{B}_{E6}$. -/
theorem exists_deg8Wp_det_ne_zero :
    ∃ (pts : Fin 14 → Fin 48) (mons : Fin 14 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 8) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalWpE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalWpE6 evalWp31 e6Mod31_evalWpE6
    deg8WpPts deg8WpMons deg8WpInv (by decide) (by decide)

/-- Rank-$11$ evaluation submatrix for symmetric degree-$9$ forms on $\mathcal{B}_{E6}$. -/
theorem exists_deg9Sym_det_ne_zero :
    ∃ (pts : Fin 11 → Fin 48) (mons : Fin 11 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 9) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalSymE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalSymE6 evalSym31 e6Mod31_evalSymE6
    deg9SymPts deg9SymMons deg9SymInv (by decide) (by decide)

/-- Rank-$5$ evaluation submatrix for alternating degree-$9$ forms on $\mathcal{B}_{E6}$. -/
theorem exists_deg9Alt_det_ne_zero :
    ∃ (pts : Fin 5 → Fin 48) (mons : Fin 5 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 9) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalAltE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalAltE6 evalAlt31 e6Mod31_evalAltE6
    deg9AltPts deg9AltMons deg9AltInv (by decide) (by decide)

/-- Rank-$15$ evaluation submatrix for $W_+$-projected degree-$9$ forms on
$\mathcal{B}_{E6}$. -/
theorem exists_deg9Wp_det_ne_zero :
    ∃ (pts : Fin 15 → Fin 48) (mons : Fin 15 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 9) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalWpE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalWpE6 evalWp31 e6Mod31_evalWpE6
    deg9WpPts deg9WpMons deg9WpInv (by decide) (by decide)

/-- Rank-$12$ evaluation submatrix for symmetric degree-$10$ forms on $\mathcal{B}_{E6}$. -/
theorem exists_deg10Sym_det_ne_zero :
    ∃ (pts : Fin 12 → Fin 48) (mons : Fin 12 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 10) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalSymE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalSymE6 evalSym31 e6Mod31_evalSymE6
    deg10SymPts deg10SymMons deg10SymInv (by decide) (by decide)

/-- Rank-$4$ evaluation submatrix for alternating degree-$10$ forms on $\mathcal{B}_{E6}$. -/
theorem exists_deg10Alt_det_ne_zero :
    ∃ (pts : Fin 4 → Fin 48) (mons : Fin 4 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 10) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalAltE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalAltE6 evalAlt31 e6Mod31_evalAltE6
    deg10AltPts deg10AltMons deg10AltInv (by decide) (by decide)

/-- Rank-$16$ evaluation submatrix for $W_+$-projected degree-$10$ forms on
$\mathcal{B}_{E6}$. -/
theorem exists_deg10Wp_det_ne_zero :
    ∃ (pts : Fin 16 → Fin 48) (mons : Fin 16 → ℕ × ℕ × ℕ),
      (∀ j, (mons j).1 + (mons j).2.1 + (mons j).2.2 = 10) ∧
      (Matrix.of fun i j ↦ e6Lift hs ht (evalWpE6 (e6TripleRaw (pts i)) (mons j))).det ≠ 0 :=
  exists_isotypic_det_ne_zero hs ht evalWpE6 evalWp31 e6Mod31_evalWpE6
    deg10WpPts deg10WpMons deg10WpInv (by decide) (by decide)

private def eval18Entry31 (i k : Fin 18) : ℕ :=
  let v := monOfList eval18PtsList i
  (evalMon31 v (eval18Mon2 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) *
    evalG31 ⟨k.val / 6, by omega⟩ v) % 31

private lemma checkMatInv31_eval18 :
    checkMatInv31 18 eval18Entry31 (matOfLists eval18InvList) = true := by decide

/-- Full-rank ($18 \times 18$) evaluation matrix certifying linear independence of the $18$
products $m \cdot g_j$ ($m$ degree-$2$ monomial, $j \in \mathrm{Fin}\,3$). -/
theorem exists_eval18_det_ne_zero :
    ∃ (pts : Fin 18 → Fin 3 → E6Int),
      (Matrix.of fun i (k : Fin 18) ↦
        e6Lift hs ht (evalMonE6 (pts i) (eval18Mon2 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) *
          evalGE6 ⟨k.val / 6, by omega⟩ (pts i))).det ≠ 0 := by
  let pts : Fin 18 → Fin 3 → E6Int := fun i ↦ intVec (monOfList eval18PtsList i)
  refine ⟨pts, ?_⟩
  let M : Matrix (Fin 18) (Fin 18) E6Int := Matrix.of fun i k ↦
    evalMonE6 (pts i) (eval18Mon2 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) *
      evalGE6 ⟨k.val / 6, by omega⟩ (pts i)
  have hMmap : (Matrix.of fun i (k : Fin 18) ↦
      e6Lift hs ht (evalMonE6 (pts i) (eval18Mon2 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) *
        evalGE6 ⟨k.val / 6, by omega⟩ (pts i))) = M.map (e6Lift hs ht) := by
    ext i k; rfl
  rw [hMmap]
  refine det_map_e6Lift_ne_zero_of_checkMatInv31 hs ht M eval18Entry31
    (matOfLists eval18InvList) (fun i k ↦ ?_) checkMatInv31_eval18
  have h0 : e6Mod31 (pts i 0) = (monOfList eval18PtsList i).1 := by simp [pts, intVec]
  have h1 : e6Mod31 (pts i 1) = (monOfList eval18PtsList i).2.1 := by simp [pts, intVec]
  have h2 : e6Mod31 (pts i 2) = (monOfList eval18PtsList i).2.2 := by simp [pts, intVec]
  simp only [M, Matrix.of_apply, map_mul, eval18Entry31, natCast_mod31, Nat.cast_mul,
    e6Mod31_evalMonE6 h0 h1 h2, e6Mod31_evalGE6 h0 h1 h2]

private def alt5Entry31 (i : Fin 5) (k : Fin 5) : ℕ :=
  evalA531 k (monOfList alt5PtsList i)

private lemma checkMatInv31_alt5 :
    checkMatInv31 5 alt5Entry31 (matOfLists alt5InvList) = true := by decide

/-- Full-rank ($5 \times 5$) evaluation matrix certifying linear independence of
$(A_1, A_2, A_3, A_4, F)$ over `K`. -/
theorem exists_alt5_det_ne_zero :
    ∃ (pts : Fin 5 → Fin 3 → E6Int),
      (Matrix.of fun i (k : Fin 5) ↦ e6Lift hs ht (evalA5E6 k (pts i))).det ≠ 0 := by
  let pts : Fin 5 → Fin 3 → E6Int := fun i ↦ intVec (monOfList alt5PtsList i)
  refine ⟨pts, ?_⟩
  let M : Matrix (Fin 5) (Fin 5) E6Int := Matrix.of fun i k ↦ evalA5E6 k (pts i)
  have hMmap : (Matrix.of fun i (k : Fin 5) ↦ e6Lift hs ht (evalA5E6 k (pts i))) =
      M.map (e6Lift hs ht) := by
    ext i k; rfl
  rw [hMmap]
  refine det_map_e6Lift_ne_zero_of_checkMatInv31 hs ht M alt5Entry31
    (matOfLists alt5InvList) (fun i k ↦ ?_) checkMatInv31_alt5
  have h0 : e6Mod31 (pts i 0) = (monOfList alt5PtsList i).1 := by simp [pts, intVec]
  have h1 : e6Mod31 (pts i 1) = (monOfList alt5PtsList i).2.1 := by simp [pts, intVec]
  have h2 : e6Mod31 (pts i 2) = (monOfList alt5PtsList i).2.2 := by simp [pts, intVec]
  exact e6Mod31_evalA5E6 h0 h1 h2 k

end RankCertificates

end Papers.arxiv_2510_17029
