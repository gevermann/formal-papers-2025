module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00664.CirculantAction
public import Papers.arxiv_2505_00664.CongruenceSimple
public import Papers.arxiv_2505_00664.OrderAndLandau
public import Papers.arxiv_2505_00664.SemigroupIrreducibility

/-!
# The 20-Element Congruence-Simple Irreducible Semiring and Block Matrix Constructions

This module formalizes the 20-element semiring of Example 24 (`\label{ex:semiring}`,
Maze–Monico–Rosenthal 2007), proves its semiring axioms, additive irreducibility,
zero-irreducibility, congruence-simplicity (`IsSimpleOrder (RingCon Semiring20)`), trivial center
`C(R) = {0, 1}` (for Corollary 29), trivial unit group `{1}`, and the
Kendziorra–Schmidt–Zumbrägel invertible matrix characterization (Theorem 26) instantiated over
`Semiring20`. It also establishes the general block upper triangular order bound
`lcm(sizes) ≤ elemOrder M` (`Circulant_key_exchange_revised.tex`, lines 348–380), verifies the
`6 × 6` construction of Example 27 (`\label{ex:6}`, lines 386–401: `ex225Upper`, `ex225Perm`,
`ex225Output`), and provides an additional `20 × 20` specialization (`ex226Sizes`,
`ex226BlockDiag`, `ex226_order_ge_280` for partition `[8, 5, 7]`) of
`blockUpperTriangular_cyclic_order_ge_lcm`.

## Main declarations

- `Papers.«arxiv-2505.00664».Semiring20`: the 20-element semiring `{0, a, b, ..., r, 1}`.
- `Papers.«arxiv-2505.00664».semiring20_irreducible`: additive irreducibility of `Semiring20`.
- `Papers.«arxiv-2505.00664».semiring20_addZeroIrreducible`: zero-irreducibility of `Semiring20`.
- `Papers.«arxiv-2505.00664».semiring20_congruence_simple`: congruence-simplicity of `Semiring20`.
- `Papers.«arxiv-2505.00664».semiring20_center_eq_zero_one`:
  every element of `Subsemiring.center Semiring20` is `0` or `1`.
- `Papers.«arxiv-2505.00664».semiring20_isUnit_iff_eq_one`,
  `Papers.«arxiv-2505.00664».semiring20_ksz_invertible_iff`: unit classification and KSZ
  invertibility characterization over `Semiring20`.
- `Papers.«arxiv-2505.00664».IsBlockUpperTriangular`, `diagBlock`, `blockUpperTriangular_mul`,
  `blockUpperTriangular_mul_diag`, `blockUpperTriangular_pow_diag`: block upper triangular matrix
  structure and power invariance.
- `Papers.«arxiv-2505.00664».cyclicPermMatrix`,
  `Papers.«arxiv-2505.00664».blockUpperTriangular_cyclic_order_ge_lcm`: general order lower bound
  `Finset.univ.lcm sizes ≤ elemOrder M` for block upper triangular matrices with cyclic blocks.
- `Papers.«arxiv-2505.00664».ex225Upper`, `ex225Perm`, `ex225Output`,
  `ex225Perm_isGenPerm`, `ex225_conjugation_eq`: Example 27 (`6 × 6` construction over
  `Semiring20`, `\label{ex:6}`, lines 386–401).
- `Papers.«arxiv-2505.00664».cyclicBlock`, `ex226Sizes`, `ex226BlockDiag`,
  `ex226BlockDiag_isBlockUpperTriangular`, `ex226_order_ge_280`: additional `20 × 20`
  specialization (`[8, 5, 7]`) of `blockUpperTriangular_cyclic_order_ge_lcm` having order `≥ 280`.

## Source correspondence

- Example 24 (`Circulant_key_exchange_revised.tex`, line 324, `\label{ex:semiring}`):
  `Semiring20`, `semiring20_irreducible`, `semiring20_addZeroIrreducible`,
  `semiring20_congruence_simple`, `semiring20_center_eq_zero_one` (used in Corollary 29, line 635),
  `semiring20_isUnit_iff_eq_one`, `semiring20_ksz_invertible_iff` (Theorem 26, line 344).
- Block upper triangular construction (`Circulant_key_exchange_revised.tex`, lines 348–380):
  `IsBlockUpperTriangular`, `blockUpperTriangular_mul`, `blockUpperTriangular_mul_diag`,
  `blockUpperTriangular_pow_diag`, `cyclicPermMatrix`, `blockUpperTriangular_cyclic_order_ge_lcm`,
  with additional `20 × 20` (`[8, 5, 7]`) specialization `ex226Sizes`, `ex226BlockDiag`, and
  `ex226_order_ge_280`.
- Example 27 (`Circulant_key_exchange_revised.tex`, lines 386–401, `\label{ex:6}`): `6 × 6`
  construction via `ex225Upper`, `ex225Perm`, `ex225Output`, `ex225Perm_isGenPerm`, and
  `ex225_conjugation_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators

section Semiring20Def

/-- The 20-element semiring `{0, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, 1}`
indexed by `Fin 20` (`0 ↦ 0`, `1 ↦ a`, ..., `18 ↦ r`, `19 ↦ 1`). -/
@[ext]
structure Semiring20 where
  /-- Underlying `Fin 20` index of an element of `Semiring20`. -/
  val : Fin 20
  deriving DecidableEq, Fintype, Repr

namespace Semiring20

/-- Element `0` of `Semiring20`. -/
def s0 : Semiring20 := ⟨0⟩
/-- Element `a` of `Semiring20`. -/
def sa : Semiring20 := ⟨1⟩
/-- Element `b` of `Semiring20`. -/
def sb : Semiring20 := ⟨2⟩
/-- Element `c` of `Semiring20`. -/
def sc : Semiring20 := ⟨3⟩
/-- Element `d` of `Semiring20`. -/
def sd : Semiring20 := ⟨4⟩
/-- Element `e` of `Semiring20`. -/
def se : Semiring20 := ⟨5⟩
/-- Element `f` of `Semiring20`. -/
def sf : Semiring20 := ⟨6⟩
/-- Element `g` of `Semiring20`. -/
def sg : Semiring20 := ⟨7⟩
/-- Element `h` of `Semiring20`. -/
def sh : Semiring20 := ⟨8⟩
/-- Element `i` of `Semiring20`. -/
def si : Semiring20 := ⟨9⟩
/-- Element `j` of `Semiring20`. -/
def sj : Semiring20 := ⟨10⟩
/-- Element `k` of `Semiring20`. -/
def sk : Semiring20 := ⟨11⟩
/-- Element `l` of `Semiring20`. -/
def sl : Semiring20 := ⟨12⟩
/-- Element `m` of `Semiring20`. -/
def sm : Semiring20 := ⟨13⟩
/-- Element `n` of `Semiring20`. -/
def sn : Semiring20 := ⟨14⟩
/-- Element `o` of `Semiring20`. -/
def so : Semiring20 := ⟨15⟩
/-- Element `p` of `Semiring20`. -/
def sp : Semiring20 := ⟨16⟩
/-- Element `q` of `Semiring20`. -/
def sq : Semiring20 := ⟨17⟩
/-- Element `r` of `Semiring20`. -/
def sr : Semiring20 := ⟨18⟩
/-- Element `1` of `Semiring20`. -/
def s1 : Semiring20 := ⟨19⟩

/-- Addition Cayley table for `Semiring20`. -/
def addTable : Array (Array (Fin 20)) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  #[1,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  #[2,2,2,3,5,5,6,7,8,9,11,11,12,13,14,15,16,17,18,19],
  #[3,3,3,3,6,6,6,8,8,9,12,12,12,19,14,16,16,17,18,19],
  #[4,4,5,6,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],
  #[5,5,5,6,5,5,6,7,8,9,11,11,12,13,14,15,16,17,18,19],
  #[6,6,6,6,6,6,6,8,8,9,12,12,12,19,14,16,16,17,18,19],
  #[7,7,7,8,7,7,8,7,8,9,13,13,19,13,14,15,16,17,18,19],
  #[8,8,8,8,8,8,8,8,8,9,19,19,19,19,14,16,16,17,18,19],
  #[9,9,9,9,9,9,9,9,9,9,14,14,14,14,14,17,17,17,18,14],
  #[10,10,11,12,10,11,12,13,19,14,10,11,12,13,14,15,16,17,18,19],
  #[11,11,11,12,11,11,12,13,19,14,11,11,12,13,14,15,16,17,18,19],
  #[12,12,12,12,12,12,12,19,19,14,12,12,12,19,14,16,16,17,18,19],
  #[13,13,13,19,13,13,19,13,19,14,13,13,19,13,14,15,16,17,18,19],
  #[14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,17,17,17,18,14],
  #[15,15,15,16,15,15,16,15,16,17,15,15,16,15,17,15,16,17,18,16],
  #[16,16,16,16,16,16,16,16,16,17,16,16,16,16,17,16,16,17,18,16],
  #[17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,18,17],
  #[18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18],
  #[19,19,19,19,19,19,19,19,19,14,19,19,19,19,14,16,16,17,18,19]
]

/-- Multiplication Cayley table for `Semiring20`. -/
def mulTable : Array (Array (Fin 20)) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,2,2,3,1],
  #[0,0,0,0,1,1,1,2,2,3,1,1,1,2,3,2,2,3,3,2],
  #[0,1,2,3,1,2,3,2,3,3,1,2,3,2,3,2,3,3,3,3],
  #[0,0,0,0,0,0,0,0,0,0,4,4,4,4,4,7,7,7,9,4],
  #[0,0,0,0,1,1,1,2,2,3,4,4,4,5,6,7,7,8,9,5],
  #[0,1,2,3,1,2,3,2,3,3,4,5,6,5,6,7,8,8,9,6],
  #[0,0,0,0,4,4,4,7,7,9,4,4,4,7,9,7,7,9,9,7],
  #[0,1,2,3,4,5,6,7,8,9,4,5,6,7,9,7,8,9,9,8],
  #[0,4,7,9,4,7,9,7,9,9,4,7,9,7,9,7,9,9,9,9],
  #[0,0,0,0,0,0,0,0,0,0,10,10,10,10,10,15,15,15,18,10],
  #[0,0,0,0,1,1,1,2,2,3,10,10,10,11,12,15,15,16,18,11],
  #[0,1,2,3,1,2,3,2,3,3,10,11,12,11,12,15,16,16,18,12],
  #[0,0,0,0,4,4,4,7,7,9,10,10,10,13,14,15,15,17,18,13],
  #[0,4,7,9,4,7,9,7,9,9,10,13,14,13,14,15,17,17,18,14],
  #[0,0,0,0,10,10,10,15,15,18,10,10,10,15,18,15,15,18,18,15],
  #[0,1,2,3,10,11,12,15,16,18,10,11,12,15,18,15,16,18,18,16],
  #[0,4,7,9,10,13,14,15,17,18,10,13,14,15,18,15,17,18,18,17],
  #[0,10,15,18,10,15,18,15,18,18,10,15,18,15,18,15,18,18,18,18],
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
]

/-- Table-driven addition operation on `Semiring20`. -/
def addOp (x y : Semiring20) : Semiring20 :=
  ⟨(addTable.getD x.val.1 #[]).getD y.val.1 0⟩

/-- Table-driven multiplication operation on `Semiring20`. -/
def mulOp (x y : Semiring20) : Semiring20 :=
  ⟨(mulTable.getD x.val.1 #[]).getD y.val.1 0⟩

/-- Additive identity `0` (`s0`) of `Semiring20`. -/
instance : Zero Semiring20 := ⟨s0⟩
/-- Multiplicative identity `1` (`s1`) of `Semiring20`. -/
instance : One Semiring20 := ⟨s1⟩
/-- Table-driven addition on `Semiring20`. -/
instance : Add Semiring20 := ⟨addOp⟩
/-- Table-driven multiplication on `Semiring20`. -/
instance : Mul Semiring20 := ⟨mulOp⟩

private def evalFin4 (x : Fin 20) (i : Fin 4) : Fin 4 :=
  match x.1, i.1 with
  | 0, _ => 0
  | 1, 3 => 1 | 1, _ => 0
  | 2, 3 => 2 | 2, _ => 0
  | 3, 3 => 3 | 3, _ => 0
  | 4, 2 => 1 | 4, 3 => 1 | 4, _ => 0
  | 5, 2 => 1 | 5, 3 => 2 | 5, _ => 0
  | 6, 2 => 1 | 6, 3 => 3 | 6, _ => 0
  | 7, 2 => 2 | 7, 3 => 2 | 7, _ => 0
  | 8, 2 => 2 | 8, 3 => 3 | 8, _ => 0
  | 9, 2 => 3 | 9, 3 => 3 | 9, _ => 0
  | 10, 0 => 0 | 10, _ => 1
  | 11, 1 => 1 | 11, 2 => 1 | 11, 3 => 2 | 11, _ => 0
  | 12, 1 => 1 | 12, 2 => 1 | 12, 3 => 3 | 12, _ => 0
  | 13, 1 => 1 | 13, 2 => 2 | 13, 3 => 2 | 13, _ => 0
  | 14, 1 => 1 | 14, 2 => 3 | 14, 3 => 3 | 14, _ => 0
  | 15, 0 => 0 | 15, _ => 2
  | 16, 1 => 2 | 16, 2 => 2 | 16, 3 => 3 | 16, _ => 0
  | 17, 1 => 2 | 17, 2 => 3 | 17, 3 => 3 | 17, _ => 0
  | 18, 0 => 0 | 18, _ => 3
  | 19, _ => i
  | _, _ => 0

private lemma evalFin4_inj_aux :
    ∀ x y : Fin 20, (∀ i : Fin 4, evalFin4 x i = evalFin4 y i) → x = y := by
  decide +kernel

private lemma toEndo_inj {x y : Semiring20}
    (h : ∀ i : Fin 4, evalFin4 x.val i = evalFin4 y.val i) : x = y := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  exact congrArg Semiring20.mk (evalFin4_inj_aux x y h)

private lemma toEndo_congr {x y : Semiring20} (h : x = y) (i : Fin 4) :
    evalFin4 x.val i = evalFin4 y.val i := by
  rw [h]

private lemma evalFin4_mono (x : Fin 20) : Monotone (evalFin4 x) := by
  have h : ∀ x : Fin 20, ∀ i j : Fin 4, i ≤ j → evalFin4 x i ≤ evalFin4 x j := by
    decide +kernel
  exact h x

private lemma evalFin4_zero_map (x : Fin 20) : evalFin4 x 0 = 0 := by
  have h : ∀ x : Fin 20, evalFin4 x 0 = 0 := by decide +kernel
  exact h x

private lemma evalFin4_s0 (i : Fin 4) : evalFin4 0 i = 0 := rfl

private lemma evalFin4_s1 (i : Fin 4) : evalFin4 19 i = i := by
  fin_cases i <;> rfl

private lemma evalFin4_sr {i : Fin 4} (hi : i ≠ 0) : evalFin4 18 i = 3 := by
  fin_cases i <;> first | exact absurd rfl hi | rfl

private lemma addOp_toEndo :
    ∀ x y : Semiring20, ∀ i : Fin 4,
      evalFin4 (x + y).val i = max (evalFin4 x.val i) (evalFin4 y.val i) := by
  intro x y i
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  fin_cases x <;> revert y i <;> decide +kernel

private lemma mulOp_toEndo :
    ∀ x y : Semiring20, ∀ i : Fin 4,
      evalFin4 (x * y).val i = evalFin4 y.val (evalFin4 x.val i) := by
  intro x y i
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  fin_cases x <;> revert y i <;> decide +kernel

private lemma add_assoc_proof : ∀ a b c : Semiring20, (a + b) + c = a + (b + c) := by
  intro a b c
  refine toEndo_inj fun i ↦ ?_
  simp only [addOp_toEndo, max_assoc]

private lemma add_comm_proof : ∀ a b : Semiring20, a + b = b + a := by
  intro a b
  refine toEndo_inj fun i ↦ ?_
  simp only [addOp_toEndo, max_comm]

private lemma zero_add_proof : ∀ a : Semiring20, 0 + a = a := by
  intro a
  refine toEndo_inj fun i ↦ ?_
  change evalFin4 (s0 + a).val i = evalFin4 a.val i
  simp only [addOp_toEndo, s0, evalFin4_s0, Fin.zero_le, max_eq_right]

private lemma add_zero_proof : ∀ a : Semiring20, a + 0 = a := by
  intro a
  refine toEndo_inj fun i ↦ ?_
  change evalFin4 (a + s0).val i = evalFin4 a.val i
  simp only [addOp_toEndo, s0, evalFin4_s0, Fin.zero_le, max_eq_left]

private lemma mul_assoc_proof : ∀ a b c : Semiring20, (a * b) * c = a * (b * c) := by
  intro a b c
  refine toEndo_inj fun i ↦ ?_
  simp only [mulOp_toEndo]

private lemma one_mul_proof : ∀ a : Semiring20, 1 * a = a := by
  intro a
  refine toEndo_inj fun i ↦ ?_
  change evalFin4 (s1 * a).val i = evalFin4 a.val i
  simp only [mulOp_toEndo, s1, evalFin4_s1]

private lemma mul_one_proof : ∀ a : Semiring20, a * 1 = a := by
  intro a
  refine toEndo_inj fun i ↦ ?_
  change evalFin4 (a * s1).val i = evalFin4 a.val i
  simp only [mulOp_toEndo, s1, evalFin4_s1]

private lemma zero_mul_proof : ∀ a : Semiring20, 0 * a = 0 := by
  intro a
  refine toEndo_inj fun i ↦ ?_
  change evalFin4 (s0 * a).val i = evalFin4 0 i
  simp only [mulOp_toEndo, s0, evalFin4_s0, evalFin4_zero_map]

private lemma mul_zero_proof : ∀ a : Semiring20, a * 0 = 0 := by
  intro a
  refine toEndo_inj fun i ↦ ?_
  change evalFin4 (a * s0).val i = evalFin4 0 i
  simp only [mulOp_toEndo, s0, evalFin4_s0]

private lemma left_distrib_proof : ∀ a b c : Semiring20, a * (b + c) = a * b + a * c := by
  intro a b c
  refine toEndo_inj fun i ↦ ?_
  simp only [mulOp_toEndo, addOp_toEndo]

private lemma right_distrib_proof : ∀ a b c : Semiring20, (a + b) * c = a * c + b * c := by
  intro a b c
  refine toEndo_inj fun i ↦ ?_
  simp only [mulOp_toEndo, addOp_toEndo, (evalFin4_mono c.val).map_max]

/-- Semiring structure on `Semiring20`. -/
instance : Semiring Semiring20 where
  add_assoc := by exact add_assoc_proof
  zero_add := by exact zero_add_proof
  add_zero := by exact add_zero_proof
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm := by exact add_comm_proof
  mul_assoc := by exact mul_assoc_proof
  zero_mul := by exact zero_mul_proof
  mul_zero := by exact mul_zero_proof
  one_mul := by exact one_mul_proof
  mul_one := by exact mul_one_proof
  left_distrib := by exact left_distrib_proof
  right_distrib := by exact right_distrib_proof

/-- `Semiring20` is nontrivial since `0 ≠ 1`. -/
instance : Nontrivial Semiring20 := ⟨⟨0, 1, by decide⟩⟩

/-- Every element of `Semiring20` is additively idempotent. -/
theorem add_idempotent (x : Semiring20) : x + x = x := by
  refine toEndo_inj fun i ↦ ?_
  simp only [addOp_toEndo, max_self]

/-- The element `sr` is additively absorbing in `Semiring20`. -/
lemma sr_absorbing (x : Semiring20) : sr + x = sr ∧ x + sr = sr := by
  refine ⟨toEndo_inj fun i ↦ ?_, toEndo_inj fun i ↦ ?_⟩ <;>
  · by_cases hi : i = 0
    · subst hi
      simp only [evalFin4_zero_map]
    · rw [addOp_toEndo]
      dsimp only [sr]
      rw [evalFin4_sr hi]
      have hle : evalFin4 x.val i ≤ 3 :=
        Fin.le_def.mpr (Nat.lt_succ_iff.mp (evalFin4 x.val i).2)
      first | exact max_eq_left hle | exact max_eq_right hle

private lemma eq_sr_of_eval_one {x : Semiring20} (hx : evalFin4 x.val 1 = 3) : x = sr := by
  refine toEndo_inj fun i ↦ ?_
  fin_cases i
  · exact evalFin4_zero_map x.val
  · exact hx
  · have hle : (3 : Fin 4) ≤ evalFin4 x.val 2 := by
      have hmono : evalFin4 x.val 1 ≤ evalFin4 x.val 2 := evalFin4_mono x.val (by decide)
      rwa [hx] at hmono
    change evalFin4 x.val 2 = 3
    exact Fin.ext (by have := (evalFin4 x.val 2).2; simp only [Fin.le_def] at hle; omega)
  · have hle : (3 : Fin 4) ≤ evalFin4 x.val 3 := by
      have hmono : evalFin4 x.val 1 ≤ evalFin4 x.val 3 := evalFin4_mono x.val (by decide)
      rwa [hx] at hmono
    change evalFin4 x.val 3 = 3
    exact Fin.ext (by have := (evalFin4 x.val 3).2; simp only [Fin.le_def] at hle; omega)

/-- The element `sr` is additively indecomposable in `Semiring20`. -/
lemma sr_indecomposable (x y : Semiring20) : x + y = sr → x = sr ∨ y = sr := by
  intro h
  have h1 := toEndo_congr h 1
  rw [addOp_toEndo] at h1
  change max (evalFin4 x.val 1) (evalFin4 y.val 1) = 3 at h1
  rcases le_total (evalFin4 x.val 1) (evalFin4 y.val 1) with hle | hle
  · rw [max_eq_right hle] at h1
    exact Or.inr (eq_sr_of_eval_one h1)
  · rw [max_eq_left hle] at h1
    exact Or.inl (eq_sr_of_eval_one h1)

/-- Distinct elements of `Semiring20` reduce to `{0, sr}` under two-sided multiplication. -/
lemma nonzero_reduces_to_zero_sr :
    ∀ x y : Semiring20, x ≠ y →
      ∃ a b : Semiring20, (a * x * b = 0 ∧ a * y * b = sr) ∨ (a * x * b = sr ∧ a * y * b = 0) := by
  intro x y hxy
  have hex : ∃ i : Fin 4, evalFin4 x.val i ≠ evalFin4 y.val i := by
    by_contra hall
    push Not at hall
    exact hxy (toEndo_inj hall)
  obtain ⟨i, hi⟩ := hex
  have hi0 : i ≠ 0 := by
    intro h0
    subst h0
    exact hi ((evalFin4_zero_map x.val).trans (evalFin4_zero_map y.val).symm)
  let a : Semiring20 := if i = 1 then sj else if i = 2 then so else sr
  have ha_aux : ∀ i₀ : Fin 4, i₀ ≠ 0 → ∀ j : Fin 4, j ≠ 0 →
      evalFin4 (if i₀ = 1 then sj else if i₀ = 2 then so else sr).val j = i₀ := by
    decide
  have ha : ∀ j : Fin 4, j ≠ 0 → evalFin4 a.val j = i := ha_aux i hi0
  let u := evalFin4 x.val i
  let v := evalFin4 y.val i
  let m : Fin 4 := min u v
  have hm3 : m.1 < 3 := by
    have hle1 : m ≤ u := min_le_left u v
    have hle2 : m ≤ v := min_le_right u v
    have hlt : m < u ∨ m < v := by
      rcases eq_or_lt_of_le hle1 with h1 | h1
      · right
        have huv : u ≤ v := by rw [← h1]; exact hle2
        exact h1 ▸ lt_of_le_of_ne huv hi
      · left; exact h1
    rcases hlt with h1 | h2
    · have := u.2; simp only [Fin.lt_def] at h1; omega
    · have := v.2; simp only [Fin.lt_def] at h2; omega
  let b : Semiring20 := if m = 0 then sr else if m = 1 then si else sc
  have hb_le_aux : ∀ m₀ : Fin 4, m₀.1 < 3 → ∀ t : Fin 4, t ≤ m₀ →
      evalFin4 (if m₀ = 0 then sr else if m₀ = 1 then si else sc).val t = 0 := by
    decide
  have hb_le : ∀ t : Fin 4, t ≤ m → evalFin4 b.val t = 0 := hb_le_aux m hm3
  have hb_gt_aux : ∀ m₀ : Fin 4, m₀.1 < 3 → ∀ t : Fin 4, m₀ < t →
      evalFin4 (if m₀ = 0 then sr else if m₀ = 1 then si else sc).val t = 3 := by
    decide
  have hb_gt : ∀ t : Fin 4, m < t → evalFin4 b.val t = 3 := hb_gt_aux m hm3
  refine ⟨a, b, ?_⟩
  rcases lt_trichotomy u v with huv | huv | hvu
  · left
    have hmu : m = u := min_eq_left (le_of_lt huv)
    have hmv : m < v := hmu ▸ huv
    refine ⟨toEndo_inj fun j ↦ ?_, toEndo_inj fun j ↦ ?_⟩
    · by_cases hj : j = 0
      · subst hj; exact evalFin4_zero_map _
      · simp only [mulOp_toEndo, ha j hj]
        exact (hb_le u (le_of_eq hmu.symm)).trans (evalFin4_s0 j).symm
    · by_cases hj : j = 0
      · subst hj; exact evalFin4_zero_map _
      · simp only [mulOp_toEndo, ha j hj]
        exact (hb_gt v hmv).trans (evalFin4_sr hj).symm
  · exact absurd huv hi
  · right
    have hmv : m = v := min_eq_right (le_of_lt hvu)
    have hmu : m < u := hmv ▸ hvu
    refine ⟨toEndo_inj fun j ↦ ?_, toEndo_inj fun j ↦ ?_⟩
    · by_cases hj : j = 0
      · subst hj; exact evalFin4_zero_map _
      · simp only [mulOp_toEndo, ha j hj]
        exact (hb_gt u hmu).trans (evalFin4_sr hj).symm
    · by_cases hj : j = 0
      · subst hj; exact evalFin4_zero_map _
      · simp only [mulOp_toEndo, ha j hj]
        exact (hb_le v (le_of_eq hmv.symm)).trans (evalFin4_s0 j).symm

end Semiring20

/-- `Semiring20` is additively irreducible (`r` is an additively indecomposable absorbing
element). -/
theorem semiring20_irreducible : IsIrreducibleSemigroup Semiring20 :=
  irreducible_of_indecomposable_absorbing Semiring20.sr
    Semiring20.sr_indecomposable Semiring20.sr_absorbing

/-- `Semiring20` is additively zero-irreducible (`IsAddZeroIrreducible Semiring20`). -/
theorem semiring20_addZeroIrreducible : IsAddZeroIrreducible Semiring20 :=
  addZeroIrreducible_of_indecomposable_absorbing Semiring20.sr
    Semiring20.sr_indecomposable Semiring20.sr_absorbing

/-- `Semiring20` is congruence-simple (`IsSimpleOrder (RingCon Semiring20)`). -/
theorem semiring20_congruence_simple : IsCongruenceSimple Semiring20 := by
  refine IsSimpleOrder.mk' fun c ↦ ?_
  by_cases hbot : c = ⊥
  · exact Or.inr hbot
  · left
    have hex : ∃ x y : Semiring20, x ≠ y ∧ c x y := by
      by_contra hall
      push Not at hall
      apply hbot
      ext x y
      change c x y ↔ x = y
      exact ⟨fun h ↦ by_contra fun hne ↦ hall x y hne h, fun h ↦ h ▸ c.refl x⟩
    obtain ⟨x, y, hxy, hcxy⟩ := hex
    obtain ⟨a, b, hred⟩ := Semiring20.nonzero_reduces_to_zero_sr x y hxy
    have h0r : c 0 Semiring20.sr := by
      have hmul := c.mul (c.mul (c.refl a) hcxy) (c.refl b)
      rcases hred with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at hmul
      · rw [h1, h2] at hmul
        exact c.symm hmul
    have hall_r : ∀ z : Semiring20, c z Semiring20.sr := by
      intro z
      have hadd := c.add h0r (c.refl z)
      rw [zero_add, (Semiring20.sr_absorbing z).1] at hadd
      exact hadd
    ext u v
    change c u v ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ c.trans (hall_r u) (c.symm (hall_r v))⟩

/-- The center of `Semiring20` consists solely of `0` and `1`. -/
theorem semiring20_center_eq_zero_one :
    ∀ c ∈ Subsemiring.center Semiring20, c = 0 ∨ c = 1 := by
  intro c hc
  have hcomm := Subsemiring.mem_center_iff.mp hc
  have h10 := Semiring20.toEndo_congr (hcomm Semiring20.sj).symm 1
  have h15 := Semiring20.toEndo_congr (hcomm Semiring20.so).symm 1
  have h18 := Semiring20.toEndo_congr (hcomm Semiring20.sr).symm 1
  rw [Semiring20.mulOp_toEndo, Semiring20.mulOp_toEndo] at h10 h15 h18
  change Semiring20.evalFin4 10 (Semiring20.evalFin4 c.val 1) =
    Semiring20.evalFin4 c.val (Semiring20.evalFin4 10 1) at h10
  change Semiring20.evalFin4 15 (Semiring20.evalFin4 c.val 1) =
    Semiring20.evalFin4 c.val (Semiring20.evalFin4 15 1) at h15
  change Semiring20.evalFin4 18 (Semiring20.evalFin4 c.val 1) =
    Semiring20.evalFin4 c.val (Semiring20.evalFin4 18 1) at h18
  by_cases hc1 : Semiring20.evalFin4 c.val 1 = 0
  · left
    refine Semiring20.toEndo_inj fun i ↦ ?_
    fin_cases i
    · exact Semiring20.evalFin4_zero_map c.val
    · exact hc1
    · change Semiring20.evalFin4 c.val (Semiring20.evalFin4 15 1) = 0
      rw [← h15, hc1]; rfl
    · change Semiring20.evalFin4 c.val (Semiring20.evalFin4 18 1) = 0
      rw [← h18, hc1]; rfl
  · right
    refine Semiring20.toEndo_inj fun i ↦ ?_
    have he10 : Semiring20.evalFin4 10 (Semiring20.evalFin4 c.val 1) = 1 := by
      generalize Semiring20.evalFin4 c.val 1 = v at hc1
      fin_cases v <;> first | exact absurd rfl hc1 | rfl
    have he15 : Semiring20.evalFin4 15 (Semiring20.evalFin4 c.val 1) = 2 := by
      generalize Semiring20.evalFin4 c.val 1 = v at hc1
      fin_cases v <;> first | exact absurd rfl hc1 | rfl
    have he18 : Semiring20.evalFin4 18 (Semiring20.evalFin4 c.val 1) = 3 := by
      generalize Semiring20.evalFin4 c.val 1 = v at hc1
      fin_cases v <;> first | exact absurd rfl hc1 | rfl
    fin_cases i
    · exact Semiring20.evalFin4_zero_map c.val
    · change Semiring20.evalFin4 c.val 1 = Semiring20.evalFin4 19 1
      exact (h10.symm.trans he10).trans (Semiring20.evalFin4_s1 1).symm
    · change Semiring20.evalFin4 c.val 2 = Semiring20.evalFin4 19 2
      exact (h15.symm.trans he15).trans (Semiring20.evalFin4_s1 2).symm
    · change Semiring20.evalFin4 c.val 3 = Semiring20.evalFin4 19 3
      exact (h18.symm.trans he18).trans (Semiring20.evalFin4_s1 3).symm

/-- The only invertible element of `Semiring20` is `1`. -/
theorem semiring20_isUnit_iff_eq_one (x : Semiring20) : IsUnit x ↔ x = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x', y, hxy, _⟩, rfl⟩
    have hcomp : ∀ i : Fin 4, Semiring20.evalFin4 y.val (Semiring20.evalFin4 x'.val i) = i := by
      intro i
      have hi := Semiring20.toEndo_congr hxy i
      rw [Semiring20.mulOp_toEndo] at hi
      exact hi.trans (Semiring20.evalFin4_s1 i)
    have hinj : Function.Injective (Semiring20.evalFin4 x'.val) := by
      intro i₁ i₂ h
      have := congrArg (Semiring20.evalFin4 y.val) h
      rwa [hcomp i₁, hcomp i₂] at this
    have h0 : Semiring20.evalFin4 x'.val 0 = 0 := Semiring20.evalFin4_zero_map x'.val
    have hmono := Semiring20.evalFin4_mono x'.val
    have h01 : Semiring20.evalFin4 x'.val 0 < Semiring20.evalFin4 x'.val 1 :=
      lt_of_le_of_ne (hmono (by decide)) (fun h ↦ by cases hinj h)
    have h12 : Semiring20.evalFin4 x'.val 1 < Semiring20.evalFin4 x'.val 2 :=
      lt_of_le_of_ne (hmono (by decide)) (fun h ↦ by cases hinj h)
    have h23 : Semiring20.evalFin4 x'.val 2 < Semiring20.evalFin4 x'.val 3 :=
      lt_of_le_of_ne (hmono (by decide)) (fun h ↦ by cases hinj h)
    refine Semiring20.toEndo_inj fun i ↦ ?_
    have hv1 : (Semiring20.evalFin4 x'.val 1).1 = 1 := by
      have := (Semiring20.evalFin4 x'.val 3).2
      rw [h0] at h01
      simp only [Fin.lt_def] at h01 h12 h23
      omega
    have hv2 : (Semiring20.evalFin4 x'.val 2).1 = 2 := by
      have := (Semiring20.evalFin4 x'.val 3).2
      rw [h0] at h01
      simp only [Fin.lt_def] at h01 h12 h23
      omega
    have hv3 : (Semiring20.evalFin4 x'.val 3).1 = 3 := by
      have := (Semiring20.evalFin4 x'.val 3).2
      rw [h0] at h01
      simp only [Fin.lt_def] at h01 h12 h23
      omega
    fin_cases i
    · exact h0
    · exact Fin.ext hv1
    · exact Fin.ext hv2
    · exact Fin.ext hv3
  · rintro rfl
    exact isUnit_one

/-- Direct instantiation of the Kendziorra–Schmidt–Zumbrägel invertibility characterization on
`Semiring20`: a square matrix over `Semiring20` is invertible if and only if it is a generalized
permutation matrix. -/
theorem semiring20_ksz_invertible_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) Semiring20) :
    IsUnit A ↔ IsGenPermMatrix A :=
  isUnit_iff_isGenPermMatrix Semiring20.add_idempotent semiring20_addZeroIrreducible A

end Semiring20Def

section BlockUpperTriangular

/-- A block matrix indexed by `(i : Fin k) × Fin (sizes i)` is **block upper triangular** if all
blocks strictly below the block diagonal (`j < i`) are zero. -/
def IsBlockUpperTriangular {R : Type*} [Zero R] {k : ℕ} (sizes : Fin k → ℕ)
    (M : Matrix ((i : Fin k) × Fin (sizes i)) ((i : Fin k) × Fin (sizes i)) R) : Prop :=
  ∀ (i j : Fin k), j < i → ∀ (u : Fin (sizes i)) (v : Fin (sizes j)), M ⟨i, u⟩ ⟨j, v⟩ = 0

/-- The `(i, i)` diagonal block of a block matrix. -/
def diagBlock {R : Type*} {k : ℕ} {sizes : Fin k → ℕ}
    (M : Matrix ((i : Fin k) × Fin (sizes i)) ((i : Fin k) × Fin (sizes i)) R) (i : Fin k) :
    Matrix (Fin (sizes i)) (Fin (sizes i)) R :=
  fun u v ↦ M ⟨i, u⟩ ⟨i, v⟩

/-- The product of two block upper triangular matrices is block upper triangular. -/
theorem blockUpperTriangular_mul {R : Type*} [Semiring R] {k : ℕ} {sizes : Fin k → ℕ}
    {A B : Matrix ((i : Fin k) × Fin (sizes i)) ((i : Fin k) × Fin (sizes i)) R}
    (hA : IsBlockUpperTriangular sizes A) (hB : IsBlockUpperTriangular sizes B) :
    IsBlockUpperTriangular sizes (A * B) := by
  intro i j hij u v
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rcases lt_or_ge idx.1 i with h1 | h2
  · rw [hA i idx.1 h1 u idx.2, zero_mul]
  · have h3 : j < idx.1 := lt_of_lt_of_le hij h2
    rw [hB idx.1 j h3 idx.2 v, mul_zero]

/-- Diagonal blocks of a product of block upper triangular matrices are the products of the
corresponding diagonal blocks. -/
theorem blockUpperTriangular_mul_diag {R : Type*} [Semiring R] {k : ℕ} {sizes : Fin k → ℕ}
    {A B : Matrix ((i : Fin k) × Fin (sizes i)) ((i : Fin k) × Fin (sizes i)) R}
    (hA : IsBlockUpperTriangular sizes A) (hB : IsBlockUpperTriangular sizes B) (i : Fin k) :
    diagBlock (A * B) i = diagBlock A i * diagBlock B i := by
  ext u v
  simp only [diagBlock, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · rw [hA i j hlt u w, zero_mul]
    · exact absurd rfl hji
    · rw [hB j i hgt w v, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Powers of a block upper triangular matrix remain block upper triangular, and their diagonal
blocks are the corresponding powers of the original diagonal blocks. -/
theorem blockUpperTriangular_pow_diag {R : Type*} [Semiring R] {k : ℕ} {sizes : Fin k → ℕ}
    {M : Matrix ((i : Fin k) × Fin (sizes i)) ((i : Fin k) × Fin (sizes i)) R}
    (hM : IsBlockUpperTriangular sizes M) (s : ℕ) :
    IsBlockUpperTriangular sizes (M ^ s) ∧
      ∀ i : Fin k, diagBlock (M ^ s) i = diagBlock M i ^ s := by
  induction s with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j hij u v
      have hne : (⟨i, u⟩ : (i : Fin k) × Fin (sizes i)) ≠ ⟨j, v⟩ := by
        intro h
        cases h
        omega
      simp [hne]
    · intro i
      ext u v
      simp [diagBlock, Matrix.one_apply]
  | succ s ih =>
    rcases ih with ⟨hpow, hdiag⟩
    refine ⟨?_, ?_⟩
    · rw [pow_succ]
      exact blockUpperTriangular_mul hpow hM
    · intro i
      rw [pow_succ, blockUpperTriangular_mul_diag hpow hM i, hdiag i, pow_succ]

/-- Cyclic shift permutation matrix `T_m` of size `m × m` over a semiring `R`. -/
def cyclicPermMatrix (R : Type*) [Semiring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if (i.1 + 1) % m = j.1 then 1 else 0

/-- Entry formula for powers of the cyclic shift permutation matrix `cyclicPermMatrix R m`. -/
lemma cyclicPermMatrix_pow_apply {R : Type*} [Semiring R] {m : ℕ} (hm : 0 < m)
    (s : ℕ) (i j : Fin m) :
    (cyclicPermMatrix R m ^ s) i j = if (i.1 + s) % m = j.1 then 1 else 0 := by
  induction s generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [Nat.add_zero, Nat.mod_eq_of_lt i.2, Fin.ext_iff]
  | succ s ih =>
    rw [pow_succ, Matrix.mul_apply]
    let mid : Fin m := ⟨(i.1 + s) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single mid]
    · rw [ih]
      have hstep : ((i.1 + s) % m + 1) % m = (i.1 + (s + 1)) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simp [mid, cyclicPermMatrix, hstep]
    · intro b _ hb
      rw [ih]
      have hb' : (i.1 + s) % m ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
      simp [hb']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- A power `cyclicPermMatrix R m ^ s` equals `1` if and only if `m ∣ s`. -/
lemma cyclicPermMatrix_pow_eq_one_iff {R : Type*} [Semiring R] [Nontrivial R] {m : ℕ}
    (hm : 2 ≤ m) (s : ℕ) :
    cyclicPermMatrix R m ^ s = 1 ↔ m ∣ s := by
  constructor
  · intro h
    have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [cyclicPermMatrix_pow_apply (by omega), Matrix.one_apply_eq] at h0
    simp only [Nat.zero_add] at h0
    split_ifs at h0 with hmod
    · exact Nat.dvd_of_mod_eq_zero hmod
    · exact absurd h0.symm one_ne_zero
  · rintro ⟨q, rfl⟩
    ext i j
    rw [cyclicPermMatrix_pow_apply (by omega), Matrix.one_apply]
    have hmod : (i.1 + m * q) % m = i.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    rw [hmod]
    simp [Fin.ext_iff]

/-- Every cyclic shift permutation matrix of positive size is invertible. -/
lemma cyclicPermMatrix_isUnit {R : Type*} [Semiring R] {m : ℕ} (hm : 0 < m) :
    IsUnit (cyclicPermMatrix R m) := by
  refine ⟨⟨cyclicPermMatrix R m, (cyclicPermMatrix R m).transpose, ?_, ?_⟩, rfl⟩
  · ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    let w : Fin m := ⟨(u.1 + 1) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single w]
    · by_cases huv : u = v
      · subst huv; simp [w, cyclicPermMatrix]
      · have hne_mod : (v.1 + 1) % m ≠ (u.1 + 1) % m := by
          intro hmod
          apply huv
          ext
          have hlt_u : u.1 < m := u.2
          have hlt_v : v.1 < m := v.2
          rcases le_or_gt u.1 v.1 with hle | hgt
          · have hdiv : m ∣ (v.1 + 1) - (u.1 + 1) :=
              (Nat.modEq_iff_dvd' (by omega : u.1 + 1 ≤ v.1 + 1)).mp hmod.symm
            have hdiff_lt : (v.1 + 1) - (u.1 + 1) < m := by omega
            have hle_d : m ≤ (v.1 + 1) - (u.1 + 1) := Nat.le_of_dvd (by omega) hdiv
            omega
          · have hdiv : m ∣ (u.1 + 1) - (v.1 + 1) :=
              (Nat.modEq_iff_dvd' (by omega : v.1 + 1 ≤ u.1 + 1)).mp hmod
            have hdiff_lt : (u.1 + 1) - (v.1 + 1) < m := by omega
            have hle_d : m ≤ (u.1 + 1) - (v.1 + 1) := Nat.le_of_dvd (by omega) hdiv
            omega
        simp [w, cyclicPermMatrix, huv, hne_mod]
    · intro b _ hb
      have hb' : (u.1 + 1) % m ≠ b.1 := fun h ↦ hb (Fin.ext h.symm)
      simp [cyclicPermMatrix, hb']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · ext u v
    rw [Matrix.mul_apply, Matrix.one_apply]
    let w : Fin m := ⟨(u.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩
    have hw_step : (w.1 + 1) % m = u.1 := by
      dsimp [w]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : u.1 + (m - 1) + 1 = u.1 + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
    rw [Finset.sum_eq_single w]
    · by_cases huv : u = v
      · subst huv; simp [cyclicPermMatrix, hw_step]
      · have huv' : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
        simp [cyclicPermMatrix, hw_step, huv, huv']
    · intro b _ hb
      have hb' : (b.1 + 1) % m ≠ u.1 := by
        intro h
        apply hb
        ext
        dsimp [w]
        have hlt_b : b.1 < m := b.2
        have h1 : ((b.1 + 1) % m + (m - 1)) % m = b.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : b.1 + 1 + (m - 1) = b.1 + m := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_b]
        rw [h] at h1
        exact h1.symm
      simp [cyclicPermMatrix, hb']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Block upper triangular cyclic-diagonal order bound**: any block upper triangular matrix
over a finite nontrivial semiring `R` whose diagonal blocks are cyclic permutation matrices of
positive sizes `sizes i` has multiplicative order at least `Finset.univ.lcm sizes`. -/
theorem blockUpperTriangular_cyclic_order_ge_lcm {R : Type*} [Semiring R] [Nontrivial R]
    [Finite R] {k : ℕ} (sizes : Fin k → ℕ) (hsizes : ∀ i, 1 ≤ sizes i)
    (M : Matrix ((i : Fin k) × Fin (sizes i)) ((i : Fin k) × Fin (sizes i)) R)
    (hupper : IsBlockUpperTriangular sizes M)
    (hdiag : ∀ i : Fin k, diagBlock M i = cyclicPermMatrix R (sizes i)) :
    Finset.univ.lcm sizes ≤ elemOrder M := by
  obtain ⟨k₀, hkm, heq⟩ := elemOrder_spec M
  set mOrd := elemOrder M
  have hdvd : ∀ i : Fin k, sizes i ∣ (mOrd - k₀) := by
    intro i
    rcases eq_or_lt_of_le (hsizes i) with h1 | hgt1
    · rw [← h1]
      exact one_dvd _
    · have hdiag_eq : diagBlock (M ^ k₀) i = diagBlock (M ^ mOrd) i := by
        ext u v
        exact congrFun (congrFun heq ⟨i, u⟩) ⟨i, v⟩
      rw [(blockUpperTriangular_pow_diag hupper k₀).2 i,
        (blockUpperTriangular_pow_diag hupper mOrd).2 i, hdiag i] at hdiag_eq
      have hpow_split : cyclicPermMatrix R (sizes i) ^ mOrd =
          cyclicPermMatrix R (sizes i) ^ k₀ * cyclicPermMatrix R (sizes i) ^ (mOrd - k₀) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkm)]
      have hunit : IsUnit (cyclicPermMatrix R (sizes i) ^ k₀) :=
        IsUnit.pow k₀ (cyclicPermMatrix_isUnit (hsizes i))
      have hpow_one : cyclicPermMatrix R (sizes i) ^ (mOrd - k₀) = 1 := by
        apply hunit.mul_left_cancel
        rw [mul_one, ← hpow_split, hdiag_eq]
      exact (cyclicPermMatrix_pow_eq_one_iff hgt1 (mOrd - k₀)).mp hpow_one
  have hlcm : Finset.univ.lcm sizes ∣ (mOrd - k₀) := Finset.lcm_dvd fun i _ ↦ hdvd i
  have hpos : 0 < mOrd - k₀ := Nat.sub_pos_of_lt hkm
  have hle : Finset.univ.lcm sizes ≤ mOrd - k₀ := Nat.le_of_dvd hpos hlcm
  omega

end BlockUpperTriangular

section WorkedExamples

open Semiring20

/-- The modified upper-triangular `6 × 6` matrix over `Semiring20`. -/
def ex225Upper : Matrix (Fin 6) (Fin 6) Semiring20 :=
  Matrix.of ![![s0, s1, s0, s0, s0, s0],
              ![s1, s0, s1, sr, sb, sl],
              ![s0, s0, s0, s1, s0, se],
              ![s0, s0, s0, s0, s1, s0],
              ![s0, s0, s1, s0, s0, s0],
              ![s0, s0, s0, s0, s0, s1]]

/-- The `6 × 6` generalized permutation matrix `P` over `Semiring20`. -/
def ex225Perm : Matrix (Fin 6) (Fin 6) Semiring20 :=
  Matrix.of ![![s1, s0, s0, s0, s0, s0],
              ![s0, s0, s1, s0, s0, s0],
              ![s0, s0, s0, s1, s0, s0],
              ![s0, s1, s0, s0, s0, s0],
              ![s0, s0, s0, s0, s1, s0],
              ![s0, s0, s0, s0, s0, s1]]

/-- The conjugated `6 × 6` output matrix over `Semiring20`. -/
def ex225Output : Matrix (Fin 6) (Fin 6) Semiring20 :=
  Matrix.of ![![s0, s0, s0, s1, s0, s0],
              ![s0, s0, s1, s0, s0, se],
              ![s0, s0, s0, s0, s1, s0],
              ![s1, s1, sr, s0, sb, sl],
              ![s0, s1, s0, s0, s0, s0],
              ![s0, s0, s0, s0, s0, s1]]

/-- The `6 × 6` permutation matrix `ex225Perm` is a generalized permutation matrix. -/
theorem ex225Perm_isGenPerm : IsGenPermMatrix ex225Perm := by
  refine ⟨?_, ?_, fun i j hij ↦ ?_⟩
  · intro i
    fin_cases i
    · exact ⟨0, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj⟩
    · exact ⟨2, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj⟩
    · exact ⟨3, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj⟩
    · exact ⟨1, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj⟩
    · exact ⟨4, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj⟩
    · exact ⟨5, by decide, fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj⟩
  · intro j
    fin_cases j
    · exact ⟨0, by decide, fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi⟩
    · exact ⟨3, by decide, fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi⟩
    · exact ⟨1, by decide, fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi⟩
    · exact ⟨2, by decide, fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi⟩
    · exact ⟨4, by decide, fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi⟩
    · exact ⟨5, by decide, fun i hi ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi⟩
  · have hone : ex225Perm i j = 1 := by
      revert hij
      fin_cases i <;> fin_cases j <;> decide
    rw [hone]
    exact isUnit_one

/-- Verification that `ex225Perm` is orthogonal and conjugates `ex225Upper` to `ex225Output`. -/
theorem ex225_conjugation_eq :
    ex225Perm * ex225Upper * ex225Perm.transpose = ex225Output ∧
      ex225Perm * ex225Perm.transpose = 1 ∧ ex225Perm.transpose * ex225Perm = 1 := by
  have hs0 : s0 = (0 : Semiring20) := rfl
  have hs1 : s1 = (1 : Semiring20) := rfl
  have hmid : ex225Perm * ex225Upper =
      Matrix.of ![![s0, s1, s0, s0, s0, s0],
                  ![s0, s0, s0, s1, s0, se],
                  ![s0, s0, s0, s0, s1, s0],
                  ![s1, s0, s1, sr, sb, sl],
                  ![s0, s0, s1, s0, s0, s0],
                  ![s0, s0, s0, s0, s0, s1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six, ex225Perm, ex225Upper, hs0, hs1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmid]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six, ex225Perm, ex225Output, hs0, hs1]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six, ex225Perm, hs0, hs1]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_six, ex225Perm, hs0, hs1]

/-- Cyclic shift permutation matrix `T_m` of size `m × m` over `Semiring20`. -/
def cyclicBlock (m : ℕ) : Matrix (Fin m) (Fin m) Semiring20 :=
  cyclicPermMatrix Semiring20 m

/-- Entry formula for powers of the `Semiring20` cyclic shift matrix `cyclicBlock m`. -/
lemma cyclicBlock_pow_apply {m : ℕ} (hm : 0 < m) (s : ℕ) (i j : Fin m) :
    (cyclicBlock m ^ s) i j = if (i.1 + s) % m = j.1 then 1 else 0 :=
  cyclicPermMatrix_pow_apply hm s i j

/-- A power `cyclicBlock m ^ s` over `Semiring20` equals `1` if and only if `m ∣ s`. -/
lemma cyclicBlock_pow_eq_one_iff {m : ℕ} (hm : 2 ≤ m) (s : ℕ) :
    cyclicBlock m ^ s = 1 ↔ m ∣ s :=
  cyclicPermMatrix_pow_eq_one_iff hm s

/-- Block sizes `[8, 5, 7]` of sum `20` and least common multiple `280` (a `20 × 20` instance of
the block upper triangular construction). -/
def ex226Sizes : Fin 3 → ℕ := ![8, 5, 7]

/-- The `20 × 20` block diagonal matrix `diag(T_8, T_5, T_7)`. -/
def ex226BlockDiag :
    Matrix ((i : Fin 3) × Fin (ex226Sizes i)) ((i : Fin 3) × Fin (ex226Sizes i)) Semiring20 :=
  Matrix.of fun a b ↦
    if h : a.1 = b.1 then cyclicBlock (ex226Sizes a.1) a.2 (h ▸ b.2) else 0

/-- The `20 × 20` block diagonal matrix `ex226BlockDiag` is block upper triangular. -/
theorem ex226BlockDiag_isBlockUpperTriangular :
    IsBlockUpperTriangular ex226Sizes ex226BlockDiag := by
  intro i j hij u v
  have hne : i ≠ j := ne_of_gt hij
  simp [ex226BlockDiag, hne]

/-- Every block upper triangular `20 × 20` matrix over `Semiring20` with diagonal blocks
`T_8, T_5, T_7` has multiplicative order at least `lcm(8, 5, 7) = 280`. -/
theorem ex226_order_ge_280
    (M : Matrix ((i : Fin 3) × Fin (ex226Sizes i)) ((i : Fin 3) × Fin (ex226Sizes i)) Semiring20)
    (hupper : IsBlockUpperTriangular ex226Sizes M)
    (hdiag : ∀ i : Fin 3, diagBlock M i = cyclicBlock (ex226Sizes i)) :
    280 ≤ elemOrder M := by
  have hlcm : Finset.univ.lcm ex226Sizes = 280 := by decide
  rw [← hlcm]
  exact blockUpperTriangular_cyclic_order_ge_lcm ex226Sizes
    (fun i ↦ by fin_cases i <;> decide) M hupper hdiag

end WorkedExamples

end Papers.arxiv_2505_00664
