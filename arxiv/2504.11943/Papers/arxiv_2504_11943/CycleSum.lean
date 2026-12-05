module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2504_11943.FuncDigraph

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Semiring of Sums of Cycles and its Functional Digraph Realization

Formalization of the formal semiring $\mathbb{S}$ of sums of cycles (`CycleSum`), its arithmetic
operations, support, vertex count, partial order, and its size-preserving semiring isomorphism
`CycleSum.toFuncDigraphRingEquiv` onto `FuncDigraph.cycleSubsemiring` from Sections 1 and 2 of
`2026-01-07_div_R1.tex`.

## Main declarations

- `CycleSum`: formal sums of cycles $A = \sum_{\ell \ge 1} A(\ell) C_\ell$ with finite support,
  equipped with `CommSemiring`, `IsCancelAdd`, `NoZeroDivisors`, `PartialOrder`, and `OrderedSub`.
- `CycleSum.coeff`, `CycleSum.cycle`: multiplicity $A(\ell)$ and single cycle $C_\ell$.
- `CycleSum.cycle_mul_cycle`: $C_a C_b = \gcd(a, b) C_{\mathrm{lcm}(a, b)}$.
- `CycleSum.mul_coeff_mul`, `CycleSum.coeff_mul`: multiplication formula.
- `CycleSum.support`: finite set $L(A)$ of cycle lengths in $A$.
- `CycleSum.size`, `CycleSum.size_def`: vertex count $|A| = \sum_{\ell \in L(A)} \ell A(\ell)$.
- `CycleSum.isUnit_iff`, `CycleSum.natCast_injective`: units and injectivity of `ℕ → CycleSum`.
- `CycleSum.le_iff_coeff`, `CycleSum.coeff_tsub`, `CycleSum.add_tsub_cancel_of_le`,
  `CycleSum.tsub_add_cancel_of_le`, `CycleSum.size_tsub`: coefficientwise order and subtraction.
- `CycleSum.toFuncDigraphRingEquiv`, `CycleSum.size_toFuncDigraph`: size-preserving semiring
  isomorphism `CycleSum ≃+* FuncDigraph.cycleSubsemiring`.

## Source correspondence

- Section 1 (`lines 189-245`): `CycleSum` ($\mathbb{S}$), `CycleSum.cycle_mul_cycle`,
  `CycleSum.toFuncDigraphRingEquiv`, `CycleSum.size_toFuncDigraph`, `CycleSum.natCast_injective`.
- Section 2 (`lines 400-416`): `CycleSum.size_def`,
  `CycleSum.mul_coeff_mul` and `CycleSum.coeff_mul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_11943

/-! ### Section 1 & 2: Sums of Cycles -/

/-- The semiring $\mathbb{S}$ of formal sums of cycles $A = \sum_{\ell \ge 1} A(\ell) C_\ell$
with finite support. -/
@[ext]
structure CycleSum where
  /-- Construct a sum of cycles from a finitely supported multiplicity function on `ℕ+`. -/
  ofFinsupp ::
  /-- Underlying multiplicity function on positive cycle lengths `ℕ+`. -/
  toFinsupp : ℕ+ →₀ ℕ
  deriving DecidableEq

namespace CycleSum

private lemma pnat_eta (p : ℕ+) : Nat.toPNat p p.pos = p := Subtype.ext rfl

private lemma pnat_mk_inj {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.toPNat a ha = Nat.toPNat b hb ↔ a = b :=
  ⟨fun h ↦ congrArg PNat.val h, fun h ↦ Subtype.ext h⟩

/-- Multiplicity $A(\ell)$ of cycles of length $\ell$ in `A`, returning `0` at `l = 0`. -/
def coeff (A : CycleSum) (l : ℕ) : ℕ :=
  if hl : 0 < l then A.toFinsupp (Nat.toPNat l hl) else 0

/-- Explicit definition of `CycleSum.coeff`. -/
theorem coeff_def (A : CycleSum) (l : ℕ) :
    A.coeff l = if hl : 0 < l then A.toFinsupp (Nat.toPNat l hl) else 0 :=
  rfl

/-- Cycle multiplicity at length `0` is `0`. -/
@[simp]
theorem coeff_zero_right (A : CycleSum) : A.coeff 0 = 0 := by
  simp [coeff]

/-- Cycle multiplicity at a positive natural `p : ℕ+` agrees with `toFinsupp p`. -/
@[simp]
theorem coeff_pnat (A : CycleSum) (p : ℕ+) : A.coeff p = A.toFinsupp p := by
  simp only [coeff, p.pos, ↓reduceDIte, pnat_eta]

/-- Two sums of cycles are equal if they have the same multiplicity at every positive length. -/
theorem ext_coeff {A B : CycleSum} (h : ∀ l : ℕ, l ≠ 0 → A.coeff l = B.coeff l) : A = B := by
  apply CycleSum.ext
  ext p
  rw [← coeff_pnat A p, ← coeff_pnat B p]
  exact h p p.ne_zero

/-- Two sums of cycles are equal if they have the same multiplicity at every natural number. -/
theorem ext_coeff_all {A B : CycleSum} (h : ∀ l : ℕ, A.coeff l = B.coeff l) : A = B :=
  ext_coeff fun l _ ↦ h l

/-- Empty sum of cycles `0 : CycleSum`. -/
noncomputable instance : Zero CycleSum := ⟨⟨0⟩⟩

/-- Pointwise multiplicity addition on `CycleSum`. -/
noncomputable instance : Add CycleSum := ⟨fun A B ↦ ⟨A.toFinsupp + B.toFinsupp⟩⟩

/-- A single cycle $C_\ell$ of length $\ell$ (equal to `0` when $\ell = 0$). -/
noncomputable def cycle (l : ℕ) : CycleSum :=
  if hl : 0 < l then ⟨Finsupp.single (Nat.toPNat l hl) 1⟩ else 0

/-- `cycle 0` is `0`. -/
@[simp]
theorem cycle_zero : cycle 0 = 0 := by
  simp [cycle]

/-- Multiplicative identity `1 = C_1` in `CycleSum`. -/
noncomputable instance : One CycleSum := ⟨cycle 1⟩

/-- Direct-product multiplication on `CycleSum`. -/
noncomputable instance : Mul CycleSum :=
  ⟨fun A B ↦ ⟨A.toFinsupp.sum fun a ca ↦ B.toFinsupp.sum fun b cb ↦
    Finsupp.single (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos))
      (Nat.gcd a b * ca * cb)⟩⟩

private lemma toFinsupp_zero : (0 : CycleSum).toFinsupp = 0 := rfl

private lemma toFinsupp_add (A B : CycleSum) :
    (A + B).toFinsupp = A.toFinsupp + B.toFinsupp := rfl

private lemma toFinsupp_one : (1 : CycleSum).toFinsupp = Finsupp.single 1 1 := by
  change (cycle 1).toFinsupp = Finsupp.single 1 1
  simp only [cycle, Nat.zero_lt_one, ↓reduceDIte]
  rfl

private lemma toFinsupp_mul_def (A B : CycleSum) :
    (A * B).toFinsupp = A.toFinsupp.sum fun a ca ↦ B.toFinsupp.sum fun b cb ↦
      Finsupp.single (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos))
        (Nat.gcd a b * ca * cb) :=
  rfl

private lemma mul_single_single (a b : ℕ+) (ca cb : ℕ) :
    ofFinsupp (Finsupp.single a ca) * ofFinsupp (Finsupp.single b cb) =
      ofFinsupp (Finsupp.single (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos))
        (Nat.gcd a b * ca * cb)) := by
  apply CycleSum.ext
  rw [toFinsupp_mul_def]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma zero_mul_aux (A : CycleSum) : 0 * A = 0 := by
  apply CycleSum.ext
  rw [toFinsupp_mul_def, toFinsupp_zero, Finsupp.sum_zero_index]

private lemma mul_zero_aux (A : CycleSum) : A * 0 = 0 := by
  apply CycleSum.ext
  rw [toFinsupp_mul_def, toFinsupp_zero]
  simp

private lemma left_distrib_aux (A B C : CycleSum) : A * (B + C) = A * B + A * C := by
  apply CycleSum.ext
  simp only [toFinsupp_mul_def, toFinsupp_add]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun a _ ↦ ?_
  rw [Finsupp.sum_add_index']
  · intro b; simp
  · intro b c₁ c₂
    rw [mul_add, Finsupp.single_add]

private lemma right_distrib_aux (A B C : CycleSum) : (A + B) * C = A * C + B * C := by
  apply CycleSum.ext
  simp only [toFinsupp_mul_def, toFinsupp_add]
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun b _ ↦ ?_
    have hmul : (a : ℕ).gcd b * (c₁ + c₂) * C.toFinsupp b =
        (a : ℕ).gcd b * c₁ * C.toFinsupp b + (a : ℕ).gcd b * c₂ * C.toFinsupp b := by ring
    rw [hmul, Finsupp.single_add]

private lemma induction_aux {P : CycleSum → Prop} (h0 : P 0)
    (hadd : ∀ (a : ℕ+) (c : ℕ) (A : CycleSum), c ≠ 0 → P A → P (⟨Finsupp.single a c⟩ + A))
    (A : CycleSum) : P A := by
  obtain ⟨f⟩ := A
  induction f using Finsupp.induction with
  | zero => exact h0
  | single_add a c f _ hc ih => exact hadd a c ⟨f⟩ hc ih

private lemma gcd_lcm_assoc_coeff (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd a b * Nat.gcd (Nat.lcm a b) c = Nat.gcd a (Nat.lcm b c) * Nat.gcd b c := by
  let L := Nat.lcm (Nat.lcm a b) c
  have hL : 0 < L := Nat.lcm_pos (Nat.lcm_pos ha hb) hc
  apply Nat.mul_right_cancel hL
  calc
    Nat.gcd a b * Nat.gcd (Nat.lcm a b) c * L
        = Nat.gcd a b * (Nat.gcd (Nat.lcm a b) c * Nat.lcm (Nat.lcm a b) c) := by
          simp only [L]; ring
    _ = Nat.gcd a b * (Nat.lcm a b * c) := by rw [Nat.gcd_mul_lcm]
    _ = (Nat.gcd a b * Nat.lcm a b) * c := by ring
    _ = a * b * c := by rw [Nat.gcd_mul_lcm]
    _ = a * (b * c) := by ring
    _ = a * (Nat.gcd b c * Nat.lcm b c) := by rw [Nat.gcd_mul_lcm]
    _ = (a * Nat.lcm b c) * Nat.gcd b c := by ring
    _ = (Nat.gcd a (Nat.lcm b c) * Nat.lcm a (Nat.lcm b c)) * Nat.gcd b c := by
          rw [Nat.gcd_mul_lcm]
    _ = Nat.gcd a (Nat.lcm b c) * Nat.gcd b c * L := by
          simp only [L, Nat.lcm_assoc]; ring

/-- Commutative semiring structure on `CycleSum`. -/
noncomputable instance : CommSemiring CycleSum where
  add_assoc A B C := CycleSum.ext (add_assoc A.toFinsupp B.toFinsupp C.toFinsupp)
  zero_add A := CycleSum.ext (zero_add A.toFinsupp)
  add_zero A := CycleSum.ext (add_zero A.toFinsupp)
  nsmul n A := ⟨n • A.toFinsupp⟩
  nsmul_zero A := CycleSum.ext (zero_smul ℕ A.toFinsupp)
  nsmul_succ n A := CycleSum.ext (succ_nsmul A.toFinsupp n)
  add_comm A B := CycleSum.ext (add_comm A.toFinsupp B.toFinsupp)
  zero_mul A := by exact zero_mul_aux A
  mul_zero A := by exact mul_zero_aux A
  left_distrib A B C := by exact left_distrib_aux A B C
  right_distrib A B C := by exact right_distrib_aux A B C
  mul_comm A B := by
    apply CycleSum.ext
    simp only [toFinsupp_mul_def]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun b _ ↦ Finsupp.sum_congr fun a _ ↦ ?_
    congr 1
    · exact Subtype.ext (Nat.lcm_comm a b)
    · rw [Nat.gcd_comm]
      ring
  one_mul A := by
    apply CycleSum.ext
    rw [toFinsupp_mul_def, toFinsupp_one, Finsupp.sum_single_index (by simp)]
    have hsum : ∀ (b : ℕ+) (cb : ℕ),
        Finsupp.single (Nat.toPNat (Nat.lcm (1 : ℕ+) b) (Nat.lcm_pos (1 : ℕ+).pos b.pos))
          (Nat.gcd (1 : ℕ+) b * 1 * cb) = Finsupp.single b cb := by
      intro b cb
      have hb : Nat.toPNat (Nat.lcm (1 : ℕ+) b) (Nat.lcm_pos (1 : ℕ+).pos b.pos) = b := by
        apply Subtype.ext
        change Nat.lcm 1 (b : ℕ) = (b : ℕ)
        exact Nat.lcm_one_left b
      rw [hb]
      have hg : Nat.gcd 1 (b : ℕ) * 1 * cb = cb := by simp
      exact congrArg (Finsupp.single b) hg
    simp_rw [hsum]
    exact Finsupp.sum_single A.toFinsupp
  mul_one A := by
    apply CycleSum.ext
    rw [toFinsupp_mul_def, toFinsupp_one]
    have hsum : ∀ (a : ℕ+) (ca : ℕ),
        (Finsupp.single (1 : ℕ+) 1).sum (fun b cb ↦
          Finsupp.single (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos))
            (Nat.gcd a b * ca * cb)) = Finsupp.single a ca := by
      intro a ca
      rw [Finsupp.sum_single_index (by simp)]
      have ha : Nat.toPNat (Nat.lcm a (1 : ℕ+)) (Nat.lcm_pos a.pos (1 : ℕ+).pos) = a := by
        apply Subtype.ext
        change Nat.lcm (a : ℕ) 1 = (a : ℕ)
        exact Nat.lcm_one_right a
      rw [ha]
      have hg : Nat.gcd (a : ℕ) 1 * ca * 1 = ca := by simp
      exact congrArg (Finsupp.single a) hg
    simp_rw [hsum]
    exact Finsupp.sum_single A.toFinsupp
  npow := npowRec
  natCast n := ⟨Finsupp.single (1 : ℕ+) n⟩
  natCast_zero := CycleSum.ext (by simp [toFinsupp_zero])
  natCast_succ n := CycleSum.ext (by simp [toFinsupp_add, toFinsupp_one, Finsupp.single_add])
  mul_assoc A B C := by
    induction A using induction_aux with
    | h0 => rw [zero_mul_aux, zero_mul_aux, zero_mul_aux]
    | hadd a ca A' _ ihA =>
      rw [right_distrib_aux, right_distrib_aux, right_distrib_aux, ihA]
      congr 1
      clear ihA A'
      induction B using induction_aux with
      | h0 => rw [mul_zero_aux, zero_mul_aux, mul_zero_aux]
      | hadd b cb B' _ ihB =>
        rw [left_distrib_aux, right_distrib_aux, right_distrib_aux, left_distrib_aux, ihB]
        congr 1
        clear ihB B'
        induction C using induction_aux with
        | h0 => rw [mul_zero_aux, mul_zero_aux, mul_zero_aux]
        | hadd c cc C' _ ihC =>
          rw [left_distrib_aux, left_distrib_aux, left_distrib_aux, ihC]
          congr 1
          simp only [mul_single_single]
          have hlcm :
              Nat.toPNat (Nat.lcm (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos)) c)
                (Nat.lcm_pos (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos)).pos c.pos) =
              Nat.toPNat (Nat.lcm a (Nat.toPNat (Nat.lcm b c) (Nat.lcm_pos b.pos c.pos)))
                (Nat.lcm_pos a.pos (Nat.toPNat (Nat.lcm b c) (Nat.lcm_pos b.pos c.pos)).pos) :=
            Subtype.ext (Nat.lcm_assoc a b c)
          have hg := gcd_lcm_assoc_coeff a b c a.pos b.pos c.pos
          have hcoeff :
              Nat.gcd (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos)) c *
                (Nat.gcd a b * ca * cb) * cc =
              Nat.gcd a (Nat.toPNat (Nat.lcm b c) (Nat.lcm_pos b.pos c.pos)) * ca *
                (Nat.gcd b c * cb * cc) := by
            change Nat.gcd (Nat.lcm a b) c * (Nat.gcd a b * ca * cb) * cc =
              Nat.gcd a (Nat.lcm b c) * ca * (Nat.gcd b c * cb * cc)
            calc
              Nat.gcd (Nat.lcm a b) c * (Nat.gcd a b * ca * cb) * cc
                  = (Nat.gcd a b * Nat.gcd (Nat.lcm a b) c) * ca * cb * cc := by ring
              _ = (Nat.gcd a (Nat.lcm b c) * Nat.gcd b c) * ca * cb * cc := by rw [hg]
              _ = Nat.gcd a (Nat.lcm b c) * ca * (Nat.gcd b c * cb * cc) := by ring
          apply CycleSum.ext
          change Finsupp.single _ _ = Finsupp.single _ _
          rw [hlcm, hcoeff]

private lemma toFinsupp_nsmul (n : ℕ) (A : CycleSum) :
    (n • A).toFinsupp = n • A.toFinsupp := rfl

/-- Multiplicity of `0 : CycleSum` is `0` at every length. -/
@[simp]
theorem coeff_zero_left (l : ℕ) : (0 : CycleSum).coeff l = 0 := by
  by_cases hl : 0 < l <;> simp [coeff, hl, toFinsupp_zero]

/-- Multiplicity of a sum of cycles is the sum of multiplicities. -/
@[simp]
theorem coeff_add (A B : CycleSum) (l : ℕ) :
    (A + B).coeff l = A.coeff l + B.coeff l := by
  by_cases hl : 0 < l <;> simp [coeff, hl, toFinsupp_add]

/-- Multiplicity scales linearly under `ℕ`-scalar multiplication. -/
theorem coeff_nsmul (n : ℕ) (A : CycleSum) (l : ℕ) :
    (n • A).coeff l = n * A.coeff l := by
  by_cases hl : 0 < l
  · rw [coeff, coeff, toFinsupp_nsmul]
    simp [hl]
  · simp [coeff, hl]

/-- Multiplicity formula for a single cycle `cycle l`. -/
theorem coeff_cycle (l m : ℕ) :
    (cycle l).coeff m = if l ≠ 0 ∧ m = l then 1 else 0 := by
  by_cases hl : 0 < l
  · simp only [cycle, hl, ↓reduceDIte, coeff]
    by_cases hm : 0 < m
    · simp only [hm, ↓reduceDIte, Finsupp.single_apply, pnat_mk_inj]
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 ⟨hl.ne', h1.symm⟩)
      · exact False.elim (h1 h2.2.symm)
      · rfl
    · simp only [hm, ↓reduceDIte]
      symm
      rw [ite_eq_right_iff]
      intro h
      exact False.elim (hm (h.2 ▸ hl))
  · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl
    simp [hl0]

/-- `cycle l` has multiplicity `1` at positive length `l`. -/
@[simp]
theorem coeff_cycle_self {l : ℕ} (hl : 0 < l) : (cycle l).coeff l = 1 := by
  simp [coeff_cycle, hl.ne']

/-- Every cycle of positive length is nonzero. -/
theorem cycle_ne_zero {l : ℕ} (hl : 0 < l) : cycle l ≠ 0 := by
  intro h
  have hc := congrArg (fun A : CycleSum ↦ A.coeff l) h
  simp [hl] at hc

/-- Distinct natural numbers give distinct elements `cycle l`. -/
theorem cycle_injective : Function.Injective cycle := by
  intro a b h
  by_cases ha : 0 < a
  · have hc := congrArg (fun A : CycleSum ↦ A.coeff a) h
    simp only [coeff_cycle_self ha, coeff_cycle] at hc
    split_ifs at hc with hab
    · exact hab.2
  · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
    subst ha0
    rw [cycle_zero] at h
    by_contra hb
    exact cycle_ne_zero (Nat.pos_of_ne_zero (Ne.symm hb)) h.symm

/-- `1 : CycleSum` equals `cycle 1`. -/
@[simp]
theorem one_eq_cycle_one : (1 : CycleSum) = cycle 1 := rfl

/-- Multiplicity of `1 : CycleSum`. -/
theorem coeff_one (l : ℕ) : (1 : CycleSum).coeff l = if l = 1 then 1 else 0 := by
  rw [one_eq_cycle_one, coeff_cycle]
  simp

/-- Additive cancellativity of `CycleSum`. -/
instance : IsCancelAdd CycleSum where
  add_left_cancel A B C h := by
    ext p
    exact add_left_cancel (congrArg (fun X : CycleSum ↦ X.toFinsupp p) h)
  add_right_cancel A B C h := by
    ext p
    exact add_right_cancel (congrArg (fun X : CycleSum ↦ X.toFinsupp p) h)

/-- Product of two single cycles: $C_a C_b = \gcd(a, b) C_{\mathrm{lcm}(a, b)}$. -/
theorem cycle_mul_cycle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    cycle a * cycle b = Nat.gcd a b • cycle (Nat.lcm a b) := by
  apply ext_coeff
  intro l hl
  have hpos := Nat.pos_of_ne_zero hl
  have hlcm : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  rw [coeff_nsmul, coeff_cycle]
  have hmul : (cycle a * cycle b).toFinsupp =
      Finsupp.single (Nat.toPNat (Nat.lcm a b) hlcm) (Nat.gcd a b) := by
    have ha_eq : cycle a = ofFinsupp (Finsupp.single (Nat.toPNat a ha) 1) := by
      simp only [cycle, ha, ↓reduceDIte]
    have hb_eq : cycle b = ofFinsupp (Finsupp.single (Nat.toPNat b hb) 1) := by
      simp only [cycle, hb, ↓reduceDIte]
    rw [ha_eq, hb_eq, mul_single_single]
    simp [Nat.toPNat]
  simp only [coeff, hpos, ↓reduceDIte, hmul, Finsupp.single_apply, pnat_mk_inj]
  split_ifs with h1 h2 h2
  · simp
  · exact False.elim (h2 ⟨hlcm.ne', h1.symm⟩)
  · exact False.elim (h1 h2.2.symm)
  · simp

/-- The support $L(A)$ of a sum of cycles: the finite set of cycle lengths appearing in `A`. -/
noncomputable def support (A : CycleSum) : Finset ℕ :=
  A.toFinsupp.support.map ⟨PNat.val, PNat.coe_injective⟩

/-- A length belongs to `A.support` iff its multiplicity in `A` is positive. -/
@[simp]
theorem mem_support_iff {A : CycleSum} {l : ℕ} :
    l ∈ A.support ↔ 0 < A.coeff l := by
  rw [support, Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    change 0 < A.coeff (p : ℕ)
    rw [coeff_pnat]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  · intro hl
    have hpos : 0 < l := by
      by_contra h
      have h0 : l = 0 := Nat.eq_zero_of_not_pos h
      subst h0
      simp at hl
    refine ⟨Nat.toPNat l hpos, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    rw [← coeff_pnat]
    exact hl.ne'

/-- Every length in `A.support` is positive. -/
theorem pos_of_mem_support {A : CycleSum} {l : ℕ} (hl : l ∈ A.support) : 0 < l := by
  rw [support, Finset.mem_map] at hl
  obtain ⟨p, _, rfl⟩ := hl
  exact p.pos

/-- Support of `0 : CycleSum` is empty. -/
@[simp]
theorem support_zero : (0 : CycleSum).support = ∅ := by
  simp [support, toFinsupp_zero]

/-- `A.support` is empty iff `A = 0`. -/
theorem support_eq_empty_iff {A : CycleSum} : A.support = ∅ ↔ A = 0 := by
  rw [support, Finset.map_eq_empty, Finsupp.support_eq_empty, CycleSum.ext_iff, toFinsupp_zero]

/-- Support of `1 : CycleSum` is `{1}`. -/
theorem support_one : (1 : CycleSum).support = {1} := by
  ext l
  simp only [mem_support_iff, coeff_one, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

/-- Support of `cycle l`. -/
theorem support_cycle (l : ℕ) : (cycle l).support = if l = 0 then ∅ else {l} := by
  ext m
  by_cases hl : l = 0
  · simp [hl]
  · simp only [hl, ↓reduceIte, mem_support_iff, coeff_cycle, ne_eq, not_false_eq_true, true_and,
      Finset.mem_singleton]
    split_ifs with h <;> simp [h]

/-- Support of a sum is the union of supports. -/
theorem support_add (A B : CycleSum) : (A + B).support = A.support ∪ B.support := by
  ext l
  simp [Nat.pos_iff_ne_zero, or_iff_not_imp_left]

/-- Support under `ℕ`-scalar multiplication. -/
theorem support_nsmul (n : ℕ) (A : CycleSum) :
    (n • A).support = if n = 0 then ∅ else A.support := by
  ext l
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte, mem_support_iff, coeff_nsmul]
    exact ⟨fun h ↦ (Nat.mul_pos_iff_of_pos_left (Nat.pos_of_ne_zero hn)).mp h,
      fun h ↦ mul_pos (Nat.pos_of_ne_zero hn) h⟩

/-- Multiplicity formula for a product in gcd-sum form. -/
theorem coeff_mul_gcd (A X : CycleSum) (l : ℕ) :
    (A * X).coeff l = ∑ a ∈ A.support, ∑ x ∈ X.support,
      if Nat.lcm a x = l then Nat.gcd a x * A.coeff a * X.coeff x else 0 := by
  by_cases hl : 0 < l
  · have hcoeff : (A * X).coeff l = (A * X).toFinsupp (Nat.toPNat l hl) := by
      simp [coeff, hl]
    rw [hcoeff, toFinsupp_mul_def]
    simp only [Finsupp.sum]
    rw [Finsupp.finsetSum_apply]
    rw [support, support, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.finsetSum_apply, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Finsupp.single_apply, pnat_mk_inj, coeff_pnat]
  · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl
    subst hl0
    rw [coeff_zero_right]
    symm
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun x hx ↦ ?_
    have hlcm : Nat.lcm a x ≠ 0 :=
      (Nat.lcm_pos (pos_of_mem_support ha) (pos_of_mem_support hx)).ne'
    simp [hlcm]

/-- Product-of-length form of `\label{eq:mult}`:
$\ell \cdot (AX)(\ell) = \sum_{a \lor x = \ell} a A(a) x X(x)$. -/
theorem mul_coeff_mul (A X : CycleSum) (l : ℕ) :
    l * (A * X).coeff l = ∑ a ∈ A.support, ∑ x ∈ X.support,
      if Nat.lcm a x = l then a * A.coeff a * (x * X.coeff x) else 0 := by
  rw [coeff_mul_gcd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rw [← h]
    calc
      Nat.lcm a x * (Nat.gcd a x * A.coeff a * X.coeff x)
          = (Nat.gcd a x * Nat.lcm a x) * A.coeff a * X.coeff x := by ring
      _ = (a * x) * A.coeff a * X.coeff x := by rw [Nat.gcd_mul_lcm]
      _ = a * A.coeff a * (x * X.coeff x) := by ring
  · rw [mul_zero]

/-- Division form of `\label{eq:mult}` for positive lengths $\ell > 0$:
$(AX)(\ell) = \frac{1}{\ell} \sum_{a \lor x = \ell} a A(a) x X(x)$. -/
theorem coeff_mul (A X : CycleSum) {l : ℕ} (hl : 0 < l) :
    (A * X).coeff l = (∑ a ∈ A.support, ∑ x ∈ X.support,
      if Nat.lcm a x = l then a * A.coeff a * (x * X.coeff x) else 0) / l := by
  rw [← mul_coeff_mul, Nat.mul_div_right _ hl]

/-- `CycleSum` has no zero divisors. -/
instance : NoZeroDivisors CycleSum where
  eq_zero_or_eq_zero_of_mul_eq_zero {A B} h := by
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hA, hB⟩ := hne
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hA)
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hB)
    have hpos : 0 < (A * B).coeff (Nat.lcm a b) := by
      rw [coeff_mul_gcd]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) ha)
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y _ ↦ Nat.zero_le _) hb)
      have ha' := pos_of_mem_support ha
      have hca := mem_support_iff.mp ha
      have hcb := mem_support_iff.mp hb
      simp [Nat.gcd_pos_of_pos_left b ha', hca, hcb]
    rw [h, coeff_zero_left] at hpos
    exact Nat.lt_irrefl 0 hpos

private lemma size_add_aux (A B : CycleSum) :
    ((A + B).toFinsupp.sum fun l c ↦ (l : ℕ) * c) =
      (A.toFinsupp.sum fun l c ↦ (l : ℕ) * c) + (B.toFinsupp.sum fun l c ↦ (l : ℕ) * c) := by
  rw [toFinsupp_add, Finsupp.sum_add_index']
  · intro l; simp
  · intro l c₁ c₂; rw [mul_add]

private lemma size_mul_aux (A B : CycleSum) :
    ((A * B).toFinsupp.sum fun l c ↦ (l : ℕ) * c) =
      (A.toFinsupp.sum fun l c ↦ (l : ℕ) * c) * (B.toFinsupp.sum fun l c ↦ (l : ℕ) * c) := by
  induction A using induction_aux with
  | h0 => simp [toFinsupp_zero]
  | hadd a ca A' _ ihA =>
    rw [right_distrib, size_add_aux, size_add_aux, ihA, add_mul]
    congr 1
    clear ihA A'
    induction B using induction_aux with
    | h0 => simp [toFinsupp_zero]
    | hadd b cb B' _ ihB =>
      rw [left_distrib, size_add_aux, size_add_aux, ihB, mul_add]
      congr 1
      rw [mul_single_single]
      have hs1 : (Finsupp.single (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos))
          (Nat.gcd a b * ca * cb)).sum (fun l c ↦ (l : ℕ) * c) =
          Nat.lcm a b * (Nat.gcd a b * ca * cb) := by
        rw [Finsupp.sum_single_index (by simp)]
        rfl
      have hs2 : (Finsupp.single a ca).sum (fun l c ↦ (l : ℕ) * c) = (a : ℕ) * ca :=
        Finsupp.sum_single_index (by simp)
      have hs3 : (Finsupp.single b cb).sum (fun l c ↦ (l : ℕ) * c) = (b : ℕ) * cb :=
        Finsupp.sum_single_index (by simp)
      change (Finsupp.single (Nat.toPNat (Nat.lcm a b) (Nat.lcm_pos a.pos b.pos))
          (Nat.gcd a b * ca * cb)).sum (fun l c ↦ (l : ℕ) * c) =
        ((Finsupp.single a ca).sum (fun l c ↦ (l : ℕ) * c)) *
          ((Finsupp.single b cb).sum (fun l c ↦ (l : ℕ) * c))
      rw [hs1, hs2, hs3]
      calc
        Nat.lcm a b * (Nat.gcd a b * ca * cb)
            = (Nat.gcd a b * Nat.lcm a b) * ca * cb := by ring
        _ = (a * b : ℕ) * ca * cb := by rw [Nat.gcd_mul_lcm]
        _ = ((a : ℕ) * ca) * ((b : ℕ) * cb) := by ring

/-- The total number of vertices $|A| = \sum_{\ell \ge 1} \ell A(\ell)$ of a sum of cycles, as
a semiring homomorphism into `ℕ`. -/
noncomputable def size : CycleSum →+* ℕ where
  toFun A := A.toFinsupp.sum fun l c ↦ (l : ℕ) * c
  map_zero' := by simp [toFinsupp_zero]
  map_one' := by
    rw [toFinsupp_one, Finsupp.sum_single_index (by simp)]
    simp
  map_add' A B := by exact size_add_aux A B
  map_mul' A B := by exact size_mul_aux A B

/-- Vertex-count partition identity:
$|A| = \sum_{\ell \in L(A)} \ell A(\ell)$. -/
theorem size_def (A : CycleSum) :
    A.size = ∑ l ∈ A.support, l * A.coeff l := by
  have h : A.size = A.toFinsupp.sum fun l c ↦ (l : ℕ) * c := rfl
  rw [h, Finsupp.sum, support, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp

/-- Vertex count of `cycle l` is `l`. -/
@[simp]
theorem size_cycle (l : ℕ) : (cycle l).size = l := by
  by_cases hl : 0 < l
  · rw [size_def, support_cycle]
    simp only [hl.ne', ↓reduceIte, Finset.sum_singleton, coeff_cycle_self hl, mul_one]
  · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl
    subst hl0
    rw [cycle_zero, size.map_zero]

/-- Vertex count is `0` iff `A = 0`. -/
@[simp]
theorem size_eq_zero_iff {A : CycleSum} : A.size = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [size_def, Finset.sum_eq_zero_iff] at h
    rw [← support_eq_empty_iff]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl ↦ ?_
    have h0 := h l hl
    have hpos : 0 < l * A.coeff l := mul_pos (pos_of_mem_support hl) (mem_support_iff.mp hl)
    omega
  · rintro rfl
    exact size.map_zero

/-- Vertex count is `1` iff `A = 1`. -/
theorem size_eq_one_iff {A : CycleSum} : A.size = 1 ↔ A = 1 := by
  constructor
  · intro h
    have hA0 : A ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hsupp : ∀ l ∈ A.support, l = 1 := by
      intro l hl
      have hpos := pos_of_mem_support hl
      have hcoeff := mem_support_iff.mp hl
      have hle : l * A.coeff l ≤ A.size := by
        rw [size_def]
        exact Finset.single_le_sum (f := fun k ↦ k * A.coeff k) (fun _ _ ↦ Nat.zero_le _) hl
      nlinarith
    have h1 : 1 ∈ A.support := by
      obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hA0)
      rwa [hsupp l hl] at hl
    have hsub : A.support = {1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h1, hsupp⟩
    have hc1 : A.coeff 1 = 1 := by
      rw [size_def, hsub, Finset.sum_singleton, one_mul] at h
      exact h
    apply ext_coeff
    intro l hl
    by_cases hl1 : l = 1
    · subst hl1; simpa using hc1
    · have hlnot : l ∉ A.support := by simp [hsub, hl1]
      have h0 : A.coeff l = 0 := by
        by_contra hc
        exact hlnot (mem_support_iff.mpr (Nat.pos_of_ne_zero hc))
      rw [h0, coeff_one]
      simp [hl1]
  · rintro rfl
    exact size.map_one

/-- Every supported cycle length of `A` is at most `A.size`. -/
theorem le_size_of_mem_support {A : CycleSum} {l : ℕ} (hl : l ∈ A.support) : l ≤ A.size := by
  have hcoeff : 1 ≤ A.coeff l := mem_support_iff.mp hl
  have hle : l * A.coeff l ≤ A.size := by
    rw [size_def]
    exact Finset.single_le_sum (f := fun k ↦ k * A.coeff k) (fun _ _ ↦ Nat.zero_le _) hl
  nlinarith

/-- `1` is the unique multiplicative unit of `CycleSum`. -/
theorem isUnit_iff {A : CycleSum} : IsUnit A ↔ A = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hsz : (u : CycleSum).size * (↑u⁻¹ : CycleSum).size = 1 := by
      rw [← size.map_mul, u.mul_inv, size.map_one]
    exact size_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_right hsz)
  · rintro rfl
    exact isUnit_one

/-- The canonical semiring map `ℕ → CycleSum` is injective. -/
theorem natCast_injective : Function.Injective (Nat.cast : ℕ → CycleSum) := by
  intro m n h
  have hs := congrArg size h
  simpa using hs

/-- Coefficientwise partial order on `CycleSum`. -/
instance : PartialOrder CycleSum where
  le A B := A.toFinsupp ≤ B.toFinsupp
  le_refl A := le_refl A.toFinsupp
  le_trans A B C := le_trans
  le_antisymm A B h1 h2 := CycleSum.ext (le_antisymm h1 h2)

/-- Coefficientwise truncated subtraction on `CycleSum`. -/
noncomputable instance : Sub CycleSum := ⟨fun A B ↦ ⟨A.toFinsupp - B.toFinsupp⟩⟩

/-- `toFinsupp` of truncated subtraction on `CycleSum`. -/
@[simp]
theorem toFinsupp_sub (A B : CycleSum) : (A - B).toFinsupp = A.toFinsupp - B.toFinsupp := rfl

/-- Order on `CycleSum` is coefficientwise inequality. -/
theorem le_iff_coeff {A B : CycleSum} : A ≤ B ↔ ∀ l : ℕ, A.coeff l ≤ B.coeff l := by
  change A.toFinsupp ≤ B.toFinsupp ↔ _
  rw [Finsupp.le_def]
  constructor
  · intro h l
    by_cases hl : 0 < l
    · simpa [coeff, hl] using h (Nat.toPNat l hl)
    · simp [coeff, hl]
  · intro h p
    simpa [coeff_pnat] using h p

/-- Multiplicity of truncated subtraction `B - A`. -/
theorem coeff_tsub (A B : CycleSum) (l : ℕ) :
    (B - A).coeff l = B.coeff l - A.coeff l := by
  by_cases hl : 0 < l
  · simp only [coeff, hl, ↓reduceDIte, toFinsupp_sub, Finsupp.tsub_apply]
  · simp [coeff, hl]

/-- `OrderedSub` instance on `CycleSum`. -/
instance : OrderedSub CycleSum where
  tsub_le_iff_right A B C := by
    change A.toFinsupp - B.toFinsupp ≤ C.toFinsupp ↔ A.toFinsupp ≤ C.toFinsupp + B.toFinsupp
    exact tsub_le_iff_right

/-- `A + (B - A) = B` whenever `A ≤ B`. -/
theorem add_tsub_cancel_of_le {A B : CycleSum} (h : A ≤ B) : A + (B - A) = B := by
  apply ext_coeff_all
  intro l
  rw [coeff_add, coeff_tsub]
  exact Nat.add_sub_of_le (le_iff_coeff.mp h l)

/-- `(B - A) + A = B` whenever `A ≤ B`. -/
theorem tsub_add_cancel_of_le {A B : CycleSum} (h : A ≤ B) : (B - A) + A = B := by
  rw [add_comm]
  exact add_tsub_cancel_of_le h

/-- Vertex count of `B - A` when `A ≤ B`. -/
theorem size_tsub {A B : CycleSum} (h : A ≤ B) : (B - A).size = B.size - A.size := by
  have hsum : A.size + (B - A).size = B.size := by
    rw [← size.map_add, add_tsub_cancel_of_le h]
  omega

/-! ### Semiring Isomorphism $\mathbb{S} \simeq \text{cycleSubsemiring} \subseteq \mathbb{F}$ -/

/-- Canonical vertex type of a sum of cycles `A`, consisting of triples `(p, i, j)` for each
supported cycle length `p`, copy index `i < A(p)`, and vertex position `j < p`. -/
abbrev toVertex (A : CycleSum) : Type :=
  Σ p : A.toFinsupp.support, Fin (A.toFinsupp p) × Fin (p.1 : ℕ)

/-- Canonical permutation on `toVertex A` rotating each cycle of length `p` by `1`. -/
def toEndo (A : CycleSum) : toVertex A → toVertex A
  | ⟨p, i, j⟩ => ⟨p, i, finRotate (p.1 : ℕ) j⟩

private lemma toEndo_bijective (A : CycleSum) : Function.Bijective (toEndo A) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun ⟨p, i, j⟩ ↦ ⟨p, i, (finRotate p.1).symm j⟩,
    fun ⟨p, i, j⟩ ↦ ?_, fun ⟨p, i, j⟩ ↦ ?_⟩
  · dsimp only [toEndo]
    rw [Equiv.symm_apply_apply]
  · dsimp only [toEndo]
    rw [Equiv.apply_symm_apply]

private noncomputable def toFuncDigraphFun (A : CycleSum) : FuncDigraph :=
  FuncDigraph.ofEndo (toEndo A)

private lemma toFuncDigraphFun_on_subset (A : CycleSum) {S : Finset ℕ+}
    (hS : A.toFinsupp.support ⊆ S) :
    toFuncDigraphFun A =
      FuncDigraph.ofEndo (V := Σ p : S, Fin (A.toFinsupp p) × Fin (p.1 : ℕ))
        (fun ⟨p, i, j⟩ ↦ ⟨p, i, finRotate (p.1 : ℕ) j⟩) := by
  rw [toFuncDigraphFun, FuncDigraph.ofEndo_eq_iff]
  refine ⟨⟨fun ⟨⟨p, hp⟩, i, j⟩ ↦ ⟨⟨p, hS hp⟩, i, j⟩,
    fun ⟨⟨p, _⟩, i, j⟩ ↦ ⟨⟨p, Finsupp.mem_support_iff.mpr (Fin.pos i).ne'⟩, i, j⟩,
    fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl⟩, fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl⟩

private lemma toFuncDigraphFun_zero : toFuncDigraphFun 0 = 0 := by
  have hempty : IsEmpty (toVertex 0) := by
    refine ⟨fun ⟨⟨p, hp⟩, _⟩ ↦ ?_⟩
    rw [toFinsupp_zero, Finsupp.support_zero] at hp
    exact Finset.notMem_empty _ hp
  rw [toFuncDigraphFun, FuncDigraph.ofEndo_empty]

private lemma toFuncDigraphFun_cycle (l : ℕ) :
    toFuncDigraphFun (cycle l) = FuncDigraph.ofEndo (finRotate l) := by
  by_cases hl : 0 < l
  · rw [toFuncDigraphFun, FuncDigraph.ofEndo_eq_iff]
    let p₀ : ℕ+ := Nat.toPNat l hl
    have hp₀ : p₀ ∈ (cycle l).toFinsupp.support := by
      rw [Finsupp.mem_support_iff, ← coeff_pnat]
      change (cycle l).coeff l ≠ 0
      rw [coeff_cycle_self hl]
      decide
    have hcoeff : (cycle l).toFinsupp p₀ = 1 := by
      rw [← coeff_pnat]
      change (cycle l).coeff l = 1
      exact coeff_cycle_self hl
    have hp_eq : ∀ p : (cycle l).toFinsupp.support, p.1 = p₀ := by
      rintro ⟨p, hp⟩
      have hp' := Finsupp.mem_support_iff.mp hp
      rw [← coeff_pnat, coeff_cycle] at hp'
      split_ifs at hp' with hcond
      · exact Subtype.ext hcond.2
      · exact False.elim (hp' rfl)
    refine ⟨⟨fun ⟨p, _, j⟩ ↦ Fin.cast (congrArg PNat.val (hp_eq p)) j,
      fun j ↦ ⟨⟨p₀, hp₀⟩, Fin.cast hcoeff.symm 0, j⟩, ?_, ?_⟩, ?_⟩
    · rintro ⟨⟨p, hp⟩, i, j⟩
      have hp' : p = p₀ := hp_eq ⟨p, hp⟩
      subst hp'
      have : Subsingleton (Fin ((cycle l).toFinsupp p₀)) := by
        rw [hcoeff]
        infer_instance
      have hi : Fin.cast hcoeff.symm 0 = i := Subsingleton.elim _ _
      exact Sigma.ext rfl (heq_of_eq (Prod.ext hi rfl))
    · intro j
      rfl
    · rintro ⟨⟨p, hp⟩, i, j⟩
      have hp' : p = p₀ := hp_eq ⟨p, hp⟩
      subst hp'
      rfl
  · have hl0 : l = 0 := Nat.eq_zero_of_not_pos hl
    subst hl0
    rw [cycle_zero, toFuncDigraphFun_zero, FuncDigraph.ofEndo_empty]

private lemma toFuncDigraphFun_add (A B : CycleSum) :
    toFuncDigraphFun (A + B) = toFuncDigraphFun A + toFuncDigraphFun B := by
  let S : Finset ℕ+ := A.toFinsupp.support ∪ B.toFinsupp.support
  have hAB : (A + B).toFinsupp.support ⊆ S := by
    rw [toFinsupp_add]
    exact Finsupp.support_add
  let eFin (p : S) :
      Fin ((A + B).toFinsupp p) ≃ Fin (A.toFinsupp p) ⊕ Fin (B.toFinsupp p) :=
    finSumFinEquiv.symm
  let e : (Σ p : S, Fin ((A + B).toFinsupp p) × Fin (p.1 : ℕ)) ≃
      (Σ p : S, Fin (A.toFinsupp p) × Fin (p.1 : ℕ)) ⊕
        (Σ p : S, Fin (B.toFinsupp p) × Fin (p.1 : ℕ)) :=
    (Equiv.sigmaCongrRight fun p ↦
      ((eFin p).prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)).trans
        (Equiv.sigmaSumDistrib _ _)
  rw [toFuncDigraphFun_on_subset (A + B) hAB,
    toFuncDigraphFun_on_subset A Finset.subset_union_left,
    toFuncDigraphFun_on_subset B Finset.subset_union_right,
    ← FuncDigraph.ofEndo_add, FuncDigraph.ofEndo_eq_iff]
  refine ⟨e, fun ⟨p, i, j⟩ ↦ ?_⟩
  simp only [e, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply,
    Equiv.sigmaSumDistrib_apply]
  cases h : eFin p i <;> simp [h]

private noncomputable def endoCycleCount {V : Type*} [Fintype V] (f : V → V) (l : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : V ↦ Function.minimalPeriod f v = l)).card / l

private lemma minimalPeriod_conj {V W : Type*} (f : V → V) (g : W → W)
    (e : V ≃ W) (he : ∀ v, e (f v) = g (e v)) (v : V) :
    Function.minimalPeriod g (e v) = Function.minimalPeriod f v := by
  have hiter : ∀ k, e (f^[k] v) = g^[k] (e v) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply', he, ih]
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter, e.injective.eq_iff]

private lemma endoCycleCount_congr {V W : Type*} [Fintype V] [Fintype W]
    (f : V → V) (g : W → W) (e : V ≃ W) (he : ∀ v, e (f v) = g (e v)) (l : ℕ) :
    endoCycleCount f l = endoCycleCount g l := by
  simp only [endoCycleCount]
  congr 1
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [minimalPeriod_conj f g e he v, hv]
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := minimalPeriod_conj f g e he (e.symm w)
    rw [e.apply_symm_apply, hw] at this
    exact this.symm

private lemma iterate_finRotate {n : ℕ} (hn : 0 < n) (k : ℕ) (j : Fin n) :
    (finRotate n)^[k] j = j + ⟨k % n, Nat.mod_lt k hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩
  induction k with
  | zero =>
    ext
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, finRotate_apply, add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod]

private lemma minimalPeriod_finRotate {n : ℕ} (hn : 0 < n) (j : Fin n) :
    Function.minimalPeriod (finRotate n) j = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hper : Function.IsPeriodicPt (finRotate n) n j := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_finRotate hn]
    ext
    simp
  apply Nat.dvd_antisymm
  · exact hper.minimalPeriod_dvd
  · have hm := Function.isPeriodicPt_minimalPeriod (finRotate n) j
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_finRotate hn] at hm
    have hv := congrArg Fin.val hm
    rw [Fin.val_add, Fin.val_mk] at hv
    have hj : j.1 < n := j.2
    have hmod : Function.minimalPeriod (finRotate n) j % n < n := Nat.mod_lt _ hn
    have hm0 : Function.minimalPeriod (finRotate n) j % n = 0 := by
      by_cases hsum : j.1 + Function.minimalPeriod (finRotate n) j % n < n
      · rw [Nat.mod_eq_of_lt hsum] at hv
        omega
      · have hsub : (j.1 + Function.minimalPeriod (finRotate n) j % n) % n =
            j.1 + Function.minimalPeriod (finRotate n) j % n - n := by
          rw [Nat.mod_eq_sub_mod (not_lt.mp hsum), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hv
        omega
    exact Nat.dvd_of_mod_eq_zero hm0

private noncomputable def fromEndo {V : Type*} [Fintype V] (f : V → V) : CycleSum :=
  ∑ l ∈ Finset.Icc 1 (Fintype.card V), endoCycleCount f l • cycle l

private lemma coeff_fromEndo {V : Type*} [Fintype V] (f : V → V) {l : ℕ} (hl : 0 < l) :
    (fromEndo f).coeff l = endoCycleCount f l := by
  rw [fromEndo]
  have hsum : ∀ (s : Finset ℕ),
      (∑ k ∈ s, endoCycleCount f k • cycle k).coeff l =
        ∑ k ∈ s, endoCycleCount f k * (cycle k).coeff l := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, coeff_add, coeff_nsmul, ih, Finset.sum_insert ha]
  rw [hsum]
  by_cases hle : l ≤ Fintype.card V
  · rw [Finset.sum_eq_single l]
    · simp [hl]
    · intro k _ hkl
      simp [coeff_cycle, hkl.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_Icc.mpr ⟨hl, hle⟩))
  · have hzero : Finset.univ.filter (fun v : V ↦ Function.minimalPeriod f v = l) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hcard : Function.minimalPeriod f v ≤ Fintype.card V := Function.minimalPeriod_le_card
      omega
    have hec : endoCycleCount f l = 0 := by simp [endoCycleCount, hzero]
    rw [hec]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k ≤ Fintype.card V := (Finset.mem_Icc.mp hk).2
    have hkl : k ≠ l := by omega
    simp [coeff_cycle, hkl.symm]

private lemma fromEndo_congr {V W : Type*} [Fintype V] [Fintype W]
    (f : V → V) (g : W → W) (e : V ≃ W) (he : ∀ v, e (f v) = g (e v)) :
    fromEndo f = fromEndo g := by
  apply ext_coeff
  intro l hl
  have hpos := Nat.pos_of_ne_zero hl
  rw [coeff_fromEndo f hpos, coeff_fromEndo g hpos]
  exact endoCycleCount_congr f g e he l

private lemma fromEndo_toEndo (A : CycleSum) : fromEndo (toEndo A) = A := by
  apply ext_coeff
  intro l hl
  have hpos := Nat.pos_of_ne_zero hl
  rw [coeff_fromEndo (toEndo A) hpos, endoCycleCount]
  have hper : ∀ v : toVertex A, Function.minimalPeriod (toEndo A) v = (v.1.1 : ℕ) := by
    rintro ⟨p, i, j⟩
    have hiter : ∀ k, (toEndo A)^[k] ⟨p, i, j⟩ = ⟨p, i, (finRotate (p.1 : ℕ))^[k] j⟩ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, toEndo, Function.iterate_succ_apply']
    trans Function.minimalPeriod (finRotate (p.1 : ℕ)) j
    · rw [Function.minimalPeriod_eq_minimalPeriod_iff]
      intro k
      simp [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    · exact minimalPeriod_finRotate p.1.pos j
  have hcard : (Finset.univ.filter (fun v : toVertex A ↦
      Function.minimalPeriod (toEndo A) v = l)).card = l * A.coeff l := by
    simp_rw [hper]
    by_cases hmem : Nat.toPNat l hpos ∈ A.toFinsupp.support
    · let p₀ : A.toFinsupp.support := ⟨Nat.toPNat l hpos, hmem⟩
      have heq : (Finset.univ.filter (fun v : toVertex A ↦ (v.1.1 : ℕ) = l)).card =
          Fintype.card (Fin (A.toFinsupp p₀.1) × Fin l) := by
        refine Finset.card_bij (fun v hv ↦
          (Fin.cast (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              have hp' : v.1.1 = p₀.1 := Subtype.ext hv
              rw [hp']) v.2.1,
           Fin.cast (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact hv) v.2.2)) ?_ ?_ ?_
        · intro v hv
          simp
        · intro ⟨p₁, i₁, j₁⟩ hv₁ ⟨p₂, i₂, j₂⟩ hv₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          have hp12 : p₁ = p₂ := Subtype.ext (Subtype.ext (hv₁.trans hv₂.symm))
          subst hp12
          simp only [Prod.mk.injEq, Fin.cast_inj] at heq
          rcases heq with ⟨rfl, rfl⟩
          rfl
        · intro ⟨i, j⟩ _
          refine ⟨⟨p₀, i, j⟩, ?_, ?_⟩
          · simp [p₀, Nat.toPNat]
          · rfl
      rw [heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
      have hcp : A.toFinsupp p₀.1 = A.coeff l := (coeff_pnat A p₀.1).symm
      rw [hcp]
    · have hempty : Finset.univ.filter (fun v : toVertex A ↦ (v.1.1 : ℕ) = l) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun ⟨⟨p, hp⟩, _, _⟩ h ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        have hp' : p = Nat.toPNat l hpos := Subtype.ext h
        exact hmem (hp' ▸ hp)
      have hc0 : A.coeff l = 0 := by
        by_contra hc
        apply hmem
        rw [Finsupp.mem_support_iff, ← coeff_pnat]
        exact hc
      rw [hempty, Finset.card_empty, hc0, mul_zero]
  rw [hcard, Nat.mul_div_right _ hpos]

private lemma bijective_orbit_decomp (n : ℕ) :
    ∀ {V : Type*} [Fintype V] (f : V → V), Fintype.card V = n → Function.Bijective f →
      (∀ l : ℕ, l ∣ (Finset.univ.filter (fun v : V ↦ Function.minimalPeriod f v = l)).card) ∧
        FuncDigraph.ofEndo f = toFuncDigraphFun (fromEndo f) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ f hn hf
    classical
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      refine ⟨fun l ↦ by simp, ?_⟩
      have hfe : fromEndo f = 0 := by
        apply ext_coeff
        intro l hl
        simp [coeff_fromEndo f (Nat.pos_of_ne_zero hl), endoCycleCount]
      rw [hfe, toFuncDigraphFun_zero, FuncDigraph.ofEndo_empty]
    · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hn ▸ hnpos)
      let l := Function.minimalPeriod f v₀
      have hv₀ : v₀ ∈ Function.periodicPts f := hf.injective.mem_periodicPts v₀
      have hlpos : 0 < l := Function.minimalPeriod_pos_of_mem_periodicPts hv₀
      let S : Set V := Set.range (fun k : Fin l ↦ f^[k] v₀)
      have hS_inv : ∀ v, f v ∈ S ↔ v ∈ S := by
        intro v
        constructor
        · rintro ⟨⟨k, hk⟩, hfk⟩
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · have hl1 : l - 1 < l := Nat.sub_lt hlpos zero_lt_one
            have hfl : f (f^[l - 1] v₀) = v₀ := by
              rw [← Function.iterate_succ_apply' f (l - 1) v₀, Nat.succ_eq_add_one,
                Nat.sub_add_cancel hlpos]
              exact Function.iterate_minimalPeriod
            have hv : v = f^[l - 1] v₀ := hf.injective (hfk.symm.trans hfl.symm)
            exact ⟨⟨l - 1, hl1⟩, hv.symm⟩
          · have hk1 : k - 1 < l := lt_of_le_of_lt (Nat.sub_le k 1) hk
            have hfk' : f^[k] v₀ = f (f^[k - 1] v₀) := by
              conv_lhs => rw [← Nat.sub_add_cancel hkpos, ← Nat.succ_eq_add_one]
              exact Function.iterate_succ_apply' f (k - 1) v₀
            have hv : v = f^[k - 1] v₀ := hf.injective (hfk.symm.trans hfk')
            exact ⟨⟨k - 1, hk1⟩, hv.symm⟩
        · rintro ⟨⟨k, hk⟩, rfl⟩
          by_cases hk1 : k + 1 < l
          · refine ⟨⟨k + 1, hk1⟩, ?_⟩
            dsimp only
            rw [Function.iterate_succ_apply']
          · have hkl : k + 1 = l := by omega
            refine ⟨⟨0, hlpos⟩, ?_⟩
            dsimp only
            rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' f k v₀,
              Nat.succ_eq_add_one, hkl]
            exact Function.iterate_minimalPeriod.symm
      let fS : S → S := fun v ↦ ⟨f v.1, (hS_inv v.1).mpr v.2⟩
      let fSc : ↥Sᶜ → ↥Sᶜ := fun v ↦ ⟨f v.1, fun h ↦ v.2 ((hS_inv v.1).mp h)⟩
      have hfSc_inj : Function.Injective fSc := by
        intro ⟨x, _⟩ ⟨y, _⟩ h
        exact Subtype.ext (hf.injective (congrArg Subtype.val h))
      have hfSc_bij : Function.Bijective fSc := Finite.injective_iff_bijective.mp hfSc_inj
      have hv₀S : v₀ ∈ S := ⟨⟨0, hlpos⟩, rfl⟩
      have hScard_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀S⟩⟩
      let eSplit : V ≃ S ⊕ ↥Sᶜ := (Equiv.Set.sumCompl S).symm
      have hcard_lt : Fintype.card ↥Sᶜ < n := by
        have hsum := Fintype.card_congr eSplit
        rw [hn, Fintype.card_sum] at hsum
        omega
      obtain ⟨ih_dvd, ih_eq⟩ := ih (Fintype.card ↥Sᶜ) hcard_lt fSc rfl hfSc_bij
      let φ : Fin l ≃ S := Equiv.ofBijective
        (fun k : Fin l ↦ ⟨f^[k] v₀, Set.mem_range_self k⟩)
        ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ Fin.ext <|
          Function.iterate_injOn_Iio_minimalPeriod ha hb (congrArg Subtype.val h),
         fun ⟨v, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
      have hφ_conj : ∀ k : Fin l, φ (finRotate l k) = fS (φ k) := by
        intro ⟨k, hk⟩
        apply Subtype.ext
        change f^[(finRotate l ⟨k, hk⟩).1] v₀ = f (f^[k] v₀)
        have hrot := iterate_finRotate hlpos 1 ⟨k, hk⟩
        rw [Function.iterate_one] at hrot
        rw [hrot]
        by_cases hk1 : k + 1 < l
        · have h1 : 1 % l = 1 := Nat.mod_eq_of_lt (by omega)
          have hval : ((⟨k, hk⟩ + ⟨1 % l, Nat.mod_lt 1 hlpos⟩ : Fin l) : ℕ) = k + 1 := by
            rw [Fin.val_add, Fin.val_mk, Fin.val_mk, h1, Nat.mod_eq_of_lt hk1]
          rw [hval, Function.iterate_succ_apply']
        · have hkl : k + 1 = l := by omega
          have hval : ((⟨k, hk⟩ + ⟨1 % l, Nat.mod_lt 1 hlpos⟩ : Fin l) : ℕ) = 0 := by
            rw [Fin.val_add, Fin.val_mk, Fin.val_mk, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              hkl, Nat.mod_self]
          rw [hval, Function.iterate_zero_apply, ← Function.iterate_succ_apply' f k v₀,
            Nat.succ_eq_add_one, hkl]
          exact Function.iterate_minimalPeriod.symm
      have hS_period : ∀ v : S, Function.minimalPeriod fS v = l := by
        intro v
        rw [← φ.apply_symm_apply v, minimalPeriod_conj (finRotate l) fS φ hφ_conj]
        exact minimalPeriod_finRotate hlpos _
      have hScard_eq : Fintype.card S = l := by simpa using (Fintype.card_congr φ).symm
      have hconj : ∀ x : V, eSplit (f x) = Sum.map fS fSc (eSplit x) := by
        intro x
        by_cases hx : x ∈ S
        · have hfx : f x ∈ S := (hS_inv x).mpr hx
          simp [eSplit, Equiv.Set.sumCompl_symm_apply_of_mem hx,
            Equiv.Set.sumCompl_symm_apply_of_mem hfx, fS]
        · have hfx : f x ∉ S := (hS_inv x).not.mpr hx
          simp [eSplit, Equiv.Set.sumCompl_symm_apply_of_notMem hx,
            Equiv.Set.sumCompl_symm_apply_of_notMem hfx, fSc]
      have hfilter_card : ∀ m : ℕ,
          (Finset.univ.filter (fun v : V ↦ Function.minimalPeriod f v = m)).card =
            (if m = l then l else 0) +
              (Finset.univ.filter (fun v : ↥Sᶜ ↦ Function.minimalPeriod fSc v = m)).card := by
        intro m
        have hpart : (Finset.univ.filter (fun v : V ↦ Function.minimalPeriod f v = m)).card =
            (Finset.univ.filter (fun v : S ⊕ ↥Sᶜ ↦
              Function.minimalPeriod (Sum.map fS fSc) v = m)).card := by
          refine Finset.card_bij (fun v _ ↦ eSplit v) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rw [minimalPeriod_conj f (Sum.map fS fSc) eSplit hconj v, hv]
          · intro _ _ _ _ h
            exact eSplit.injective h
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine ⟨eSplit.symm w, ?_, eSplit.apply_symm_apply w⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := minimalPeriod_conj f (Sum.map fS fSc) eSplit hconj (eSplit.symm w)
            rw [eSplit.apply_symm_apply, hw] at this
            exact this.symm
        rw [hpart]
        have hsum_filter :
            (Finset.univ.filter (fun v : S ⊕ ↥Sᶜ ↦
              Function.minimalPeriod (Sum.map fS fSc) v = m)).card =
              (Finset.univ.filter (fun v : S ↦ Function.minimalPeriod fS v = m)).card +
                (Finset.univ.filter (fun v : ↥Sᶜ ↦ Function.minimalPeriod fSc v = m)).card := by
          have hS_mp : ∀ v : S,
              Function.minimalPeriod (Sum.map fS fSc) (Sum.inl v) =
                Function.minimalPeriod fS v := by
            intro v
            rw [Function.minimalPeriod_eq_minimalPeriod_iff]
            intro k
            have hmap : (Sum.map fS fSc)^[k] (Sum.inl v) = Sum.inl (fS^[k] v) := by
              induction k with
              | zero => rfl
              | succ k ihk => simp [Function.iterate_succ_apply', ihk]
            simp [Function.IsPeriodicPt, Function.IsFixedPt, hmap]
          have hSc_mp : ∀ v : ↥Sᶜ,
              Function.minimalPeriod (Sum.map fS fSc) (Sum.inr v) =
                Function.minimalPeriod fSc v := by
            intro v
            rw [Function.minimalPeriod_eq_minimalPeriod_iff]
            intro k
            have hmap : (Sum.map fS fSc)^[k] (Sum.inr v) = Sum.inr (fSc^[k] v) := by
              induction k with
              | zero => rfl
              | succ k ihk => simp [Function.iterate_succ_apply', ihk]
            simp [Function.IsPeriodicPt, Function.IsFixedPt, hmap]
          have heq_f : Finset.univ.filter (fun v : S ⊕ ↥Sᶜ ↦
              Function.minimalPeriod (Sum.map fS fSc) v = m) =
              (Finset.univ.filter (fun v : S ↦ Function.minimalPeriod fS v = m)).map
                  ⟨Sum.inl, Sum.inl_injective⟩ ∪
                (Finset.univ.filter (fun v : ↥Sᶜ ↦ Function.minimalPeriod fSc v = m)).map
                  ⟨Sum.inr, Sum.inr_injective⟩ := by
            ext x
            rcases x with x | x <;> simp [hS_mp, hSc_mp]
          rw [heq_f, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk] at hx₁ hx₂
          obtain ⟨_, _, rfl⟩ := hx₁
          obtain ⟨_, _, h⟩ := hx₂
          cases h
        rw [hsum_filter]
        congr 1
        by_cases hm : m = l
        · subst hm
          simp [hS_period, hScard_eq]
        · have hempty : Finset.univ.filter (fun v : S ↦ Function.minimalPeriod fS v = m) = ∅ := by
            refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact hm (hv.symm.trans (hS_period v))
          simp [hm, hempty]
      refine ⟨fun m ↦ ?_, ?_⟩
      · rw [hfilter_card m]
        split_ifs with hm
        · have hd := ih_dvd m
          rw [hm] at hd ⊢
          exact dvd_add dvd_rfl hd
        · rw [zero_add]
          exact ih_dvd m
      · have hfrom : fromEndo f = cycle l + fromEndo fSc := by
          apply ext_coeff
          intro m hm
          have hmpos := Nat.pos_of_ne_zero hm
          rw [coeff_add, coeff_fromEndo f hmpos, coeff_fromEndo fSc hmpos, coeff_cycle]
          simp only [endoCycleCount, hfilter_card m, hlpos.ne', ne_eq, not_false_eq_true, true_and]
          by_cases hml : m = l
          · obtain ⟨q, hq⟩ := ih_dvd m
            rw [hq]
            simp only [hml, ↓reduceIte]
            have h1 : (l + l * q) / l = 1 + q := by
              rw [← mul_one_add, Nat.mul_div_cancel_left _ hlpos]
            have h2 : (l * q) / l = q := Nat.mul_div_cancel_left _ hlpos
            rw [h1, h2]
          · simp [hml]
        have heq1 : FuncDigraph.ofEndo f = FuncDigraph.ofEndo (Sum.map fS fSc) :=
          (FuncDigraph.ofEndo_eq_iff f (Sum.map fS fSc)).mpr ⟨eSplit, hconj⟩
        have heq2 : FuncDigraph.ofEndo fS = FuncDigraph.ofEndo (finRotate l) :=
          (FuncDigraph.ofEndo_eq_iff fS (finRotate l)).mpr
            ⟨φ.symm, fun v ↦ by
              apply φ.injective
              rw [φ.apply_symm_apply, hφ_conj, φ.apply_symm_apply]⟩
        rw [hfrom, toFuncDigraphFun_add, toFuncDigraphFun_cycle, ← ih_eq, ← heq2,
          ← FuncDigraph.ofEndo_add, ← heq1]

private lemma toFuncDigraphFun_nsmul (n : ℕ) (A : CycleSum) :
    toFuncDigraphFun (n • A) = n • toFuncDigraphFun A := by
  induction n with
  | zero => simp [toFuncDigraphFun_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, toFuncDigraphFun_add, ih]

private lemma toFuncDigraphFun_mul_cycle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    toFuncDigraphFun (cycle a * cycle b) =
      toFuncDigraphFun (cycle a) * toFuncDigraphFun (cycle b) := by
  rw [toFuncDigraphFun_cycle, toFuncDigraphFun_cycle, ← FuncDigraph.ofEndo_mul]
  have hbij : Function.Bijective (Prod.map (finRotate a) (finRotate b)) :=
    (finRotate a).bijective.prodMap (finRotate b).bijective
  have hdec := (bijective_orbit_decomp (a * b) (Prod.map (finRotate a) (finRotate b))
    (by simp) hbij).2
  rw [hdec]
  congr 1
  rw [cycle_mul_cycle ha hb]
  apply ext_coeff
  intro l hl
  have hpos := Nat.pos_of_ne_zero hl
  rw [coeff_fromEndo _ hpos, endoCycleCount, coeff_nsmul, coeff_cycle]
  have hmp : ∀ v : Fin a × Fin b,
      Function.minimalPeriod (Prod.map (finRotate a) (finRotate b)) v = Nat.lcm a b := by
    intro ⟨i, j⟩
    rw [Function.minimalPeriod_prodMap, minimalPeriod_finRotate ha, minimalPeriod_finRotate hb]
  by_cases hllcm : l = Nat.lcm a b
  · subst hllcm
    have hfilt : Finset.univ.filter (fun v : Fin a × Fin b ↦
        Function.minimalPeriod (Prod.map (finRotate a) (finRotate b)) v = Nat.lcm a b) =
        Finset.univ := by
      ext v
      simp [hmp v]
    rw [hfilt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hg : a * b = Nat.lcm a b * Nat.gcd a b := by
      rw [← Nat.gcd_mul_lcm a b, mul_comm]
    rw [hg, Nat.mul_div_cancel_left _ (Nat.lcm_pos ha hb)]
    simp [(Nat.lcm_pos ha hb).ne']
  · have hfilt : Finset.univ.filter (fun v : Fin a × Fin b ↦
        Function.minimalPeriod (Prod.map (finRotate a) (finRotate b)) v = l) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hllcm (hv.symm.trans (hmp v))
    rw [hfilt, Finset.card_empty, Nat.zero_div]
    simp [hllcm]

private lemma ofFinsupp_single_eq_nsmul_cycle (a : ℕ+) (ca : ℕ) :
    ofFinsupp (Finsupp.single a ca) = ca • cycle a := by
  apply CycleSum.ext
  ext p
  rw [toFinsupp_nsmul]
  have hcy : (cycle (a : ℕ)).toFinsupp = Finsupp.single a 1 := by
    simp only [cycle, a.pos, ↓reduceDIte, pnat_eta]
  rw [hcy, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma toFuncDigraphFun_mul (A B : CycleSum) :
    toFuncDigraphFun (A * B) = toFuncDigraphFun A * toFuncDigraphFun B := by
  induction A using induction_aux with
  | h0 => simp [toFuncDigraphFun_zero]
  | hadd a ca A' _ ihA =>
    rw [ofFinsupp_single_eq_nsmul_cycle, right_distrib, toFuncDigraphFun_add, ihA,
      toFuncDigraphFun_add, right_distrib]
    congr 1
    clear ihA A'
    induction B using induction_aux with
    | h0 => simp [toFuncDigraphFun_zero]
    | hadd b cb B' _ ihB =>
      rw [ofFinsupp_single_eq_nsmul_cycle, left_distrib, toFuncDigraphFun_add, ihB,
        toFuncDigraphFun_add, left_distrib]
      congr 1
      have hmul : (ca • cycle a) * (cb • cycle b) = (ca * cb) • (cycle a * cycle b) := by
        rw [smul_mul_assoc, mul_smul_comm, mul_smul]
      rw [hmul, toFuncDigraphFun_nsmul, toFuncDigraphFun_mul_cycle a.pos b.pos,
        toFuncDigraphFun_nsmul, toFuncDigraphFun_nsmul]
      simp only [nsmul_eq_mul, Nat.cast_mul]
      ring

/-- The semiring homomorphism from `CycleSum` to `FuncDigraph.cycleSubsemiring`. -/
noncomputable def toFuncDigraphRingHom : CycleSum →+* FuncDigraph.cycleSubsemiring where
  toFun A := ⟨FuncDigraph.ofEndo (toEndo A), by
    rw [FuncDigraph.mem_cycleSubsemiring, FuncDigraph.isCyclic_ofEndo]
    exact toEndo_bijective A⟩
  map_zero' := by exact Subtype.ext toFuncDigraphFun_zero
  map_one' := by
    apply Subtype.ext
    change toFuncDigraphFun 1 = 1
    rw [one_eq_cycle_one, toFuncDigraphFun_cycle]
    exact FuncDigraph.ofEndo_unique (finRotate 1)
  map_add' A B := by exact Subtype.ext (toFuncDigraphFun_add A B)
  map_mul' A B := by exact Subtype.ext (toFuncDigraphFun_mul A B)

/-- The semiring isomorphism `CycleSum ≃+* FuncDigraph.cycleSubsemiring`. -/
noncomputable def toFuncDigraphRingEquiv : CycleSum ≃+* FuncDigraph.cycleSubsemiring :=
  RingEquiv.ofBijective toFuncDigraphRingHom
    ⟨by
      intro A B h
      have h' : toFuncDigraphFun A = toFuncDigraphFun B := congrArg Subtype.val h
      rw [toFuncDigraphFun, toFuncDigraphFun, FuncDigraph.ofEndo_eq_iff] at h'
      obtain ⟨e, he⟩ := h'
      rw [← fromEndo_toEndo A, ← fromEndo_toEndo B]
      exact fromEndo_congr (toEndo A) (toEndo B) e he,
     by
      rintro ⟨G, hG⟩
      obtain ⟨n, f', rfl⟩ := FuncDigraph.exists_ofEndo G
      rw [FuncDigraph.mem_cycleSubsemiring, FuncDigraph.isCyclic_ofEndo] at hG
      exact ⟨fromEndo f', Subtype.ext (bijective_orbit_decomp n f' (by simp) hG).2.symm⟩⟩

/-- `toFuncDigraphRingEquiv` preserves vertex count `size`. -/
theorem size_toFuncDigraph (A : CycleSum) :
    (toFuncDigraphRingEquiv A : FuncDigraph).size = A.size := by
  have hval : (toFuncDigraphRingEquiv A : FuncDigraph) = FuncDigraph.ofEndo (toEndo A) := rfl
  rw [hval, FuncDigraph.size_ofEndo]
  simp only [toVertex, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have huniv : (Finset.univ : Finset A.toFinsupp.support) = A.toFinsupp.support.attach := rfl
  rw [huniv, Finset.sum_attach (f := fun p : ℕ+ ↦ A.toFinsupp p * (p : ℕ))]
  rw [size_def, support, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [mul_comm]

end CycleSum

end Papers.arxiv_2504_11943
