module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lael Edwards-Costa, "Outer length billiards
   on polygons", arXiv:2510.11869, https://arxiv.org/abs/2510.11869. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11869.OrbitErrataSetup

/-!
# Pure-Integer Affine-Form Interval Arithmetic and Box Checks

This module implements exact-integer first-order affine forms `AF` (`c + a₁ u + a₂ v ± err`
scaled by a positive integer `D`, for `|u|, |v| ≤ 1`) together with soundness theorems for
arithmetic, inner products, determinants, positive division, positive square roots, and
axis-aligned box checks used to certify finite open-box orbit counterexamples in
`Papers/arxiv-2510.11869/OrbitErrataCounterexamples.lean` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_11869

open Affine EuclideanGeometry Set
open scoped Affine EuclideanGeometry Pointwise Real RealInnerProductSpace

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "areaForm" => stdPlaneOrientation.areaForm

/-! ### Section 1: Pure-`ℤ` Affine Forms and Arithmetic Soundness -/

section AffineArithmetic

private lemma inner_fin2 (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring

private lemma abs_intCast (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma abs_intCast_mul_le {k : ℤ} {t : ℝ} (ht : |t| ≤ 1) :
    |(k : ℝ) * t| ≤ (k.natAbs : ℝ) := by
  rw [abs_mul, abs_intCast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) ht

private lemma nat_le_mul_ceil_div {m d : ℕ} (hd : 0 < d) : m ≤ d * ((m + d - 1) / d) := by
  have h1 := Nat.div_add_mod (m + d - 1) d
  have hmod : (m + d - 1) % d < d := Nat.mod_lt _ hd
  omega

/-- Pure-integer first-order affine form `c + a₁ u + a₂ v ± err` scaled by `D : ℕ`. -/
@[ext] structure AF where
  /-- Scaled center coefficient `c`. -/
  c : ℤ
  /-- First perturbation sensitivity coefficient `a₁`. -/
  a₁ : ℤ
  /-- Second perturbation sensitivity coefficient `a₂`. -/
  a₂ : ℤ
  /-- Nonnegative remainder radius `err`. -/
  err : ℕ
deriving Repr, DecidableEq

/-- Total absolute enclosure radius `|a₁| + |a₂| + err` of an affine form `x : AF`. -/
@[expose] def AF.rad (x : AF) : ℕ := x.a₁.natAbs + x.a₂.natAbs + x.err

/-- Definitional expansion of `AF.rad`. -/
theorem AF.rad_def (x : AF) : x.rad = x.a₁.natAbs + x.a₂.natAbs + x.err := by rfl

/-- Scaled lower interval endpoint `x.c - x.rad` of an affine form `x : AF`. -/
@[expose] def AF.lo (x : AF) : ℤ := x.c - x.rad

/-- Definitional expansion of `AF.lo`. -/
theorem AF.lo_def (x : AF) : x.lo = x.c - x.rad := by rfl

/-- Scaled upper interval endpoint `x.c + x.rad` of an affine form `x : AF`. -/
@[expose] def AF.hi (x : AF) : ℤ := x.c + x.rad

/-- Definitional expansion of `AF.hi`. -/
theorem AF.hi_def (x : AF) : x.hi = x.c + x.rad := by rfl

/-- Representation invariant stating that `x : AF` validly encloses `X : ℝ` at `(u, v)` and
scale `D : ℕ`. -/
def AF.rep (D : ℕ) (x : AF) (u v X : ℝ) : Prop :=
  |(D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)| ≤ x.err

/-- Definitional expansion of `AF.rep`. -/
theorem AF.rep_def (D : ℕ) (x : AF) (u v X : ℝ) :
    x.rep D u v X = (|(D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)| ≤ x.err) := by rfl

/-- Membership characterization of `AF.rep`. -/
@[simp] theorem AF.rep_iff {D : ℕ} {x : AF} {u v X : ℝ} :
    x.rep D u v X ↔ |(D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)| ≤ x.err := by rfl

/-- Total absolute deviation bound around the scaled center `x.c`. -/
theorem AF.abs_eval_sub_le {D : ℕ} {x : AF} {u v X : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hX : x.rep D u v X) : |(D : ℝ) * X - x.c| ≤ x.rad := by
  have h1 : (D : ℝ) * X - x.c = ((D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)) +
      (x.a₁ * u + x.a₂ * v) := by ring
  rw [h1, AF.rad_def]
  have hrad : ((x.a₁.natAbs + x.a₂.natAbs + x.err : ℕ) : ℝ) =
      (x.a₁.natAbs : ℝ) + x.a₂.natAbs + x.err := by push_cast; ring
  calc |((D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)) + (x.a₁ * u + x.a₂ * v)|
      ≤ |(D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)| + |x.a₁ * u + x.a₂ * v| := abs_add_le _ _
    _ ≤ x.err + (|x.a₁ * u| + |x.a₂ * v|) := add_le_add hX (abs_add_le _ _)
    _ ≤ ((x.a₁.natAbs + x.a₂.natAbs + x.err : ℕ) : ℝ) := by
        linarith [abs_intCast_mul_le (k := x.a₁) hu, abs_intCast_mul_le (k := x.a₂) hv]

/-- Scaled lower bound `(x.lo : ℝ) ≤ (D : ℝ) * X` from `x.rep`. -/
theorem AF.lo_le_mul {D : ℕ} {x : AF} {u v X : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hX : x.rep D u v X) : (x.lo : ℝ) ≤ (D : ℝ) * X := by
  have h := (abs_le.mp (x.abs_eval_sub_le hu hv hX)).1
  rw [AF.lo_def]; push_cast; linarith

/-- Scaled upper bound `(D : ℝ) * X ≤ (x.hi : ℝ)` from `x.rep`. -/
theorem AF.mul_le_hi {D : ℕ} {x : AF} {u v X : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hX : x.rep D u v X) : (D : ℝ) * X ≤ x.hi := by
  have h := (abs_le.mp (x.abs_eval_sub_le hu hv hX)).2
  rw [AF.hi_def]; push_cast; linarith

/-- Exact affine form representing an integer `z : ℤ` at scale `D`. -/
@[expose] def afInt (D : ℕ) (z : ℤ) : AF := ⟨z * D, 0, 0, 0⟩

/-- Definitional expansion of `afInt`. -/
theorem afInt_def (D : ℕ) (z : ℤ) : afInt D z = ⟨z * D, 0, 0, 0⟩ := by rfl

/-- Soundness of `afInt`. -/
theorem afInt_rep (D : ℕ) (z : ℤ) (u v : ℝ) : (afInt D z).rep D u v z := by
  rw [AF.rep_iff, afInt_def]; simp [mul_comm]

/-- Addition of affine forms. -/
@[expose] def afAdd (x y : AF) : AF := ⟨x.c + y.c, x.a₁ + y.a₁, x.a₂ + y.a₂, x.err + y.err⟩

/-- Definitional expansion of `afAdd`. -/
theorem afAdd_def (x y : AF) :
    afAdd x y = ⟨x.c + y.c, x.a₁ + y.a₁, x.a₂ + y.a₂, x.err + y.err⟩ := by rfl

/-- Soundness of `afAdd`. -/
theorem afAdd_rep {D : ℕ} {x y : AF} {u v X Y : ℝ}
    (hX : x.rep D u v X) (hY : y.rep D u v Y) : (afAdd x y).rep D u v (X + Y) := by
  rw [AF.rep_iff, afAdd_def]; simp only [Int.cast_add, Nat.cast_add]
  have heq : (D : ℝ) * (X + Y) - ((x.c + y.c : ℝ) + (x.a₁ + y.a₁) * u + (x.a₂ + y.a₂) * v) =
      ((D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)) +
        ((D : ℝ) * Y - (y.c + y.a₁ * u + y.a₂ * v)) := by ring
  rw [heq]; exact (abs_add_le _ _).trans (add_le_add hX hY)

/-- Subtraction of affine forms. -/
@[expose] def afSub (x y : AF) : AF := ⟨x.c - y.c, x.a₁ - y.a₁, x.a₂ - y.a₂, x.err + y.err⟩

/-- Definitional expansion of `afSub`. -/
theorem afSub_def (x y : AF) :
    afSub x y = ⟨x.c - y.c, x.a₁ - y.a₁, x.a₂ - y.a₂, x.err + y.err⟩ := by rfl

/-- Soundness of `afSub`. -/
theorem afSub_rep {D : ℕ} {x y : AF} {u v X Y : ℝ}
    (hX : x.rep D u v X) (hY : y.rep D u v Y) : (afSub x y).rep D u v (X - Y) := by
  rw [AF.rep_iff, afSub_def]; simp only [Int.cast_sub, Nat.cast_add]
  have heq : (D : ℝ) * (X - Y) - ((x.c - y.c : ℝ) + (x.a₁ - y.a₁) * u + (x.a₂ - y.a₂) * v) =
      ((D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v)) -
        ((D : ℝ) * Y - (y.c + y.a₁ * u + y.a₂ * v)) := by ring
  rw [heq]; exact (abs_sub _ _).trans (add_le_add hX hY)

/-- Multiplication of affine forms at scale `D`. -/
@[expose] def afMul (D : ℕ) (x y : AF) : AF :=
  let d : ℤ := D
  let c' := (x.c * y.c) / d
  let a1' := (x.c * y.a₁ + y.c * x.a₁) / d
  let a2' := (x.c * y.a₂ + y.c * x.a₂) / d
  let rem : ℕ :=
    (x.c * y.c - c' * d).natAbs +
    (x.c * y.a₁ + y.c * x.a₁ - a1' * d).natAbs +
    (x.c * y.a₂ + y.c * x.a₂ - a2' * d).natAbs +
    x.c.natAbs * y.err + y.c.natAbs * x.err + x.rad * y.rad
  ⟨c', a1', a2', (rem + D - 1) / D⟩

/-- Soundness of `afMul`. -/
theorem afMul_rep {D : ℕ} (hD : 0 < D) {x y : AF} {u v X Y : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hX : x.rep D u v X) (hY : y.rep D u v Y) :
    (afMul D x y).rep D u v (X * Y) := by
  dsimp only [afMul]; rw [AF.rep_iff]
  set d : ℤ := (D : ℤ)
  set c' := (x.c * y.c) / d
  set a1' := (x.c * y.a₁ + y.c * x.a₁) / d
  set a2' := (x.c * y.a₂ + y.c * x.a₂) / d
  set rem : ℕ :=
    (x.c * y.c - c' * d).natAbs +
    (x.c * y.a₁ + y.c * x.a₁ - a1' * d).natAbs +
    (x.c * y.a₂ + y.c * x.a₂ - a2' * d).natAbs +
    x.c.natAbs * y.err + y.c.natAbs * x.err + x.rad * y.rad
  set L₁ : ℝ := x.a₁ * u + x.a₂ * v
  set L₂ : ℝ := y.a₁ * u + y.a₂ * v
  set δ₁ : ℝ := (D : ℝ) * X - (x.c + L₁)
  set δ₂ : ℝ := (D : ℝ) * Y - (y.c + L₂)
  have hX' : (D : ℝ) * X = x.c + L₁ + δ₁ := by dsimp [δ₁]; ring
  have hY' : (D : ℝ) * Y = y.c + L₂ + δ₂ := by dsimp [δ₂]; ring
  have hLδ1 : |L₁ + δ₁| ≤ x.rad := by
    have := x.abs_eval_sub_le hu hv hX
    rwa [show (D : ℝ) * X - x.c = L₁ + δ₁ by rw [hX']; ring] at this
  have hLδ2 : |L₂ + δ₂| ≤ y.rad := by
    have := y.abs_eval_sub_le hu hv hY
    rwa [show (D : ℝ) * Y - y.c = L₂ + δ₂ by rw [hY']; ring] at this
  have hδ1 : |δ₁| ≤ x.err := by
    rw [show δ₁ = (D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v) by dsimp [δ₁, L₁]; ring]
    exact hX
  have hδ2 : |δ₂| ≤ y.err := by
    rw [show δ₂ = (D : ℝ) * Y - (y.c + y.a₁ * u + y.a₂ * v) by dsimp [δ₂, L₂]; ring]
    exact hY
  have hid : (D : ℝ) * ((D : ℝ) * (X * Y) - (c' + a1' * u + a2' * v)) =
      ((x.c * y.c - c' * d : ℤ) : ℝ) +
      ((x.c * y.a₁ + y.c * x.a₁ - a1' * d : ℤ) : ℝ) * u +
      ((x.c * y.a₂ + y.c * x.a₂ - a2' * d : ℤ) : ℝ) * v +
      (x.c : ℝ) * δ₂ + (y.c : ℝ) * δ₁ + (L₁ + δ₁) * (L₂ + δ₂) := by
    have hmul : (D : ℝ) * X * ((D : ℝ) * Y) =
        (x.c + L₁ + δ₁) * (y.c + L₂ + δ₂) := by rw [← hX', ← hY']
    have hlhs : (D : ℝ) * ((D : ℝ) * (X * Y) - (c' + a1' * u + a2' * v)) =
        (D : ℝ) * X * ((D : ℝ) * Y) - (D : ℝ) * (c' + a1' * u + a2' * v) := by ring
    rw [hlhs, hmul]; push_cast [d]; dsimp [L₁, L₂]; ring
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hmul_le : (D : ℝ) * |(D : ℝ) * (X * Y) - (c' + a1' * u + a2' * v)| ≤ rem := by
    have hD_abs : (D : ℝ) * |(D : ℝ) * (X * Y) - (c' + a1' * u + a2' * v)| =
        |(D : ℝ) * ((D : ℝ) * (X * Y) - (c' + a1' * u + a2' * v))| := by
      rw [abs_mul, abs_of_pos hD_pos]
    rw [hD_abs, hid]
    have ht1 := (abs_intCast (x.c * y.c - c' * d)).le
    have ht2 := abs_intCast_mul_le (k := x.c * y.a₁ + y.c * x.a₁ - a1' * d) hu
    have ht3 := abs_intCast_mul_le (k := x.c * y.a₂ + y.c * x.a₂ - a2' * d) hv
    have ht4 : |(x.c : ℝ) * δ₂| ≤ (x.c.natAbs : ℝ) * y.err := by
      rw [abs_mul, abs_intCast]; exact mul_le_mul_of_nonneg_left hδ2 (Nat.cast_nonneg _)
    have ht5 : |(y.c : ℝ) * δ₁| ≤ (y.c.natAbs : ℝ) * x.err := by
      rw [abs_mul, abs_intCast]; exact mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg _)
    have ht6 : |(L₁ + δ₁) * (L₂ + δ₂)| ≤ (x.rad : ℝ) * y.rad := by
      rw [abs_mul]; exact mul_le_mul hLδ1 hLδ2 (abs_nonneg _) (by positivity)
    have hrem : (rem : ℝ) = ((x.c * y.c - c' * d).natAbs : ℝ) +
        ((x.c * y.a₁ + y.c * x.a₁ - a1' * d).natAbs : ℝ) +
        ((x.c * y.a₂ + y.c * x.a₂ - a2' * d).natAbs : ℝ) +
        (x.c.natAbs : ℝ) * y.err + (y.c.natAbs : ℝ) * x.err + (x.rad : ℝ) * y.rad := by
      dsimp [rem]; push_cast; ring
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)) ht5)) ht6)
    linarith
  have hceil : (rem : ℝ) ≤ (D : ℝ) * ((rem + D - 1) / D : ℕ) := by
    exact_mod_cast nat_le_mul_ceil_div hD
  nlinarith

/-- Division of an affine form `x` by a strictly positive affine form `y` (`0 < y.lo`). -/
@[expose] def afDivPos (D : ℕ) (x y : AF) : Option AF :=
  if _h : 0 < y.lo then
    if y.c = 0 then none else
      let d : ℤ := D
      let lo : ℕ := y.lo.toNat
      let q := (x.c * d) / y.c
      let a1' := (x.a₁ * d - q * y.a₁) / y.c
      let a2' := (x.a₂ * d - q * y.a₂) / y.c
      let r' : ℕ := a1'.natAbs + a2'.natAbs
      let M : ℕ :=
        (x.c * d - q * y.c).natAbs +
        (x.a₁ * d - q * y.a₁ - a1' * y.c).natAbs +
        (x.a₂ * d - q * y.a₂ - a2' * y.c).natAbs +
        r' * y.rad + x.err * D + q.natAbs * y.err
      some ⟨q, a1', a2', (M + lo - 1) / lo⟩
  else none

/-- Soundness of `afDivPos`. -/
theorem afDivPos_rep {D : ℕ} (hD : 0 < D) {x y z : AF} {u v X Y : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hX : x.rep D u v X) (hY : y.rep D u v Y)
    (hres : afDivPos D x y = some z) : 0 < Y ∧ z.rep D u v (X / Y) := by
  dsimp only [afDivPos] at hres
  split_ifs at hres with hlo hzc
  injection hres with hz; subst hz
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlo_pos : (0 : ℝ) < y.lo := by exact_mod_cast hlo
  have hDY_ge : (y.lo : ℝ) ≤ (D : ℝ) * Y := y.lo_le_mul hu hv hY
  have hDY_pos : 0 < (D : ℝ) * Y := lt_of_lt_of_le hlo_pos hDY_ge
  have hY_pos : 0 < Y := pos_of_mul_pos_right hDY_pos hD_pos.le
  refine ⟨hY_pos, ?_⟩
  rw [AF.rep_iff]
  set d : ℤ := (D : ℤ)
  set lo : ℕ := y.lo.toNat
  set q := (x.c * d) / y.c
  set a1' := (x.a₁ * d - q * y.a₁) / y.c
  set a2' := (x.a₂ * d - q * y.a₂) / y.c
  set r' : ℕ := a1'.natAbs + a2'.natAbs
  set M : ℕ :=
    (x.c * d - q * y.c).natAbs +
    (x.a₁ * d - q * y.a₁ - a1' * y.c).natAbs +
    (x.a₂ * d - q * y.a₂ - a2' * y.c).natAbs +
    r' * y.rad + x.err * D + q.natAbs * y.err
  set L₁ : ℝ := x.a₁ * u + x.a₂ * v
  set L₂ : ℝ := y.a₁ * u + y.a₂ * v
  set L' : ℝ := a1' * u + a2' * v
  set δ₁ : ℝ := (D : ℝ) * X - (x.c + L₁)
  set δ₂ : ℝ := (D : ℝ) * Y - (y.c + L₂)
  have hX' : (D : ℝ) * X = x.c + L₁ + δ₁ := by dsimp [δ₁]; ring
  have hY' : (D : ℝ) * Y = y.c + L₂ + δ₂ := by dsimp [δ₂]; ring
  have hLδ2 : |L₂ + δ₂| ≤ y.rad := by
    have := y.abs_eval_sub_le hu hv hY
    rwa [show (D : ℝ) * Y - y.c = L₂ + δ₂ by rw [hY']; ring] at this
  have hL' : |L'| ≤ r' := by
    have hr' : (r' : ℝ) = (a1'.natAbs : ℝ) + a2'.natAbs := by dsimp [r']; push_cast; ring
    exact (abs_add_le _ _).trans (by
      linarith [abs_intCast_mul_le (k := a1') hu, abs_intCast_mul_le (k := a2') hv])
  have hδ1 : |δ₁| ≤ x.err := by
    rw [show δ₁ = (D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v) by dsimp [δ₁, L₁]; ring]
    exact hX
  have hδ2 : |δ₂| ≤ y.err := by
    rw [show δ₂ = (D : ℝ) * Y - (y.c + y.a₁ * u + y.a₂ * v) by dsimp [δ₂, L₂]; ring]
    exact hY
  have hid : (D : ℝ) * Y * ((D : ℝ) * (X / Y) - (q + a1' * u + a2' * v)) =
      ((x.c * d - q * y.c : ℤ) : ℝ) +
      ((x.a₁ * d - q * y.a₁ - a1' * y.c : ℤ) : ℝ) * u +
      ((x.a₂ * d - q * y.a₂ - a2' * y.c : ℤ) : ℝ) * v -
      L' * (L₂ + δ₂) + (D : ℝ) * δ₁ - (q : ℝ) * δ₂ := by
    have hXY : (D : ℝ) * Y * ((D : ℝ) * (X / Y)) = (D : ℝ) * ((D : ℝ) * X) := by
      field_simp [hY_pos.ne']
    rw [mul_sub, hXY, hX', hY']; push_cast [d]; dsimp [L₁, L₂, L']; ring
  have hmul_le : (D : ℝ) * Y * |(D : ℝ) * (X / Y) - (q + a1' * u + a2' * v)| ≤ M := by
    have hDY_abs : (D : ℝ) * Y * |(D : ℝ) * (X / Y) - (q + a1' * u + a2' * v)| =
        |(D : ℝ) * Y * ((D : ℝ) * (X / Y) - (q + a1' * u + a2' * v))| := by
      rw [abs_mul, abs_of_pos hDY_pos]
    rw [hDY_abs, hid]
    have ht1 := (abs_intCast (x.c * d - q * y.c)).le
    have ht2 := abs_intCast_mul_le (k := x.a₁ * d - q * y.a₁ - a1' * y.c) hu
    have ht3 := abs_intCast_mul_le (k := x.a₂ * d - q * y.a₂ - a2' * y.c) hv
    have ht4 : |L' * (L₂ + δ₂)| ≤ (r' : ℝ) * y.rad := by
      rw [abs_mul]; exact mul_le_mul hL' hLδ2 (abs_nonneg _) (by positivity)
    have ht5 : |(D : ℝ) * δ₁| ≤ (x.err : ℝ) * D := by
      rw [abs_mul, abs_of_pos hD_pos, mul_comm (D : ℝ) _]
      exact mul_le_mul_of_nonneg_right hδ1 hD_pos.le
    have ht6 : |(q : ℝ) * δ₂| ≤ (q.natAbs : ℝ) * y.err := by
      rw [abs_mul, abs_intCast]; exact mul_le_mul_of_nonneg_left hδ2 (Nat.cast_nonneg _)
    have hM : (M : ℝ) = ((x.c * d - q * y.c).natAbs : ℝ) +
        ((x.a₁ * d - q * y.a₁ - a1' * y.c).natAbs : ℝ) +
        ((x.a₂ * d - q * y.a₂ - a2' * y.c).natAbs : ℝ) +
        (r' : ℝ) * y.rad + (x.err : ℝ) * D + (q.natAbs : ℝ) * y.err := by
      dsimp [M]; push_cast; ring
    have htri := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)) ht5)) ht6)
    linarith
  have hlo_nat : (lo : ℝ) = (y.lo : ℝ) := by
    have : (lo : ℤ) = y.lo := Int.toNat_of_nonneg hlo.le
    exact_mod_cast this
  have hlo_pos_nat : 0 < lo := by exact_mod_cast (hlo_nat.symm ▸ hlo_pos : (0 : ℝ) < lo)
  have hceil : (M : ℝ) ≤ (lo : ℝ) * ((M + lo - 1) / lo : ℕ) := by
    exact_mod_cast nat_le_mul_ceil_div hlo_pos_nat
  have h_le : (D : ℝ) * Y * |(D : ℝ) * (X / Y) - (q + a1' * u + a2' * v)| ≤
      (D : ℝ) * Y * ((M + lo - 1) / lo : ℕ) :=
    hmul_le.trans (hceil.trans (mul_le_mul_of_nonneg_right (hlo_nat ▸ hDY_ge) (by positivity)))
  exact le_of_mul_le_mul_left h_le hDY_pos

/-- Bounded Newton iteration hint for integer square root seeds. -/
@[expose] def fastSqrtNewton (n g : ℕ) : ℕ → ℕ
  | 0 => g
  | k + 1 =>
    if g = 0 then 0 else
      let nxt := (g + n / g) / 2
      if nxt < g then fastSqrtNewton n nxt k else g

/-- Fast bit-length estimate helper for `fastSqrt`. -/
@[expose] def fastLog2Step (n e : ℕ) : ℕ → ℕ
  | 0 => e
  | k + 1 =>
    if n < 65536 then
      let (n, e) := if n < 256 then (n, e) else (n / 256, e + 8)
      let (n, e) := if n < 16 then (n, e) else (n / 16, e + 4)
      let (n, e) := if n < 4 then (n, e) else (n / 4, e + 2)
      if n < 2 then e else e + 1
    else if n < 4294967296 then fastLog2Step (n / 65536) (e + 16) k
    else fastLog2Step (n / 4294967296) (e + 32) k

/-- Fast integer square root hint used only as a seed inside `afSqrtPos` (all inequalities are
re-checked explicitly against the returned candidate). -/
@[expose] def fastSqrt (n : ℕ) : ℕ :=
  if n ≤ 1 then n else
    let e := fastLog2Step n 0 12
    let g₀ := Nat.shiftLeft 1 (e / 2 + 1)
    fastSqrtNewton n g₀ 8

/-- Certified square root of a strictly positive affine form `x` (`0 < x.lo`). -/
@[expose] def afSqrtPos (D : ℕ) (x : AF) : Option AF :=
  if _h : 0 < x.lo then
    let lo : ℕ := x.lo.toNat
    let c'Nat := fastSqrt (x.c.toNat * D)
    if _hc : 0 < c'Nat then
      let dOff := (x.rad * D) / c'Nat + 2
      if _hd : dOff < c'Nat then
        let sLo := c'Nat - dOff
        let den : ℤ := 2 * (c'Nat : ℤ)
        let a1' := (x.a₁ * (D : ℤ)) / den
        let a2' := (x.a₂ * (D : ℤ)) / den
        let r' : ℕ := a1'.natAbs + a2'.natAbs
        if _hr : r' < c'Nat ∧ 0 < sLo ∧ sLo * sLo ≤ lo * D then
          let yLo : ℕ := c'Nat - r'
          let c' : ℤ := c'Nat
          let d : ℤ := D
          let M : ℕ :=
            (x.c * d - c' * c').natAbs + (x.a₁ * d - den * a1').natAbs +
            (x.a₂ * d - den * a2').natAbs + x.err * D + r' * r'
          some ⟨c', a1', a2', (M + (sLo + yLo) - 1) / (sLo + yLo)⟩
        else none
      else none
    else none
  else none

/-- Soundness of `afSqrtPos`. -/
theorem afSqrtPos_rep {D : ℕ} (hD : 0 < D) {x z : AF} {u v X : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hX : x.rep D u v X)
    (hres : afSqrtPos D x = some z) : 0 < X ∧ z.rep D u v √X := by
  dsimp only [afSqrtPos] at hres
  split_ifs at hres with hlo hc hd hr
  injection hres with hz; subst hz
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlo_pos : (0 : ℝ) < x.lo := by exact_mod_cast hlo
  have hDX_ge : (x.lo : ℝ) ≤ (D : ℝ) * X := x.lo_le_mul hu hv hX
  have hDX_pos : 0 < (D : ℝ) * X := lt_of_lt_of_le hlo_pos hDX_ge
  have hX_pos : 0 < X := pos_of_mul_pos_right hDX_pos hD_pos.le
  refine ⟨hX_pos, ?_⟩
  rw [AF.rep_iff]
  set lo : ℕ := x.lo.toNat
  set c'Nat := fastSqrt (x.c.toNat * D)
  set dOff := (x.rad * D) / c'Nat + 2
  set sLo := c'Nat - dOff
  set c' : ℤ := (c'Nat : ℤ)
  set den : ℤ := 2 * c'
  set a1' := (x.a₁ * (D : ℤ)) / den
  set a2' := (x.a₂ * (D : ℤ)) / den
  set r' : ℕ := a1'.natAbs + a2'.natAbs
  set yLo : ℕ := c'Nat - r'
  set d : ℤ := (D : ℤ)
  set M : ℕ :=
    (x.c * d - c' * c').natAbs + (x.a₁ * d - den * a1').natAbs +
    (x.a₂ * d - den * a2').natAbs + x.err * D + r' * r'
  set L : ℝ := x.a₁ * u + x.a₂ * v
  set δ : ℝ := (D : ℝ) * X - (x.c + L)
  have hX' : (D : ℝ) * X = x.c + L + δ := by dsimp [δ]; ring
  have hδ : |δ| ≤ x.err := by
    rw [show δ = (D : ℝ) * X - (x.c + x.a₁ * u + x.a₂ * v) by dsimp [δ, L]; ring]
    exact hX
  set L' : ℝ := a1' * u + a2' * v
  have hL' : |L'| ≤ r' := by
    have hr' : (r' : ℝ) = (a1'.natAbs : ℝ) + a2'.natAbs := by dsimp [r']; push_cast; ring
    exact (abs_add_le _ _).trans (by
      linarith [abs_intCast_mul_le (k := a1') hu, abs_intCast_mul_le (k := a2') hv])
  set S : ℝ := (D : ℝ) * √X
  set A : ℝ := (c' : ℝ) + a1' * u + a2' * v
  have hS_sq : S ^ 2 = (D : ℝ) * ((D : ℝ) * X) := by
    dsimp [S]; rw [mul_pow, Real.sq_sqrt hX_pos.le]; ring
  have hlo_nat : (lo : ℝ) = (x.lo : ℝ) := by
    have : (lo : ℤ) = x.lo := Int.toNat_of_nonneg hlo.le
    exact_mod_cast this
  have hsLo_le : (sLo : ℝ) ≤ S := (sq_le_sq₀ (by positivity) (by positivity)).mp (by
    rw [hS_sq, sq]
    have h1 : (sLo : ℝ) * sLo ≤ (lo : ℝ) * D := by exact_mod_cast hr.2.2
    nlinarith [hlo_nat])
  have hyLo_le : (yLo : ℝ) ≤ A := by
    have hyZ : (yLo : ℤ) = c' - r' := by
      have : (yLo : ℤ) = (c'Nat : ℤ) - r' := by omega
      exact this
    have hy : (yLo : ℝ) = (c' : ℝ) - r' := by exact_mod_cast hyZ
    have := (abs_le.mp hL').1
    dsimp [A, L'] at *; linarith
  have hden_pos : 0 < (sLo : ℝ) + yLo := by
    have : 0 < sLo + yLo := by omega
    exact_mod_cast this
  have hSA_ge : (sLo : ℝ) + yLo ≤ S + A := add_le_add hsLo_le hyLo_le
  have hSA_pos : 0 < S + A := lt_of_lt_of_le hden_pos hSA_ge
  have hid : S ^ 2 - A ^ 2 =
      ((x.c * d - c' * c' : ℤ) : ℝ) + ((x.a₁ * d - den * a1' : ℤ) : ℝ) * u +
      ((x.a₂ * d - den * a2' : ℤ) : ℝ) * v + (D : ℝ) * δ - L' ^ 2 := by
    rw [hS_sq, hX']; dsimp [A]; push_cast [d, den]; dsimp [L, L']; ring
  have hsq_diff : (S + A) * |S - A| ≤ M := by
    have hSA_abs : (S + A) * |S - A| = |S ^ 2 - A ^ 2| := by
      rw [← abs_of_pos hSA_pos, ← abs_mul, show (S + A) * (S - A) = S ^ 2 - A ^ 2 by ring]
    rw [hSA_abs, hid]
    have ht1 := (abs_intCast (x.c * d - c' * c')).le
    have ht2 := abs_intCast_mul_le (k := x.a₁ * d - den * a1') hu
    have ht3 := abs_intCast_mul_le (k := x.a₂ * d - den * a2') hv
    have ht4 : |(D : ℝ) * δ| ≤ (x.err : ℝ) * D := by
      rw [abs_mul, abs_of_pos hD_pos, mul_comm (D : ℝ) _]
      exact mul_le_mul_of_nonneg_right hδ hD_pos.le
    have ht5 : |L' ^ 2| ≤ (r' : ℝ) * r' := by
      rw [abs_pow, sq]; exact mul_le_mul hL' hL' (abs_nonneg _) (by positivity)
    have hM : (M : ℝ) = ((x.c * d - c' * c').natAbs : ℝ) +
        ((x.a₁ * d - den * a1').natAbs : ℝ) + ((x.a₂ * d - den * a2').natAbs : ℝ) +
        (x.err : ℝ) * D + (r' : ℝ) * r' := by
      dsimp [M]; push_cast; ring
    have htri := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3))
      ht4)) ht5)
    linarith
  have hceil : (M : ℝ) ≤ ((sLo + yLo : ℕ) : ℝ) * ((M + (sLo + yLo) - 1) / (sLo + yLo) : ℕ) := by
    exact_mod_cast nat_le_mul_ceil_div (by omega : 0 < sLo + yLo)
  have hle : (S + A) * |S - A| ≤ (S + A) * ((M + (sLo + yLo) - 1) / (sLo + yLo) : ℕ) :=
    hsq_diff.trans (hceil.trans (mul_le_mul_of_nonneg_right (by push_cast; exact hSA_ge)
      (by positivity)))
  exact le_of_mul_le_mul_left hle hSA_pos

/-- Planar inner product `a 0 * b 0 + a 1 * b 1` on affine forms. -/
@[expose] def afInner (D : ℕ) (a0 a1 b0 b1 : AF) : AF :=
  afAdd (afMul D a0 b0) (afMul D a1 b1)

/-- Definitional expansion of `afInner`. -/
theorem afInner_def (D : ℕ) (a0 a1 b0 b1 : AF) :
    afInner D a0 a1 b0 b1 = afAdd (afMul D a0 b0) (afMul D a1 b1) := by rfl

/-- Soundness of `afInner`. -/
theorem afInner_rep {D : ℕ} (hD : 0 < D) {a0 a1 b0 b1 : AF} {u v : ℝ} {a b : Plane}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (ha0 : a0.rep D u v (a 0)) (ha1 : a1.rep D u v (a 1))
    (hb0 : b0.rep D u v (b 0)) (hb1 : b1.rep D u v (b 1)) :
    (afInner D a0 a1 b0 b1).rep D u v (inner ℝ a b) := by
  rw [inner_fin2, afInner_def]
  exact afAdd_rep (afMul_rep hD hu hv ha0 hb0) (afMul_rep hD hu hv ha1 hb1)

/-- Planar area form `u0 * b1 - u1 * b0` against an exact integer vector `(u0, u1)`. -/
@[expose] def afAreaInt (_D : ℕ) (u0 u1 : ℤ) (b0 b1 : AF) : AF :=
  ⟨u0 * b1.c - u1 * b0.c, u0 * b1.a₁ - u1 * b0.a₁, u0 * b1.a₂ - u1 * b0.a₂,
    u0.natAbs * b1.err + u1.natAbs * b0.err⟩

/-- Definitional expansion of `afAreaInt`. -/
theorem afAreaInt_def (D : ℕ) (u0 u1 : ℤ) (b0 b1 : AF) :
    afAreaInt D u0 u1 b0 b1 =
      ⟨u0 * b1.c - u1 * b0.c, u0 * b1.a₁ - u1 * b0.a₁, u0 * b1.a₂ - u1 * b0.a₂,
        u0.natAbs * b1.err + u1.natAbs * b0.err⟩ := by rfl

/-- Soundness of `afAreaInt`. -/
theorem afAreaInt_rep {D : ℕ} (u0 u1 : ℤ) {b0 b1 : AF} {u v B0 B1 : ℝ}
    (hb0 : b0.rep D u v B0) (hb1 : b1.rep D u v B1) :
    (afAreaInt D u0 u1 b0 b1).rep D u v (u0 * B1 - u1 * B0) := by
  rw [AF.rep_iff, afAreaInt_def]
  simp only [Int.cast_sub, Int.cast_mul, Nat.cast_add, Nat.cast_mul]
  have heq : (D : ℝ) * (u0 * B1 - u1 * B0) -
      ((u0 * b1.c - u1 * b0.c : ℝ) + (u0 * b1.a₁ - u1 * b0.a₁) * u +
        (u0 * b1.a₂ - u1 * b0.a₂) * v) =
      (u0 : ℝ) * ((D : ℝ) * B1 - (b1.c + b1.a₁ * u + b1.a₂ * v)) -
        (u1 : ℝ) * ((D : ℝ) * B0 - (b0.c + b0.a₁ * u + b0.a₂ * v)) := by ring
  rw [heq]
  have h1 : |(u0 : ℝ) * ((D : ℝ) * B1 - (b1.c + b1.a₁ * u + b1.a₂ * v))| ≤
      (u0.natAbs : ℝ) * b1.err := by
    rw [abs_mul, abs_intCast]; exact mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
  have h2 : |(u1 : ℝ) * ((D : ℝ) * B0 - (b0.c + b0.a₁ * u + b0.a₂ * v))| ≤
      (u1.natAbs : ℝ) * b0.err := by
    rw [abs_mul, abs_intCast]; exact mul_le_mul_of_nonneg_left hb0 (Nat.cast_nonneg _)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Subtract an exact integer `z` from an affine form `a` at scale `D`. -/
@[expose] def afSubInt (D : ℕ) (a : AF) (z : ℤ) : AF :=
  ⟨a.c - z * (D : ℤ), a.a₁, a.a₂, a.err⟩

/-- Definitional expansion of `afSubInt`. -/
theorem afSubInt_def (D : ℕ) (a : AF) (z : ℤ) :
    afSubInt D a z = ⟨a.c - z * (D : ℤ), a.a₁, a.a₂, a.err⟩ := by rfl

/-- Soundness of `afSubInt`. -/
theorem afSubInt_rep {D : ℕ} {a : AF} (z : ℤ) {u v A : ℝ} (ha : a.rep D u v A) :
    (afSubInt D a z).rep D u v (A - z) := by
  rw [AF.rep_iff, afSubInt_def]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have heq : (D : ℝ) * (A - z) - ((a.c - z * (D : ℝ)) + a.a₁ * u + a.a₂ * v) =
      (D : ℝ) * A - (a.c + a.a₁ * u + a.a₂ * v) := by ring
  rw [heq]; exact ha

/-- Subtract an affine form `a` from an exact integer `z` at scale `D`. -/
@[expose] def afSubFromInt (D : ℕ) (z : ℤ) (a : AF) : AF :=
  ⟨z * (D : ℤ) - a.c, -a.a₁, -a.a₂, a.err⟩

/-- Definitional expansion of `afSubFromInt`. -/
theorem afSubFromInt_def (D : ℕ) (z : ℤ) (a : AF) :
    afSubFromInt D z a = ⟨z * (D : ℤ) - a.c, -a.a₁, -a.a₂, a.err⟩ := by rfl

/-- Soundness of `afSubFromInt`. -/
theorem afSubFromInt_rep {D : ℕ} (z : ℤ) {a : AF} {u v A : ℝ} (ha : a.rep D u v A) :
    (afSubFromInt D z a).rep D u v ((z : ℝ) - A) := by
  rw [AF.rep_iff, afSubFromInt_def]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  have heq : (D : ℝ) * ((z : ℝ) - A) - ((z * (D : ℝ) - a.c) + (-a.a₁) * u + (-a.a₂) * v) =
      -((D : ℝ) * A - (a.c + a.a₁ * u + a.a₂ * v)) := by ring
  rw [heq, abs_neg]; exact ha

/-- Negation of an affine form. -/
@[expose] def afNeg (a : AF) : AF := ⟨-a.c, -a.a₁, -a.a₂, a.err⟩

/-- Definitional expansion of `afNeg`. -/
theorem afNeg_def (a : AF) : afNeg a = ⟨-a.c, -a.a₁, -a.a₂, a.err⟩ := by rfl

/-- Soundness of `afNeg`. -/
theorem afNeg_rep {D : ℕ} {a : AF} {u v A : ℝ} (ha : a.rep D u v A) :
    (afNeg a).rep D u v (-A) := by
  rw [AF.rep_iff, afNeg_def]; simp only [Int.cast_neg]
  have heq : (D : ℝ) * (-A) - ((-a.c : ℝ) + (-a.a₁) * u + (-a.a₂) * v) =
      -((D : ℝ) * A - (a.c + a.a₁ * u + a.a₂ * v)) := by ring
  rw [heq, abs_neg]; exact ha

/-- Inner product `u0 * b0 + u1 * b1` of an exact integer vector `(u0, u1)` with `(b0, b1)`. -/
@[expose] def afInnerInt (u0 u1 : ℤ) (b0 b1 : AF) : AF :=
  ⟨u0 * b0.c + u1 * b1.c, u0 * b0.a₁ + u1 * b1.a₁, u0 * b0.a₂ + u1 * b1.a₂,
    u0.natAbs * b0.err + u1.natAbs * b1.err⟩

/-- Definitional expansion of `afInnerInt`. -/
theorem afInnerInt_def (u0 u1 : ℤ) (b0 b1 : AF) :
    afInnerInt u0 u1 b0 b1 =
      ⟨u0 * b0.c + u1 * b1.c, u0 * b0.a₁ + u1 * b1.a₁, u0 * b0.a₂ + u1 * b1.a₂,
        u0.natAbs * b0.err + u1.natAbs * b1.err⟩ := by rfl

/-- Soundness of `afInnerInt`. -/
theorem afInnerInt_rep {D : ℕ} (u0 u1 : ℤ) {b0 b1 : AF} {u v B0 B1 : ℝ}
    (hb0 : b0.rep D u v B0) (hb1 : b1.rep D u v B1) :
    (afInnerInt u0 u1 b0 b1).rep D u v (u0 * B0 + u1 * B1) := by
  rw [AF.rep_iff, afInnerInt_def]
  simp only [Int.cast_add, Int.cast_mul, Nat.cast_add, Nat.cast_mul]
  have heq : (D : ℝ) * (u0 * B0 + u1 * B1) -
      ((u0 * b0.c + u1 * b1.c : ℝ) + (u0 * b0.a₁ + u1 * b1.a₁) * u +
        (u0 * b0.a₂ + u1 * b1.a₂) * v) =
      (u0 : ℝ) * ((D : ℝ) * B0 - (b0.c + b0.a₁ * u + b0.a₂ * v)) +
        (u1 : ℝ) * ((D : ℝ) * B1 - (b1.c + b1.a₁ * u + b1.a₂ * v)) := by ring
  rw [heq]
  have h1 : |(u0 : ℝ) * ((D : ℝ) * B0 - (b0.c + b0.a₁ * u + b0.a₂ * v))| ≤
      (u0.natAbs : ℝ) * b0.err := by
    rw [abs_mul, abs_intCast]; exact mul_le_mul_of_nonneg_left hb0 (Nat.cast_nonneg _)
  have h2 : |(u1 : ℝ) * ((D : ℝ) * B1 - (b1.c + b1.a₁ * u + b1.a₂ * v))| ≤
      (u1.natAbs : ℝ) * b1.err := by
    rw [abs_mul, abs_intCast]; exact mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end AffineArithmetic

/-! ### Section 2: Scaled Integer Boxes and Interval Predicates -/

section BoxChecks

/-- Scaled closed box predicate asserting `b = (lo₀, hi₀, lo₁, hi₁)` encloses `D • x`. -/
def inScaledBox (D : ℕ) (b : ℤ × ℤ × ℤ × ℤ) (x : Plane) : Prop :=
  (b.1 : ℝ) ≤ D * x 0 ∧ D * x 0 ≤ b.2.1 ∧ (b.2.2.1 : ℝ) ≤ D * x 1 ∧ D * x 1 ≤ b.2.2.2

/-- Definitional expansion of `inScaledBox`. -/
theorem inScaledBox_def (D : ℕ) (b : ℤ × ℤ × ℤ × ℤ) (x : Plane) :
    inScaledBox D b x =
      ((b.1 : ℝ) ≤ D * x 0 ∧ D * x 0 ≤ b.2.1 ∧ (b.2.2.1 : ℝ) ≤ D * x 1 ∧ D * x 1 ≤ b.2.2.2) :=
  by rfl

/-- Membership characterization of `inScaledBox`. -/
@[simp] theorem inScaledBox_iff {D : ℕ} {b : ℤ × ℤ × ℤ × ℤ} {x : Plane} :
    inScaledBox D b x ↔
      (b.1 : ℝ) ≤ D * x 0 ∧ D * x 0 ≤ b.2.1 ∧ (b.2.2.1 : ℝ) ≤ D * x 1 ∧ D * x 1 ≤ b.2.2.2 :=
  by rfl

/-- Minimum absolute value over an integer interval `[lo, hi]`. -/
@[expose] def afMinAbs (lo hi : ℤ) : ℤ :=
  if 0 ≤ lo then lo else if hi ≤ 0 then -hi else 0

private lemma afMinAbs_sq_le {lo hi : ℤ} {t : ℝ} (hlo : (lo : ℝ) ≤ t) (hhi : t ≤ hi) :
    ((afMinAbs lo hi : ℤ) : ℝ) ^ 2 ≤ t ^ 2 := by
  rw [afMinAbs]; split_ifs with h1 h2
  · have h1' : (0 : ℝ) ≤ lo := by exact_mod_cast h1
    nlinarith
  · have h2' : (hi : ℝ) ≤ 0 := by exact_mod_cast h2
    rw [Int.cast_neg]; nlinarith
  · simp [sq_nonneg]

/-- Decidable check that every point in box `b` at scale `D` satisfies `B < ‖x‖ ^ 2`. -/
@[expose] def afBoxNormSqGt (D : ℕ) (B : ℤ) (b : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let m0 := afMinAbs b.1 b.2.1; let m1 := afMinAbs b.2.2.1 b.2.2.2
  B * (D : ℤ) * D < m0 * m0 + m1 * m1

/-- Soundness of `afBoxNormSqGt`. -/
theorem afBoxNormSqGt_sound {D : ℕ} (hD : 0 < D) {B : ℤ} {b : ℤ × ℤ × ℤ × ℤ} {x : Plane}
    (hx : inScaledBox D b x) (h : afBoxNormSqGt D B b = true) : (B : ℝ) < ‖x‖ ^ 2 := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  rw [inScaledBox_iff] at hx
  dsimp only [afBoxNormSqGt] at h
  have h1 : (B : ℝ) * D * D < (afMinAbs b.1 b.2.1 : ℝ) ^ 2 +
      (afMinAbs b.2.2.1 b.2.2.2 : ℝ) ^ 2 := by
    have hlt := decide_eq_true_eq.mp h
    have hlt' : (B : ℝ) * D * D < (afMinAbs b.1 b.2.1 : ℝ) * afMinAbs b.1 b.2.1 +
        afMinAbs b.2.2.1 b.2.2.2 * afMinAbs b.2.2.1 b.2.2.2 := by exact_mod_cast hlt
    linarith
  have h2 : (afMinAbs b.1 b.2.1 : ℝ) ^ 2 + (afMinAbs b.2.2.1 b.2.2.2 : ℝ) ^ 2 ≤
      (D : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sq_fin2]; linarith [afMinAbs_sq_le hx.1 hx.2.1, afMinAbs_sq_le hx.2.2.1 hx.2.2.2]
  nlinarith [sq_pos_of_pos hD_pos]

/-- Interval multiplication lower endpoint on integer bounds. -/
@[expose] def afMulLo (aLo aHi bLo bHi : ℤ) : ℤ :=
  min (min (aLo * bLo) (aLo * bHi)) (min (aHi * bLo) (aHi * bHi))

/-- Interval multiplication upper endpoint on integer bounds. -/
@[expose] def afMulHi (aLo aHi bLo bHi : ℤ) : ℤ :=
  max (max (aLo * bLo) (aLo * bHi)) (max (aHi * bLo) (aHi * bHi))

private lemma afMulBounds {aLo aHi bLo bHi : ℤ} {A B : ℝ}
    (ha1 : (aLo : ℝ) ≤ A) (ha2 : A ≤ aHi) (hb1 : (bLo : ℝ) ≤ B) (hb2 : B ≤ bHi) :
    (afMulLo aLo aHi bLo bHi : ℝ) ≤ A * B ∧ A * B ≤ afMulHi aLo aHi bLo bHi := by
  dsimp only [afMulLo, afMulHi]; push_cast
  have hL : ∀ c : ℝ,
      min (c * bLo) (c * bHi) ≤ c * B ∧ c * B ≤ max (c * bLo) (c * bHi) := fun c ↦ by
    rcases le_total 0 c with hc | hc
    exacts [⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩,
      ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩]
  have h1 := hL aLo; have h2 := hL aHi
  rcases le_total 0 B with hB | hB
  · exact ⟨le_trans (min_le_left _ _) (h1.1.trans (by nlinarith)),
      le_trans (by nlinarith) (h2.2.trans (le_max_right _ _))⟩
  · exact ⟨le_trans (min_le_right _ _) (h2.1.trans (by nlinarith)),
      le_trans (by nlinarith) (h1.2.trans (le_max_left _ _))⟩

/-- Decidable check that `0 < areaForm x y` for all `x` in box `a` and `y` in box `b`. -/
@[expose] def afBoxAreaPos (a b : ℤ × ℤ × ℤ × ℤ) : Bool :=
  0 < afMulLo a.1 a.2.1 b.2.2.1 b.2.2.2 - afMulHi a.2.2.1 a.2.2.2 b.1 b.2.1

/-- Decidable check that `areaForm x y < 0` for all `x` in box `a` and `y` in box `b`. -/
@[expose] def afBoxAreaNeg (a b : ℤ × ℤ × ℤ × ℤ) : Bool :=
  afMulHi a.1 a.2.1 b.2.2.1 b.2.2.2 - afMulLo a.2.2.1 a.2.2.2 b.1 b.2.1 < 0

/-- Soundness of `afBoxAreaPos`. -/
theorem afBoxAreaPos_sound {D : ℕ} (hD : 0 < D) {a b : ℤ × ℤ × ℤ × ℤ} {x y : Plane}
    (hx : inScaledBox D a x) (hy : inScaledBox D b y) (h : afBoxAreaPos a b = true) :
    0 < areaForm x y := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  rw [inScaledBox_iff] at hx hy
  dsimp only [afBoxAreaPos] at h
  have h1 := (afMulBounds hx.1 hx.2.1 hy.2.2.1 hy.2.2.2).1
  have h2 := (afMulBounds hx.2.2.1 hx.2.2.2 hy.1 hy.2.1).2
  have hgt : (0 : ℝ) < (afMulLo a.1 a.2.1 b.2.2.1 b.2.2.2 : ℝ) -
      afMulHi a.2.2.1 a.2.2.2 b.1 b.2.1 := by exact_mod_cast decide_eq_true_eq.mp h
  have harea : (D : ℝ) ^ 2 * areaForm x y =
      (D * x 0) * (D * y 1) - (D * x 1) * (D * y 0) := by
    rw [stdPlaneOrientation_areaForm_apply]; ring
  nlinarith [sq_pos_of_pos hD_pos]

/-- Soundness of `afBoxAreaNeg`. -/
theorem afBoxAreaNeg_sound {D : ℕ} (hD : 0 < D) {a b : ℤ × ℤ × ℤ × ℤ} {x y : Plane}
    (hx : inScaledBox D a x) (hy : inScaledBox D b y) (h : afBoxAreaNeg a b = true) :
    areaForm x y < 0 := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  rw [inScaledBox_iff] at hx hy
  dsimp only [afBoxAreaNeg] at h
  have h1 := (afMulBounds hx.1 hx.2.1 hy.2.2.1 hy.2.2.2).2
  have h2 := (afMulBounds hx.2.2.1 hx.2.2.2 hy.1 hy.2.1).1
  have hlt : (afMulHi a.1 a.2.1 b.2.2.1 b.2.2.2 : ℝ) -
      afMulLo a.2.2.1 a.2.2.2 b.1 b.2.1 < 0 := by exact_mod_cast decide_eq_true_eq.mp h
  have harea : (D : ℝ) ^ 2 * areaForm x y =
      (D * x 0) * (D * y 1) - (D * x 1) * (D * y 0) := by
    rw [stdPlaneOrientation_areaForm_apply]; ring
  nlinarith [sq_pos_of_pos hD_pos]

/-- Decidable separation check for two scaled closed boxes `a` and `b`. -/
@[expose] def afBoxDisjoint (a b : ℤ × ℤ × ℤ × ℤ) : Bool :=
  a.2.1 < b.1 || b.2.1 < a.1 || a.2.2.2 < b.2.2.1 || b.2.2.2 < a.2.2.1

/-- Soundness of `afBoxDisjoint`. -/
theorem afBoxDisjoint_sound {D : ℕ} {a b : ℤ × ℤ × ℤ × ℤ} {x y : Plane}
    (hx : inScaledBox D a x) (hy : inScaledBox D b y) (h : afBoxDisjoint a b = true) :
    x ≠ y := by
  rintro rfl
  rw [inScaledBox_iff] at hx hy
  simp only [afBoxDisjoint, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h1 | h2) | h3) | h4
  · have : (a.2.1 : ℝ) < b.1 := by exact_mod_cast h1
    linarith [hx.2.1, hy.1]
  · have : (b.2.1 : ℝ) < a.1 := by exact_mod_cast h2
    linarith [hx.1, hy.2.1]
  · have : (a.2.2.2 : ℝ) < b.2.2.1 := by exact_mod_cast h3
    linarith [hx.2.2.2, hy.2.2.1]
  · have : (b.2.2.2 : ℝ) < a.2.2.1 := by exact_mod_cast h4
    linarith [hx.2.2.1, hy.2.2.2]

/-- Parameterize a symmetric open coordinate interval `((c - r) / D, (c + r) / D)` by `|u| ≤ 1`
with `(D : ℝ) * X = c + r * u`. -/
theorem openBox_sym_rep {D : ℕ} (hD : 0 < D) (c r : ℤ) (hr : 0 < r) (X : ℝ)
    (hlo : ((c : ℝ) - r) / D < X) (hhi : X < ((c : ℝ) + r) / D) :
    ∃ u : ℝ, |u| ≤ 1 ∧ (D : ℝ) * X - (c + r * u) = 0 := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨((D : ℝ) * X - c) / r, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, abs_le]
    have h1 := (div_lt_iff₀ hD_pos).mp hlo; have h2 := (lt_div_iff₀ hD_pos).mp hhi
    constructor <;> linarith
  · rw [mul_div_cancel₀ _ hr_pos.ne']; ring

end BoxChecks

end Papers.arxiv_2510_11869
