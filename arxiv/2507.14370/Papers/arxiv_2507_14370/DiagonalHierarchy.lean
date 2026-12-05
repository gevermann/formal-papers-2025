module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14370.CliffordGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal Clifford Hierarchy ($\mathcal{D}_k^n$ and $Diag_k^n$)

This module gives an unconditional proof of the Cui–Gottesman–Krishna (2017) classification of
diagonal gates in the $n$-qubit Clifford hierarchy, together with all diagonal-gate results used
in `arXiv:2507.14370`:
- Boolean Möbius inversion and exact characterization of $\mathcal{D}_k^n$ (`diagHierarchySet`),
- Group structure of $\mathcal{D}_k^n$ (`Lemma \ref{diagGroup}`, L710) and cardinality formula
  Eq. (L866),
- Inclusions $\mathcal{D}_k^n \subseteq Diag_k^n \subseteq \mathcal{D}_{k+n}^n$ (L869),
  `Lemma \ref{D3/D2}` (L222), `Lemma \ref{diag}` (L706), and `Lemma \ref{gsc}` (L695),
- The $Z$-rotation picture Eq. (L824) and multi-controlled phase gate picture $\Lambda^m(Z^{1/2^l})$
  (including the exact level $l + m + 1$ and witness showing L863's prose $l + m$ is off by one),
- All five diagonal lemmas of Appendix C (L828, L833, L840, L846, L871),
- Necessary conditions for a level-3 monomial gate $\pi d \in \mathcal{CH}_3$.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.BitString
open scoped ComplexOrder

/-! ### Complex $2^k$-th Roots of Unity -/

/-- Primitive $2^k$-th root of unity $\zeta_{2^k} = \exp(2\pi i / 2^k)$. -/
noncomputable def zeta2Pow (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℕ))

/-- Formula for `zeta2Pow k`. -/
theorem zeta2Pow_eq (k : ℕ) :
    zeta2Pow k = Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℕ)) := by
  rfl

/-- `zeta2Pow k` is a primitive $2^k$-th root of unity. -/
theorem isPrimitiveRoot_zeta2Pow (k : ℕ) : IsPrimitiveRoot (zeta2Pow k) (2 ^ k) :=
  Complex.isPrimitiveRoot_exp (2 ^ k) (pow_ne_zero k two_ne_zero)

/-- `zeta2Pow k` has unit modulus (`star ζ * ζ = 1`). -/
theorem zeta2Pow_unit (k : ℕ) : star (zeta2Pow k) * zeta2Pow k = 1 := by
  have hrew : (2 * Real.pi * Complex.I / (2 ^ k : ℕ) : ℂ) =
      (((2 * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [zeta2Pow, hrew, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  have hzero : (((2 * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * -Complex.I +
      ((2 * Real.pi / (2 ^ k : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Squaring `zeta2Pow (k + 1)` gives `zeta2Pow k`. -/
theorem zeta2Pow_succ_sq (k : ℕ) : zeta2Pow (k + 1) ^ 2 = zeta2Pow k := by
  rw [zeta2Pow, zeta2Pow, ← Complex.exp_nat_mul]
  congr 1
  have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k two_ne_zero
  push_cast
  rw [pow_succ]
  field_simp [hne]

/-- `zeta2Pow 0 = 1`. -/
theorem zeta2Pow_zero : zeta2Pow 0 = 1 := by
  simp [zeta2Pow, Complex.exp_two_pi_mul_I]

/-- `zeta2Pow 1 = -1`. -/
theorem zeta2Pow_one : zeta2Pow 1 = -1 := by
  rw [zeta2Pow]
  have h : (2 * Real.pi * Complex.I / ((2 ^ 1 : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

/-- `zeta2Pow 2 = Complex.I`. -/
theorem zeta2Pow_two : zeta2Pow 2 = Complex.I := by
  rw [zeta2Pow]
  have h : (2 * Real.pi * Complex.I / ((2 ^ 2 : ℕ) : ℂ)) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- Canonical isomorphism from `ZMod (2 ^ k)` to $2^k$-th roots of unity in `ℂ`. -/
noncomputable def zmodRoot (k : ℕ) (a : ZMod (2 ^ k)) : ℂ :=
  zeta2Pow k ^ a.val

/-- `zmodRoot k a` has unit modulus. -/
theorem zmodRoot_unit (k : ℕ) (a : ZMod (2 ^ k)) :
    star (zmodRoot k a) * zmodRoot k a = 1 := by
  rw [zmodRoot, star_pow, ← mul_pow, zeta2Pow_unit, one_pow]

/-- `zmodRoot k 0 = 1`. -/
@[simp] theorem zmodRoot_zero (k : ℕ) : zmodRoot k 0 = 1 := by
  simp [zmodRoot]

/-- `zmodRoot k` converts addition in `ZMod (2 ^ k)` to multiplication in `ℂ`. -/
theorem zmodRoot_add (k : ℕ) (a b : ZMod (2 ^ k)) :
    zmodRoot k (a + b) = zmodRoot k a * zmodRoot k b := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  rw [zmodRoot, zmodRoot, zmodRoot, ← pow_add, ZMod.val_add]
  have hpow : zeta2Pow k ^ (2 ^ k) = 1 := (isPrimitiveRoot_zeta2Pow k).pow_eq_one
  have hdiv : a.val + b.val = 2 ^ k * ((a.val + b.val) / 2 ^ k) + (a.val + b.val) % 2 ^ k :=
    (Nat.div_add_mod (a.val + b.val) (2 ^ k)).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]

/-- `zmodRoot k (-a) = (zmodRoot k a)⁻¹`. -/
theorem zmodRoot_neg (k : ℕ) (a : ZMod (2 ^ k)) :
    zmodRoot k (-a) = (zmodRoot k a)⁻¹ := by
  have h : zmodRoot k a * zmodRoot k (-a) = 1 := by
    rw [← zmodRoot_add, add_neg_cancel, zmodRoot_zero]
  exact eq_inv_of_mul_eq_one_right h

/-- `zmodRoot k (a - b) = zmodRoot k a * (zmodRoot k b)⁻¹`. -/
theorem zmodRoot_sub (k : ℕ) (a b : ZMod (2 ^ k)) :
    zmodRoot k (a - b) = zmodRoot k a * (zmodRoot k b)⁻¹ := by
  rw [sub_eq_add_neg, zmodRoot_add, zmodRoot_neg]

/-- `zmodRoot k` is a `2 ^ k`-th root of unity. -/
theorem zmodRoot_pow_two_pow (k : ℕ) (a : ZMod (2 ^ k)) :
    zmodRoot k a ^ (2 ^ k) = 1 := by
  rw [zmodRoot, ← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_zeta2Pow k).pow_eq_one, one_pow]

/-- `zmodRoot k` is injective. -/
theorem zmodRoot_injective (k : ℕ) : Function.Injective (zmodRoot k) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  intro a b h
  have hval : a.val = b.val :=
    (isPrimitiveRoot_zeta2Pow k).pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h
  exact (ZMod.val_injective (2 ^ k)) hval

/-- `zmodRoot k (m : ZMod (2 ^ k)) = zeta2Pow k ^ m`. -/
theorem zmodRoot_natCast (k m : ℕ) : zmodRoot k (m : ZMod (2 ^ k)) = zeta2Pow k ^ m := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  rw [zmodRoot, ZMod.val_natCast]
  have hpow : zeta2Pow k ^ (2 ^ k) = 1 := (isPrimitiveRoot_zeta2Pow k).pow_eq_one
  have hdiv : m = 2 ^ k * (m / 2 ^ k) + m % 2 ^ k := (Nat.div_add_mod m (2 ^ k)).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hpow, one_pow, one_mul]

/-- Characterization of $2^k$-th roots of unity in `ℂ`. -/
theorem pow_two_pow_eq_one_iff (k : ℕ) (z : ℂ) :
    z ^ (2 ^ k) = 1 ↔ ∃ a : ZMod (2 ^ k), z = zmodRoot k a := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  constructor
  · intro hz
    rcases (isPrimitiveRoot_zeta2Pow k).eq_pow_of_pow_eq_one hz with ⟨i, hi, rfl⟩
    refine ⟨(i : ZMod (2 ^ k)), ?_⟩
    rw [zmodRoot, ZMod.val_natCast_of_lt hi]
  · rintro ⟨a, rfl⟩
    exact zmodRoot_pow_two_pow k a

/-- `zmodRoot 1` takes values `±1`. -/
theorem zmodRoot_one_apply (a : ZMod 2) :
    zmodRoot 1 a = if a = 1 then -1 else 1 := by
  have ha : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha with rfl | rfl
  · simp [zmodRoot]
  · have hv : (1 : ZMod 2).val = 1 := rfl
    change zeta2Pow 1 ^ (1 : ZMod 2).val = if (1 : ZMod 2) = 1 then -1 else 1
    simp [zeta2Pow_one, hv]

/-- `zmodRoot 2` equals `Complex.I ^ a.val`. -/
theorem zmodRoot_two_apply (a : ZMod 4) : zmodRoot 2 a = Complex.I ^ a.val := by
  rw [zmodRoot, zeta2Pow_two]

/-- The doubling homomorphism `ZMod (2 ^ k) →+ ZMod (2 ^ (k + 1))` sending `a ↦ 2 * a.val`. -/
def doubleLift (k : ℕ) : ZMod (2 ^ k) →+ ZMod (2 ^ (k + 1)) where
  toFun a := ((2 * a.val : ℕ) : ZMod (2 ^ (k + 1)))
  map_zero' := by simp
  map_add' a b := by
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
    rw [ZMod.val_add]
    have hmod : 2 * ((a.val + b.val) % 2 ^ k) = (2 * a.val + 2 * b.val) % 2 ^ (k + 1) := by
      rw [pow_succ', ← mul_add, Nat.mul_mod_mul_left]
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_mod]

/-- Exact `.val` of `doubleLift k a`. -/
theorem doubleLift_val (k : ℕ) (a : ZMod (2 ^ k)) : (doubleLift k a).val = 2 * a.val := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have hlt : 2 * a.val < 2 ^ (k + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) (by omega)
  exact ZMod.val_natCast_of_lt hlt

/-- `doubleLift k` is injective. -/
theorem doubleLift_injective (k : ℕ) : Function.Injective (doubleLift k) := by
  intro a b h
  have hval := congr_arg ZMod.val h
  rw [doubleLift_val, doubleLift_val] at hval
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  exact (ZMod.val_injective (2 ^ k)) (by omega)

/-- `zmodRoot (k + 1) (doubleLift k a) = zmodRoot k a`. -/
theorem zmodRoot_doubleLift (k : ℕ) (a : ZMod (2 ^ k)) :
    zmodRoot (k + 1) (doubleLift k a) = zmodRoot k a := by
  rw [zmodRoot, zmodRoot, doubleLift_val, pow_mul, zeta2Pow_succ_sq]

/-- `doubleLift k` multiplies `2`-divisibility by one power of `2`. -/
theorem two_pow_succ_dvd_doubleLift_iff (k m : ℕ) (a : ZMod (2 ^ k)) :
    ((2 : ZMod (2 ^ (k + 1))) ^ (m + 1)) ∣ doubleLift k a ↔
      ((2 : ZMod (2 ^ k)) ^ m) ∣ a := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) two_ne_zero⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(c.val : ZMod (2 ^ k)), ?_⟩
    have hc' : ((2 * a.val : ℕ) : ZMod (2 ^ (k + 1))) =
        ((2 * (2 ^ m * c.val) : ℕ) : ZMod (2 ^ (k + 1))) := by
      calc ((2 * a.val : ℕ) : ZMod (2 ^ (k + 1)))
          = doubleLift k a := rfl
        _ = (2 : ZMod (2 ^ (k + 1))) ^ (m + 1) * c := hc
        _ = ((2 * (2 ^ m * c.val) : ℕ) : ZMod (2 ^ (k + 1))) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
            ring
    rw [ZMod.natCast_eq_natCast_iff] at hc'
    have hdvd : (2 ^ (k + 1) : ℤ) ∣ ((2 * a.val : ℕ) : ℤ) - ((2 * (2 ^ m * c.val) : ℕ) : ℤ) := by
      have hmod := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hc'.symm)
      simpa using hmod
    have hdvd2 : (2 ^ k : ℤ) ∣ (a.val : ℤ) - ((2 ^ m * c.val : ℕ) : ℤ) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      push_cast at hq ⊢
      have h2k : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := pow_succ' 2 k
      rw [h2k] at hq
      linarith
    have hmod_nat : a.val ≡ 2 ^ m * c.val [MOD 2 ^ k] := by
      rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
      have hneg := dvd_neg.mpr hdvd2
      simpa [neg_sub] using hneg
    have hcast : ((a.val : ℕ) : ZMod (2 ^ k)) = ((2 ^ m * c.val : ℕ) : ZMod (2 ^ k)) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod_nat
    simpa [ZMod.natCast_zmod_val] using hcast
  · rintro ⟨b, rfl⟩
    refine ⟨(b.val : ZMod (2 ^ (k + 1))), ?_⟩
    have hmod : (2 ^ m * b).val ≡ 2 ^ m * b.val [MOD 2 ^ k] := by
      have hcast : (((2 ^ m * b).val : ℕ) : ZMod (2 ^ k)) =
          ((2 ^ m * b.val : ℕ) : ZMod (2 ^ k)) := by
        simp
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hmod2 : 2 * (2 ^ m * b).val ≡ 2 * (2 ^ m * b.val) [MOD 2 ^ (k + 1)] := by
      simpa [pow_succ'] using Nat.ModEq.mul_left' 2 hmod
    have hcast2 : ((2 * (2 ^ m * b).val : ℕ) : ZMod (2 ^ (k + 1))) =
        ((2 * (2 ^ m * b.val) : ℕ) : ZMod (2 ^ (k + 1))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod2
    calc doubleLift k ((2 : ZMod (2 ^ k)) ^ m * b)
        = ((2 * ((2 : ZMod (2 ^ k)) ^ m * b).val : ℕ) : ZMod (2 ^ (k + 1))) := rfl
      _ = ((2 * (2 ^ m * b.val) : ℕ) : ZMod (2 ^ (k + 1))) := hcast2
      _ = (2 : ZMod (2 ^ (k + 1))) ^ (m + 1) * (b.val : ZMod (2 ^ (k + 1))) := by
          push_cast; ring

/-- An element of `ZMod (2 ^ (k + 1))` lies in the range of `doubleLift k` iff `2` divides it. -/
theorem mem_range_doubleLift_iff (k : ℕ) (y : ZMod (2 ^ (k + 1))) :
    (∃ a : ZMod (2 ^ k), doubleLift k a = y) ↔ (2 : ZMod (2 ^ (k + 1))) ∣ y := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) two_ne_zero⟩
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(a.val : ZMod (2 ^ (k + 1))), ?_⟩
    simp [doubleLift]
  · rintro ⟨c, rfl⟩
    refine ⟨(c.val : ZMod (2 ^ k)), ?_⟩
    have hmod : (c.val : ZMod (2 ^ k)).val ≡ c.val [MOD 2 ^ k] := by
      rw [ZMod.val_natCast]
      exact Nat.mod_modEq _ _
    have hmod2 : 2 * (c.val : ZMod (2 ^ k)).val ≡ 2 * c.val [MOD 2 ^ (k + 1)] := by
      simpa [pow_succ'] using Nat.ModEq.mul_left' 2 hmod
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod2
    simpa [doubleLift, ZMod.natCast_zmod_val] using hcast

/-- Squaring `zmodRoot (k + 1) a` gives `zmodRoot k (ZMod.castHom _ _ a)`. -/
theorem zmodRoot_succ_sq (k : ℕ) (a : ZMod (2 ^ (k + 1))) :
    zmodRoot (k + 1) a ^ 2 =
      zmodRoot k (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) a) := by
  rw [zmodRoot, ← pow_mul, mul_comm, pow_mul, zeta2Pow_succ_sq]
  have hcast : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) a =
      (a.val : ZMod (2 ^ k)) := by
    have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero (k + 1) two_ne_zero⟩
    calc ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) a
        = ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))
            ((a.val : ℕ) : ZMod (2 ^ (k + 1))) := by rw [ZMod.natCast_zmod_val]
      _ = (a.val : ZMod (2 ^ k)) := map_natCast _ _
  rw [hcast, zmodRoot_natCast]

/-- Construct a diagonal unitary in `Diag_k^n` from an exponent function into `ZMod (2 ^ k)`. -/
noncomputable def diagRootUnitary {n k : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ k)) :
    QubitUnitary n :=
  diagUnitary (fun x => zmodRoot k (f x)) (fun x => zmodRoot_unit k (f x))

theorem diagRootUnitary_isDiagonal {n k : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ k)) :
    IsDiagonal (diagRootUnitary f) :=
  diagUnitary_isDiagonal _ _

@[simp] theorem diagEntry_diagRootUnitary {n k : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ k))
    (x : Fin n → Bool) :
    diagEntry (diagRootUnitary f) x = zmodRoot k (f x) :=
  diagEntry_diagUnitary _ _ x

theorem diagRootUnitary_injective (n k : ℕ) :
    Function.Injective (@diagRootUnitary n k) := by
  intro f g h
  ext x
  have hx := congr_arg (fun U : QubitUnitary n => diagEntry U x) h
  simp only [diagEntry_diagRootUnitary] at hx
  exact zmodRoot_injective k hx

theorem diagRootUnitary_add {n k : ℕ} (f g : (Fin n → Bool) → ZMod (2 ^ k)) :
    diagRootUnitary (f + g) = diagRootUnitary f * diagRootUnitary g := by
  apply IsDiagonal.ext (diagRootUnitary_isDiagonal _)
    ((diagRootUnitary_isDiagonal _).mul (diagRootUnitary_isDiagonal _))
  intro x
  rw [(diagRootUnitary_isDiagonal f).diagEntry_mul (diagRootUnitary_isDiagonal g),
    diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, diagEntry_diagRootUnitary,
    Pi.add_apply, zmodRoot_add]

theorem diagRootUnitary_neg {n k : ℕ} (f : (Fin n → Bool) → ZMod (2 ^ k)) :
    diagRootUnitary (-f) = (diagRootUnitary f)⁻¹ := by
  apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (diagRootUnitary_isDiagonal _).inv
  intro x
  rw [(diagRootUnitary_isDiagonal f).diagEntry_inv, diagEntry_diagRootUnitary,
    diagEntry_diagRootUnitary, Pi.neg_apply, zmodRoot_neg]

theorem diagRootUnitary_zero (n k : ℕ) :
    diagRootUnitary (0 : (Fin n → Bool) → ZMod (2 ^ k)) = 1 := by
  apply IsDiagonal.ext (diagRootUnitary_isDiagonal _) (isDiagonal_one n)
  intro x
  simp

/-- Characterization of `diagRootGroup n k` via `diagRootUnitary`. -/
theorem mem_diagRootGroup_iff {n k : ℕ} (D : QubitUnitary n) :
    D ∈ diagRootGroup n k ↔
      ∃ f : (Fin n → Bool) → ZMod (2 ^ k), f 0 = 0 ∧ D = diagRootUnitary f := by
  rw [mem_diagRootGroup_iff_entries]
  constructor
  · rintro ⟨hD, h0, hpow⟩
    have hex : ∀ x, ∃ a : ZMod (2 ^ k), diagEntry D x = zmodRoot k a :=
      fun x => (pow_two_pow_eq_one_iff k (diagEntry D x)).mp (hpow x)
    choose f hf using hex
    refine ⟨f, ?_, ?_⟩
    · apply zmodRoot_injective k
      rw [← hf 0, h0, zmodRoot_zero]
    · exact IsDiagonal.ext hD (diagRootUnitary_isDiagonal f) (fun x => by simp [hf x])
  · rintro ⟨f, hf0, rfl⟩
    refine ⟨diagRootUnitary_isDiagonal f, ?_, ?_⟩
    · simp [hf0]
    · intro x; simp [zmodRoot_pow_two_pow]

/-! ### Boolean Möbius Inversion and Discrete Derivatives -/

/-- Support of a bitstring `x : Fin n → Bool` as a `Finset (Fin n)`. -/
def bitSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- Indicator bitstring of a `Finset (Fin n)`. -/
def bitInd {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

@[simp] theorem mem_bitSupp_iff {n : ℕ} {x : Fin n → Bool} {i : Fin n} :
    i ∈ bitSupp x ↔ x i = true := by
  simp [bitSupp]

@[simp] theorem bitInd_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    bitInd S i = decide (i ∈ S) := by
  rfl

/-- Standard basis bitstring `e_j` with a single `true` at wire `j`. -/
def singleBit {n : ℕ} (j : Fin n) : Fin n → Bool :=
  fun i => decide (i = j)

@[simp] theorem bitSupp_bitInd {n : ℕ} (S : Finset (Fin n)) : bitSupp (bitInd S) = S := by
  ext i; simp [bitSupp, bitInd]

@[simp] theorem bitInd_bitSupp {n : ℕ} (x : Fin n → Bool) : bitInd (bitSupp x) = x := by
  ext i; cases h : x i <;> simp [bitInd, bitSupp, h]

@[simp] theorem bitInd_empty (n : ℕ) : bitInd (∅ : Finset (Fin n)) = 0 := by
  ext i; rfl

@[simp] theorem bitSupp_zero (n : ℕ) : bitSupp (0 : Fin n → Bool) = ∅ := by
  ext i; simp [bitSupp]

@[simp] theorem bitInd_singleton {n : ℕ} (j : Fin n) :
    bitInd ({j} : Finset (Fin n)) = singleBit j := by
  ext i; simp [bitInd, singleBit]

theorem bitInd_insert_of_not_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    bitInd (insert j S) = bitInd S + singleBit j := by
  ext i
  simp only [bitInd, singleBit, Pi.add_apply, bool_add_eq_xor]
  by_cases hi : i = j
  · subst hi; simp [hj]
  · simp [hi]

theorem bitSupp_add_singleBit_of_mem {n : ℕ} {x : Fin n → Bool} {j : Fin n}
    (hj : j ∈ bitSupp x) :
    bitSupp (x + singleBit j) = (bitSupp x).erase j := by
  ext i
  simp only [bitSupp, singleBit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Pi.add_apply, bool_add_eq_xor] at hj ⊢
  by_cases hi : i = j
  · subst hi; simp [hj]
  · simp [hi]

/-- Evaluate a Boolean polynomial given by its Möbius coefficients `c : Finset (Fin n) → A`. -/
def mobiusEval {n : ℕ} {A : Type*} [AddCommGroup A] (c : Finset (Fin n) → A)
    (x : Fin n → Bool) : A :=
  ∑ S ∈ (bitSupp x).powerset, c S

theorem mobiusEval_eq {n : ℕ} {A : Type*} [AddCommGroup A] (c : Finset (Fin n) → A)
    (x : Fin n → Bool) : mobiusEval c x = ∑ S ∈ (bitSupp x).powerset, c S := by
  rfl

/-- Möbius coefficients of a function `f : (Fin n → Bool) → A`. -/
def mobiusCoeff {n : ℕ} {A : Type*} [AddCommGroup A] (f : (Fin n → Bool) → A)
    (S : Finset (Fin n)) : A :=
  ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (bitInd T)

theorem mobiusCoeff_eq {n : ℕ} {A : Type*} [AddCommGroup A] (f : (Fin n → Bool) → A)
    (S : Finset (Fin n)) :
    mobiusCoeff f S = ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (bitInd T) := by
  rfl

@[simp] theorem mobiusCoeff_empty {n : ℕ} {A : Type*} [AddCommGroup A]
    (f : (Fin n → Bool) → A) : mobiusCoeff f ∅ = f 0 := by
  simp [mobiusCoeff]

theorem mobiusCoeff_zero {n : ℕ} {A : Type*} [AddCommGroup A] (S : Finset (Fin n)) :
    mobiusCoeff (0 : (Fin n → Bool) → A) S = 0 := by
  simp [mobiusCoeff]

theorem mobiusCoeff_add {n : ℕ} {A : Type*} [AddCommGroup A]
    (f g : (Fin n → Bool) → A) (S : Finset (Fin n)) :
    mobiusCoeff (f + g) S = mobiusCoeff f S + mobiusCoeff g S := by
  simp only [mobiusCoeff, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem mobiusCoeff_neg {n : ℕ} {A : Type*} [AddCommGroup A]
    (f : (Fin n → Bool) → A) (S : Finset (Fin n)) :
    mobiusCoeff (-f) S = -mobiusCoeff f S := by
  simp only [mobiusCoeff, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

theorem mobiusCoeff_sub {n : ℕ} {A : Type*} [AddCommGroup A]
    (f g : (Fin n → Bool) → A) (S : Finset (Fin n)) :
    mobiusCoeff (f - g) S = mobiusCoeff f S - mobiusCoeff g S := by
  rw [sub_eq_add_neg, mobiusCoeff_add, mobiusCoeff_neg, ← sub_eq_add_neg]

theorem mobiusCoeff_map {n : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) (f : (Fin n → Bool) → A) (S : Finset (Fin n)) :
    mobiusCoeff (fun x => φ (f x)) S = φ (mobiusCoeff f S) := by
  simp only [mobiusCoeff, map_sum, map_zsmul]

/-- Alternating sum over subsets between `T` and `R`: `1` if `T = R`, `0` otherwise. -/
private theorem sum_neg_one_pow_interval {α : Type*} [DecidableEq α] {T R : Finset α}
    (hTR : T ⊆ R) :
    (∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) =
      if T = R then 1 else 0 := by
  have hbij : ∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card) =
      ∑ U ∈ (R \ T).powerset, (-1 : ℤ) ^ U.card := by
    refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl T)
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, hEq]
    · intro U hU
      rw [Finset.mem_powerset] at hU
      refine ⟨U ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) hTR, Finset.subset_union_right⟩
      · have hdisj : Disjoint U T :=
          Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
    · intro S hS
      simp only [Finset.mem_filter] at hS
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2]
  rw [hbij, Finset.sum_powerset_neg_one_pow_card]
  have hiff : R \ T = ∅ ↔ T = R := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hTR h, fun h => h ▸ Finset.Subset.refl R⟩
  rw [if_congr hiff rfl rfl]

/-- Boolean Möbius inversion: evaluating the Möbius coefficients recovers `f`. -/
theorem mobiusEval_mobiusCoeff {n : ℕ} {A : Type*} [AddCommGroup A]
    (f : (Fin n → Bool) → A) (x : Fin n → Bool) :
    mobiusEval (mobiusCoeff f) x = f x := by
  let R := bitSupp x
  have hstep : mobiusEval (mobiusCoeff f) x =
      ∑ T ∈ R.powerset,
        (∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) •
          f (bitInd T) := by
    simp only [mobiusEval, mobiusCoeff, R]
    have h1 : ∀ S ∈ R.powerset,
        ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (bitInd T) =
        ∑ T ∈ R.powerset,
          if T ⊆ S then ((-1 : ℤ) ^ (S.card - T.card)) • f (bitInd T) else 0 := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hS, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_smul, ← Finset.sum_filter]
  rw [hstep]
  have hterm : ∀ T ∈ R.powerset,
      (∑ S ∈ R.powerset.filter (fun S => T ⊆ S), (-1 : ℤ) ^ (S.card - T.card)) • f (bitInd T) =
      if T = R then f (bitInd R) else 0 := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [sum_neg_one_pow_interval hT]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' R.powerset R]
  simp [R]

/-- Boolean Möbius inversion (dual direction): Möbius coefficients of `mobiusEval c` equal `c`. -/
theorem mobiusCoeff_mobiusEval {n : ℕ} {A : Type*} [AddCommGroup A]
    (c : Finset (Fin n) → A) (S : Finset (Fin n)) :
    mobiusCoeff (mobiusEval c) S = c S := by
  have hstep : mobiusCoeff (mobiusEval c) S =
      ∑ U ∈ S.powerset,
        (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℤ) ^ (S.card - T.card)) • c U := by
    simp only [mobiusCoeff, mobiusEval, bitSupp_bitInd]
    have h1 : ∀ T ∈ S.powerset,
        ((-1 : ℤ) ^ (S.card - T.card)) • (∑ U ∈ T.powerset, c U) =
        ∑ U ∈ S.powerset, if U ⊆ T then ((-1 : ℤ) ^ (S.card - T.card)) • c U else 0 := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      rw [Finset.smul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨h.trans hT, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_smul, ← Finset.sum_filter]
  rw [hstep]
  have hterm : ∀ U ∈ S.powerset,
      (∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℤ) ^ (S.card - T.card)) • c U =
      if U = S then c S else 0 := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    have hsign : ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℤ) ^ (S.card - T.card) =
        (-1 : ℤ) ^ (S.card - U.card) *
          ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℤ) ^ (T.card - U.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have h1 : U.card ≤ T.card := Finset.card_le_card hT.2
      have h2 : T.card ≤ S.card := Finset.card_le_card hT.1
      rw [← pow_add]
      have hpar : (S.card - U.card) + (T.card - U.card) =
          (S.card - T.card) + 2 * (T.card - U.card) := by omega
      rw [hpar, pow_add, pow_mul]
      norm_num
    rw [hsign, sum_neg_one_pow_interval hU]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S.powerset S]
  simp

/-- Normalized discrete derivative of `f` along basis direction `e_j`:
`derivBit j f x = f x + f e_j - f (x + e_j)`. -/
def derivBit {n : ℕ} {A : Type*} [AddCommGroup A] (j : Fin n)
    (f : (Fin n → Bool) → A) (x : Fin n → Bool) : A :=
  f x + f (singleBit j) - f (x + singleBit j)

theorem derivBit_apply {n : ℕ} {A : Type*} [AddCommGroup A] (j : Fin n)
    (f : (Fin n → Bool) → A) (x : Fin n → Bool) :
    derivBit j f x = f x + f (singleBit j) - f (x + singleBit j) := by
  rfl

/-- Normalized discrete derivative of `f` along vector `a`:
`derivBitVec a f x = f x + f a - f (x + a)`. -/
def derivBitVec {n : ℕ} {A : Type*} [AddCommGroup A] (a : Fin n → Bool)
    (f : (Fin n → Bool) → A) (x : Fin n → Bool) : A :=
  f x + f a - f (x + a)

theorem derivBitVec_apply {n : ℕ} {A : Type*} [AddCommGroup A] (a : Fin n → Bool)
    (f : (Fin n → Bool) → A) (x : Fin n → Bool) :
    derivBitVec a f x = f x + f a - f (x + a) := by
  rfl

@[simp] theorem derivBit_zero_arg {n : ℕ} {A : Type*} [AddCommGroup A] (j : Fin n)
    (f : (Fin n → Bool) → A) : derivBit j f 0 = f 0 := by
  simp [derivBit]

@[simp] theorem derivBitVec_zero_arg {n : ℕ} {A : Type*} [AddCommGroup A] (a : Fin n → Bool)
    (f : (Fin n → Bool) → A) : derivBitVec a f 0 = f 0 := by
  simp [derivBitVec]

@[simp] theorem derivBitVec_zero {n : ℕ} {A : Type*} [AddCommGroup A]
    (f : (Fin n → Bool) → A) (x : Fin n → Bool) : derivBitVec 0 f x = f 0 := by
  simp [derivBitVec]

theorem derivBitVec_singleBit {n : ℕ} {A : Type*} [AddCommGroup A] (j : Fin n)
    (f : (Fin n → Bool) → A) : derivBitVec (singleBit j) f = derivBit j f := by
  rfl

/-- Exact telescoping identity for `derivBitVec (a + singleBit j)`. -/
theorem derivBitVec_add_singleBit {n : ℕ} {A : Type*} [AddCommGroup A]
    (a : Fin n → Bool) (j : Fin n) (f : (Fin n → Bool) → A) (x : Fin n → Bool) :
    derivBitVec (a + singleBit j) f x =
      derivBitVec a f x + (derivBit j f (x + a) - derivBit j f a) := by
  simp only [derivBitVec, derivBit, add_assoc]
  abel

/-- Splitting `mobiusCoeff f (insert j S)` for `j ∉ S`. -/
private theorem mobiusCoeff_insert {n : ℕ} {A : Type*} [AddCommGroup A]
    (f : (Fin n → Bool) → A) {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    mobiusCoeff f (insert j S) =
      ∑ U ∈ S.powerset, ((-1 : ℤ) ^ (S.card - U.card)) •
        (f (bitInd (insert j U)) - f (bitInd U)) := by
  simp only [mobiusCoeff]
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.mem_powerset] at hU
      have hjU : j ∉ U := fun h => hj (hU h)
      have hle : U.card ≤ S.card := Finset.card_le_card hU
      rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hjU,
        Nat.succ_sub_succ_eq_sub, Nat.succ_sub hle, pow_succ]
      rw [mul_comm, mul_zsmul, neg_one_zsmul, smul_sub]
      abel
    · intro U₁ hU₁ U₂ hU₂ hEq
      have hU₁' : U₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_coe.mp hU₁)
      have hU₂' : U₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_coe.mp hU₂)
      have hj1 : j ∉ U₁ := fun h => hj (hU₁' h)
      have hj2 : j ∉ U₂ := fun h => hj (hU₂' h)
      have h := congr_arg (fun s => s.erase j) hEq
      simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using h
  · rw [Finset.disjoint_left]
    intro T hT hImg
    rw [Finset.mem_powerset] at hT
    rw [Finset.mem_image] at hImg
    rcases hImg with ⟨U, _, rfl⟩
    exact hj (hT (Finset.mem_insert_self j U))

/-- For `j ∉ T` and `T.Nonempty`, `mobiusCoeff (derivBit j f) T = - mobiusCoeff f (insert j T)`. -/
theorem mobiusCoeff_derivBit_not_mem {n : ℕ} {A : Type*} [AddCommGroup A]
    (j : Fin n) (f : (Fin n → Bool) → A) {T : Finset (Fin n)}
    (hj : j ∉ T) (hT : T.Nonempty) :
    mobiusCoeff (derivBit j f) T = -mobiusCoeff f (insert j T) := by
  rw [mobiusCoeff_insert f hj, ← Finset.sum_neg_distrib]
  simp only [mobiusCoeff, derivBit]
  have hconst : ∑ U ∈ T.powerset, ((-1 : ℤ) ^ (T.card - U.card)) • f (singleBit j) = 0 := by
    rw [← Finset.sum_smul]
    have h0 : (∑ U ∈ T.powerset, (-1 : ℤ) ^ (T.card - U.card)) = 0 := by
      have heq : ∑ U ∈ T.powerset, (-1 : ℤ) ^ (T.card - U.card) =
          (-1 : ℤ) ^ T.card * ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [Finset.mem_powerset] at hU
        have hle : U.card ≤ T.card := Finset.card_le_card hU
        rw [← pow_add]
        have hpar : T.card + U.card = (T.card - U.card) + 2 * U.card := by omega
        rw [hpar, pow_add, pow_mul]; norm_num
      rw [heq, Finset.sum_powerset_neg_one_pow_card_of_nonempty hT, mul_zero]
    rw [h0, zero_smul]
  calc ∑ U ∈ T.powerset,
        ((-1 : ℤ) ^ (T.card - U.card)) •
          (f (bitInd U) + f (singleBit j) - f (bitInd U + singleBit j))
      = (∑ U ∈ T.powerset,
          ((-1 : ℤ) ^ (T.card - U.card)) • (f (bitInd U) - f (bitInd U + singleBit j))) +
        (∑ U ∈ T.powerset, ((-1 : ℤ) ^ (T.card - U.card)) • f (singleBit j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [← smul_add]; congr 1; abel
    _ = ∑ U ∈ T.powerset,
          -(((-1 : ℤ) ^ (T.card - U.card)) • (f (bitInd (insert j U)) - f (bitInd U))) := by
          rw [hconst, add_zero]
          refine Finset.sum_congr rfl fun U hU => ?_
          rw [Finset.mem_powerset] at hU
          have hjU : j ∉ U := fun h => hj (hU h)
          rw [bitInd_insert_of_not_mem hjU, ← smul_neg, neg_sub]

/-- For `j ∈ T`, `mobiusCoeff (derivBit j f) T = 2 • mobiusCoeff f T`. -/
theorem mobiusCoeff_derivBit_mem {n : ℕ} {A : Type*} [AddCommGroup A]
    (j : Fin n) (f : (Fin n → Bool) → A) {T : Finset (Fin n)} (hj : j ∈ T) :
    mobiusCoeff (derivBit j f) T = (2 : ℤ) • mobiusCoeff f T := by
  let S := T.erase j
  have hjS : j ∉ S := Finset.notMem_erase j T
  have hT : insert j S = T := Finset.insert_erase hj
  rw [← hT, mobiusCoeff_insert _ hjS, mobiusCoeff_insert _ hjS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.mem_powerset] at hU
  have hjU : j ∉ U := fun h => hjS (hU h)
  have h1 : bitInd (insert j U) = bitInd U + singleBit j := bitInd_insert_of_not_mem hjU
  have h2 : bitInd (insert j U) + singleBit j = bitInd U := by
    rw [h1, Cslib.BitString.add_cancel_right]
  have hdiff : derivBit j f (bitInd (insert j U)) - derivBit j f (bitInd U) =
      (2 : ℤ) • (f (bitInd (insert j U)) - f (bitInd U)) := by
    simp only [derivBit, h2, two_zsmul]
    rw [← h1]; abel
  rw [hdiff, smul_comm]

/-! ### Cui–Gottesman–Krishna Classification of $\mathcal{D}_k^n$ -/

/-- The Cui–Gottesman–Krishna Möbius divisibility condition for $\mathcal{D}_k^n$:
`f 0 = 0` and for every nonempty `S`, `2 ^ (S.card - 1) ∣ mobiusCoeff f S` in `ZMod (2 ^ k)`. -/
def IsDiagHierarchyCoeff {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ZMod (2 ^ k)) : Prop :=
  f 0 = 0 ∧ ∀ S : Finset (Fin n), S.Nonempty →
    ((2 : ZMod (2 ^ k)) ^ (S.card - 1)) ∣ mobiusCoeff f S

theorem isDiagHierarchyCoeff_iff {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ZMod (2 ^ k)) :
    IsDiagHierarchyCoeff k f ↔
      f 0 = 0 ∧ ∀ S : Finset (Fin n), S.Nonempty →
        ((2 : ZMod (2 ^ k)) ^ (S.card - 1)) ∣ mobiusCoeff f S :=
  Iff.rfl

theorem isDiagHierarchyCoeff_zero (n k : ℕ) :
    IsDiagHierarchyCoeff k (0 : (Fin n → Bool) → ZMod (2 ^ k)) :=
  ⟨rfl, fun S _ => by rw [mobiusCoeff_zero]; exact dvd_zero _⟩

theorem IsDiagHierarchyCoeff.add {n k : ℕ} {f g : (Fin n → Bool) → ZMod (2 ^ k)}
    (hf : IsDiagHierarchyCoeff k f) (hg : IsDiagHierarchyCoeff k g) :
    IsDiagHierarchyCoeff k (f + g) :=
  ⟨by simp [hf.1, hg.1], fun S hS => by
    rw [mobiusCoeff_add]; exact dvd_add (hf.2 S hS) (hg.2 S hS)⟩

theorem IsDiagHierarchyCoeff.neg {n k : ℕ} {f : (Fin n → Bool) → ZMod (2 ^ k)}
    (hf : IsDiagHierarchyCoeff k f) :
    IsDiagHierarchyCoeff k (-f) :=
  ⟨by simp [hf.1], fun S hS => by
    rw [mobiusCoeff_neg]; exact dvd_neg.mpr (hf.2 S hS)⟩

theorem IsDiagHierarchyCoeff.sub {n k : ℕ} {f g : (Fin n → Bool) → ZMod (2 ^ k)}
    (hf : IsDiagHierarchyCoeff k f) (hg : IsDiagHierarchyCoeff k g) :
    IsDiagHierarchyCoeff k (f - g) :=
  ⟨by simp [hf.1, hg.1], fun S hS => by
    rw [mobiusCoeff_sub]; exact dvd_sub (hf.2 S hS) (hg.2 S hS)⟩

/-- `derivBit j` preserves `IsDiagHierarchyCoeff k` (and in fact gains a factor of 2). -/
theorem IsDiagHierarchyCoeff.derivBit_closed {n k : ℕ} {f : (Fin n → Bool) → ZMod (2 ^ k)}
    (hf : IsDiagHierarchyCoeff k f) (j : Fin n) :
    IsDiagHierarchyCoeff k (derivBit j f) := by
  refine ⟨by simp [hf.1], fun T hT => ?_⟩
  by_cases hj : j ∈ T
  · rw [mobiusCoeff_derivBit_mem j f hj]
    have h2 : (2 : ℤ) • mobiusCoeff f T = 2 * mobiusCoeff f T := by simp [two_mul]
    rw [h2]
    exact dvd_mul_of_dvd_right (hf.2 T hT) 2
  · rw [mobiusCoeff_derivBit_not_mem j f hj hT, dvd_neg]
    have hcard : (insert j T).card - 1 = (T.card - 1) + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos hT
      omega
    have hdvd := hf.2 (insert j T) (Finset.insert_nonempty j T)
    rw [hcard, pow_succ] at hdvd
    exact dvd_of_mul_right_dvd hdvd

/-- Translation `x ↦ f (x + a) - f a` preserves `IsDiagHierarchyCoeff k`. -/
theorem IsDiagHierarchyCoeff.translate {n k : ℕ} {f : (Fin n → Bool) → ZMod (2 ^ k)}
    (hf : IsDiagHierarchyCoeff k f) (a : Fin n → Bool) :
    IsDiagHierarchyCoeff k (fun x => f (x + a) - f a) := by
  suffices h : ∀ m (a : Fin n → Bool), (bitSupp a).card = m →
      IsDiagHierarchyCoeff k (fun x => f (x + a) - f a) from h _ a rfl
  intro m
  induction m with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by
      rw [← bitInd_bitSupp a, Finset.card_eq_zero.mp ha, bitInd_empty]
    subst ha0
    simpa [hf.1] using hf
  | succ m ih =>
    intro a ha
    have hne : (bitSupp a).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j, hj⟩
    let a' := a + singleBit j
    have ha'_card : (bitSupp a').card = m := by
      rw [bitSupp_add_singleBit_of_mem hj, Finset.card_erase_of_mem hj, ha]
      omega
    have hg : IsDiagHierarchyCoeff k (fun x => f (x + a') - f a') := ih a' ha'_card
    have hstep : (fun x => f (x + a) - f a) =
        (fun x => f (x + a') - f a') - derivBit j (fun x => f (x + a') - f a') := by
      ext x
      have ha_eq : a = a' + singleBit j := by simp [a', Cslib.BitString.add_cancel_right]
      have hcomm : x + singleBit j + a' = x + (a' + singleBit j) := by
        rw [add_assoc, add_comm (singleBit j) a']
      simp only [Pi.sub_apply, derivBit, ha_eq, hcomm, add_comm (singleBit j) a']
      abel
    rw [hstep]
    exact hg.sub (hg.derivBit_closed j)

/-- For `f` satisfying `IsDiagHierarchyCoeff (k + 1)`, `derivBit j f` lifts via `doubleLift k`
from a function satisfying `IsDiagHierarchyCoeff k`. -/
theorem IsDiagHierarchyCoeff.exists_derivBit_doubleLift {n k : ℕ}
    {f : (Fin n → Bool) → ZMod (2 ^ (k + 1))}
    (hf : IsDiagHierarchyCoeff (k + 1) f) (j : Fin n) :
    ∃ g : (Fin n → Bool) → ZMod (2 ^ k),
      IsDiagHierarchyCoeff k g ∧ ∀ x, derivBit j f x = doubleLift k (g x) := by
  have h2coeff : ∀ T : Finset (Fin n), (2 : ZMod (2 ^ (k + 1))) ∣ mobiusCoeff (derivBit j f) T := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [mobiusCoeff_empty, derivBit_zero_arg, hf.1]; exact dvd_zero _
    · by_cases hj : j ∈ T
      · rw [mobiusCoeff_derivBit_mem j f hj]
        exact ⟨mobiusCoeff f T, by simp [two_mul]⟩
      · rw [mobiusCoeff_derivBit_not_mem j f hj hT, dvd_neg]
        have hcard : 1 ≤ (insert j T).card - 1 := by
          rw [Finset.card_insert_of_notMem hj]
          have := hT.card_pos; omega
        have hdvd := hf.2 (insert j T) (Finset.insert_nonempty j T)
        exact dvd_trans (dvd_pow_self 2 (by omega)) hdvd
  have hpre : ∀ T : Finset (Fin n), ∃ c : ZMod (2 ^ k),
      doubleLift k c = mobiusCoeff (derivBit j f) T :=
    fun T => (mem_range_doubleLift_iff k _).mpr (h2coeff T)
  choose c hc using hpre
  let g : (Fin n → Bool) → ZMod (2 ^ k) := mobiusEval c
  have hlift : ∀ x, derivBit j f x = doubleLift k (g x) := by
    intro x
    rw [← mobiusEval_mobiusCoeff (derivBit j f) x]
    simp only [mobiusEval, g, map_sum]
    refine Finset.sum_congr rfl fun T _ => (hc T).symm
  refine ⟨g, ⟨?_, ?_⟩, hlift⟩
  · apply doubleLift_injective k
    rw [← hlift 0, derivBit_zero_arg, hf.1, map_zero]
  · intro T hT
    rw [← two_pow_succ_dvd_doubleLift_iff k (T.card - 1) (mobiusCoeff g T)]
    have hmc : doubleLift k (mobiusCoeff g T) = mobiusCoeff (derivBit j f) T := by
      rw [← mobiusCoeff_map]
      congr 1; ext x; exact (hlift x).symm
    rw [hmc]
    by_cases hj : j ∈ T
    · rw [mobiusCoeff_derivBit_mem j f hj]
      have h2 : (2 : ℤ) • mobiusCoeff f T = 2 * mobiusCoeff f T := by simp [two_mul]
      have h2p : ((2 : ZMod (2 ^ (k + 1))) ^ (T.card - 1 + 1)) =
          2 * ((2 : ZMod (2 ^ (k + 1))) ^ (T.card - 1)) := pow_succ' 2 (T.card - 1)
      rw [h2, h2p]
      exact mul_dvd_mul_left 2 (hf.2 T hT)
    · rw [mobiusCoeff_derivBit_not_mem j f hj hT, dvd_neg]
      have hcard : (insert j T).card - 1 = (T.card - 1) + 1 := by
        rw [Finset.card_insert_of_notMem hj]
        have := hT.card_pos; omega
      rw [← hcard]
      exact hf.2 (insert j T) (Finset.insert_nonempty j T)

/-- For `f` satisfying `IsDiagHierarchyCoeff (k + 1)` and any `a`, `derivBitVec a f` lifts via
`doubleLift k` from a function satisfying `IsDiagHierarchyCoeff k`. -/
theorem IsDiagHierarchyCoeff.exists_derivBitVec_doubleLift {n k : ℕ}
    {f : (Fin n → Bool) → ZMod (2 ^ (k + 1))}
    (hf : IsDiagHierarchyCoeff (k + 1) f) (a : Fin n → Bool) :
    ∃ g : (Fin n → Bool) → ZMod (2 ^ k),
      IsDiagHierarchyCoeff k g ∧ ∀ x, derivBitVec a f x = doubleLift k (g x) := by
  suffices h : ∀ m (a : Fin n → Bool), (bitSupp a).card = m →
      ∃ g : (Fin n → Bool) → ZMod (2 ^ k),
        IsDiagHierarchyCoeff k g ∧ ∀ x, derivBitVec a f x = doubleLift k (g x) from
    h _ a rfl
  intro m
  induction m with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by
      rw [← bitInd_bitSupp a, Finset.card_eq_zero.mp ha, bitInd_empty]
    subst ha0
    exact ⟨0, isDiagHierarchyCoeff_zero n k, fun x => by simp [hf.1]⟩
  | succ m ih =>
    intro a ha
    have hne : (bitSupp a).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j, hj⟩
    let a' := a + singleBit j
    have ha'_card : (bitSupp a').card = m := by
      rw [bitSupp_add_singleBit_of_mem hj, Finset.card_erase_of_mem hj, ha]
      omega
    rcases ih a' ha'_card with ⟨g₁, hg₁, hlift₁⟩
    rcases hf.exists_derivBit_doubleLift j with ⟨g₂, hg₂, hlift₂⟩
    refine ⟨g₁ + (fun x => g₂ (x + a') - g₂ a'), hg₁.add (hg₂.translate a'), fun x => ?_⟩
    have ha_eq : a = a' + singleBit j := by simp [a', Cslib.BitString.add_cancel_right]
    rw [ha_eq, derivBitVec_add_singleBit]
    simp only [Pi.add_apply, map_add, map_sub]
    rw [hlift₁ x, hlift₂ (x + a'), hlift₂ a']

/-- Converse lift: if `f 0 = 0` and every single-bit derivative `derivBit j f` lifts via
`doubleLift k` from an `IsDiagHierarchyCoeff k` function, then `IsDiagHierarchyCoeff (k + 1) f`. -/
theorem isDiagHierarchyCoeff_succ_of_derivBit {n k : ℕ}
    {f : (Fin n → Bool) → ZMod (2 ^ (k + 1))} (hf0 : f 0 = 0)
    (hderiv : ∀ j : Fin n, ∃ g : (Fin n → Bool) → ZMod (2 ^ k),
      IsDiagHierarchyCoeff k g ∧ ∀ x, derivBit j f x = doubleLift k (g x)) :
    IsDiagHierarchyCoeff (k + 1) f := by
  refine ⟨hf0, fun S hS => ?_⟩
  by_cases h1 : S.card = 1
  · rw [h1]; simp
  · rcases hS with ⟨j, hj⟩
    let T := S.erase j
    have hjT : j ∉ T := Finset.notMem_erase j S
    have hST : insert j T = S := Finset.insert_erase hj
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hj]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    rcases hderiv j with ⟨g, hg, hlift⟩
    have hmc : mobiusCoeff (derivBit j f) T = doubleLift k (mobiusCoeff g T) := by
      rw [← mobiusCoeff_map]
      congr 1; ext x; exact hlift x
    have hneg := mobiusCoeff_derivBit_not_mem j f hjT hTne
    rw [hST, hmc] at hneg
    have hcard : S.card - 1 = (T.card - 1) + 1 := by
      rw [← hST, Finset.card_insert_of_notMem hjT]
      have := hTne.card_pos; omega
    rw [hcard, ← dvd_neg, ← hneg]
    exact (two_pow_succ_dvd_doubleLift_iff k (T.card - 1) (mobiusCoeff g T)).mpr (hg.2 T hTne)

/-- Diagonal entry of `D * pauliXUnitary a * D⁻¹ * pauliXUnitary a`. -/
theorem diagEntry_diag_conj_pauliX {n : ℕ} {D : QubitUnitary n} (hD : IsDiagonal D)
    (a x : Fin n → Bool) :
    diagEntry (D * pauliXUnitary a * D⁻¹ * pauliXUnitary a) x =
      diagEntry D x * (diagEntry D (x + a))⁻¹ := by
  have hconj : IsDiagonal (pauliXUnitary a * D⁻¹ * (pauliXUnitary a)⁻¹) := by
    rw [pauliXUnitary_eq_permUnitaryHom]
    exact hD.inv.conj_perm (Equiv.addRight a)
  have heq : D * pauliXUnitary a * D⁻¹ * pauliXUnitary a =
      D * (pauliXUnitary a * D⁻¹ * (pauliXUnitary a)⁻¹) := by
    rw [pauliXUnitary_inv]; group
  rw [heq, hD.diagEntry_mul hconj, pauliXUnitary_eq_permUnitaryHom, diagEntry_conj_perm,
    hD.diagEntry_inv]
  have hinv : (Equiv.addRight a)⁻¹ x = x + a := by
    change Equiv.addRight (-a) x = x + a
    have hneg : (-a : Fin n → Bool) = a := by
      ext i; exact (add_eq_zero_iff_eq_neg.mp (Cslib.BitString.add_self a) ▸ rfl)
    simp [Equiv.addRight, hneg]
  rw [hinv]

/-- `D * pauliXUnitary a * D⁻¹ * pauliXUnitary a` is diagonal whenever `D` is diagonal. -/
theorem isDiagonal_diag_conj_pauliX {n : ℕ} {D : QubitUnitary n} (hD : IsDiagonal D)
    (a : Fin n → Bool) :
    IsDiagonal (D * pauliXUnitary a * D⁻¹ * pauliXUnitary a) := by
  have heq : D * pauliXUnitary a * D⁻¹ * pauliXUnitary a =
      D * (pauliXUnitary a * D⁻¹ * (pauliXUnitary a)⁻¹) := by
    rw [pauliXUnitary_inv]; group
  rw [heq, pauliXUnitary_eq_permUnitaryHom]
  exact hD.mul (hD.inv.conj_perm (Equiv.addRight a))

/-- A diagonal unitary in `pauliGroup n` with `(0,0)` entry `1` is `pauliZUnitary b`. -/
private theorem eq_pauliZ_of_isDiagonal_mem_pauliGroup {n : ℕ} {D : QubitUnitary n}
    (hD : IsDiagonal D) (h0 : diagEntry D 0 = 1) (hP : D ∈ pauliGroup n) :
    ∃ b : Fin n → Bool, D = pauliZUnitary b := by
  rcases (mem_pauliGroup_iff D).mp hP with ⟨r, a, b, hEq⟩
  have ha0 : a = 0 := by
    by_contra hane
    have hzero : D.1 0 a = 0 := by
      rw [hD.val_eq_diagonal, Matrix.diagonal_apply_ne _ (Ne.symm hane)]
    rw [hEq, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val,
      Cslib.Quantum.pauliString_apply, zero_add] at hzero
    simp only [↓reduceIte] at hzero
    have h1 : Complex.I ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have h2 : (signVal (b ⬝ᵥ a) : ℂ) ≠ 0 := by cases b ⬝ᵥ a <;> simp [signVal]
    exact mul_ne_zero h1 h2 hzero
  subst ha0
  have hD_eq : D = pauliPhaseUnitary n r * pauliZUnitary b := by
    rw [hEq, pauliStringUnitary_eq_mul, pauliXUnitary_zero, one_mul]
  have hr0 : Complex.I ^ r.val = 1 := by
    have h0' := congr_arg (fun U : QubitUnitary n => diagEntry U 0) hD_eq
    rw [h0, (pauliPhaseUnitary_isDiagonal n r).diagEntry_mul (pauliZUnitary_isDiagonal b),
      diagEntry_pauliPhaseUnitary, diagEntry_pauliZUnitary] at h0'
    have hdot : b ⬝ᵥ (0 : Fin n → Bool) = false := by
      simp only [dotProduct]
      apply Finset.sum_eq_zero; intro i _; cases b i <;> rfl
    rw [hdot] at h0'
    simpa [signVal] using h0'.symm
  refine ⟨b, ?_⟩
  apply IsDiagonal.ext hD (pauliZUnitary_isDiagonal b)
  intro x
  rw [hD_eq, (pauliPhaseUnitary_isDiagonal n r).diagEntry_mul (pauliZUnitary_isDiagonal b),
    diagEntry_pauliPhaseUnitary, hr0, one_mul]

/-- Characterization of `IsDiagHierarchyCoeff 1`: linear functions `(b ⬝ᵥ ·)` into `ZMod 2`. -/
private theorem isDiagHierarchyCoeff_one_iff {n : ℕ} (f : (Fin n → Bool) → ZMod 2) :
    IsDiagHierarchyCoeff 1 f ↔ ∃ b : Fin n → Bool, ∀ x, f x = if b ⬝ᵥ x then 1 else 0 := by
  constructor
  · intro hf
    let b : Fin n → Bool := fun i => decide (mobiusCoeff f {i} = 1)
    refine ⟨b, fun x => ?_⟩
    rw [← mobiusEval_mobiusCoeff f x]
    have honly : mobiusEval (mobiusCoeff f) x =
        ∑ i ∈ bitSupp x, mobiusCoeff f {i} := by
      simp only [mobiusEval]
      have hsub : ∀ S ∈ (bitSupp x).powerset,
          S ∉ (bitSupp x).image (fun i => ({i} : Finset (Fin n))) →
          mobiusCoeff f S = 0 := by
        intro S _ hSnot
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · rw [mobiusCoeff_empty, hf.1]
        · by_cases h1 : S.card = 1
          · rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
            exfalso; apply hSnot
            refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
            have hSmem : ({i} : Finset (Fin n)) ⊆ bitSupp x := by
              simpa [Finset.mem_powerset] using ‹{i} ∈ (bitSupp x).powerset›
            exact hSmem (Finset.mem_singleton_self i)
          · have h2 : 1 ≤ S.card - 1 := by
              have := hSne.card_pos; omega
            have hdvd := hf.2 S hSne
            have hz : ((2 : ZMod (2 ^ 1)) ^ (S.card - 1)) = 0 := by
              have h20 : (2 : ZMod (2 ^ 1)) = 0 := by decide
              rw [h20, zero_pow (by omega)]
            rw [hz, zero_dvd_iff] at hdvd
            exact hdvd
      rw [← Finset.sum_subset (by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
        exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)) hsub]
      rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    rw [honly]
    have hdot : (if b ⬝ᵥ x then (1 : ZMod 2) else 0) =
        ∑ i : Fin n, if b i && x i then (1 : ZMod 2) else 0 := by
      have hfold : ∀ (s : Finset (Fin n)),
          (if (∑ i ∈ s, b i * x i) = true then (1 : ZMod 2) else 0) =
          ∑ i ∈ s, if b i && x i then (1 : ZMod 2) else 0 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
          rw [bool_add_eq_xor, bool_mul_eq_and]
          cases (b i && x i) <;> cases (∑ j ∈ s, b j * x j) <;> decide
      exact hfold Finset.univ
    rw [hdot]
    have hsub2 : ∀ i ∈ Finset.univ, i ∉ bitSupp x →
        (if b i && x i then (1 : ZMod 2) else 0) = 0 := by
      intro i _ hi
      simp only [bitSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hxf : x i = false := Bool.eq_false_iff.mpr hi
      simp [hxf]
    rw [← Finset.sum_subset (Finset.subset_univ (bitSupp x)) hsub2]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [bitSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [hi, Bool.and_true, b]
    have hc : mobiusCoeff f {i} = 0 ∨ mobiusCoeff f {i} = 1 := by
      generalize mobiusCoeff f {i} = v
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with hc | hc <;> simp [hc]
  · rintro ⟨b, hb⟩
    refine ⟨?_, fun S hS => ?_⟩
    · rw [hb 0]
      have hdot : b ⬝ᵥ (0 : Fin n → Bool) = false := by
        simp only [dotProduct]
        apply Finset.sum_eq_zero; intro i _; cases b i <;> rfl
      simp [hdot]
    · by_cases h1 : S.card = 1
      · rw [h1]; simp
      · have hpos : 2 ≤ S.card := by have := hS.card_pos; omega
        have hzero : mobiusCoeff f S = 0 := by
          have hlin : f = mobiusEval (fun T => if h : T.card = 1 then
              if b (Finset.card_eq_one.mp h).choose then 1 else 0 else 0) := by
            ext x
            rw [hb x]
            simp only [mobiusEval]
            have hdot : (if b ⬝ᵥ x then (1 : ZMod 2) else 0) =
                ∑ i ∈ bitSupp x, if b i then (1 : ZMod 2) else 0 := by
              have hfold : ∀ (s : Finset (Fin n)),
                  (if (∑ i ∈ s, b i * x i) = true then (1 : ZMod 2) else 0) =
                  ∑ i ∈ s, if b i && x i then (1 : ZMod 2) else 0 := by
                intro s
                induction s using Finset.induction with
                | empty => simp
                | insert i s hi ih =>
                  rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih,
                    bool_add_eq_xor, bool_mul_eq_and]
                  cases (b i && x i) <;> cases (∑ j ∈ s, b j * x j) <;> decide
              rw [dotProduct, hfold Finset.univ]
              have hsub : ∀ i ∈ Finset.univ, i ∉ bitSupp x →
                  (if b i && x i then (1 : ZMod 2) else 0) = 0 := by
                intro i _ hi
                simp only [bitSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                have hxf : x i = false := Bool.eq_false_iff.mpr hi
                simp [hxf]
              rw [← Finset.sum_subset (Finset.subset_univ (bitSupp x)) hsub]
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [bitSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi]
            rw [hdot]
            symm
            rw [← Finset.sum_subset (by
              intro T hT
              rcases Finset.mem_image.mp hT with ⟨i, hi, rfl⟩
              exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)) (by
              intro T hT hTnot
              by_cases hcard : T.card = 1
              · exfalso; apply hTnot
                rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
                rw [Finset.mem_powerset, Finset.singleton_subset_iff] at hT
                exact Finset.mem_image.mpr ⟨i, hT, rfl⟩
              · simp [hcard])]
            rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hcard1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
            rw [dite_eq_left hcard1]
            have hch : (Finset.card_eq_one.mp hcard1).choose = i :=
              Finset.singleton_injective (Finset.card_eq_one.mp hcard1).choose_spec.symm
            rw [hch]
          rw [hlin, mobiusCoeff_mobiusEval]
          have hne1 : S.card ≠ 1 := by omega
          simp [hne1]
        rw [hzero]; exact dvd_zero _

/-- **Cui–Gottesman–Krishna Theorem (2017)**: For every $k \ge 1$, a diagonal $n$-qubit unitary
with upper-left entry `1` lies in $\mathcal{D}_k^n$ (`diagHierarchySet n k`) iff it equals
`diagRootUnitary f` for a function `f : (Fin n → Bool) → ZMod (2 ^ k)` satisfying
`IsDiagHierarchyCoeff k f`. -/
theorem mem_diagHierarchySet_iff_isDiagHierarchyCoeff {n k : ℕ} (hk : 1 ≤ k)
    (D : QubitUnitary n) :
    D ∈ diagHierarchySet n k ↔
      ∃ f : (Fin n → Bool) → ZMod (2 ^ k), IsDiagHierarchyCoeff k f ∧ D = diagRootUnitary f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing D with
  | zero =>
    rw [mem_diagHierarchySet_iff]
    constructor
    · rintro ⟨hD, h0, hCH⟩
      rw [mem_cliffordHierarchy_one_iff] at hCH
      rcases eq_pauliZ_of_isDiagonal_mem_pauliGroup hD h0 hCH with ⟨b, rfl⟩
      refine ⟨fun x => if b ⬝ᵥ x then 1 else 0,
        (isDiagHierarchyCoeff_one_iff _).mpr ⟨b, fun _ => rfl⟩, ?_⟩
      apply IsDiagonal.ext (pauliZUnitary_isDiagonal b) (diagRootUnitary_isDiagonal _)
      intro x
      rw [diagEntry_pauliZUnitary, diagEntry_diagRootUnitary, zmodRoot_one_apply]
      cases b ⬝ᵥ x <;> simp [signVal]
    · rintro ⟨f, hf, rfl⟩
      rcases (isDiagHierarchyCoeff_one_iff f).mp hf with ⟨b, hb⟩
      have hEq : diagRootUnitary f = pauliZUnitary b := by
        apply IsDiagonal.ext (diagRootUnitary_isDiagonal f) (pauliZUnitary_isDiagonal b)
        intro x
        rw [diagEntry_diagRootUnitary, diagEntry_pauliZUnitary, hb x, zmodRoot_one_apply]
        cases b ⬝ᵥ x <;> simp [signVal]
      rw [hEq]
      refine ⟨pauliZUnitary_isDiagonal b, ?_, ?_⟩
      · rw [diagEntry_pauliZUnitary]
        have hdot : b ⬝ᵥ (0 : Fin n → Bool) = false := by
          simp only [dotProduct]
          apply Finset.sum_eq_zero; intro i _; cases b i <;> rfl
        simp [hdot, signVal]
      · rw [mem_cliffordHierarchy_one_iff]
        exact pauliZUnitary_mem_pauliGroup b
  | succ m ih =>
    let k' := m + 1
    have hk' : 1 ≤ k' := by omega
    rw [mem_diagHierarchySet_iff]
    constructor
    · rintro ⟨hD, h0, hCH⟩
      have hderiv_mem : ∀ j : Fin n,
          phaseUnitary n (diagEntry D (singleBit j)) (hD.star_mul_diagEntry _) *
            (D * pauliXUnitary (singleBit j) * D⁻¹ * pauliXUnitary (singleBit j)) ∈
              diagHierarchySet n k' := by
        intro j
        rw [mem_diagHierarchySet_iff]
        have hconj : D * pauliXUnitary (singleBit j) * D⁻¹ ∈ cliffordHierarchy n k' :=
          (mem_cliffordHierarchy_succ_iff hk' D).mp hCH _ (pauliXUnitary_mem_pauliGroup _)
        have hmulX : D * pauliXUnitary (singleBit j) * D⁻¹ * pauliXUnitary (singleBit j) ∈
            cliffordHierarchy n k' :=
          (mul_pauli_mem_cliffordHierarchy_iff hk' (pauliXUnitary_mem_pauliGroup _) _).mpr hconj
        have hdiagX : IsDiagonal
            (D * pauliXUnitary (singleBit j) * D⁻¹ * pauliXUnitary (singleBit j)) :=
          isDiagonal_diag_conj_pauliX hD (singleBit j)
        have hphase_mem :
            phaseUnitary n (diagEntry D (singleBit j)) (hD.star_mul_diagEntry _) *
              (D * pauliXUnitary (singleBit j) * D⁻¹ * pauliXUnitary (singleBit j)) ∈
                cliffordHierarchy n k' := by
          by_cases h2 : 2 ≤ k'
          · exact (phaseUnitary_mul_mem_cliffordHierarchy_iff h2 _ _ _).mpr hmulX
          · have hm0 : m = 0 := by omega
            subst hm0
            rw [mem_cliffordHierarchy_one_iff] at hmulX ⊢
            rcases (mem_pauliGroup_iff _).mp hmulX with ⟨r, a, b, hEq⟩
            have ha0 : a = 0 := by
              by_contra hane
              have hz : (D * pauliXUnitary (singleBit j) * D⁻¹ *
                  pauliXUnitary (singleBit j)).1 0 a = 0 := by
                rw [hdiagX.val_eq_diagonal, Matrix.diagonal_apply_ne _ (Ne.symm hane)]
              rw [hEq, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul,
                Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val,
                Cslib.Quantum.pauliString_apply, zero_add] at hz
              simp only [↓reduceIte] at hz
              have h1 : Complex.I ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
              have h2' : (signVal (b ⬝ᵥ a) : ℂ) ≠ 0 := by cases b ⬝ᵥ a <;> simp [signVal]
              exact mul_ne_zero h1 h2' hz
            subst ha0
            have h00 : diagEntry (D * pauliXUnitary (singleBit j) * D⁻¹ *
                pauliXUnitary (singleBit j)) 0 = Complex.I ^ r.val := by
              rw [hEq, pauliStringUnitary_eq_mul, pauliXUnitary_zero, one_mul,
                (pauliPhaseUnitary_isDiagonal n r).diagEntry_mul (pauliZUnitary_isDiagonal b),
                diagEntry_pauliPhaseUnitary, diagEntry_pauliZUnitary]
              have hdot : b ⬝ᵥ (0 : Fin n → Bool) = false := by
                simp only [dotProduct]
                apply Finset.sum_eq_zero; intro i _; cases b i <;> rfl
              simp [hdot, signVal]
            rw [diagEntry_diag_conj_pauliX hD, h0, zero_add, one_mul] at h00
            have hu : diagEntry D (singleBit j) = Complex.I ^ (-r).val := by
              have hinv := congr_arg Inv.inv h00
              rw [inv_inv] at hinv
              rw [hinv, ← zmodRoot_two_apply, ← zmodRoot_neg, zmodRoot_two_apply]
            have hph : phaseUnitary n (diagEntry D (singleBit j)) (hD.star_mul_diagEntry _) =
                pauliPhaseUnitary n (-r) := by
              apply Subtype.ext; simp [phaseUnitary_val, pauliPhaseUnitary_val, hu]
            rw [hph]
            exact (pauliGroup n).mul_mem (pauliPhaseUnitary_mem_pauliGroup n (-r)) hmulX
        refine ⟨(phaseUnitary_isDiagonal _ _).mul hdiagX, ?_, hphase_mem⟩
        rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul hdiagX, diagEntry_phaseUnitary,
          diagEntry_diag_conj_pauliX hD, h0, zero_add, one_mul,
          mul_inv_cancel₀ (hD.diagEntry_ne_zero _)]
      have hg_ex : ∀ j : Fin n, ∃ g : (Fin n → Bool) → ZMod (2 ^ k'),
          IsDiagHierarchyCoeff k' g ∧
          phaseUnitary n (diagEntry D (singleBit j)) (hD.star_mul_diagEntry _) *
            (D * pauliXUnitary (singleBit j) * D⁻¹ * pauliXUnitary (singleBit j)) =
              diagRootUnitary g :=
        fun j => (ih _ hk').mp (hderiv_mem j)
      choose g hg hgeq using hg_ex
      have hroot_single : ∀ j : Fin n, diagEntry D (singleBit j) ^ (2 ^ (k' + 1)) = 1 := by
        intro j
        have hej := congr_arg (fun U : QubitUnitary n => diagEntry U (singleBit j)) (hgeq j)
        rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul (isDiagonal_diag_conj_pauliX hD _),
          diagEntry_phaseUnitary, diagEntry_diag_conj_pauliX hD,
          Cslib.BitString.add_self, h0, inv_one, mul_one, diagEntry_diagRootUnitary] at hej
        rw [pow_succ', pow_mul, sq, hej, zmodRoot_pow_two_pow]
      have hroot_all : ∀ x : Fin n → Bool, diagEntry D x ^ (2 ^ (k' + 1)) = 1 := by
        suffices hall : ∀ w (x : Fin n → Bool), (bitSupp x).card = w →
            diagEntry D x ^ (2 ^ (k' + 1)) = 1 from fun x => hall _ x rfl
        intro w
        induction w with
        | zero =>
          intro x hx
          have hx0 : x = 0 := by
            rw [← bitInd_bitSupp x, Finset.card_eq_zero.mp hx, bitInd_empty]
          subst hx0; rw [h0, one_pow]
        | succ w ihw =>
          intro x hx
          have hne : (bitSupp x).Nonempty := Finset.card_pos.mp (by omega)
          rcases hne with ⟨j, hj⟩
          let y := x + singleBit j
          have hy_card : (bitSupp y).card = w := by
            rw [bitSupp_add_singleBit_of_mem hj, Finset.card_erase_of_mem hj, hx]; omega
          have hxy : x = y + singleBit j := by simp [y, Cslib.BitString.add_cancel_right]
          have hrel := congr_arg (fun U : QubitUnitary n => diagEntry U y) (hgeq j)
          rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul (isDiagonal_diag_conj_pauliX hD _),
            diagEntry_phaseUnitary, diagEntry_diag_conj_pauliX hD, ← hxy,
            diagEntry_diagRootUnitary] at hrel
          have hDx : diagEntry D x =
              diagEntry D (singleBit j) * diagEntry D y * (zmodRoot k' (g j y))⁻¹ := by
            have hneD := hD.diagEntry_ne_zero x
            have hneZ : zmodRoot k' (g j y) ≠ 0 := by
              intro hz
              have h1 := zmodRoot_unit k' (g j y)
              rw [hz, mul_zero] at h1
              exact zero_ne_one h1
            have hm := congr_arg (· * diagEntry D x * (zmodRoot k' (g j y))⁻¹) hrel
            have hL : diagEntry D (singleBit j) * (diagEntry D y * (diagEntry D x)⁻¹) *
                diagEntry D x * (zmodRoot k' (g j y))⁻¹ =
                diagEntry D (singleBit j) * diagEntry D y * (zmodRoot k' (g j y))⁻¹ := by
              field_simp [hneD, hneZ]
            have hR : zmodRoot k' (g j y) * diagEntry D x * (zmodRoot k' (g j y))⁻¹ =
                diagEntry D x := by
              field_simp [hneZ]
            rw [hL, hR] at hm
            exact hm.symm
          rw [hDx, mul_pow, mul_pow, inv_pow, hroot_single j, ihw y hy_card,
            pow_succ, pow_mul, zmodRoot_pow_two_pow, one_pow, inv_one, mul_one, mul_one]
      have hmem_root : D ∈ diagRootGroup n (k' + 1) :=
        (mem_diagRootGroup_iff_entries D).mpr ⟨hD, h0, hroot_all⟩
      rcases (mem_diagRootGroup_iff D).mp hmem_root with ⟨f, hf0, rfl⟩
      refine ⟨f, isDiagHierarchyCoeff_succ_of_derivBit hf0 fun j => ⟨g j, hg j, fun x => ?_⟩, rfl⟩
      apply zmodRoot_injective (k' + 1)
      rw [zmodRoot_doubleLift]
      have hx := congr_arg (fun U : QubitUnitary n => diagEntry U x) (hgeq j)
      rw [(phaseUnitary_isDiagonal _ _).diagEntry_mul
          (isDiagonal_diag_conj_pauliX (diagRootUnitary_isDiagonal f) _),
        diagEntry_phaseUnitary,
        diagEntry_diag_conj_pauliX (diagRootUnitary_isDiagonal f),
        diagEntry_diagRootUnitary, diagEntry_diagRootUnitary, diagEntry_diagRootUnitary,
        diagEntry_diagRootUnitary] at hx
      rw [derivBit, zmodRoot_sub, zmodRoot_add]
      calc zmodRoot (k' + 1) (f x) * zmodRoot (k' + 1) (f (singleBit j)) *
            (zmodRoot (k' + 1) (f (x + singleBit j)))⁻¹
          = zmodRoot (k' + 1) (f (singleBit j)) *
            (zmodRoot (k' + 1) (f x) * (zmodRoot (k' + 1) (f (x + singleBit j)))⁻¹) := by ring
        _ = zmodRoot k' (g j x) := hx
    · rintro ⟨f, hf, rfl⟩
      refine ⟨diagRootUnitary_isDiagonal f, by simp [hf.1], ?_⟩
      rw [mem_cliffordHierarchy_succ_iff_pauliString hk']
      intro a b
      have hsplit : diagRootUnitary f * pauliStringUnitary a b * (diagRootUnitary f)⁻¹ =
          (diagRootUnitary f * pauliXUnitary a * (diagRootUnitary f)⁻¹ * pauliXUnitary a) *
            pauliStringUnitary a b := by
        have hcomm : diagRootUnitary f * pauliZUnitary b = pauliZUnitary b * diagRootUnitary f :=
          (diagRootUnitary_isDiagonal f).mul_comm (pauliZUnitary_isDiagonal b)
        rw [pauliStringUnitary_eq_mul]
        calc diagRootUnitary f * (pauliXUnitary a * pauliZUnitary b) * (diagRootUnitary f)⁻¹
            = diagRootUnitary f * pauliXUnitary a * (diagRootUnitary f)⁻¹ *
                (diagRootUnitary f * pauliZUnitary b * (diagRootUnitary f)⁻¹) := by group
          _ = diagRootUnitary f * pauliXUnitary a * (diagRootUnitary f)⁻¹ *
                pauliZUnitary b := by
                rw [hcomm]; group
          _ = (diagRootUnitary f * pauliXUnitary a * (diagRootUnitary f)⁻¹ * pauliXUnitary a) *
                (pauliXUnitary a * pauliZUnitary b) := by
                rw [mul_assoc (diagRootUnitary f * pauliXUnitary a * (diagRootUnitary f)⁻¹),
                  ← mul_assoc (pauliXUnitary a) (pauliXUnitary a), pauliXUnitary_mul_self, one_mul]
      rw [hsplit, mul_pauli_mem_cliffordHierarchy_iff hk' (pauliStringUnitary_mem_pauliGroup a b)]
      rcases hf.exists_derivBitVec_doubleLift a with ⟨g, hg, hlift⟩
      have hg_ch : diagRootUnitary g ∈ cliffordHierarchy n k' :=
        ((mem_diagHierarchySet_iff _).mp ((ih (diagRootUnitary g) hk').mpr ⟨g, hg, rfl⟩)).2.2
      have hfa_unit : star (zmodRoot (k' + 1) (-f a)) * zmodRoot (k' + 1) (-f a) = 1 :=
        zmodRoot_unit (k' + 1) (-f a)
      have heq : diagRootUnitary f * pauliXUnitary a * (diagRootUnitary f)⁻¹ * pauliXUnitary a =
          phaseUnitary n (zmodRoot (k' + 1) (-f a)) hfa_unit * diagRootUnitary g := by
        apply IsDiagonal.ext
          (isDiagonal_diag_conj_pauliX (diagRootUnitary_isDiagonal f) a)
          ((phaseUnitary_isDiagonal _ _).mul (diagRootUnitary_isDiagonal g))
        intro x
        rw [diagEntry_diag_conj_pauliX (diagRootUnitary_isDiagonal f),
          (phaseUnitary_isDiagonal _ _).diagEntry_mul (diagRootUnitary_isDiagonal g),
          diagEntry_phaseUnitary, diagEntry_diagRootUnitary, diagEntry_diagRootUnitary,
          diagEntry_diagRootUnitary, ← zmodRoot_doubleLift k' (g x), ← hlift x, derivBitVec,
          ← zmodRoot_add, ← zmodRoot_sub]
        congr 1; abel
      rw [heq]
      by_cases h2 : 2 ≤ k'
      · exact (phaseUnitary_mul_mem_cliffordHierarchy_iff h2 _ _ _).mpr hg_ch
      · have hm0 : m = 0 := by omega
        subst hm0
        rw [mem_cliffordHierarchy_one_iff] at hg_ch ⊢
        have hph : phaseUnitary n (zmodRoot 2 (-f a)) hfa_unit = pauliPhaseUnitary n (-f a) := by
          apply Subtype.ext; simp [phaseUnitary_val, pauliPhaseUnitary_val, zmodRoot_two_apply]
        rw [hph]
        exact (pauliGroup n).mul_mem (pauliPhaseUnitary_mem_pauliGroup n (-f a)) hg_ch

end Papers.arxiv_2507_14370
