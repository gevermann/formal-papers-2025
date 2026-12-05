module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Bagourd, Julian Jang-Jaccard, Vincent
   Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel, "Practical Challenges in Executing
   Shor's Algorithm on Existing Quantum Platforms", arXiv:2512.15330,
   https://arxiv.org/abs/2512.15330. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Shor's Order-Finding Unitary and Classical Factoring Reduction

Formalizes the modular-multiplication permutation unitary, its eigenbasis decomposition, the
classical post-processing factoring theorem, and the classical success-probability bound $\nu_N$
from `arXiv:2512.15330` (§3.1, §4.2, §4.3, and Appendix A.2).

## Main definitions

* `Papers.arxiv_2512_15330.modMulPerm`: permutation of `Fin (2 ^ n)` acting as
  `x ↦ (a * x) % N` for `x < N` and as the identity for `N ≤ x < 2 ^ n` (§4.2).
* `Papers.arxiv_2512_15330.modMulUnitary`: the corresponding unitary matrix `U_a` in
  `unitaryGroup (Fin (2 ^ n)) ℂ` (§4.2).
* `Papers.arxiv_2512_15330.modMulEigenstate`: orthonormal eigenstates `|u_s⟩` of `U_a` with
  eigenvalues `exp(2πi s / r)`.
* `Papers.arxiv_2512_15330.IsGoodBase`: Shor's classical post-processing predicate
  (`r` even and `a ^ (r / 2) ≠ -1` in `ZMod N`, §3.1 Step 3 & Appendix A.2).
* `Papers.arxiv_2512_15330.classicalStepProb`: the fraction `ν_N` of coprime bases `a ∈ (ZMod N)ˣ`
  satisfying `IsGoodBase` (Appendix A.2).

## Main results

* `Papers.arxiv_2512_15330.unitaryEquiv_modMulUnitary_ket`: `U_a |x⟩ = |modMulPerm x⟩`.
* `Papers.arxiv_2512_15330.modMulEigenstate_orthonormal`,
  `Papers.arxiv_2512_15330.unitaryEquiv_modMulUnitary_pow_eigenstate`, and
  `Papers.arxiv_2512_15330.ket_one_eq_sum_modMulEigenstate`: spectral decomposition of `U_a`
  and expansion of `|1⟩` into the uniform superposition of eigenstates.
* `Papers.arxiv_2512_15330.shor_factor_of_even_order`: both `gcd(a^(r/2) - 1, N)` and
  `gcd(a^(r/2) + 1, N)` are nontrivial divisors of `N` (§3.1 Step 3).
* `Papers.arxiv_2512_15330.classicalStepProb_ge_one_sub_inv_two_pow` and
  `Papers.arxiv_2512_15330.classicalStepProb_ge_half`: for any odd composite `N` with `m ≥ 2`
  distinct prime factors (in particular any odd semiprime), `ν_N ≥ 1 - 1 / 2 ^ (m - 1) ≥ 1 / 2`
  (Appendix A.2).
* Concrete order and factoring verifications for the four experimental instances
  `(N=15, a=7)`, `(N=21, a=2)`, `(N=35, a=4)`, and `(N=35, a=8)` (§4.3).
-/

public section

namespace Papers.arxiv_2512_15330

open Cslib.Quantum Finset Matrix
open scoped Real

/-! ### Modular Multiplication Permutation and Unitary (§4.2) -/

/-- Auxiliary function mapping `x < N` to `(a * x) % N` and fixing `x ≥ N` on `Fin (2 ^ n)`. -/
private def modMulFun (N n a : ℕ) (hN : N ≤ 2 ^ n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  if hx : x.val < N then
    ⟨(a * x.val) % N, lt_of_lt_of_le (Nat.mod_lt _ (Nat.zero_lt_of_lt hx)) hN⟩
  else
    x

private lemma modMulFun_comp {N n a b : ℕ} (hN : N ≤ 2 ^ n) (hab : (a * b) % N = 1 % N)
    (x : Fin (2 ^ n)) :
    modMulFun N n a hN (modMulFun N n b hN x) = x := by
  by_cases hx : x.val < N
  · have hpos : 0 < N := Nat.zero_lt_of_lt hx
    have hbx : (b * x.val) % N < N := Nat.mod_lt _ hpos
    simp only [modMulFun, hx, ↓reduceDIte, hbx]
    apply Fin.ext
    change (a * ((b * x.val) % N)) % N = x.val
    calc
      (a * ((b * x.val) % N)) % N = (a * (b * x.val)) % N := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((a * b) * x.val) % N := by rw [mul_assoc]
      _ = (((a * b) % N) * (x.val % N)) % N := by rw [Nat.mul_mod]
      _ = ((1 % N) * (x.val % N)) % N := by rw [hab]
      _ = (1 * x.val) % N := by rw [← Nat.mul_mod]
      _ = x.val := by rw [one_mul, Nat.mod_eq_of_lt hx]
  · simp [modMulFun, hx]

/-- Permutation of `Fin (2 ^ n)` mapping `x ↦ (a * x) % N` for `x < N` and acting as the identity
for `N ≤ x < 2 ^ n` (Section 4.2, `main.tex:289`). -/
noncomputable def modMulPerm (N n a : ℕ) (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N) :
    Equiv.Perm (Fin (2 ^ n)) := by
  classical
  by_cases hN0 : N = 0
  · exact Equiv.refl _
  · have : NeZero N := ⟨hN0⟩
    let b : ℕ := ((a : ZMod N)⁻¹).val
    have habZ : ((a * b : ℕ) : ZMod N) = 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit]
      exact (ZMod.isUnit_iff_coprime a N).mpr ha
    have hbaZ : ((b * a : ℕ) : ZMod N) = 1 := by
      rw [mul_comm]; exact habZ
    have hab : (a * b) % N = 1 % N :=
      (ZMod.natCast_eq_natCast_iff' (a * b) 1 N).mp (by simpa using habZ)
    have hba : (b * a) % N = 1 % N :=
      (ZMod.natCast_eq_natCast_iff' (b * a) 1 N).mp (by simpa using hbaZ)
    exact
      { toFun := modMulFun N n a hN
        invFun := modMulFun N n b hN
        left_inv := modMulFun_comp hN hba
        right_inv := modMulFun_comp hN hab }

/-- Action of `modMulPerm` on states `x < N`. -/
theorem modMulPerm_apply_of_lt {N n a : ℕ} (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N)
    {x : Fin (2 ^ n)} (hx : x.val < N) :
    (modMulPerm N n a hN ha x).val = (a * x.val) % N := by
  have hN0 : N ≠ 0 := (Nat.zero_lt_of_lt hx).ne'
  simp [modMulPerm, hN0, modMulFun, hx]

/-- Action of `modMulPerm` on states `x ≥ N` (acts as the identity). -/
theorem modMulPerm_apply_of_ge {N n a : ℕ} (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N)
    {x : Fin (2 ^ n)} (hx : N ≤ x.val) :
    modMulPerm N n a hN ha x = x := by
  by_cases hN0 : N = 0
  · simp [modMulPerm, hN0]
  · simp [modMulPerm, hN0, modMulFun, Nat.not_lt.mpr hx]

/-- Iterated action of `modMulPerm` on states `x < N`. -/
theorem modMulPerm_pow_apply_of_lt {N n a : ℕ} (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N)
    (k : ℕ) {x : Fin (2 ^ n)} (hx : x.val < N) :
    ((modMulPerm N n a hN ha ^ k) x).val = (a ^ k * x.val) % N := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt hx]
  | succ k ih =>
    have hpos : 0 < N := Nat.zero_lt_of_lt hx
    have hlt : ((modMulPerm N n a hN ha ^ k) x).val < N := by
      rw [ih]; exact Nat.mod_lt _ hpos
    rw [pow_succ', Equiv.Perm.mul_apply, modMulPerm_apply_of_lt hN ha hlt, ih, pow_succ']
    calc
      (a * ((a ^ k * x.val) % N)) % N = (a * (a ^ k * x.val)) % N := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (a * a ^ k * x.val) % N := by rw [mul_assoc]

/-- The unitary permutation operator `U_a` on the `2^n`-dimensional computational basis `Fin (2^n)`
implementing `|x⟩ ↦ |(a * x) % N⟩` for `x < N` and `|x⟩ ↦ |x⟩` otherwise (Section 4.2,
`main.tex:289`). -/
noncomputable def modMulUnitary (N n a : ℕ) (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N) :
    unitaryGroup (Fin (2 ^ n)) ℂ :=
  ⟨(modMulPerm N n a hN ha)⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- `U_a |x⟩ = |modMulPerm x⟩` on computational basis states. -/
theorem unitaryEquiv_modMulUnitary_ket {N n a : ℕ} (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N)
    (x : Fin (2 ^ n)) :
    unitaryEquiv (modMulUnitary N n a hN ha) (ket x) = ket (modMulPerm N n a hN ha x) := by
  ext y
  rw [unitaryEquiv_apply, modMulUnitary, permMatrix_mulVec]
  simp only [Function.comp_apply, ket_apply, Equiv.Perm.inv_eq_iff_eq]

/-- `U_a ^ k |x⟩ = |(modMulPerm ^ k) x⟩` on computational basis states. -/
theorem unitaryEquiv_modMulUnitary_pow_ket {N n a : ℕ} (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N)
    (k : ℕ) (x : Fin (2 ^ n)) :
    unitaryEquiv (modMulUnitary N n a hN ha ^ k) (ket x) =
      ket ((modMulPerm N n a hN ha ^ k) x) := by
  induction k with
  | zero =>
    simp [unitaryEquiv_one]
  | succ k ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, unitaryEquiv_modMulUnitary_ket, pow_succ',
      Equiv.Perm.mul_apply]

/-! ### Eigenbasis of `U_a` on the Orbit of `|1⟩` -/

/-- Auxiliary lemma: `orderOf` of a unit coincides with `orderOf` of its underlying value. -/
private lemma orderOf_unit_val {M : Type*} [Monoid M] (u : Mˣ) :
    orderOf (u : M) = orderOf u :=
  orderOf_injective (Units.coeHom M) Units.val_injective u

/-- Auxiliary lemma: for `N ≥ 2` and `gcd(a, N) = 1`, the order of `(a : ZMod N)` is positive. -/
theorem orderOf_zmod_pos {N a : ℕ} (hN : 2 ≤ N) (ha : Nat.Coprime a N) :
    0 < orderOf (a : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a N).mpr ha
  rw [← hu, orderOf_unit_val]
  exact orderOf_pos u

/-- For `N ≥ 2` and `gcd(a, N) = 1`, the multiplicative order `r` satisfies `r < N`. -/
theorem orderOf_zmod_lt {N a : ℕ} (hN : 2 ≤ N) (ha : Nat.Coprime a N) :
    orderOf (a : ZMod N) < N := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a N).mpr ha
  rw [← hu, orderOf_unit_val]
  have hdvd : orderOf u ∣ Fintype.card (ZMod N)ˣ := orderOf_dvd_card
  have hle : orderOf u ≤ Fintype.card (ZMod N)ˣ :=
    Nat.le_of_dvd Fintype.card_pos hdvd
  rw [ZMod.card_units_eq_totient] at hle
  exact lt_of_le_of_lt hle (Nat.totient_lt N (by omega))

/-- The `j`-th orbit basis state `|a ^ j mod N⟩` inside `Fin (2 ^ n)`. -/
private def orbitState (N n a : ℕ) (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n) (j : ℕ) : Fin (2 ^ n) :=
  ⟨(a ^ j) % N, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hN⟩

private lemma orbitState_injOn {N n a : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N) :
    Function.Injective (fun j : Fin (orderOf (a : ZMod N)) => orbitState N n a hN2 hN j.val) := by
  have : NeZero N := ⟨by omega⟩
  intro j₁ j₂ hEq
  have hval : (a ^ j₁.val) % N = (a ^ j₂.val) % N := congrArg Fin.val hEq
  have hZ : (a : ZMod N) ^ j₁.val = (a : ZMod N) ^ j₂.val := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
    exact hval
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a N).mpr ha
  have hord : orderOf (a : ZMod N) = orderOf u := by rw [← hu, orderOf_unit_val]
  have huEq : u ^ j₁.val = u ^ j₂.val := by
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val, hu] using hZ
  have hmod : j₁.val ≡ j₂.val [MOD orderOf u] := pow_eq_pow_iff_modEq.mp huEq
  rw [← hord] at hmod
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod)

private lemma modMulPerm_orbitState {N n a : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) (j : ℕ) :
    modMulPerm N n a hN ha (orbitState N n a hN2 hN j) = orbitState N n a hN2 hN (j + 1) := by
  have hlt : (orbitState N n a hN2 hN j).val < N := Nat.mod_lt _ (by omega)
  apply Fin.ext
  rw [modMulPerm_apply_of_lt hN ha hlt]
  change (a * (a ^ j % N)) % N = a ^ (j + 1) % N
  rw [pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma orbitState_mod_orderOf {N n a : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n) (j : ℕ) :
    orbitState N n a hN2 hN (j % orderOf (a : ZMod N)) = orbitState N n a hN2 hN j := by
  have : NeZero N := ⟨by omega⟩
  apply Fin.ext
  change a ^ (j % orderOf (a : ZMod N)) % N = a ^ j % N
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  exact pow_mod_orderOf (a : ZMod N) j

/-- The `s`-th eigenstate `|u_s⟩ = r^{-1/2} ∑_{j=0}^{r-1} exp(-2πi s j / r) |a^j mod N⟩` of the
modular-multiplication unitary `U_a` on `Fin (2 ^ n)`. -/
noncomputable def modMulEigenstate (N n a : ℕ) (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (s : Fin (orderOf (a : ZMod N))) : EuclideanSpace ℂ (Fin (2 ^ n)) :=
  let r := orderOf (a : ZMod N)
  (((Real.sqrt r)⁻¹ : ℝ) : ℂ) •
    ∑ j : Fin r,
      Complex.exp (-2 * π * Complex.I * (s.val : ℂ) * (j.val : ℂ) / (r : ℂ)) •
        ket (orbitState N n a hN2 hN j.val)

/-- Geometric sum of roots of unity over `Fin r`: equals `r` if `s₁ = s₂` and `0` otherwise. -/
private lemma sum_exp_rootOfUnity {r : ℕ} (hr : 0 < r) (s₁ s₂ : Fin r) :
    ∑ j : Fin r,
      Complex.exp (2 * π * Complex.I * ((s₁.val : ℂ) - (s₂.val : ℂ)) * (j.val : ℂ) / (r : ℂ)) =
      if s₁ = s₂ then (r : ℂ) else 0 := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * ((s₁.val : ℂ) - (s₂.val : ℂ)) / (r : ℂ))
  have hterm : ∀ j : Fin r,
      Complex.exp (2 * π * Complex.I * ((s₁.val : ℂ) - (s₂.val : ℂ)) * (j.val : ℂ) / (r : ℂ)) =
        ζ ^ j.val := fun j => by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hs : s₁ = s₂
  · subst hs
    have hζ : ζ = 1 := by simp [ζ]
    simp [hζ]
  · rw [ite_eq_right hs, geom_sum_eq]
    · have hζr : ζ ^ r = 1 := by
        rw [← Complex.exp_nat_mul]
        have hexp : (r : ℂ) * (2 * π * Complex.I * ((s₁.val : ℂ) - (s₂.val : ℂ)) / (r : ℂ)) =
            (((s₁.val : ℤ) - (s₂.val : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast; field_simp [hrC]
        rw [hexp]
        exact Complex.exp_int_mul_two_pi_mul_I _
      rw [hζr, sub_self, zero_div]
    · intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨k, hk⟩ := hζ1
      have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : ((s₁.val : ℂ) - (s₂.val : ℂ)) / (r : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          2 * π * Complex.I * (((s₁.val : ℂ) - (s₂.val : ℂ)) / (r : ℂ))
              = 2 * π * Complex.I * ((s₁.val : ℂ) - (s₂.val : ℂ)) / (r : ℂ) := by ring
          _ = k * (2 * π * Complex.I) := hk
          _ = 2 * π * Complex.I * k := by ring
      have hZ : (((s₁.val : ℤ) - (s₂.val : ℤ) : ℤ) : ℂ) = ((k * (r : ℤ) : ℤ) : ℂ) := by
        push_cast
        have := congrArg (· * (r : ℂ)) hrat
        simp only [div_mul_cancel₀ _ hrC] at this
        exact this
      have hInt : (s₁.val : ℤ) - (s₂.val : ℤ) = k * (r : ℤ) := Int.cast_injective hZ
      have hlt1 : (s₁.val : ℤ) < r := Int.ofNat_lt.mpr s₁.isLt
      have hlt2 : (s₂.val : ℤ) < r := Int.ofNat_lt.mpr s₂.isLt
      have hk0 : k = 0 := by nlinarith
      have hEqZ : (s₁.val : ℤ) = (s₂.val : ℤ) := by rw [hk0, zero_mul] at hInt; omega
      exact hs (Fin.ext (Int.ofNat.inj hEqZ))

/-- The eigenstates `|u_s⟩` (`s : Fin r`) form an orthonormal family in
`EuclideanSpace ℂ (Fin (2 ^ n))`. -/
theorem modMulEigenstate_orthonormal {N n a : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) :
    Orthonormal ℂ (modMulEigenstate N n a hN2 hN) := by
  let r := orderOf (a : ZMod N)
  have hr : 0 < r := orderOf_zmod_pos hN2 ha
  have hinj := orbitState_injOn hN2 hN ha
  rw [orthonormal_iff_ite]
  intro s₁ s₂
  have hket : ∀ j₁ j₂ : Fin r,
      @inner ℂ _ _ (ket (orbitState N n a hN2 hN j₁.val))
        (ket (orbitState N n a hN2 hN j₂.val)) = if j₁ = j₂ then 1 else 0 := fun j₁ j₂ => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hterm : ∀ x : Fin (2 ^ n),
        (ket (orbitState N n a hN2 hN j₂.val)).ofLp x *
          star ((ket (orbitState N n a hN2 hN j₁.val)).ofLp x) =
          if x = orbitState N n a hN2 hN j₁.val ∧ x = orbitState N n a hN2 hN j₂.val then 1
          else 0 := fun x => by
      simp only [ket_apply]
      by_cases h1 : x = orbitState N n a hN2 hN j₁.val <;>
        by_cases h2 : x = orbitState N n a hN2 hN j₂.val <;>
        simp [h1, h2]
    simp only [Pi.star_apply]
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [ite_eq_left rfl, Fintype.sum_eq_single (orbitState N n a hN2 hN j₁.val)]
      · simp
      · intro x hx; rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hx h1
    · have hne : orbitState N n a hN2 hN j₁.val ≠ orbitState N n a hN2 hN j₂.val :=
        fun h => hj (hinj h)
      rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right]
      rintro ⟨rfl, h2⟩
      exact hne h2
  have hsum :
      ∑ j₁ : Fin r, ∑ j₂ : Fin r,
        (starRingEnd ℂ) (Complex.exp (-2 * π * Complex.I * s₁.val * j₁.val / r)) *
          (Complex.exp (-2 * π * Complex.I * s₂.val * j₂.val / r) *
            @inner ℂ _ _ (ket (orbitState N n a hN2 hN j₁.val))
              (ket (orbitState N n a hN2 hN j₂.val))) =
        if s₁ = s₂ then (r : ℂ) else 0 := by
    have hinner_eval : ∀ j₁ : Fin r,
        ∑ j₂ : Fin r,
          (starRingEnd ℂ) (Complex.exp (-2 * π * Complex.I * s₁.val * j₁.val / r)) *
            (Complex.exp (-2 * π * Complex.I * s₂.val * j₂.val / r) *
              @inner ℂ _ _ (ket (orbitState N n a hN2 hN j₁.val))
                (ket (orbitState N n a hN2 hN j₂.val))) =
          Complex.exp
            (2 * π * Complex.I * ((s₁.val : ℂ) - (s₂.val : ℂ)) * (j₁.val : ℂ) / (r : ℂ)) :=
      fun j₁ => by
        simp_rw [hket]
        rw [Finset.sum_eq_single j₁]
        · simp only [↓reduceIte, mul_one, ← Complex.exp_conj]
          rw [← Complex.exp_add]
          congr 1
          simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast]
          ring
        · intro j₂ _ hj₂
          rw [ite_eq_right (Ne.symm hj₂), mul_zero, mul_zero]
        · intro h; exact absurd (mem_univ j₁) h
    simp_rw [hinner_eval]
    exact sum_exp_rootOfUnity hr s₁ s₂
  have hconst :
      (starRingEnd ℂ) (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg r)]
    push_cast; rfl
  have hexpand :
      @inner ℂ _ _ (modMulEigenstate N n a hN2 hN s₁) (modMulEigenstate N n a hN2 hN s₂) =
        ((starRingEnd ℂ) (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ)) *
          ∑ j₁ : Fin r, ∑ j₂ : Fin r,
            (starRingEnd ℂ) (Complex.exp (-2 * π * Complex.I * s₁.val * j₁.val / r)) *
              (Complex.exp (-2 * π * Complex.I * s₂.val * j₂.val / r) *
                @inner ℂ _ _ (ket (orbitState N n a hN2 hN j₁.val))
                  (ket (orbitState N n a hN2 hN j₂.val))) := by
    simp only [modMulEigenstate, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    ring
  rw [hexpand, hconst, hsum]
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  split_ifs
  · exact inv_mul_cancel₀ hrC
  · exact mul_zero _

/-- Eigenvalue equation: `U_a |u_s⟩ = exp(2πi s / r) • |u_s⟩`. -/
theorem unitaryEquiv_modMulUnitary_eigenstate {N n a : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) (s : Fin (orderOf (a : ZMod N))) :
    unitaryEquiv (modMulUnitary N n a hN ha) (modMulEigenstate N n a hN2 hN s) =
      Complex.exp (2 * π * Complex.I * (s.val : ℂ) / (orderOf (a : ZMod N) : ℂ)) •
        modMulEigenstate N n a hN2 hN s := by
  let r := orderOf (a : ZMod N)
  have hr : 0 < r := orderOf_zmod_pos hN2 ha
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [modMulEigenstate, map_smul, map_sum, unitaryEquiv_modMulUnitary_ket,
    modMulPerm_orbitState]
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  let σ : Equiv.Perm (Fin r) :=
    { toFun := fun j => ⟨(j.val + 1) % r, Nat.mod_lt _ hr⟩
      invFun := fun j => ⟨(j.val + r - 1) % r, Nat.mod_lt _ hr⟩
      left_inv := fun j => Fin.ext (by
        dsimp only
        have hj : j.val < r := j.isLt
        by_cases h : j.val + 1 < r
        · have hmod : (j.val + 1) % r = j.val + 1 := Nat.mod_eq_of_lt h
          rw [hmod]
          have h1 : j.val + 1 + r - 1 = j.val + r := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hEq : j.val + 1 = r := by omega
          rw [hEq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega)
      right_inv := fun j => Fin.ext (by
        dsimp only
        have hj : j.val < r := j.isLt
        by_cases h0 : j.val = 0
        · have hmod : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h0, zero_add, hmod, show r - 1 + 1 = r by omega, Nat.mod_self]
        · have h1 : j.val + r - 1 = (j.val - 1) + r := by omega
          have hmod : (j.val - 1) % r = j.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.add_mod_right, hmod, show j.val - 1 + 1 = j.val by omega,
            Nat.mod_eq_of_lt hj]) }
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  rw [smul_smul, ← Complex.exp_add]
  have horb : orbitState N n a hN2 hN (j.val + 1) = orbitState N n a hN2 hN (σ j).val :=
    (orbitState_mod_orderOf hN2 hN (j.val + 1)).symm
  rw [horb]
  congr 1
  have hphase : Complex.exp (-2 * π * Complex.I * (s.val : ℂ) * (j.val : ℂ) / (r : ℂ)) =
      Complex.exp (2 * π * Complex.I * (s.val : ℂ) / (r : ℂ) +
        -2 * π * Complex.I * (s.val : ℂ) * ((σ j).val : ℂ) / (r : ℂ)) := by
    by_cases hlt : j.val + 1 < r
    · have hσ : ((σ j).val : ℂ) = (j.val : ℂ) + 1 := by
        change (((j.val + 1) % r : ℕ) : ℂ) = _
        rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
      rw [hσ]
      congr 1
      field_simp [hrC]
      ring
    · have hEq : j.val + 1 = r := by have := j.isLt; omega
      have hσ : ((σ j).val : ℂ) = 0 := by
        change (((j.val + 1) % r : ℕ) : ℂ) = 0
        rw [hEq, Nat.mod_self]; simp
      have hjC : (j.val : ℂ) + 1 = (r : ℂ) := by exact_mod_cast hEq
      rw [hσ]
      have harg :
          2 * π * Complex.I * (s.val : ℂ) / (r : ℂ) +
            -2 * π * Complex.I * (s.val : ℂ) * 0 / (r : ℂ) =
          -2 * π * Complex.I * (s.val : ℂ) * (j.val : ℂ) / (r : ℂ) +
            (s.val : ℂ) * (2 * π * Complex.I) := by
        have hsub : (j.val : ℂ) = (r : ℂ) - 1 := eq_sub_of_add_eq hjC
        rw [hsub]
        field_simp [hrC]
        ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  exact hphase

/-- Iterated eigenvalue equation: `U_a ^ k |u_s⟩ = exp(2πi k s / r) • |u_s⟩`. -/
theorem unitaryEquiv_modMulUnitary_pow_eigenstate {N n a : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) (k : ℕ) (s : Fin (orderOf (a : ZMod N))) :
    unitaryEquiv (modMulUnitary N n a hN ha ^ k) (modMulEigenstate N n a hN2 hN s) =
      Complex.exp (2 * π * Complex.I * (k : ℂ) * (s.val : ℂ) / (orderOf (a : ZMod N) : ℂ)) •
        modMulEigenstate N n a hN2 hN s := by
  induction k with
  | zero =>
    simp [unitaryEquiv_one]
  | succ k ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, map_smul, unitaryEquiv_modMulUnitary_eigenstate,
      smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- The initial target state `|1⟩` is the uniform superposition of the `r` eigenstates `|u_s⟩`:
`|1⟩ = r^{-1/2} ∑_{s=0}^{r-1} |u_s⟩`. -/
theorem ket_one_eq_sum_modMulEigenstate {N n a : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) :
    ket (⟨1, by omega⟩ : Fin (2 ^ n)) =
      (((Real.sqrt (orderOf (a : ZMod N)))⁻¹ : ℝ) : ℂ) •
        ∑ s : Fin (orderOf (a : ZMod N)), modMulEigenstate N n a hN2 hN s := by
  let r := orderOf (a : ZMod N)
  have hr : 0 < r := orderOf_zmod_pos hN2 ha
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [modMulEigenstate, ← Finset.smul_sum, smul_smul]
  have hconst : (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg r)]
    push_cast; rfl
  rw [hconst, Finset.sum_comm]
  have hinner : ∀ j : Fin r,
      ∑ s : Fin r,
        Complex.exp (-2 * π * Complex.I * (s.val : ℂ) * (j.val : ℂ) / (r : ℂ)) •
          ket (orbitState N n a hN2 hN j.val) =
        (if j = ⟨0, hr⟩ then (r : ℂ) else 0) • ket (orbitState N n a hN2 hN j.val) := fun j => by
    rw [← Finset.sum_smul]
    congr 1
    have hsum :
        ∑ s : Fin r,
          Complex.exp (2 * π * Complex.I * ((0 : ℂ) - (j.val : ℂ)) * (s.val : ℂ) / (r : ℂ)) =
          if ⟨0, hr⟩ = j then (r : ℂ) else 0 := by
      simpa using sum_exp_rootOfUnity hr ⟨0, hr⟩ j
    have hrew : ∀ s : Fin r,
        Complex.exp (-2 * π * Complex.I * (s.val : ℂ) * (j.val : ℂ) / (r : ℂ)) =
          Complex.exp (2 * π * Complex.I * ((0 : ℂ) - (j.val : ℂ)) * (s.val : ℂ) / (r : ℂ)) :=
      fun s => by congr 1; ring
    simp_rw [hrew]
    rw [hsum]
    by_cases hj : j = ⟨0, hr⟩
    · rw [ite_eq_left hj.symm, ite_eq_left hj]
    · rw [ite_eq_right (Ne.symm hj), ite_eq_right hj]
  rw [Finset.sum_congr rfl fun j _ => hinner j]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · simp only [↓reduceIte, smul_smul, inv_mul_cancel₀ hrC, one_smul]
    congr 1
    apply Fin.ext
    change 1 = 1 % N
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · intro j _ hj
    rw [ite_eq_right hj, zero_smul]
  · intro h; exact absurd (mem_univ _) h

/-! ### Classical Factoring Step (§3.1 Step 3 & Appendix A.2) -/

/-- Shor's classical factoring step (Section 3.1 Step 3, `main.tex:184-188`): if `N > 1`,
`gcd(a, N) = 1`, `r = orderOf (a : ZMod N)` is even, and `a ^ (r / 2) ≠ -1` in `ZMod N`, then
both `gcd(a ^ (r / 2) - 1, N)` and `gcd(a ^ (r / 2) + 1, N)` are nontrivial divisors of `N`. -/
theorem shor_factor_of_even_order {N a : ℕ} (hN : 1 < N) (ha : Nat.Coprime a N)
    (heven : Even (orderOf (a : ZMod N)))
    (hne : (a : ZMod N) ^ (orderOf (a : ZMod N) / 2) ≠ -1) :
    (1 < Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) - 1) N ∧
      Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) - 1) N < N ∧
      Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) - 1) N ∣ N) ∧
    (1 < Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) + 1) N ∧
      Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) + 1) N < N ∧
      Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) + 1) N ∣ N) := by
  have : NeZero N := ⟨by omega⟩
  set r := orderOf (a : ZMod N)
  have hrpos : 0 < r := orderOf_zmod_pos (by omega) ha
  obtain ⟨k, hk⟩ := heven
  have hr2 : r / 2 = k := by omega
  have hkpos : 0 < k := by omega
  have h2k : 2 * k = r := by omega
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.coprime_zero_left] at ha
    omega
  have hapow : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
  have hdvd_prod : N ∣ (a ^ k - 1) * (a ^ k + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hdiff : ((a ^ k - 1 : ℕ) : ZMod N) = (a : ZMod N) ^ k - 1 := by
      rw [Nat.cast_sub hapow, Nat.cast_pow, Nat.cast_one]
    have hsum : ((a ^ k + 1 : ℕ) : ZMod N) = (a : ZMod N) ^ k + 1 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [Nat.cast_mul, hdiff, hsum]
    calc
      ((a : ZMod N) ^ k - 1) * ((a : ZMod N) ^ k + 1) = ((a : ZMod N) ^ k) ^ 2 - 1 := by ring
      _ = (a : ZMod N) ^ r - 1 := by rw [← pow_mul, mul_comm, h2k]
      _ = 1 - 1 := by rw [pow_orderOf_eq_one]
      _ = 0 := sub_self 1
  have hndvd_sub : ¬ (N ∣ a ^ k - 1) := by
    intro hdvd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hapow, Nat.cast_pow, Nat.cast_one,
      sub_eq_zero] at hdvd
    have := orderOf_le_of_pow_eq_one hkpos hdvd
    omega
  have hndvd_add : ¬ (N ∣ a ^ k + 1) := by
    intro hdvd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hdvd
    apply hne
    rw [hr2]
    exact eq_neg_of_add_eq_zero_left hdvd
  rw [hr2]
  refine ⟨⟨?_, ?_, Nat.gcd_dvd_right _ _⟩, ⟨?_, ?_, Nat.gcd_dvd_right _ _⟩⟩
  · have hpos : 0 < Nat.gcd (a ^ k - 1) N := Nat.gcd_pos_of_pos_right _ (by omega)
    by_contra hle
    have h1 : Nat.Coprime N (a ^ k - 1) := by
      rw [Nat.Coprime, Nat.gcd_comm]; omega
    exact hndvd_add (h1.dvd_of_dvd_mul_left hdvd_prod)
  · have hle : Nat.gcd (a ^ k - 1) N ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    by_contra hge
    have hEq : Nat.gcd (a ^ k - 1) N = N := by omega
    exact hndvd_sub (hEq ▸ Nat.gcd_dvd_left _ _)
  · have hpos : 0 < Nat.gcd (a ^ k + 1) N := Nat.gcd_pos_of_pos_right _ (by omega)
    by_contra hle
    have h1 : Nat.Coprime N (a ^ k + 1) := by
      rw [Nat.Coprime, Nat.gcd_comm]; omega
    exact hndvd_sub (h1.dvd_of_dvd_mul_right hdvd_prod)
  · have hle : Nat.gcd (a ^ k + 1) N ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    by_contra hge
    have hEq : Nat.gcd (a ^ k + 1) N = N := by omega
    exact hndvd_add (hEq ▸ Nat.gcd_dvd_left _ _)

/-! ### Classical Success Probability `ν_N ≥ 1 - 2^{-(m-1)} ≥ 1/2` (Appendix A.2) -/

/-- Predicate expressing that a unit `a ∈ (ZMod N)ˣ` satisfies the classical post-processing
condition of Shor's algorithm: its order `r` is even and `a ^ (r / 2) ≠ -1` in `ZMod N`
(Appendix A.2, `main.tex:524`). -/
def IsGoodBase (N : ℕ) (a : (ZMod N)ˣ) : Prop :=
  Even (orderOf a) ∧ (a : ZMod N) ^ (orderOf a / 2) ≠ -1

/-- The classical step conditional success probability `ν_N` (Appendix A.2, `main.tex:498,524`):
the fraction of coprime bases `a ∈ (ZMod N)ˣ` satisfying `IsGoodBase N a`. -/
noncomputable def classicalStepProb (N : ℕ) [NeZero N] : ℝ := by
  classical
  exact (#(Finset.univ.filter (IsGoodBase N)) : ℝ) / (Fintype.card (ZMod N)ˣ : ℝ)

theorem classicalStepProb_nonneg (N : ℕ) [NeZero N] : 0 ≤ classicalStepProb N := by
  unfold classicalStepProb
  positivity

theorem classicalStepProb_le_one (N : ℕ) [NeZero N] : classicalStepProb N ≤ 1 := by
  classical
  unfold classicalStepProb
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le _ _

/-- In a finite cyclic group `G` of order `n`, for any divisor `m ∣ n`, exactly `m` elements
satisfy `orderOf g ∣ m`. -/
private lemma card_filter_orderOf_dvd_of_isCyclic {G : Type*} [CommGroup G] [Fintype G]
    (hcyc : IsCyclic G) {m : ℕ} (hm : m ∣ Fintype.card G) :
    #(Finset.univ.filter fun g : G => orderOf g ∣ m) = m := by
  classical
  have hcard_eq : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  have hm' : m ∣ Nat.card G := hcard_eq.symm ▸ hm
  have hn : Nat.card G ≠ 0 := hcard_eq.symm ▸ Fintype.card_ne_zero
  have : NeZero (Nat.card G) := ⟨hn⟩
  let e : Multiplicative (ZMod (Nat.card G)) ≃* G := zmodCyclicMulEquiv hcyc
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hm' (hcard_eq.symm ▸ Fintype.card_pos)
  let d := Nat.card G / m
  have hdm : d * m = Nat.card G := Nat.div_mul_cancel hm'
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (hcard_eq.symm ▸ Fintype.card_pos) hm') hmpos
  have hcount :
      #(Finset.univ.filter fun g : G => orderOf g ∣ m) =
        #(Finset.univ.filter fun z : ZMod (Nat.card G) => d ∣ z.val) := by
    refine Finset.card_bij (fun g _ => Multiplicative.toAdd (e.symm g)) ?_ ?_ ?_
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      have hpow : g ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hg
      have hmul : (m : ℕ) • Multiplicative.toAdd (e.symm g) = 0 := by
        have h1 : e.symm g ^ m = 1 := by
          have := congrArg e.symm hpow
          simpa [map_pow, map_one] using this
        have h2 := congrArg Multiplicative.toAdd h1
        simpa [toAdd_pow, toAdd_one] using h2
      have hdvdN : Nat.card G ∣ m * (Multiplicative.toAdd (e.symm g)).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hmul
      have hdvd_dm : m * d ∣ m * (Multiplicative.toAdd (e.symm g)).val := by
        rw [mul_comm m d, hdm]
        exact hdvdN
      exact (Nat.mul_dvd_mul_iff_left hmpos).mp hdvd_dm
    · intro g₁ _ g₂ _ h
      exact e.symm.injective (Multiplicative.toAdd.injective h)
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨e (Multiplicative.ofAdd z), ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and, orderOf_dvd_iff_pow_eq_one]
      obtain ⟨q, hq⟩ := hz
      have hz0 : (m : ℕ) • z = 0 := by
        have hcast : ((m * z.val : ℕ) : ZMod (Nat.card G)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff, hq, ← mul_assoc, mul_comm m d, hdm]
          exact dvd_mul_right _ _
        simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hcast
      calc
        (e (Multiplicative.ofAdd z)) ^ m = e (Multiplicative.ofAdd (m • z)) := by
          rw [← map_pow, ofAdd_nsmul]
        _ = 1 := by rw [hz0, ofAdd_zero, map_one]
  rw [hcount]
  refine (Finset.card_eq_of_equiv_fintype ?_).trans (Fintype.card_fin m)
  refine
    { toFun := fun ⟨z, _⟩ =>
        ⟨z.val / d, by
          have hzlt : z.val < d * m := by rw [hdm]; exact z.val_lt
          exact Nat.div_lt_of_lt_mul hzlt⟩
      invFun := fun k =>
        ⟨((d * k.val : ℕ) : ZMod (Nat.card G)), by
          simp only [mem_filter, mem_univ, true_and]
          have hlt : d * k.val < Nat.card G := by
            rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left k.isLt hd_pos
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_right d k.val⟩
      left_inv := fun ⟨z, hz⟩ => by
        simp only [mem_filter, mem_univ, true_and] at hz
        apply Subtype.ext
        dsimp only
        rw [Nat.mul_div_cancel' hz, ZMod.natCast_zmod_val]
      right_inv := fun k => by
        apply Fin.ext
        have hlt : d * k.val < Nat.card G := by
          rw [← hdm]; exact Nat.mul_lt_mul_of_pos_left k.isLt hd_pos
        dsimp only
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hd_pos] }

/-- Counting elements of a finite cyclic group `G` of order `2^k * s` (`Odd s`)
whose order has 2-adic valuation equal to `d`. -/
private lemma card_filter_factorization_two_of_isCyclic {G : Type*} [CommGroup G] [Fintype G]
    (hcyc : IsCyclic G) (d : ℕ) :
    let k := (Fintype.card G).factorization 2
    let s := Fintype.card G / 2 ^ k
    #(Finset.univ.filter fun g : G => (orderOf g).factorization 2 = d) =
      if d = 0 then s
      else if d ≤ k then 2 ^ (d - 1) * s
      else 0 := by
  classical
  intro k s
  have hn0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have h2k_dvd : 2 ^ k ∣ Fintype.card G := Nat.ordProj_dvd _ 2
  have hks : 2 ^ k * s = Fintype.card G := Nat.mul_div_cancel' h2k_dvd
  have hs0 : s ≠ 0 := by intro hs; rw [hs, mul_zero] at hks; exact hn0 hks.symm
  have hs_odd : ¬ (2 ∣ s) := by
    intro h2s
    have h2k1 : 2 ^ (k + 1) ∣ Fintype.card G := by
      rw [← hks, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) h2s
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp h2k1
    omega
  have hfact_s : s.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hs_odd
  have hdvd_iff : ∀ j ≤ k, ∀ g : G,
      orderOf g ∣ 2 ^ j * s ↔ (orderOf g).factorization 2 ≤ j := fun j hj g => by
    have hord_dvd : orderOf g ∣ Fintype.card G := orderOf_dvd_card
    have hord0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
    have h2js0 : 2 ^ j * s ≠ 0 := by positivity
    rw [← Nat.factorization_le_iff_dvd hord0 h2js0, Finsupp.le_def]
    constructor
    · intro h
      have h2 := h 2
      rw [Nat.factorization_mul (by positivity) hs0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hfact_s, add_zero] at h2
      exact h2
    · intro hle q
      by_cases hq2 : q = 2
      · subst hq2
        rw [Nat.factorization_mul (by positivity) hs0, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, hfact_s, add_zero]
        exact hle
      · have hqN := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hord0 hn0).mpr hord_dvd) q
        rw [← hks, Nat.factorization_mul (by positivity) hs0, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by omega),
          zero_add] at hqN
        rw [Nat.factorization_mul (by positivity) hs0, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by omega),
          zero_add]
        exact hqN
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte]
    have hEq : (Finset.univ.filter fun g : G => (orderOf g).factorization 2 = 0) =
        Finset.univ.filter fun g : G => orderOf g ∣ s := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      have := hdvd_iff 0 (Nat.zero_le k) g
      simpa using this.symm
    rw [hEq]
    exact card_filter_orderOf_dvd_of_isCyclic hcyc ⟨2 ^ k, by rw [mul_comm, hks]⟩
  · simp only [hd0, ↓reduceIte]
    by_cases hdk : d ≤ k
    · simp only [hdk, ↓reduceIte]
      have hsub : (Finset.univ.filter fun g : G => orderOf g ∣ 2 ^ (d - 1) * s) ⊆
          Finset.univ.filter fun g : G => orderOf g ∣ 2 ^ d * s := by
        intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg ⊢
        rw [hdvd_iff d hdk]
        have := (hdvd_iff (d - 1) (by omega) g).mp hg
        omega
      have hsdiff :
          (Finset.univ.filter fun g : G => (orderOf g).factorization 2 = d) =
            (Finset.univ.filter fun g : G => orderOf g ∣ 2 ^ d * s) \
              (Finset.univ.filter fun g : G => orderOf g ∣ 2 ^ (d - 1) * s) := by
        ext g
        simp only [mem_filter, mem_sdiff, mem_univ, true_and, hdvd_iff d hdk,
          hdvd_iff (d - 1) (by omega)]
        omega
      rw [hsdiff, Finset.card_sdiff_of_subset hsub]
      have hdvd1 : 2 ^ d * s ∣ Fintype.card G := by
        rw [← hks]; exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hdk) s
      have hdvd0 : 2 ^ (d - 1) * s ∣ Fintype.card G := by
        rw [← hks]; exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) s
      rw [card_filter_orderOf_dvd_of_isCyclic hcyc hdvd1,
        card_filter_orderOf_dvd_of_isCyclic hcyc hdvd0]
      have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [hpow, mul_assoc, two_mul, Nat.add_sub_cancel]
    · simp only [hdk, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hEq
      have hle := (hdvd_iff k le_rfl g).mp (by rw [hks]; exact orderOf_dvd_card)
      omega

/-- Elementary geometric bound used in Shor's classical step: for `m ≥ 2` and `k ≥ 1`,
`1 + ∑_{d=1}^k 2 ^ (m * (d - 1)) ≤ 2 ^ (m * k - m + 1)`. -/
private lemma one_add_sum_two_pow_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    1 + ∑ d ∈ Finset.Icc 1 k, 2 ^ (m * (d - 1)) ≤ 2 ^ (m * k - m + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hsum : ∑ d ∈ Finset.Icc 1 (k + 1), 2 ^ (m * (d - 1)) =
        (∑ d ∈ Finset.Icc 1 k, 2 ^ (m * (d - 1))) + 2 ^ (m * k) := by
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      simp [add_comm]
    rw [hsum, ← add_assoc]
    have hmk : m ≤ m * k := Nat.le_mul_of_pos_right m hk
    have hstep : 2 ^ (m * k - m + 1) ≤ 2 ^ (m * k) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 ^ (m * (k + 1) - m + 1) = 2 ^ (m * k) + 2 ^ (m * k) := by
      have heq : m * (k + 1) - m + 1 = m * k + 1 := by
        have : m * (k + 1) = m * k + m := by ring
        omega
      rw [heq, pow_succ, mul_two]
    rw [hpow]
    exact Nat.add_le_add_right (le_trans ih hstep) _

/-- **Shor's classical step bound** (Appendix A.2, `main.tex:524`): for any odd composite `N`
with `m ≥ 2` distinct prime factors, the probability `ν_N` that a uniformly random coprime base
`a ∈ (ZMod N)ˣ` has even order `r` with `a ^ (r / 2) ≠ -1` satisfies `ν_N ≥ 1 - 1 / 2 ^ (m - 1)`. -/
theorem classicalStepProb_ge_one_sub_inv_two_pow {N : ℕ} (hodd : Odd N)
    (hm : 2 ≤ N.primeFactors.card) :
    have : NeZero N := ⟨by obtain ⟨k, rfl⟩ := hodd; omega⟩
    1 - (1 : ℝ) / 2 ^ (N.primeFactors.card - 1) ≤ classicalStepProb N := by
  classical
  have hN0 : N ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  have : NeZero N := ⟨hN0⟩
  set P := N.primeFactors
  set m := P.card
  let Q : P → ℕ := fun p => p.1 ^ (N.factorization p.1)
  have hQ_pos : ∀ p : P, 0 < Q p := fun p =>
    pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  have hQ_ge3 : ∀ p : P, 3 ≤ Q p := fun p => by
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_odd : Odd p.1 := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors p.2)
    have hp3 : 3 ≤ p.1 := by
      have := hp_prime.two_le
      obtain ⟨t, ht⟩ := hp_odd
      omega
    have he1 : 1 ≤ N.factorization p.1 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simp [Nat.support_factorization]))
    calc 3 ≤ p.1 := hp3
      _ = p.1 ^ 1 := (pow_one _).symm
      _ ≤ p.1 ^ (N.factorization p.1) := Nat.pow_le_pow_right hp_prime.pos he1
  have : ∀ p : P, NeZero (Q p) := fun p => ⟨(hQ_pos p).ne'⟩
  let eRing : ZMod N ≃+* ∀ p : P, ZMod (Q p) := ZMod.equivPi N hN0
  let eUnits : (ZMod N)ˣ ≃* ∀ p : P, (ZMod (Q p))ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans
      { toFun := fun u p =>
          ⟨(u : ∀ p : P, ZMod (Q p)) p, (↑u⁻¹ : ∀ p : P, ZMod (Q p)) p,
            congr_fun u.val_inv p, congr_fun u.inv_val p⟩
        invFun := fun f =>
          ⟨fun p => (f p : ZMod (Q p)), fun p => (↑(f p)⁻¹ : ZMod (Q p)),
            funext fun p => (f p).val_inv, funext fun p => (f p).inv_val⟩
        left_inv := fun u => Units.ext (funext fun _ => rfl)
        right_inv := fun f => funext fun _ => Units.ext rfl
        map_mul' := fun _ _ => funext fun _ => Units.ext rfl }
  have hbad_subset :
      (Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a).image eUnits ⊆
        Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
          ∃ d : ℕ, ∀ p : P, (orderOf (x p)).factorization 2 = d := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    let r := orderOf a
    have hr_eq : r = Finset.univ.lcm fun p : P => orderOf (eUnits a p) := by
      have h1 : orderOf a = orderOf (eUnits a) := (MulEquiv.orderOf_eq eUnits a).symm
      exact h1.trans (Pi.orderOf (eUnits a))
    by_cases heven : Even r
    · have hneg : (a : ZMod N) ^ (r / 2) = -1 := by
        by_contra hne
        exact ha ⟨heven, hne⟩
      refine ⟨r.factorization 2, fun p => ?_⟩
      have hdvd_p : orderOf (eUnits a p) ∣ r := by
        rw [hr_eq]; exact Finset.dvd_lcm (mem_univ p)
      have hr0 : r ≠ 0 := (orderOf_pos a).ne'
      have h2r : 2 ∣ r := even_iff_two_dvd.mp heven
      have hfact_le : (orderOf (eUnits a p)).factorization 2 ≤ r.factorization 2 :=
        Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd (orderOf_pos _).ne' hr0).mpr hdvd_p) 2
      by_contra hne_d
      have hlt : (orderOf (eUnits a p)).factorization 2 < r.factorization 2 :=
        lt_of_le_of_ne hfact_le hne_d
      have hr2_pos : r / 2 ≠ 0 := by
        obtain ⟨t, ht⟩ := heven
        have hrpos : 0 < r := orderOf_pos a
        omega
      have hdvd_half : orderOf (eUnits a p) ∣ r / 2 := by
        rw [← Nat.factorization_le_iff_dvd (orderOf_pos _).ne' hr2_pos, Finsupp.le_def]
        intro q
        have hq :=
          Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd (orderOf_pos _).ne' hr0).mpr hdvd_p) q
        have hrf : r = 2 * (r / 2) := (Nat.mul_div_cancel' h2r).symm
        by_cases hq2 : q = 2
        · subst hq2
          rw [hrf, Nat.factorization_mul (by omega) hr2_pos, Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two] at hlt
          omega
        · rw [hrf, Nat.factorization_mul (by omega) hr2_pos, Finsupp.add_apply,
            Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne (by omega),
            zero_add] at hq
          exact hq
      have hpow1 : (eUnits a p) ^ (r / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_half
      have hpow1_val : ((eUnits a p : ZMod (Q p))) ^ (r / 2) = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow1
      have hpow_neg : ((eUnits a p : ZMod (Q p))) ^ (r / 2) = -1 := by
        have hring := congr_fun (congrArg eRing hneg) p
        simpa [eUnits, eRing, map_pow, map_neg, map_one] using hring
      have h1neg1 : (1 : ZMod (Q p)) = -1 := hpow1_val.symm.trans hpow_neg
      have h2zero : ((2 : ℕ) : ZMod (Q p)) = 0 := by
        calc ((2 : ℕ) : ZMod (Q p)) = 1 + 1 := by norm_num
          _ = 1 + (-1) := by rw [← h1neg1]
          _ = 0 := add_neg_cancel 1
      have hQ2 : Q p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (Q p)).mp h2zero
      have hle2 : Q p ≤ 2 := Nat.le_of_dvd (by omega) hQ2
      have := hQ_ge3 p
      omega
    · refine ⟨0, fun p => ?_⟩
      have hdvd_p : orderOf (eUnits a p) ∣ r := by
        rw [hr_eq]; exact Finset.dvd_lcm (mem_univ p)
      have h2ndvd : ¬ (2 ∣ orderOf (eUnits a p)) := fun h2 =>
        heven (even_iff_two_dvd.mpr (dvd_trans h2 hdvd_p))
      exact Nat.factorization_eq_zero_of_not_dvd h2ndvd
  have hcyc : ∀ p : P, IsCyclic (ZMod (Q p))ˣ := fun p => by
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_odd : Odd p.1 := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors p.2)
    have hp2 : p.1 ≠ 2 := by obtain ⟨t, ht⟩ := hp_odd; omega
    exact ZMod.isCyclic_units_of_prime_pow p.1 hp_prime hp2 (N.factorization p.1)
  let K : P → ℕ := fun p => (Fintype.card (ZMod (Q p))ˣ).factorization 2
  have hK_pos : ∀ p : P, 1 ≤ K p := fun p => by
    have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_odd : Odd p.1 := Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors p.2)
    have he1 : 1 ≤ N.factorization p.1 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simp [Nat.support_factorization]))
    have hcard : Fintype.card (ZMod (Q p))ˣ = Nat.totient (Q p) := ZMod.card_units_eq_totient _
    have h2dvd : 2 ∣ Fintype.card (ZMod (Q p))ˣ := by
      rw [hcard, Nat.totient_prime_pow hp_prime he1]
      have h2sub : 2 ∣ p.1 - 1 := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t, by omega⟩
      exact dvd_mul_of_dvd_right h2sub _
    have hcard0 : Fintype.card (ZMod (Q p))ˣ ≠ 0 := Fintype.card_ne_zero
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hcard0).mp (by simpa using h2dvd)
  have hPne : (Finset.univ : Finset P).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    have : 0 < P.card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp this
    exact ⟨⟨p, hp⟩⟩
  let kmin : ℕ := (Finset.univ : Finset P).inf' hPne K
  have hkmin_pos : 1 ≤ kmin := by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' hPne K
    change 1 ≤ (Finset.univ : Finset P).inf' hPne K
    rw [hp]; exact hK_pos p
  have hkmin_le : ∀ p : P, kmin ≤ K p := fun p => Finset.inf'_le K (mem_univ p)
  have hbad_union :
      (Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
          ∃ d : ℕ, ∀ p : P, (orderOf (x p)).factorization 2 = d) ⊆
        (Finset.Icc 0 kmin).biUnion fun d =>
          Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
            ∀ p : P, (orderOf (x p)).factorization 2 = d := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨d, hd⟩ := hx
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨Nat.zero_le d, ?_⟩, ?_⟩
    · obtain ⟨p₀, -, hp₀⟩ := Finset.exists_mem_eq_inf' hPne K
      change d ≤ (Finset.univ : Finset P).inf' hPne K
      rw [hp₀, ← hd p₀]
      have hdvd : orderOf (x p₀) ∣ Fintype.card (ZMod (Q p₀))ˣ := orderOf_dvd_card
      exact Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd (orderOf_pos _).ne'
        Fintype.card_ne_zero).mpr hdvd) 2
    · simp [hd]
  let S : P → ℕ := fun p => Fintype.card (ZMod (Q p))ˣ / 2 ^ (K p)
  have hcard_prod : Fintype.card (ZMod N)ˣ = ∏ p : P, Fintype.card (ZMod (Q p))ˣ := by
    rw [Fintype.card_congr eUnits.toEquiv, Fintype.card_pi]
  have hcard_slice : ∀ d ∈ Finset.Icc 0 kmin,
      #(Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
          ∀ p : P, (orderOf (x p)).factorization 2 = d) =
        (if d = 0 then 1 else 2 ^ (m * (d - 1))) * ∏ p : P, S p := by
    intro d hd
    have hdk : ∀ p : P, d ≤ K p := fun p => le_trans (Finset.mem_Icc.mp hd).2 (hkmin_le p)
    have hpi :
        (Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
            ∀ p : P, (orderOf (x p)).factorization 2 = d) =
          Fintype.piFinset fun p : P =>
            Finset.univ.filter fun g : (ZMod (Q p))ˣ => (orderOf g).factorization 2 = d := by
      ext x; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    have hfactor : ∀ p : P,
        #(Finset.univ.filter fun g : (ZMod (Q p))ˣ => (orderOf g).factorization 2 = d) =
          (if d = 0 then 1 else 2 ^ (d - 1)) * S p := fun p => by
      rw [card_filter_factorization_two_of_isCyclic (hcyc p) d]
      change (if d = 0 then S p else if d ≤ K p then 2 ^ (d - 1) * S p else 0) = _
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte, one_mul]
      · simp only [hd0, hdk p, ↓reduceIte]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hcardP : (Finset.univ : Finset P).card = m := by simp [m, P]
    rw [hcardP]
    by_cases hd0 : d = 0
    · simp [hd0]
    · simp [hd0, ← pow_mul, mul_comm]
  have hbad_card_le :
      #(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) ≤
        (1 + ∑ d ∈ Finset.Icc 1 kmin, 2 ^ (m * (d - 1))) * ∏ p : P, S p := by
    calc
      #(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a)
          = #((Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a).image eUnits) := by
            rw [Finset.card_image_of_injective _ eUnits.injective]
      _ ≤ #(Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
              ∃ d : ℕ, ∀ p : P, (orderOf (x p)).factorization 2 = d) :=
            Finset.card_le_card hbad_subset
      _ ≤ #((Finset.Icc 0 kmin).biUnion fun d =>
              Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
                ∀ p : P, (orderOf (x p)).factorization 2 = d) :=
            Finset.card_le_card hbad_union
      _ ≤ ∑ d ∈ Finset.Icc 0 kmin,
            #(Finset.univ.filter fun x : ∀ p : P, (ZMod (Q p))ˣ =>
                ∀ p : P, (orderOf (x p)).factorization 2 = d) :=
            Finset.card_biUnion_le
      _ = ∑ d ∈ Finset.Icc 0 kmin, (if d = 0 then 1 else 2 ^ (m * (d - 1))) * ∏ p : P, S p :=
            Finset.sum_congr rfl hcard_slice
      _ = (∑ d ∈ Finset.Icc 0 kmin, if d = 0 then 1 else 2 ^ (m * (d - 1))) * ∏ p : P, S p := by
            rw [Finset.sum_mul]
      _ = (1 + ∑ d ∈ Finset.Icc 1 kmin, 2 ^ (m * (d - 1))) * ∏ p : P, S p := by
            congr 1
            rw [show Finset.Icc 0 kmin = insert 0 (Finset.Icc 1 kmin) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.sum_insert (by simp)]
            simp only [↓reduceIte]
            congr 1
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd1 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
            simp [hd1]
  have htot_ge : 2 ^ (m * kmin) * ∏ p : P, S p ≤ Fintype.card (ZMod N)ˣ := by
    rw [hcard_prod]
    have hfact : ∀ p : P, Fintype.card (ZMod (Q p))ˣ = 2 ^ (K p) * S p := fun p =>
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)).symm
    simp_rw [hfact]
    rw [Finset.prod_mul_distrib]
    refine Nat.mul_le_mul_right _ ?_
    calc
      2 ^ (m * kmin) = ∏ _p : P, 2 ^ kmin := by
        rw [Finset.prod_const, show (Finset.univ : Finset P).card = m by simp [m, P],
          ← pow_mul, mul_comm]
      _ ≤ ∏ p : P, 2 ^ (K p) :=
        Finset.prod_le_prod fun p _ => Nat.pow_le_pow_right (by omega) (hkmin_le p)
  have hbad_mul :
      2 ^ (m - 1) * #(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) ≤
        Fintype.card (ZMod N)ˣ := by
    calc
      2 ^ (m - 1) * #(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a)
          ≤ 2 ^ (m - 1) * ((1 + ∑ d ∈ Finset.Icc 1 kmin, 2 ^ (m * (d - 1))) * ∏ p : P, S p) :=
            Nat.mul_le_mul_left _ hbad_card_le
      _ ≤ 2 ^ (m - 1) * (2 ^ (m * kmin - m + 1) * ∏ p : P, S p) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (one_add_sum_two_pow_le hm hkmin_pos))
      _ = (2 ^ (m - 1) * 2 ^ (m * kmin - m + 1)) * ∏ p : P, S p := by ring
      _ = 2 ^ (m * kmin) * ∏ p : P, S p := by
            rw [← pow_add]
            have hexp : m - 1 + (m * kmin - m + 1) = m * kmin := by
              have hmk : m ≤ m * kmin := Nat.le_mul_of_pos_right m hkmin_pos
              omega
            rw [hexp]
      _ ≤ Fintype.card (ZMod N)ˣ := htot_ge
  have hsplit :
      #(Finset.univ.filter (IsGoodBase N)) +
        #(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) =
        Fintype.card (ZMod N)ˣ := by
    have hdisj : Disjoint (Finset.univ.filter (IsGoodBase N))
        (Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : (Finset.univ.filter (IsGoodBase N)) ∪
        (Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) = Finset.univ := by
      ext a; simp [em]
    rw [hunion, Finset.card_univ]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod N)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hbad_real :
      (#(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) : ℝ) /
        (Fintype.card (ZMod N)ˣ : ℝ) ≤ (1 : ℝ) / 2 ^ (m - 1) := by
    rw [div_le_div_iff₀ hcard_pos hpow_pos, one_mul, mul_comm]
    exact_mod_cast hbad_mul
  have hgood_eq :
      classicalStepProb N =
        1 - (#(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) : ℝ) /
          (Fintype.card (ZMod N)ˣ : ℝ) := by
    unfold classicalStepProb
    have hsplitR :
        (#(Finset.univ.filter (IsGoodBase N)) : ℝ) +
          (#(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) : ℝ) =
          (Fintype.card (ZMod N)ˣ : ℝ) := by exact_mod_cast hsplit
    have hsub : (#(Finset.univ.filter (IsGoodBase N)) : ℝ) =
        (Fintype.card (ZMod N)ˣ : ℝ) -
          (#(Finset.univ.filter fun a : (ZMod N)ˣ => ¬ IsGoodBase N a) : ℝ) := by linarith
    rw [hsub, sub_div, div_self hcard_pos.ne']
  linarith

/-- Universal lower bound `ν_N ≥ 1 / 2` for every odd composite integer `N` with at least two
distinct prime factors, in particular every odd semiprime (Appendix A.2, `main.tex:524`). -/
theorem classicalStepProb_ge_half {N : ℕ} (hodd : Odd N) (hm : 2 ≤ N.primeFactors.card) :
    have : NeZero N := ⟨by obtain ⟨k, rfl⟩ := hodd; omega⟩
    (1 : ℝ) / 2 ≤ classicalStepProb N := by
  have : NeZero N := ⟨by obtain ⟨k, rfl⟩ := hodd; omega⟩
  have h := classicalStepProb_ge_one_sub_inv_two_pow hodd hm
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (N.primeFactors.card - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (N.primeFactors.card - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : (1 : ℝ) / (2 : ℝ) ^ (N.primeFactors.card - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith

/-- Specialization to odd semiprimes `N = p * q` with distinct odd primes `p ≠ q`
(Appendix A.2, `main.tex:524`). -/
theorem classicalStepProb_semiprime_ge_half {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_odd : Odd p) (hq_odd : Odd q) (hpq : p ≠ q) :
    have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    (1 : ℝ) / 2 ≤ classicalStepProb (p * q) := by
  have hodd : Odd (p * q) := hp_odd.mul hq_odd
  have hm : 2 ≤ (p * q).primeFactors.card := by
    have hmemp : p ∈ (p * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have hmemq : q ∈ (p * q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ (p * q).primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({p, q} : Finset ℕ).card := (Finset.card_pair hpq).symm
      _ ≤ (p * q).primeFactors.card := Finset.card_le_card hsub
  exact classicalStepProb_ge_half hodd hm

/-! ### Concrete Verification of the Paper's Experimental Instances (§4.3) -/

/-- Helper verifying `orderOf (a : ZMod N) = r` by finite decidable prime-divisor checks. -/
private lemma orderOf_zmod_eq_of_forall {N a r : ℕ} (hr : 0 < r)
    (hpow : (a : ZMod N) ^ r = 1)
    (hmin : ∀ p ∈ Finset.Icc 2 r, Nat.Prime p → p ∣ r → (a : ZMod N) ^ (r / p) ≠ 1) :
    orderOf (a : ZMod N) = r := by
  refine orderOf_eq_of_pow_and_pow_div_prime hpow fun p hp hdvd => ?_
  exact hmin p (Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_of_dvd hr hdvd⟩) hp hdvd

/-- For `N = 15` and base `a = 7`, the multiplicative order is `r = 4` (§4.3, `main.tex:314`),
and Shor's classical step recovers factors `3` and `5`. -/
theorem order_and_factors_15_7 :
    orderOf (7 : ZMod 15) = 4 ∧
      Nat.gcd (7 ^ (4 / 2) - 1) 15 = 3 ∧ Nat.gcd (7 ^ (4 / 2) + 1) 15 = 5 :=
  ⟨orderOf_zmod_eq_of_forall (by decide) (by decide) (by decide), by decide, by decide⟩

/-- For `N = 21` and base `a = 2`, the multiplicative order is `r = 6` (§4.3, `main.tex:325`),
and Shor's classical step recovers factors `7` and `3`. -/
theorem order_and_factors_21_2 :
    orderOf (2 : ZMod 21) = 6 ∧
      Nat.gcd (2 ^ (6 / 2) - 1) 21 = 7 ∧ Nat.gcd (2 ^ (6 / 2) + 1) 21 = 3 :=
  ⟨orderOf_zmod_eq_of_forall (by decide) (by decide) (by decide), by decide, by decide⟩

/-- For `N = 35` and base `a = 4`, the multiplicative order is `r = 6` (§4.3, `main.tex:335`),
and Shor's classical step recovers factors `7` and `5`. -/
theorem order_and_factors_35_4 :
    orderOf (4 : ZMod 35) = 6 ∧
      Nat.gcd (4 ^ (6 / 2) - 1) 35 = 7 ∧ Nat.gcd (4 ^ (6 / 2) + 1) 35 = 5 :=
  ⟨orderOf_zmod_eq_of_forall (by decide) (by decide) (by decide), by decide, by decide⟩

/-- For `N = 35` and base `a = 8`, the multiplicative order is `r = 4` (§4.3, `main.tex:346`),
and Shor's classical step recovers factors `7` and `5`. -/
theorem order_and_factors_35_8 :
    orderOf (8 : ZMod 35) = 4 ∧
      Nat.gcd (8 ^ (4 / 2) - 1) 35 = 7 ∧ Nat.gcd (8 ^ (4 / 2) + 1) 35 = 5 :=
  ⟨orderOf_zmod_eq_of_forall (by decide) (by decide) (by decide), by decide, by decide⟩

/-- Non-vacuity witness for the odd-semiprime classical bound `ν_N ≥ 1 / 2` on `N = 15, 21, 35`. -/
theorem classicalStepProb_experiments_ge_half :
    (1 : ℝ) / 2 ≤ classicalStepProb 15 ∧
      (1 : ℝ) / 2 ≤ classicalStepProb 21 ∧
      (1 : ℝ) / 2 ≤ classicalStepProb 35 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using classicalStepProb_semiprime_ge_half (p := 3) (q := 5)
      (by decide) (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  · simpa using classicalStepProb_semiprime_ge_half (p := 3) (q := 7)
      (by decide) (by decide) ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  · simpa using classicalStepProb_semiprime_ge_half (p := 5) (q := 7)
      (by decide) (by decide) ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)

end Papers.arxiv_2512_15330
