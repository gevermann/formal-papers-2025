module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Chnaras, Noah Kupinsky, "The
   Structure and Degrees of Polynomials Computing Square Roots $\mod p$", arXiv:2511.22881,
   https://arxiv.org/abs/2511.22881. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Bounds.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2511_22881.Defs
import Mathlib.Tactic.Ring

/-!
# Signed Half Sums, Flip Shifts, and Alternating Order

This module formalizes root-choice independence of signed half sums, the flip-shift permutation
and its cyclic group, and the alternating-order characterization of sign vectors modulo an odd
prime $p$, following Chnaras and Kupinsky (`arXiv:2511.22881v1`), proved under standard Lean
axioms.

## Main declarations

- `exists_perm_signedHalfSum_eq`: any two primitive $2d$-th roots of unity $\zeta, \eta$ are
  related by a single signed permutation $T \in \mathrm{Perm}(E_d)$ satisfying
  $H_{d,k}^{(\zeta)}(\varepsilon) = H_{d,k}^{(\eta)}(T(\varepsilon))$ simultaneously for all odd
  integers $k$.
- `card_signedHalfSumJointZeroSet_eq`: root-choice independence of $|V_{d,K}^{(\zeta)}|$ for any
  set $K$ of odd integers.
- `flipShiftPerm_zpow_apply`: agreement of integer iterates of `flipShiftPerm` with the closed
  formula `flipShiftIter`.
- `flipShift_neg`, `flipShiftPerm_pow_self`, `flipShiftPerm_pow_two_mul_eq_one`,
  `orderOf_flipShiftPerm`, `card_zpowers_flipShiftPerm`: algebraic and order properties of the
  flip-shift permutation $\sigma$ and $\langle \sigma \rangle$.
- `signedHalfSum_eq_mul_flipShift`, `mem_signedHalfSumZeroSet_flipShift_iff`,
  `mem_signedHalfSumJointZeroSet_flipShift_iff`: flip-shift covariance of $H_{d,k}^{(\zeta)}$ and
  invariance of $V_{d,k}^{(\zeta)}$ and $V_{d,K}^{(\zeta)}$ for odd $k$.
- `even_flipShiftOrder`, `isLeast_flipShiftOrder`, `isLeast_alternatingOrder`,
  `flipShiftOrder_zpow`, `alternatingOrder_dvd`, `flipShiftOrder_dvd`: divisibility, shift
  invariance, and minimal-period characterizations of $o(\varepsilon)$ and $a(\varepsilon)$.
- `dvd_card_signedHalfSumJointZeroSet_filter_flipShiftOrder`: divisibility of
  $|\{\varepsilon \in V_{r,K} : o(\varepsilon) = m\}|$ by $m$.
- `alternatingOrder_isAlternatingPeriodic`, `alternatingOrder_le_of_isAlternatingPeriodic`,
  `isLeast_alternatingOrder_isAlternatingPeriodic`: characterization of $a(\varepsilon)$ as the
  least divisor $d \mid r$ with $r / d$ odd such that $\varepsilon$ is alternating periodic of
  order $d$.

## Source correspondence

- `main.tex:752–790` (`lem:root choice independence` and its corollary on $|V_{d,K}^{(\zeta)}|$;
  reducing $u n$ modulo $d$ for $\zeta = \eta^u$ with $\gcd(u, 2d) = 1$ introduces a quotient sign
  $(-1)^{\lfloor u n / d \rfloor}$ since $\eta^{d k} = -1$ for odd $k$, absorbed into the signed
  coordinate permutation `T : Equiv.Perm (SignVec d)` simultaneously for all odd $k$)
- `main.tex:825–903` (`sec: Flip Shift`, `prop: properties of flip shift`,
  `prop: half sum solns are flip shift invariant`)
- `main.tex:905–1048` (`prop: properties of alternating order`,
  `prop: num solns with a(epsilon) = d is divisible by d`, `thm: alternating order form`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22881

open Finset

/-! ### Primitive $2d$-th roots of unity and root-choice independence -/

/-- Over an integral domain, the $d$-th power of any primitive $2d$-th root of unity ($d > 0$) is
$-1$. -/
theorem primitiveRoot_two_mul_pow_eq_neg_one {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (hd : 0 < d) {ζ : R} (hζ : IsPrimitiveRoot ζ (2 * d)) :
    ζ ^ d = -1 := by
  have hsq : (ζ ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hζ.pow_eq_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exfalso
    have hle : 2 * d ≤ d := Nat.le_of_dvd hd (hζ.dvd_of_pow_eq_one d h1)
    omega
  · exact hneg

/-- For a unit $\zeta \in R^\times$ over a domain whose coercion is a primitive $2d$-th root of
unity ($d > 0$) and any odd integer $k$, $\zeta^{d k} = -1$. -/
theorem units_primitiveRoot_two_mul_zpow_mul_odd {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (hd : 0 < d) {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) (2 * d)) {k : ℤ} (hk : Odd k) :
    ζ ^ ((d : ℤ) * k) = -1 := by
  have hzd : ζ ^ d = -1 := by
    ext
    simp [primitiveRoot_two_mul_pow_eq_neg_one hd hζ]
  obtain ⟨m, rfl⟩ := hk
  rw [zpow_mul, zpow_natCast, hzd, zpow_add, zpow_one, zpow_mul]
  have h2 : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by ext; simp
  rw [h2, one_zpow, one_mul]

private lemma units_int_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma units_int_neg_ne_self (u : ℤˣ) : -u ≠ u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private lemma signCast_neg_one_zpow {R : Type*} [Ring R] (q : ℤ) :
    signCast (R := R) ((-1 : ℤˣ) ^ q) = (((-1 : Rˣ) ^ q : Rˣ) : R) := by
  have h1 : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
  have h2 : (-1 : Rˣ) ^ (2 : ℤ) = 1 := by ext; simp
  rcases Int.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, zpow_mul, zpow_mul, h1, h2, one_zpow, one_zpow, signCast_one, Units.val_one]
  · rw [zpow_add, zpow_one, zpow_mul, zpow_add, zpow_one, zpow_mul, h1, h2, one_zpow, one_zpow,
      one_mul, one_mul, signCast_neg_one, Units.val_neg, Units.val_one]

/-- Given any two primitive $2d$-th roots of unity $\zeta, \eta \in R^\times$ over a domain, there
exists a single permutation $T : E_d \to E_d$ such that
$H_{d,k}^{(\zeta)}(\varepsilon) = H_{d,k}^{(\eta)}(T(\varepsilon))$ for all odd $k \in \mathbb{Z}$
and all $\varepsilon \in E_d$. -/
theorem exists_perm_signedHalfSum_eq {R : Type*} [CommRing R] [IsDomain R] {d : ℕ} {ζ η : Rˣ}
    (hζ : IsPrimitiveRoot (ζ : R) (2 * d)) (hη : IsPrimitiveRoot (η : R) (2 * d)) :
    ∃ T : Equiv.Perm (SignVec d), ∀ {k : ℤ}, Odd k → ∀ ε : SignVec d,
      signedHalfSum ζ k ε = signedHalfSum η k (T ε) := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨Equiv.refl _, fun _ _ ↦ ?_⟩
    simp [signedHalfSum_def]
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have h2d : 1 < 2 * d := by omega
  have : NeZero (2 * d) := ⟨by omega⟩
  obtain ⟨u, _, hu_val⟩ := hη.eq_pow_of_pow_eq_one hζ.pow_eq_one
  obtain ⟨v, _, hv_val⟩ := hζ.eq_pow_of_pow_eq_one hη.pow_eq_one
  have hu : η ^ u = ζ := by ext; simpa using hu_val
  have hv : ζ ^ v = η := by ext; simpa using hv_val
  have hu0 : u ≠ 0 := by rintro rfl; exact hζ.ne_one h2d (by simpa using hu_val.symm)
  have hv0 : v ≠ 0 := by rintro rfl; exact hη.ne_one h2d (by simpa using hv_val.symm)
  have huv_pos : 1 ≤ u * v := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hu0 hv0)
  have huv_pow : (η : R) ^ (u * v - 1) = 1 := by
    have hmul : η ^ (u * v - 1) * η = 1 * η := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel huv_pos, pow_mul, hu, hv]
    simpa using congrArg (Units.val : Rˣ → R) (mul_right_cancel hmul)
  obtain ⟨c, hc⟩ := (dvd_mul_left d 2).trans (hη.dvd_of_pow_eq_one (u * v - 1) huv_pow)
  have huv_eq : u * v = d * c + 1 := by omega
  have hmod : ∀ {a b n : ℕ}, a * b = d * c + 1 → n < d → (a * ((b * n) % d)) % d = n :=
    fun {a b n} hab hn ↦ by
      calc (a * ((b * n) % d)) % d = ((a * b) * n) % d := by
            rw [Nat.mul_mod_mod, mul_assoc]
        _ = (n + d * (c * n)) % d := by rw [hab]; congr 1; ring
        _ = n := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  let π : Fin d ≃ Fin d :=
    { toFun := fun n ↦ ⟨(u * (n : ℕ)) % d, Nat.mod_lt _ hd⟩
      invFun := fun m ↦ ⟨(v * (m : ℕ)) % d, Nat.mod_lt _ hd⟩
      left_inv := fun n ↦ Fin.ext (hmod (mul_comm v u ▸ huv_eq) n.isLt)
      right_inv := fun m ↦ Fin.ext (hmod huv_eq m.isLt) }
  let s : Fin d → ℤˣ := fun n ↦ (-1 : ℤˣ) ^ ((u * (n : ℕ)) / d)
  let T : Equiv.Perm (SignVec d) :=
    { toFun := fun ε m ↦ s (π.symm m) * ε (π.symm m)
      invFun := fun δ n ↦ s n * δ (π n)
      left_inv := fun ε ↦ by
        funext n; dsimp; rw [π.symm_apply_apply, ← mul_assoc, units_int_mul_self, one_mul]
      right_inv := fun δ ↦ by
        funext m; dsimp; rw [← mul_assoc, units_int_mul_self, one_mul, π.apply_symm_apply] }
  refine ⟨T, fun {k} hk ε ↦ ?_⟩
  rw [signedHalfSum_def, signedHalfSum_def]
  conv_rhs => rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hTπ : T ε (π n) = s n * ε n := by dsimp [T]; rw [π.symm_apply_apply]
  rw [hTπ, signCast_mul]
  let q : ℕ := (u * (n : ℕ)) / d
  have hdiv : d * q + (π n : ℕ) = u * (n : ℕ) := Nat.div_add_mod (u * (n : ℕ)) d
  have hηdk : η ^ ((d : ℤ) * k) = -1 := units_primitiveRoot_two_mul_zpow_mul_odd hd hη hk
  have hzpow : ζ ^ ((n : ℕ) * k : ℤ) = (-1 : Rˣ) ^ (q : ℤ) * η ^ (((π n : ℕ) : ℤ) * k) := by
    calc ζ ^ ((n : ℕ) * k : ℤ)
        = (η ^ (u : ℤ)) ^ ((n : ℕ) * k : ℤ) := by rw [zpow_natCast, hu]
      _ = η ^ (((u * (n : ℕ) : ℕ) : ℤ) * k) := by rw [← zpow_mul]; congr 1; push_cast; ring
      _ = η ^ ((q : ℤ) * ((d : ℤ) * k) + ((π n : ℕ) : ℤ) * k) := by
          congr 1
          rw [← congrArg Nat.cast hdiv]
          push_cast
          ring
      _ = (η ^ ((d : ℤ) * k)) ^ (q : ℤ) * η ^ (((π n : ℕ) : ℤ) * k) := by
          rw [zpow_add, mul_comm (q : ℤ), zpow_mul]
      _ = (-1 : Rˣ) ^ (q : ℤ) * η ^ (((π n : ℕ) : ℤ) * k) := by rw [hηdk]
  have hs_cast : signCast (R := R) (s n) = (((-1 : Rˣ) ^ (q : ℤ) : Rˣ) : R) := by
    have hs_eq : s n = (-1 : ℤˣ) ^ (q : ℤ) := (zpow_natCast (-1 : ℤˣ) q).symm
    rw [hs_eq]
    exact signCast_neg_one_zpow (q : ℤ)
  rw [hzpow, Units.val_mul, ← hs_cast]
  ring

/-- For any prime $p$, odd integer $k$, and primitive $2d$-th roots of unity
$\zeta, \eta \in (\mathrm{ZMod}\ p)^\times$, the vanishing sets $V_{d,k}^{(\zeta)}$ and
$V_{d,k}^{(\eta)}$ have equal cardinality. -/
theorem card_signedHalfSumZeroSet_eq {p d : ℕ} [Fact p.Prime] {ζ η : (ZMod p)ˣ}
    (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * d)) (hη : IsPrimitiveRoot (η : ZMod p) (2 * d))
    {k : ℤ} (hk : Odd k) :
    #(signedHalfSumZeroSet d ζ k) = #(signedHalfSumZeroSet d η k) := by
  obtain ⟨T, hT⟩ := exists_perm_signedHalfSum_eq hζ hη
  have hmap : (signedHalfSumZeroSet d ζ k).map T.toEmbedding = signedHalfSumZeroSet d η k := by
    ext δ
    simp only [Finset.mem_map_equiv, mem_signedHalfSumZeroSet]
    rw [hT hk, T.apply_symm_apply]
  rw [← hmap, Finset.card_map]

/-- For any prime $p$, set $K$ of odd integers, and primitive $2d$-th roots of unity
$\zeta, \eta \in (\mathrm{ZMod}\ p)^\times$, the joint vanishing sets $V_{d,K}^{(\zeta)}$ and
$V_{d,K}^{(\eta)}$ have equal cardinality. -/
theorem card_signedHalfSumJointZeroSet_eq {p d : ℕ} [Fact p.Prime] {ζ η : (ZMod p)ˣ}
    (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * d)) (hη : IsPrimitiveRoot (η : ZMod p) (2 * d))
    {K : Set ℤ} (hK : ∀ k ∈ K, Odd k) :
    #(signedHalfSumJointZeroSet d ζ K) = #(signedHalfSumJointZeroSet d η K) := by
  obtain ⟨T, hT⟩ := exists_perm_signedHalfSum_eq hζ hη
  have hmap :
      (signedHalfSumJointZeroSet d ζ K).map T.toEmbedding = signedHalfSumJointZeroSet d η K := by
    ext δ
    simp only [Finset.mem_map_equiv, mem_signedHalfSumJointZeroSet]
    refine forall₂_congr fun k hk ↦ ?_
    rw [hT (hK k hk), T.apply_symm_apply]
  rw [← hmap, Finset.card_map]

/-! ### Flip shifts and flip-shift invariance -/

private lemma flipShiftIter_eq_of_add_eq {d : ℕ} (n : ℤ) (ε : SignVec d) (i r : Fin d) (q : ℤ)
    (h : ((i : ℕ) : ℤ) + n = q * d + (r : ℕ)) :
    flipShiftIter n ε i = (-1 : ℤˣ) ^ q * ε r := by
  have hd : (0 : ℤ) < d := Nat.cast_pos.mpr i.pos
  have hr_nonneg : (0 : ℤ) ≤ (r : ℕ) := Nat.cast_nonneg _
  have hr_lt : ((r : ℕ) : ℤ) < d := Nat.cast_lt.mpr r.isLt
  have hdiv : (((i : ℕ) : ℤ) + n).ediv d = q := by
    change (((i : ℕ) : ℤ) + n) / d = q
    rw [h, add_comm, Int.add_mul_ediv_right _ _ hd.ne', Int.ediv_eq_zero_of_lt hr_nonneg hr_lt,
      zero_add]
  have hmod : (((i : ℕ) : ℤ) + n).emod d = (r : ℕ) := by
    change (((i : ℕ) : ℤ) + n) % d = (r : ℕ)
    rw [h, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr_nonneg hr_lt]
  rw [flipShiftIter_def, hdiv]
  exact congrArg ((-1 : ℤˣ) ^ q * ε ·) (Fin.ext (by dsimp; rw [hmod, Int.toNat_natCast]))

@[simp]
theorem flipShiftIter_zero {d : ℕ} (ε : SignVec d) :
    flipShiftIter 0 ε = ε := by
  funext i
  rw [flipShiftIter_eq_of_add_eq 0 ε i i 0 (by ring), zpow_zero, one_mul]

/-- Stepping `flipShiftIter` from $n$ to $n + 1$ applies `flipShift`. -/
theorem flipShiftIter_succ {d : ℕ} (n : ℤ) (ε : SignVec d) :
    flipShiftIter (n + 1) ε = flipShift (flipShiftIter n ε) := by
  funext i
  rw [flipShift_def]
  have hd_pos : (0 : ℤ) < d := Nat.cast_pos.mpr i.pos
  split_ifs with hlt
  · rw [flipShiftIter_def, flipShiftIter_def]
    have heq : ((i : ℕ) : ℤ) + (n + 1) = (((i : ℕ) + 1 : ℕ) : ℤ) + n := by push_cast; ring
    simp only [heq]
  · rw [flipShiftIter_def, flipShiftIter_def]
    have hi_eq : (i : ℕ) + 1 = d := by have := i.isLt; omega
    have heq : ((i : ℕ) : ℤ) + (n + 1) = (((0 : ℕ) : ℤ) + n) + d := by
      have hi_z : ((i : ℕ) : ℤ) + 1 = d := by exact_mod_cast hi_eq
      omega
    have hdiv : (((i : ℕ) : ℤ) + (n + 1)).ediv d = (((0 : ℕ) : ℤ) + n).ediv d + 1 := by
      change (((i : ℕ) : ℤ) + (n + 1)) / d = (((0 : ℕ) : ℤ) + n) / d + 1
      rw [heq, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hd_pos.ne']
    have hmod : (((i : ℕ) : ℤ) + (n + 1)).emod d = (((0 : ℕ) : ℤ) + n).emod d := by
      change (((i : ℕ) : ℤ) + (n + 1)) % d = (((0 : ℕ) : ℤ) + n) % d
      rw [heq, Int.add_emod_right]
    rw [hdiv, zpow_add_one, mul_comm _ (-1 : ℤˣ), neg_one_mul, ← neg_mul]
    congr 2
    apply Fin.ext
    exact congrArg Int.toNat hmod

/-- Stepping `flipShiftIter` from $n$ to $n - 1$ applies the inverse of `flipShiftPerm`. -/
theorem flipShiftIter_pred {d : ℕ} (n : ℤ) (ε : SignVec d) :
    flipShiftIter (n - 1) ε = (flipShiftPerm d)⁻¹ (flipShiftIter n ε) := by
  apply (flipShiftPerm d).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, flipShiftPerm_apply, ← flipShiftIter_succ,
    sub_add_cancel]

/-- Integer powers of `flipShiftPerm` agree with the explicit closed formula `flipShiftIter`. -/
theorem flipShiftPerm_zpow_apply {d : ℕ} (n : ℤ) (ε : SignVec d) :
    (flipShiftPerm d ^ n) ε = flipShiftIter n ε := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, flipShiftPerm_apply, add_comm,
      flipShiftIter_succ]
  | pred k ih =>
    apply (flipShiftPerm d).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih, flipShiftPerm_apply,
      ← flipShiftIter_succ, sub_add_cancel]

/-- Natural-number powers of `flipShiftPerm` agree with `flipShiftIter`. -/
theorem flipShiftPerm_pow_apply {d : ℕ} (n : ℕ) (ε : SignVec d) :
    (flipShiftPerm d ^ n) ε = flipShiftIter n ε := by
  rw [← zpow_natCast, flipShiftPerm_zpow_apply]

@[simp]
theorem flipShift_neg {d : ℕ} (ε : SignVec d) :
    flipShift (-ε) = -flipShift ε := by
  funext i
  rw [Pi.neg_apply, flipShift_def, flipShift_def]
  split_ifs <;> simp

@[simp]
theorem flipShiftPerm_zpow_neg {d : ℕ} (n : ℤ) (ε : SignVec d) :
    (flipShiftPerm d ^ n) (-ε) = -((flipShiftPerm d ^ n) ε) := by
  funext i
  rw [flipShiftPerm_zpow_apply, Pi.neg_apply, flipShiftPerm_zpow_apply, flipShiftIter_def,
    flipShiftIter_def, Pi.neg_apply, mul_neg]

@[simp]
theorem flipShiftPerm_pow_neg {d : ℕ} (n : ℕ) (ε : SignVec d) :
    (flipShiftPerm d ^ n) (-ε) = -((flipShiftPerm d ^ n) ε) := by
  rw [← zpow_natCast, flipShiftPerm_zpow_neg]

/-- The $d$-th iterate of the flip shift on $E_d$ negates every sign vector:
$\sigma^d(\varepsilon) = -\varepsilon$. -/
@[simp]
theorem flipShiftPerm_pow_self (d : ℕ) (ε : SignVec d) :
    (flipShiftPerm d ^ d) ε = -ε := by
  funext i
  rw [flipShiftPerm_pow_apply, Pi.neg_apply,
    flipShiftIter_eq_of_add_eq (d : ℤ) ε i i 1 (by ring), zpow_one, neg_one_mul]

/-- The $2d$-th power of `flipShiftPerm d` is the identity permutation on $E_d$. -/
@[simp]
theorem flipShiftPerm_pow_two_mul_eq_one (d : ℕ) :
    flipShiftPerm d ^ (2 * d) = 1 := by
  refine Equiv.ext fun ε ↦ ?_
  rw [two_mul, pow_add, Equiv.Perm.mul_apply, flipShiftPerm_pow_self, flipShiftPerm_pow_self,
    neg_neg, Equiv.Perm.one_apply]

/-- Applying $\sigma^{2d}$ to any sign vector $\varepsilon \in E_d$ returns $\varepsilon$. -/
theorem flipShiftPerm_pow_two_mul (d : ℕ) (ε : SignVec d) :
    (flipShiftPerm d ^ (2 * d)) ε = ε := by
  simp

/-- For $d > 0$, the order of the flip-shift permutation $\sigma$ on $E_d$ is $2d$. -/
theorem orderOf_flipShiftPerm {d : ℕ} (hd : 0 < d) :
    orderOf (flipShiftPerm d) = 2 * d := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨flipShiftPerm_pow_two_mul_eq_one d, fun m hm_lt hm_pos hpow ↦ ?_⟩
  let ε₁ : SignVec d := fun _ ↦ 1
  by_cases hmd : m ≤ d
  · let idx : Fin d := ⟨d - m, by omega⟩
    have hidx := congrFun (congrFun (congrArg DFunLike.coe hpow) ε₁) idx
    rw [Equiv.Perm.one_apply, flipShiftPerm_pow_apply,
      flipShiftIter_eq_of_add_eq (m : ℤ) ε₁ idx ⟨0, hd⟩ 1 (by dsimp [idx]; omega)] at hidx
    exact absurd hidx (by decide)
  · let idx : Fin d := ⟨0, hd⟩
    have hidx := congrFun (congrFun (congrArg DFunLike.coe hpow) ε₁) idx
    rw [Equiv.Perm.one_apply, flipShiftPerm_pow_apply,
      flipShiftIter_eq_of_add_eq (m : ℤ) ε₁ idx ⟨m - d, by omega⟩ 1
        (by dsimp [idx]; omega)] at hidx
    exact absurd hidx (by decide)

/-- For $d > 0$, the cyclic subgroup $\langle \sigma \rangle \le \mathrm{Perm}(E_d)$ generated by
the flip-shift permutation has cardinality $2d$. -/
theorem card_zpowers_flipShiftPerm {d : ℕ} (hd : 0 < d) :
    Nat.card (Subgroup.zpowers (flipShiftPerm d)) = 2 * d := by
  rw [Nat.card_zpowers, orderOf_flipShiftPerm hd]

/-- For $d > 0$, `flipShiftGroup d` has cardinality $2d$. -/
theorem card_flipShiftGroup {d : ℕ} (hd : 0 < d) :
    Nat.card (flipShiftGroup d) = 2 * d := by
  rw [flipShiftGroup_def, card_zpowers_flipShiftPerm hd]

/-- Flip-shift covariance of signed half sums: for a primitive $2d$-th root of unity $\zeta$ over
a domain and any odd integer $k$,
$H_{d,k}^{(\zeta)}(\varepsilon) = \zeta^k H_{d,k}^{(\zeta)}(\sigma(\varepsilon))$. -/
theorem signedHalfSum_eq_mul_flipShift {R : Type*} [CommRing R] [IsDomain R] {d : ℕ} {ζ : Rˣ}
    (hζ : IsPrimitiveRoot (ζ : R) (2 * d)) {k : ℤ} (hk : Odd k) (ε : SignVec d) :
    signedHalfSum ζ k ε = ((ζ ^ k : Rˣ) : R) * signedHalfSum ζ k (flipShift ε) := by
  rcases d with _ | d'
  · simp [signedHalfSum_def]
  rw [signedHalfSum_def, signedHalfSum_def, Fin.sum_univ_succ, Fin.sum_univ_castSucc, mul_add,
    Finset.mul_sum]
  have h0 : signCast (R := R) (ε 0) * ((ζ ^ (((0 : Fin (d' + 1)) : ℕ) * k : ℤ) : Rˣ) : R) =
      ((ζ ^ k : Rˣ) : R) * (signCast (flipShift ε (Fin.last d')) *
        ((ζ ^ (((Fin.last d' : Fin (d' + 1)) : ℕ) * k : ℤ) : Rˣ) : R)) := by
    have hlast_flip : flipShift ε (Fin.last d') = -ε 0 := by
      rw [flipShift_def]
      split_ifs with hlt
      · simp only [Fin.val_last] at hlt; omega
      · rfl
    have hpow_dk : ζ ^ (((d' + 1 : ℕ) : ℤ) * k) = -1 :=
      units_primitiveRoot_two_mul_zpow_mul_odd (Nat.succ_pos d') hζ hk
    have hmul_pow : ζ ^ k * ζ ^ (((Fin.last d' : Fin (d' + 1)) : ℕ) * k : ℤ) = -1 := by
      rw [Fin.val_last, ← zpow_add]
      convert hpow_dk using 1
      push_cast
      ring
    rw [hlast_flip, signCast_neg, mul_left_comm ((ζ ^ k : Rˣ) : R), ← Units.val_mul, hmul_pow]
    simp
  have hsum : (∑ i : Fin d', signCast (R := R) (ε i.succ) *
        ((ζ ^ (((i.succ : Fin (d' + 1)) : ℕ) * k : ℤ) : Rˣ) : R)) =
      ∑ i : Fin d', ((ζ ^ k : Rˣ) : R) * (signCast (flipShift ε i.castSucc) *
        ((ζ ^ (((i.castSucc : Fin (d' + 1)) : ℕ) * k : ℤ) : Rˣ) : R)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcast_flip : flipShift ε i.castSucc = ε i.succ := by
      rw [flipShift_def]
      split_ifs with hlt
      · rfl
      · exfalso; simp only [Fin.val_castSucc] at hlt; have := i.isLt; omega
    have hmul_pow : ζ ^ k * ζ ^ (((i.castSucc : Fin (d' + 1)) : ℕ) * k : ℤ) =
        ζ ^ (((i.succ : Fin (d' + 1)) : ℕ) * k : ℤ) := by
      rw [Fin.val_castSucc, Fin.val_succ, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [hcast_flip, mul_left_comm ((ζ ^ k : Rˣ) : R), ← Units.val_mul, hmul_pow]
  rw [h0, hsum, add_comm]

/-- Over a domain, a signed half sum with respect to a primitive $2d$-th root of unity and odd $k$
vanishes at $\sigma(\varepsilon)$ if and only if it vanishes at $\varepsilon$. -/
theorem signedHalfSum_flipShift_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) (2 * d)) {k : ℤ} (hk : Odd k) (ε : SignVec d) :
    signedHalfSum ζ k (flipShift ε) = 0 ↔ signedHalfSum ζ k ε = 0 := by
  rw [signedHalfSum_eq_mul_flipShift hζ hk ε, Units.mul_right_eq_zero]

/-- Flip-shift invariance of $V_{d,k}^{(\zeta)}$: for a prime $p$, a primitive $2d$-th root of
unity $\zeta \in (\mathrm{ZMod}\ p)^\times$, and odd $k$, $\varepsilon \in V_{d,k}^{(\zeta)}$ iff
$\sigma(\varepsilon) \in V_{d,k}^{(\zeta)}$. -/
theorem mem_signedHalfSumZeroSet_flipShift_iff {p d : ℕ} [Fact p.Prime] {ζ : (ZMod p)ˣ}
    (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * d)) {k : ℤ} (hk : Odd k) (ε : SignVec d) :
    ε ∈ signedHalfSumZeroSet d ζ k ↔ flipShift ε ∈ signedHalfSumZeroSet d ζ k := by
  rw [mem_signedHalfSumZeroSet, mem_signedHalfSumZeroSet,
    signedHalfSum_flipShift_eq_zero_iff hζ hk ε]

/-- Invariance of $V_{d,k}^{(\zeta)}$ under all integer iterates $\sigma^n$ ($n \in \mathbb{Z}$)
when $k$ is odd. -/
theorem mem_signedHalfSumZeroSet_zpow_flipShiftPerm_iff {p d : ℕ} [Fact p.Prime] {ζ : (ZMod p)ˣ}
    (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * d)) {k : ℤ} (hk : Odd k) (n : ℤ) (ε : SignVec d) :
    ε ∈ signedHalfSumZeroSet d ζ k ↔ (flipShiftPerm d ^ n) ε ∈ signedHalfSumZeroSet d ζ k := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [ih, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, flipShiftPerm_apply,
      ← mem_signedHalfSumZeroSet_flipShift_iff hζ hk]
  | pred m ih =>
    rw [ih, mem_signedHalfSumZeroSet_flipShift_iff hζ hk ((flipShiftPerm d ^ (-(m : ℤ) - 1)) ε),
      ← flipShiftPerm_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]

/-- Flip-shift invariance of the joint vanishing set $V_{d,K}^{(\zeta)}$ for any set $K$ of odd
integers. -/
theorem mem_signedHalfSumJointZeroSet_flipShift_iff {p d : ℕ} [Fact p.Prime] {ζ : (ZMod p)ˣ}
    (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * d)) {K : Set ℤ} (hK : ∀ k ∈ K, Odd k)
    (ε : SignVec d) :
    ε ∈ signedHalfSumJointZeroSet d ζ K ↔ flipShift ε ∈ signedHalfSumJointZeroSet d ζ K := by
  simp only [mem_signedHalfSumJointZeroSet]
  exact forall₂_congr fun k hk ↦ (signedHalfSum_flipShift_eq_zero_iff hζ (hK k hk) ε).symm

/-- Invariance of the joint vanishing set $V_{d,K}^{(\zeta)}$ under all integer iterates
$\sigma^n$ ($n \in \mathbb{Z}$) for any set $K$ of odd integers. -/
theorem mem_signedHalfSumJointZeroSet_zpow_flipShiftPerm_iff {p d : ℕ} [Fact p.Prime]
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * d)) {K : Set ℤ} (hK : ∀ k ∈ K, Odd k)
    (n : ℤ) (ε : SignVec d) :
    ε ∈ signedHalfSumJointZeroSet d ζ K ↔
      (flipShiftPerm d ^ n) ε ∈ signedHalfSumJointZeroSet d ζ K := by
  simp only [mem_signedHalfSumJointZeroSet]
  refine forall₂_congr fun k hk ↦ ?_
  simpa only [mem_signedHalfSumZeroSet] using
    mem_signedHalfSumZeroSet_zpow_flipShiftPerm_iff hζ (hK k hk) n ε

/-! ### Alternating order and alternating-periodic sign vectors -/

private lemma perm_zpow_apply_eq_self {α : Type*} (g : Equiv.Perm α) {x : α} (hx : g x = x)
    (q : ℤ) : (g ^ q) x = x := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
  | pred k ih =>
    apply g.injective
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel, ih, hx]

private lemma perm_zpow_eq_pow_emod {α : Type*} (g : Equiv.Perm α) {x : α} {n : ℕ} (hn : 0 < n)
    (hfix : (g ^ n) x = x) (t : ℤ) : (g ^ t) x = (g ^ (t % n).toNat) x := by
  have hn_z : (0 : ℤ) < n := Nat.cast_pos.mpr hn
  let r : ℕ := (t % n).toNat
  have hr_cast : (r : ℤ) = t % n := Int.toNat_of_nonneg (Int.emod_nonneg t hn_z.ne')
  have ht_eq : t = (r : ℤ) + (n : ℤ) * (t / n) := by
    rw [hr_cast]
    exact (Int.emod_add_mul_ediv t n).symm
  have hfix_mul : (g ^ ((n : ℤ) * (t / n))) x = x := by
    rw [zpow_mul]
    exact perm_zpow_apply_eq_self (g ^ (n : ℤ)) (by simpa using hfix) (t / n)
  conv_lhs => rw [ht_eq, zpow_add, Equiv.Perm.mul_apply, hfix_mul, zpow_natCast]

/-- Every sign vector lies in its own flip-shift orbit. -/
theorem self_mem_flipShiftOrbit {d : ℕ} (ε : SignVec d) :
    ε ∈ flipShiftOrbit ε :=
  mem_flipShiftOrbit.mpr ⟨0, by simp⟩

/-- Every sign vector's negation lies in its flip-shift orbit. -/
theorem neg_mem_flipShiftOrbit {d : ℕ} (ε : SignVec d) :
    -ε ∈ flipShiftOrbit ε :=
  mem_flipShiftOrbit.mpr ⟨d, by simp⟩

@[simp]
theorem flipShiftOrbit_zpow {d : ℕ} (n : ℤ) (ε : SignVec d) :
    flipShiftOrbit ((flipShiftPerm d ^ n) ε) = flipShiftOrbit ε := by
  ext δ
  simp only [mem_flipShiftOrbit]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + n, by rw [zpow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m - n, by rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]⟩

@[simp]
theorem flipShiftOrbit_flipShift {d : ℕ} (ε : SignVec d) :
    flipShiftOrbit (flipShift ε) = flipShiftOrbit ε := by
  simpa using flipShiftOrbit_zpow 1 ε

/-- The flip-shift orbit order $o(\varepsilon)$ is the least positive integer $n$ satisfying
$\sigma^n(\varepsilon) = \varepsilon$. -/
theorem isLeast_flipShiftOrder {d : ℕ} (ε : SignVec d) :
    IsLeast {n : ℕ | 0 < n ∧ (flipShiftPerm d ^ n) ε = ε} (flipShiftOrder ε) := by
  classical
  have hne : ({n : ℕ | 0 < n ∧ (flipShiftPerm d ^ n) ε = ε}).Nonempty := by
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩
    · exact ⟨2 * d, by omega, flipShiftPerm_pow_two_mul d ε⟩
  let n₀ : ℕ := Nat.find hne
  obtain ⟨hn₀_pos, hn₀_fix⟩ : 0 < n₀ ∧ (flipShiftPerm d ^ n₀) ε = ε := Nat.find_spec hne
  have hn₀_min : ∀ m : ℕ, 0 < m → (flipShiftPerm d ^ m) ε = ε → n₀ ≤ m :=
    fun m hm hfix ↦ Nat.find_min' hne ⟨hm, hfix⟩
  have hn₀_z : (0 : ℤ) < n₀ := Nat.cast_pos.mpr hn₀_pos
  have horb_eq : flipShiftOrbit ε =
      (Finset.range n₀).image (fun i : ℕ ↦ (flipShiftPerm d ^ i) ε) := by
    ext δ
    simp only [mem_flipShiftOrbit, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t % n₀).toNat, ?_, (perm_zpow_eq_pow_emod _ hn₀_pos hn₀_fix t).symm⟩
      have hlt : t % n₀ < n₀ := Int.emod_lt_of_pos t hn₀_z
      have hnn : 0 ≤ t % n₀ := Int.emod_nonneg t hn₀_z.ne'
      omega
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, by simp⟩
  have hlt_false : ∀ {a b : ℕ}, a < b → b < n₀ →
      (flipShiftPerm d ^ a) ε = (flipShiftPerm d ^ b) ε → False := fun {a b} hab hb heq ↦ by
    have hdiff : (flipShiftPerm d ^ (b - a)) ε = ε := by
      apply (flipShiftPerm d ^ a).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le, heq]
    have hle := hn₀_min (b - a) (by omega) hdiff
    omega
  have hinj : Set.InjOn (fun i : ℕ ↦ (flipShiftPerm d ^ i) ε) (Finset.range n₀) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hlt_false hlt hj hij)
    · rfl
    · exact False.elim (hlt_false hgt hi hij.symm)
  have hord_eq : flipShiftOrder ε = n₀ := by
    rw [flipShiftOrder_def, horb_eq, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hord_eq]
  exact ⟨⟨hn₀_pos, hn₀_fix⟩, fun m hm ↦ hn₀_min m hm.1 hm.2⟩

/-- Every sign vector has positive flip-shift order. -/
theorem flipShiftOrder_pos {d : ℕ} (ε : SignVec d) :
    0 < flipShiftOrder ε :=
  (isLeast_flipShiftOrder ε).1.1

@[simp]
theorem flipShiftPerm_pow_flipShiftOrder {d : ℕ} (ε : SignVec d) :
    (flipShiftPerm d ^ flipShiftOrder ε) ε = ε :=
  (isLeast_flipShiftOrder ε).1.2

/-- An integer iterate $\sigma^n$ fixes $\varepsilon$ iff $o(\varepsilon) \mid n$. -/
theorem flipShiftPerm_zpow_eq_self_iff {d : ℕ} {n : ℤ} (ε : SignVec d) :
    (flipShiftPerm d ^ n) ε = ε ↔ (flipShiftOrder ε : ℤ) ∣ n := by
  have hpos : 0 < flipShiftOrder ε := flipShiftOrder_pos ε
  have hpos_z : (0 : ℤ) < flipShiftOrder ε := Nat.cast_pos.mpr hpos
  constructor
  · intro hfix
    let r : ℕ := (n % flipShiftOrder ε).toNat
    have hr_nn : 0 ≤ n % flipShiftOrder ε := Int.emod_nonneg n hpos_z.ne'
    have hr_lt_z : n % flipShiftOrder ε < flipShiftOrder ε := Int.emod_lt_of_pos n hpos_z
    have hfix_r : (flipShiftPerm d ^ r) ε = ε := by
      rw [← perm_zpow_eq_pow_emod _ hpos (flipShiftPerm_pow_flipShiftOrder ε) n]
      exact hfix
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hle := (isLeast_flipShiftOrder ε).2 ⟨Nat.pos_of_ne_zero hr_ne, hfix_r⟩
      omega
    exact Int.dvd_of_emod_eq_zero (by omega)
  · rintro ⟨q, rfl⟩
    rw [zpow_mul]
    exact perm_zpow_apply_eq_self (flipShiftPerm d ^ (flipShiftOrder ε : ℤ)) (by simp) q

/-- A natural-number iterate $\sigma^m$ fixes $\varepsilon$ iff $o(\varepsilon) \mid m$. -/
theorem flipShiftPerm_pow_eq_self_iff {d m : ℕ} (ε : SignVec d) :
    (flipShiftPerm d ^ m) ε = ε ↔ flipShiftOrder ε ∣ m := by
  rw [← zpow_natCast, flipShiftPerm_zpow_eq_self_iff, Int.ofNat_dvd]

/-- The flip-shift order $o(\varepsilon)$ divides $2d$. -/
theorem flipShiftOrder_dvd {d : ℕ} (ε : SignVec d) :
    flipShiftOrder ε ∣ 2 * d :=
  (flipShiftPerm_pow_eq_self_iff ε).mp (flipShiftPerm_pow_two_mul d ε)

@[simp]
theorem flipShiftOrder_zpow {d : ℕ} (n : ℤ) (ε : SignVec d) :
    flipShiftOrder ((flipShiftPerm d ^ n) ε) = flipShiftOrder ε := by
  rw [flipShiftOrder_def, flipShiftOrder_def, flipShiftOrbit_zpow]

@[simp]
theorem flipShiftOrder_flipShift {d : ℕ} (ε : SignVec d) :
    flipShiftOrder (flipShift ε) = flipShiftOrder ε := by
  rw [flipShiftOrder_def, flipShiftOrder_def, flipShiftOrbit_flipShift]

@[simp]
theorem alternatingOrder_zpow {d : ℕ} (n : ℤ) (ε : SignVec d) :
    alternatingOrder ((flipShiftPerm d ^ n) ε) = alternatingOrder ε := by
  rw [alternatingOrder_def, alternatingOrder_def, flipShiftOrder_zpow]

@[simp]
theorem alternatingOrder_flipShift {d : ℕ} (ε : SignVec d) :
    alternatingOrder (flipShift ε) = alternatingOrder ε := by
  rw [alternatingOrder_def, alternatingOrder_def, flipShiftOrder_flipShift]

private lemma even_and_odd_quot_of_flipShiftOrder {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    2 ∣ flipShiftOrder ε ∧ ∃ k : ℕ, Odd k ∧ d = alternatingOrder ε * k := by
  have hnot_dvd : ¬ (flipShiftOrder ε ∣ d) := by
    rw [← flipShiftPerm_pow_eq_self_iff, flipShiftPerm_pow_self]
    intro hneg
    exact units_int_neg_ne_self (ε ⟨0, hd⟩) (congrFun hneg ⟨0, hd⟩)
  obtain ⟨k, hk⟩ := flipShiftOrder_dvd ε
  have hk_odd : Odd k := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨q, rfl⟩
    have h2 : 2 * d = 2 * (flipShiftOrder ε * q) := by rw [hk]; ring
    exact hnot_dvd ⟨q, by omega⟩
  have h2_dvd : 2 ∣ flipShiftOrder ε :=
    hk_odd.coprime_two_left.dvd_of_dvd_mul_left ⟨d, by rw [mul_comm, ← hk]⟩
  refine ⟨h2_dvd, k, hk_odd, ?_⟩
  rw [alternatingOrder_def]
  obtain ⟨a, ha⟩ := h2_dvd
  have h2 : 2 * d = 2 * (a * k) := by rw [hk, ha]; ring
  have ha_eq : flipShiftOrder ε / 2 = a := by omega
  rw [ha_eq]
  omega

/-- For $d > 0$, the flip-shift orbit order $o(\varepsilon)$ of every $\varepsilon \in E_d$ is
even. -/
theorem even_flipShiftOrder {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    2 ∣ flipShiftOrder ε :=
  (even_and_odd_quot_of_flipShiftOrder hd ε).1

/-- For $d > 0$, $o(\varepsilon) = 2 a(\varepsilon)$. -/
theorem flipShiftOrder_eq_two_mul_alternatingOrder {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    flipShiftOrder ε = 2 * alternatingOrder ε := by
  rw [alternatingOrder_def]
  exact (Nat.mul_div_cancel' (even_flipShiftOrder hd ε)).symm

/-- For $d > 0$, every sign vector $\varepsilon \in E_d$ has positive alternating order
$a(\varepsilon) > 0$. -/
theorem alternatingOrder_pos {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    0 < alternatingOrder ε := by
  have hpos := flipShiftOrder_pos ε
  have heq := flipShiftOrder_eq_two_mul_alternatingOrder hd ε
  omega

/-- For $d > 0$, the alternating order $a(\varepsilon)$ divides $d$. -/
theorem alternatingOrder_dvd {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    alternatingOrder ε ∣ d := by
  obtain ⟨k, _, hdk⟩ := (even_and_odd_quot_of_flipShiftOrder hd ε).2
  exact ⟨k, hdk⟩

/-- For $d > 0$, the quotient $d / a(\varepsilon)$ is odd. -/
theorem odd_div_alternatingOrder {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    Odd (d / alternatingOrder ε) := by
  obtain ⟨k, hk_odd, hdk⟩ := (even_and_odd_quot_of_flipShiftOrder hd ε).2
  rw [Nat.div_eq_of_eq_mul_right (alternatingOrder_pos hd ε) hdk]
  exact hk_odd

/-- Applying $\sigma^{a(\varepsilon)}$ to $\varepsilon \in E_d$ ($d > 0$) negates
$\varepsilon$. -/
theorem flipShiftPerm_pow_alternatingOrder {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    (flipShiftPerm d ^ alternatingOrder ε) ε = -ε := by
  obtain ⟨k, ⟨q, rfl⟩, hdk⟩ := (even_and_odd_quot_of_flipShiftOrder hd ε).2
  have hd_split : d = alternatingOrder ε + flipShiftOrder ε * q := by
    rw [flipShiftOrder_eq_two_mul_alternatingOrder hd ε]
    calc d = alternatingOrder ε * (2 * q + 1) := hdk
      _ = alternatingOrder ε + 2 * alternatingOrder ε * q := by ring
  have hfix : (flipShiftPerm d ^ (flipShiftOrder ε * q)) ε = ε :=
    (flipShiftPerm_pow_eq_self_iff ε).mpr (dvd_mul_right _ _)
  calc (flipShiftPerm d ^ alternatingOrder ε) ε
      = (flipShiftPerm d ^ alternatingOrder ε)
          ((flipShiftPerm d ^ (flipShiftOrder ε * q)) ε) := by rw [hfix]
    _ = (flipShiftPerm d ^ d) ε := by rw [← Equiv.Perm.mul_apply, ← pow_add, ← hd_split]
    _ = -ε := flipShiftPerm_pow_self d ε

/-- For $d > 0$, the alternating order $a(\varepsilon)$ is the least positive integer $m$
satisfying $\sigma^m(\varepsilon) = -\varepsilon$. -/
theorem isLeast_alternatingOrder {d : ℕ} (hd : 0 < d) (ε : SignVec d) :
    IsLeast {m : ℕ | 0 < m ∧ (flipShiftPerm d ^ m) ε = -ε} (alternatingOrder ε) := by
  refine ⟨⟨alternatingOrder_pos hd ε, flipShiftPerm_pow_alternatingOrder hd ε⟩,
    fun m ⟨hm_pos, hm_neg⟩ ↦ ?_⟩
  have h2m : (flipShiftPerm d ^ (2 * m)) ε = ε := by
    rw [two_mul, pow_add, Equiv.Perm.mul_apply, hm_neg, flipShiftPerm_pow_neg, hm_neg, neg_neg]
  have hle : flipShiftOrder ε ≤ 2 * m := (isLeast_flipShiftOrder ε).2 ⟨by omega, h2m⟩
  have heq := flipShiftOrder_eq_two_mul_alternatingOrder hd ε
  omega

private lemma dvd_card_of_flipShiftOrbit_subset {r m : ℕ} (S : Finset (SignVec r))
    (hclosed : ∀ ε ∈ S, flipShiftOrbit ε ⊆ S) (hord : ∀ ε ∈ S, flipShiftOrder ε = m) :
    m ∣ #S := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [← hn]
    by_cases hS : S.Nonempty
    · obtain ⟨ε, hε⟩ := hS
      have hsub : flipShiftOrbit ε ⊆ S := hclosed ε hε
      have hcard_orb : #(flipShiftOrbit ε) = m := by rw [← flipShiftOrder_def, hord ε hε]
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      have hpos : 0 < #(flipShiftOrbit ε) := Finset.card_pos.mpr ⟨ε, self_mem_flipShiftOrbit ε⟩
      have hlt : #(S \ flipShiftOrbit ε) < n := by omega
      have hclosed' : ∀ δ ∈ S \ flipShiftOrbit ε, flipShiftOrbit δ ⊆ S \ flipShiftOrbit ε := by
        intro δ hδ γ hγ
        rw [Finset.mem_sdiff] at hδ ⊢
        refine ⟨hclosed δ hδ.1 hγ, fun hγ_orb ↦ hδ.2 ?_⟩
        obtain ⟨a, ha⟩ := mem_flipShiftOrbit.mp hγ
        obtain ⟨b, hb⟩ := mem_flipShiftOrbit.mp hγ_orb
        have horb_eq : flipShiftOrbit δ = flipShiftOrbit ε := by
          rw [← flipShiftOrbit_zpow a δ, ha, ← hb, flipShiftOrbit_zpow]
        rw [← horb_eq]
        exact self_mem_flipShiftOrbit δ
      have hdvd' : m ∣ #(S \ flipShiftOrbit ε) :=
        ih _ hlt (S \ flipShiftOrbit ε) hclosed' (fun δ hδ ↦ hord δ (Finset.sdiff_subset hδ)) rfl
      rw [← hsum, hcard_orb]
      exact dvd_add hdvd' dvd_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact dvd_zero m

/-- For a prime $p$, a primitive $2r$-th root of unity $\zeta \in (\mathrm{ZMod}\ p)^\times$, any
set $K$ of odd integers, and any $m \in \mathbb{N}$, $m$ divides
$|\{\varepsilon \in V_{r,K}^{(\zeta)} : o(\varepsilon) = m\}|$. -/
theorem dvd_card_signedHalfSumJointZeroSet_filter_flipShiftOrder {p r : ℕ} [Fact p.Prime]
    {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * r)) {K : Set ℤ}
    (hK : ∀ k ∈ K, Odd k) (m : ℕ) :
    m ∣ #((signedHalfSumJointZeroSet r ζ K).filter fun ε ↦ flipShiftOrder ε = m) := by
  refine dvd_card_of_flipShiftOrbit_subset _ (fun ε hε δ hδ ↦ ?_) (fun ε hε ↦ ?_)
  · rw [Finset.mem_filter] at hε ⊢
    obtain ⟨n, rfl⟩ := mem_flipShiftOrbit.mp hδ
    exact ⟨(mem_signedHalfSumJointZeroSet_zpow_flipShiftPerm_iff hζ hK n ε).mp hε.1,
      (flipShiftOrder_zpow n ε).trans hε.2⟩
  · exact (Finset.mem_filter.mp hε).2

/-- For a prime $p$, $r > 0$, a primitive $2r$-th root of unity
$\zeta \in (\mathrm{ZMod}\ p)^\times$, any set $K$ of odd integers, and any $m \in \mathbb{N}$,
$2m$ divides $|\{\varepsilon \in V_{r,K}^{(\zeta)} : a(\varepsilon) = m\}|$. -/
theorem two_mul_dvd_card_signedHalfSumJointZeroSet_filter_alternatingOrder {p r : ℕ}
    [Fact p.Prime] (hr : 0 < r) {ζ : (ZMod p)ˣ} (hζ : IsPrimitiveRoot (ζ : ZMod p) (2 * r))
    {K : Set ℤ} (hK : ∀ k ∈ K, Odd k) (m : ℕ) :
    2 * m ∣ #((signedHalfSumJointZeroSet r ζ K).filter fun ε ↦ alternatingOrder ε = m) := by
  have hfilter : ((signedHalfSumJointZeroSet r ζ K).filter fun ε ↦ alternatingOrder ε = m) =
      (signedHalfSumJointZeroSet r ζ K).filter fun ε ↦ flipShiftOrder ε = 2 * m := by
    refine Finset.filter_congr fun ε _ ↦ ?_
    rw [flipShiftOrder_eq_two_mul_alternatingOrder hr ε]
    omega
  rw [hfilter]
  exact dvd_card_signedHalfSumJointZeroSet_filter_flipShiftOrder hζ hK (2 * m)

/-- Every sign vector $\varepsilon \in E_r$ ($r > 0$) is alternating periodic of order
$a(\varepsilon)$. -/
theorem alternatingOrder_isAlternatingPeriodic {r : ℕ} (hr : 0 < r) (ε : SignVec r) :
    IsAlternatingPeriodic (alternatingOrder ε) ε := by
  let d : ℕ := alternatingOrder ε
  have hd_pos : 0 < d := alternatingOrder_pos hr ε
  rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def]
  refine ⟨alternatingOrder_dvd hr ε, hd_pos, fun x y hxy ↦ ?_⟩
  suffices ∀ (n : ℕ) (hny : d * n + (y : ℕ) < r),
      ε ⟨d * n + (y : ℕ), hny⟩ =
        (-1 : ℤˣ) ^ n * ε ⟨(y : ℕ), lt_of_le_of_lt (Nat.le_add_left _ _) hny⟩ from
    this x hxy
  intro n
  induction n with
  | zero => intro h0y; simp
  | succ n ih =>
    intro hny1
    have hmul : d * (n + 1) = d * n + d := Nat.mul_succ d n
    have hny : d * n + (y : ℕ) < r := by omega
    let idx : Fin r := ⟨d * n + (y : ℕ), hny⟩
    let idx1 : Fin r := ⟨d * (n + 1) + (y : ℕ), hny1⟩
    have hstep : (flipShiftPerm r ^ d) ε idx = ε idx1 := by
      rw [flipShiftPerm_pow_apply,
        flipShiftIter_eq_of_add_eq (d : ℤ) ε idx idx1 0 (by dsimp [idx, idx1]; ring),
        zpow_zero, one_mul]
    have hneg : (flipShiftPerm r ^ d) ε idx = -ε idx :=
      congrFun (flipShiftPerm_pow_alternatingOrder hr ε) idx
    change ε idx1 = _
    rw [← hstep, hneg, ih hny, pow_succ', neg_one_mul, neg_mul]

/-- If $\varepsilon \in E_r$ is alternating periodic of order $m$ and $r / m$ is odd, then
$\sigma^m(\varepsilon) = -\varepsilon$. -/
theorem flipShiftPerm_pow_eq_neg_of_isAlternatingPeriodic {r m : ℕ} (hm_odd : Odd (r / m))
    {ε : SignVec r} (hper : IsAlternatingPeriodic m ε) :
    (flipShiftPerm r ^ m) ε = -ε := by
  rw [isAlternatingPeriodic_def, isPeriodicUpToSign_def] at hper
  obtain ⟨hm_dvd, hm_pos, hblock⟩ := hper
  funext i
  have hr_pos : 0 < r := i.pos
  have hrm : m * (r / m) = r := Nat.mul_div_cancel' hm_dvd
  let x : ℕ := (i : ℕ) / m
  let y : ℕ := (i : ℕ) % m
  have hy_lt : y < m := Nat.mod_lt _ hm_pos
  have hy_r : y < r := lt_of_lt_of_le hy_lt (Nat.le_of_dvd hr_pos hm_dvd)
  have hx_lt : x < r / m :=
    (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [mul_comm, hrm]; exact i.isLt)
  have hxy_eq : m * x + y = (i : ℕ) := Nat.div_add_mod (i : ℕ) m
  have hxy_lt : m * x + y < r := by rw [hxy_eq]; exact i.isLt
  have hi_val : ε i = (-1 : ℤˣ) ^ x * ε ⟨y, hy_r⟩ := by
    have h1 := hblock ⟨x, hx_lt⟩ ⟨y, hy_lt⟩ hxy_lt
    have hfin : (⟨m * x + y, hxy_lt⟩ : Fin r) = i := Fin.ext hxy_eq
    simpa [hfin] using h1
  rw [Pi.neg_apply, flipShiftPerm_pow_apply]
  by_cases hx1 : x + 1 < r / m
  · have hx1y_lt : m * (x + 1) + y < r := by
      calc m * (x + 1) + y < m * (x + 1) + m := by omega
        _ = m * (x + 2) := by ring
        _ ≤ m * (r / m) := Nat.mul_le_mul_left m (by omega)
        _ = r := hrm
    rw [flipShiftIter_eq_of_add_eq (m : ℤ) ε i ⟨m * (x + 1) + y, hx1y_lt⟩ 0
      (by dsimp; rw [← hxy_eq]; push_cast; ring), zpow_zero, one_mul]
    have h2 := hblock ⟨x + 1, hx1⟩ ⟨y, hy_lt⟩ hx1y_lt
    dsimp at h2
    rw [h2, hi_val, pow_succ', neg_one_mul, neg_mul]
  · have hx1_eq : x + 1 = r / m := by omega
    have hadd_eq : ((i : ℕ) : ℤ) + m = 1 * (r : ℤ) + y := by
      have hnat : (i : ℕ) + m = 1 * r + y := by
        calc (i : ℕ) + m = m * (x + 1) + y := by rw [← hxy_eq]; ring
          _ = 1 * r + y := by rw [hx1_eq, hrm, one_mul]
      exact_mod_cast hnat
    rw [flipShiftIter_eq_of_add_eq (m : ℤ) ε i ⟨y, hy_r⟩ 1 hadd_eq, zpow_one, neg_one_mul,
      hi_val]
    obtain ⟨t, ht⟩ := hm_odd
    have hx_even : x = 2 * t := by omega
    have hpow1 : (-1 : ℤˣ) ^ x = 1 := by
      rw [hx_even, pow_mul]
      have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
      rw [hsq, one_pow]
    rw [hpow1, one_mul]

/-- If $\varepsilon \in E_r$ ($r > 0$) is alternating periodic of order $m$ and $r / m$ is odd,
then $a(\varepsilon) \le m$. -/
theorem alternatingOrder_le_of_isAlternatingPeriodic {r m : ℕ} (hr : 0 < r)
    (hm_odd : Odd (r / m)) {ε : SignVec r} (hper : IsAlternatingPeriodic m ε) :
    alternatingOrder ε ≤ m := by
  have hm_pos : 0 < m :=
    ((isPeriodicUpToSign_def m _ ε).mp ((isAlternatingPeriodic_def m ε).mp hper)).2.1
  exact (isLeast_alternatingOrder hr ε).2
    ⟨hm_pos, flipShiftPerm_pow_eq_neg_of_isAlternatingPeriodic hm_odd hper⟩

/-- For $r > 0$ and $\varepsilon \in E_r$, the alternating order $a(\varepsilon)$ is the least
positive divisor $d \mid r$ with $r / d$ odd such that $\varepsilon$ is alternating periodic of
order $d$. -/
theorem isLeast_alternatingOrder_isAlternatingPeriodic {r : ℕ} (hr : 0 < r) (ε : SignVec r) :
    IsLeast {d : ℕ | 0 < d ∧ d ∣ r ∧ Odd (r / d) ∧ IsAlternatingPeriodic d ε}
      (alternatingOrder ε) :=
  ⟨⟨alternatingOrder_pos hr ε, alternatingOrder_dvd hr ε, odd_div_alternatingOrder hr ε,
      alternatingOrder_isAlternatingPeriodic hr ε⟩,
    fun _ ⟨_, _, hd_odd, hd_per⟩ ↦
      alternatingOrder_le_of_isAlternatingPeriodic hr hd_odd hd_per⟩

end Papers.arxiv_2511_22881
