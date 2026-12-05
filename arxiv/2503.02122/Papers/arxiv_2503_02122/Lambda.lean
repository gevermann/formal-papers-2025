module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Perrine Jouteur, "Symmetries of the q-deformed real projective line", arXiv:2503.02122 (v2),
https://arxiv.org/abs/2503.02122. Original paper copyright (c) 2026 Perrine Jouteur, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2503_02122/README.md. -/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# The Ground Ring $\Lambda = \mathbb{Z}[q, q^{-1}]_t$, Units, and $q = 1$ Specialization

Develops the ring $\Lambda = \mathbb{Z}[q, q^{-1}]_t$ (where $t = q^2 - q + 1$), the embedding
into $\mathbb{Q}(q)$, the $q$-deformed integers $[n]_q$ over arbitrary rings with invertible $q$,
and the unit group and $q = 1$ specialization properties:

1. **The base polynomial $t = q^2 - q + 1$ and $\Lambda = \mathbb{Z}[q, q^{-1}]_t$**: `tPoly`,
   `tLaurent`, `LambdaRing`, `qElem`, `qUnit`, `tElem`, `tUnit`, `toRatFunc`,
   `toRatFunc_injective`, `laurentToLambda`, `laurentToLambda_injective`.
2. **Irreducibility of $t$ and units**: `tPoly_irreducible_int`, `tLaurent_irreducible`,
   `tLaurent_prime`, `isUnit_laurent_iff`, `isUnit_lambda_iff` proving every unit of $\Lambda$ has
   the form $\pm q^m t^n$ ($m, n \in \mathbb{Z}$).
3. **Specialization at $q = 1$**: `evalOneLaurent`, `evalOneLambda`, `evalOneRatFunc`,
   `evalOneP1`, `evalOneLambda_q`, `evalOneLambda_t`, and `evalOneLambda_unit`.

## Main declarations

* `tPoly`, `tLaurent`, `LambdaRing`, `qElem`, `qUnit`, `tElem`, `tUnit`.
* `laurentToLambda`, `laurentToLambda_injective`, `toRatFunc`, `toRatFunc_injective`,
  `evalOneLaurent`, `evalOneLambda`, `evalOneRatFunc`, `evalOneP1`.
* `tPoly_irreducible_int`, `tLaurent_irreducible`, `tLaurent_prime`, `isUnit_laurent_iff`,
  `isUnit_lambda_iff`.

## Source correspondence

* Section 1.2 / 2.1 (`Lambda`, lines 327–335, 491–496) and Appendix B (`f(1)`, lines 1774–1790)
  of `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial Polynomial

/-! ### 1. The Cyclotomic Factor $t = q^2 - q + 1$ and the Localization $\Lambda$ -/

/-- The sixth cyclotomic polynomial $t(q) = q^2 - q + 1 \in \mathbb{Z}[X]$. -/
noncomputable def tPoly : ℤ[X] := X ^ 2 - X + 1

theorem tPoly_def : tPoly = X ^ 2 - X + 1 := by rfl

@[simp, grind =]
theorem tPoly_eval (x : ℤ) : tPoly.eval x = x ^ 2 - x + 1 := by simp [tPoly]

@[grind =]
theorem tPoly_eval_one : tPoly.eval 1 = 1 := by simp [tPoly]

@[simp]
theorem tPoly_ne_zero : tPoly ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] ↦ p.eval 1) h
  simp at this

theorem tPoly_natDegree : tPoly.natDegree = 2 := by
  rw [tPoly]
  compute_degree!

theorem tPoly_monic : tPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, tPoly_natDegree]
  simp only [tPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_one]
  norm_num

/-- `tPoly = X ^ 2 - X + 1` is irreducible over `ℤ`. -/
theorem tPoly_irreducible_int : Irreducible tPoly := by
  have h1 : tPoly ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [tPoly_natDegree, Polynomial.natDegree_one] at this
    omega
  rw [tPoly_monic.irreducible_iff_lt_natDegree_lt h1]
  intro q hqm hq_deg
  have hdeg : q.natDegree = 1 := by
    have : tPoly.natDegree / 2 = 1 := by rw [tPoly_natDegree]
    rw [this] at hq_deg
    exact Nat.le_antisymm (Finset.mem_Ioc.mp hq_deg).2 (Finset.mem_Ioc.mp hq_deg).1
  rintro ⟨r, hr⟩
  rw [hqm.eq_X_add_C hdeg] at hr
  have hroot : tPoly.eval (-(q.coeff 0)) = 0 := by
    rw [hr, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      neg_add_cancel, zero_mul]
  rw [tPoly_eval] at hroot
  nlinarith [sq_nonneg (2 * (-(q.coeff 0)) - 1)]

/-- `tPoly` is prime in `ℤ[X]`. -/
theorem tPoly_prime_int : Prime tPoly :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp tPoly_irreducible_int

/-- `tLaurent = q^2 - q + 1` in the Laurent polynomial ring `ℤ[q, q⁻¹]`. -/
noncomputable def tLaurent : ℤ[T;T⁻¹] := T 2 - T 1 + 1

theorem tLaurent_def : tLaurent = (T 2 : ℤ[T;T⁻¹]) - T 1 + 1 := by rfl

@[simp]
theorem toLaurent_tPoly : Polynomial.toLaurent tPoly = tLaurent := by
  simp [tPoly, tLaurent, map_add, map_sub, map_pow, map_one]

theorem tLaurent_ne_zero : tLaurent ≠ 0 := by
  rw [← toLaurent_tPoly]
  intro h
  exact tPoly_ne_zero (Polynomial.toLaurent_injective h)

private lemma not_isUnit_tLaurent : ¬IsUnit tLaurent := by
  intro hu
  obtain ⟨r, hr, n, hrn⟩ := LaurentPolynomial.isUnit_iff.mp hu
  let ev : ℤ[T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) (by norm_num))
  have hq2 : ev tLaurent = 3 := by
    simp only [ev, tLaurent, map_add, map_sub, map_one, LaurentPolynomial.eval₂_T]
    norm_num
  have hunit2 : ev (LaurentPolynomial.C r * T n) = (r : ℚ) * (2 : ℚ) ^ n := by
    simp [ev]
  rw [hrn, hq2] at hunit2
  rcases Int.isUnit_iff.mp hr with rfl | rfl
  · have h3 : (3 : ℚ) = (2 : ℚ) ^ n := by simpa using hunit2
    rcases le_or_gt 0 n with hn | hn
    · lift n to ℕ using hn
      norm_cast at h3
      have hmod : (3 : ℕ) % 2 = (2 ^ n : ℕ) % 2 := congrArg (· % 2) h3
      rcases n with _ | n
      · norm_num at h3
      · simp [pow_succ] at hmod
    · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hn.le
      rw [hm, zpow_neg, zpow_natCast] at h3
      have hpos : (0 : ℚ) < (2 : ℚ) ^ m := pow_pos (by norm_num) m
      have hmul : (3 : ℚ) * (2 : ℚ) ^ m = 1 := by rw [h3, inv_mul_cancel₀ hpos.ne']
      norm_cast at hmul
      omega
  · have h3 : (3 : ℚ) = -(2 : ℚ) ^ n := by simpa using hunit2
    have hp : (0 : ℚ) < (2 : ℚ) ^ n := zpow_pos (by norm_num) n
    linarith

private lemma prime_X_pow_split {k : ℕ} {u v : ℤ[X]} (huv : u * v = X ^ k * tPoly) :
    ∃ ka kb, ka + kb = k ∧ X ^ ka ∣ u ∧ X ^ kb ∣ v := by
  induction k generalizing u v with
  | zero => exact ⟨0, 0, rfl, by simp, by simp⟩
  | succ k ih =>
    have hdvd : (X : ℤ[X]) ∣ u * v := ⟨X ^ k * tPoly, by rw [huv, pow_succ']; ring⟩
    rcases Polynomial.prime_X.dvd_or_dvd hdvd with ⟨u', rfl⟩ | ⟨v', rfl⟩
    · have huv' : u' * v = X ^ k * tPoly := mul_left_cancel₀ Polynomial.X_ne_zero <| by
        calc
          X * (u' * v) = (X * u') * v := by ring
          _ = X ^ (k + 1) * tPoly := huv
          _ = X * (X ^ k * tPoly) := by rw [pow_succ']; ring
      obtain ⟨ka, kb, hsum, hka, hkb⟩ := ih huv'
      refine ⟨ka + 1, kb, by omega, ?_, hkb⟩
      rw [pow_succ']
      exact mul_dvd_mul_left X hka
    · have huv' : u * v' = X ^ k * tPoly := mul_left_cancel₀ Polynomial.X_ne_zero <| by
        calc
          X * (u * v') = u * (X * v') := by ring
          _ = X ^ (k + 1) * tPoly := huv
          _ = X * (X ^ k * tPoly) := by rw [pow_succ']; ring
      obtain ⟨ka, kb, hsum, hka, hkb⟩ := ih huv'
      refine ⟨ka, kb + 1, by omega, hka, ?_⟩
      rw [pow_succ']
      exact mul_dvd_mul_left X hkb

/-- `tLaurent` is an irreducible element of `ℤ[q, q⁻¹]`. -/
theorem tLaurent_irreducible : Irreducible tLaurent := by
  refine ⟨not_isUnit_tLaurent, fun a b hab ↦ ?_⟩
  obtain ⟨ma, pa, hpa⟩ := a.exists_T_pow
  obtain ⟨mb, pb, hpb⟩ := b.exists_T_pow
  have hmul_p : pa * pb = Polynomial.X ^ (ma + mb) * tPoly := by
    apply Polynomial.toLaurent_injective
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, hpa, hpb, toLaurent_tPoly]
    calc
      (a * T ↑ma) * (b * T ↑mb) = (a * b) * (T ↑ma * T ↑mb) := by ring
      _ = tLaurent * (T ↑ma * T ↑mb) := by rw [← hab]
      _ = tLaurent * T ↑(ma + mb) := by rw [← T_add, Nat.cast_add]
      _ = T 1 ^ (ma + mb) * tLaurent := by rw [T_pow, mul_one, mul_comm]
  obtain ⟨ka, kb, hsum, ⟨pa', hpa'⟩, ⟨pb', hpb'⟩⟩ := prime_X_pow_split hmul_p
  have hmul_red : tPoly = pa' * pb' := by
    symm
    apply mul_left_cancel₀ (pow_ne_zero (ma + mb) Polynomial.X_ne_zero)
    calc
      X ^ (ma + mb) * (pa' * pb') = (X ^ ka * pa') * (X ^ kb * pb') := by
        rw [← hsum, pow_add]; ring
      _ = pa * pb := by rw [← hpa', ← hpb']
      _ = X ^ (ma + mb) * tPoly := hmul_p
  rcases tPoly_irreducible_int.isUnit_or_isUnit hmul_red with hu | hu
  · left
    have ha_eq : a = Polynomial.toLaurent pa' * T ((ka : ℤ) - ma) := by
      calc
        a = a * T ↑ma * T (-↑ma) := by rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
        _ = Polynomial.toLaurent pa * T (-↑ma) := by rw [← hpa]
        _ = Polynomial.toLaurent (X ^ ka * pa') * T (-↑ma) := by rw [hpa']
        _ = Polynomial.toLaurent pa' * (T ↑ka * T (-↑ma)) := by
          simp only [map_mul, map_pow, Polynomial.toLaurent_X, T_pow, mul_one]; ring
        _ = Polynomial.toLaurent pa' * T ((ka : ℤ) - ma) := by rw [← T_add, sub_eq_add_neg]
    rw [ha_eq]
    exact (hu.map Polynomial.toLaurent).mul (LaurentPolynomial.isUnit_T _)
  · right
    have hb_eq : b = Polynomial.toLaurent pb' * T ((kb : ℤ) - mb) := by
      calc
        b = b * T ↑mb * T (-↑mb) := by rw [mul_T_assoc, add_neg_cancel, T_zero, mul_one]
        _ = Polynomial.toLaurent pb * T (-↑mb) := by rw [← hpb]
        _ = Polynomial.toLaurent (X ^ kb * pb') * T (-↑mb) := by rw [hpb']
        _ = Polynomial.toLaurent pb' * (T ↑kb * T (-↑mb)) := by
          simp only [map_mul, map_pow, Polynomial.toLaurent_X, T_pow, mul_one]; ring
        _ = Polynomial.toLaurent pb' * T ((kb : ℤ) - mb) := by rw [← T_add, sub_eq_add_neg]
    rw [hb_eq]
    exact (hu.map Polynomial.toLaurent).mul (LaurentPolynomial.isUnit_T _)

/-- `tLaurent` is prime in `ℤ[q, q⁻¹]`. -/
theorem tLaurent_prime : Prime tLaurent := by
  refine ⟨tLaurent_ne_zero, not_isUnit_tLaurent, fun a b ⟨c, hc⟩ ↦ ?_⟩
  obtain ⟨ma, pa, hpa⟩ := a.exists_T_pow
  obtain ⟨mb, pb, hpb⟩ := b.exists_T_pow
  obtain ⟨mc, pc, hpc⟩ := c.exists_T_pow
  have heq : pa * pb * X ^ mc = X ^ (ma + mb) * (tPoly * pc) := by
    apply Polynomial.toLaurent_injective
    simp only [map_mul, map_pow, Polynomial.toLaurent_X, toLaurent_tPoly, hpa, hpb, hpc]
    calc
      (a * T ↑ma) * (b * T ↑mb) * T 1 ^ mc = (a * b) * (T ↑ma * T ↑mb * T ↑mc) := by
        rw [T_pow, mul_one]; ring
      _ = (tLaurent * c) * (T ↑ma * T ↑mb * T ↑mc) := by rw [hc]
      _ = T ↑ma * T ↑mb * (tLaurent * (c * T ↑mc)) := by ring
      _ = T 1 ^ (ma + mb) * (tLaurent * (c * T ↑mc)) := by
        rw [← T_add, ← Nat.cast_add, T_pow, mul_one]
  have hdvd : tPoly ∣ pa * pb * X ^ mc := ⟨X ^ (ma + mb) * pc, by rw [heq]; ring⟩
  have hnot : ¬ (tPoly ∣ X ^ mc) := by
    rintro ⟨q, hq⟩
    rcases mc with _ | mc
    · have hq0 : q ≠ 0 := fun hz ↦ by simp [hz] at hq
      have hdeg := congrArg Polynomial.natDegree hq
      rw [pow_zero, Polynomial.natDegree_one, Polynomial.natDegree_mul tPoly_ne_zero hq0,
        tPoly_natDegree] at hdeg
      omega
    · have hcop : IsCoprime tPoly (X : ℤ[X]) :=
        ⟨1, -(X - 1), by simp only [tPoly]; ring⟩
      have hcop_pow : IsCoprime tPoly (X ^ (mc + 1) : ℤ[X]) := hcop.pow_right
      exact not_isUnit_tLaurent (by
        rw [← toLaurent_tPoly]
        have hdvdX : tPoly ∣ X ^ (mc + 1) := ⟨q, hq⟩
        exact (hcop_pow.isUnit_of_dvd' dvd_rfl hdvdX).map Polynomial.toLaurent)
  have hdvd1 : tPoly ∣ pa * pb := (tPoly_prime_int.dvd_or_dvd hdvd).resolve_right hnot
  rcases tPoly_prime_int.dvd_or_dvd hdvd1 with ⟨u, hu⟩ | ⟨v, hv⟩
  · left
    refine ⟨Polynomial.toLaurent u * T (-↑ma), ?_⟩
    have hmul : a * T ↑ma = tLaurent * Polynomial.toLaurent u := by
      rw [← hpa, hu, map_mul, toLaurent_tPoly]
    have hmul2 := congrArg (· * T (-↑ma)) hmul
    have ht1 : T (↑ma : ℤ) * T (-↑ma) = (1 : ℤ[T;T⁻¹]) := by
      rw [← T_add, add_neg_cancel, T_zero]
    rw [mul_assoc a, ht1, mul_one, mul_assoc] at hmul2
    exact hmul2
  · right
    refine ⟨Polynomial.toLaurent v * T (-↑mb), ?_⟩
    have hmul : b * T ↑mb = tLaurent * Polynomial.toLaurent v := by
      rw [← hpb, hv, map_mul, toLaurent_tPoly]
    have hmul2 := congrArg (· * T (-↑mb)) hmul
    have ht1 : T (↑mb : ℤ) * T (-↑mb) = (1 : ℤ[T;T⁻¹]) := by
      rw [← T_add, add_neg_cancel, T_zero]
    rw [mul_assoc b, ht1, mul_one, mul_assoc] at hmul2
    exact hmul2

/-- The ground ring `Λ := ℤ[q, q⁻¹]_t`, implemented canonically as Mathlib's
`Localization.Away tLaurent`. -/
abbrev LambdaRing : Type := Localization.Away tLaurent

/-- The canonical localization map `ℤ[q, q⁻¹] →+* Λ`. -/
noncomputable def laurentToLambda : ℤ[T;T⁻¹] →+* LambdaRing :=
  algebraMap ℤ[T;T⁻¹] LambdaRing

theorem laurentToLambda_def : laurentToLambda = algebraMap ℤ[T;T⁻¹] LambdaRing := by rfl

theorem laurentToLambda_injective : Function.Injective laurentToLambda :=
  IsLocalization.injective LambdaRing
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr tLaurent_ne_zero))

instance : IsDomain LambdaRing :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr tLaurent_ne_zero))

/-- The distinguished element `q ∈ Λ`. -/
noncomputable def qElem : LambdaRing := laurentToLambda (T 1)

theorem qElem_def : qElem = laurentToLambda (T 1) := by rfl

/-- `q` as a unit in `Λˣ`. -/
noncomputable def qUnit : LambdaRingˣ :=
  Units.map (laurentToLambda : ℤ[T;T⁻¹] →* LambdaRing) (LaurentPolynomial.isUnit_T 1).unit

@[simp, grind =]
theorem val_qUnit : (qUnit : LambdaRing) = qElem := by rfl

@[grind =]
theorem val_qUnit_inv : ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) = laurentToLambda (T (-1)) := by
  have hmul : (qUnit : LambdaRing) * laurentToLambda (T (-1)) = 1 := by
    rw [val_qUnit, qElem_def, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  calc
    ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)
        = ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) *
            ((qUnit : LambdaRing) * laurentToLambda (T (-1))) := by
          rw [hmul, mul_one]
    _ = (((qUnit⁻¹ * qUnit : LambdaRingˣ) : LambdaRing)) * laurentToLambda (T (-1)) := by
          rw [← mul_assoc, Units.val_mul]
    _ = laurentToLambda (T (-1)) := by rw [inv_mul_cancel, Units.val_one, one_mul]

@[simp]
theorem laurentToLambda_T (n : ℤ) :
    laurentToLambda (T n) = ((qUnit ^ n : LambdaRingˣ) : LambdaRing) := by
  have h1 : (T n : ℤ[T;T⁻¹]) = (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ n : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) := by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, Units.val_mul, ← ih, T_add]
      rfl
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ← ih, sub_eq_add_neg, T_add]
      congr 1
      symm
      exact Units.inv_eq_of_mul_eq_one_right (a := T (-1))
        (by rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero])
  rw [h1]
  have hmap : laurentToLambda
      (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((Units.map laurentToLambda.toMonoidHom
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ n) : LambdaRingˣ) : LambdaRing) := rfl
  rw [hmap, map_zpow]
  rfl

/-- The cyclotomic element `t = q^2 - q + 1` in `Λ`. -/
noncomputable def tElem : LambdaRing := laurentToLambda tLaurent

theorem tElem_def : tElem = laurentToLambda tLaurent := by rfl

@[simp]
theorem tElem_eq : tElem = qElem ^ 2 - qElem + 1 := by
  simp only [tElem_def, tLaurent_def, map_add, map_sub, map_one, qElem_def, ← map_pow, T_pow,
    mul_one]
  rfl

/-- `t = q^2 - q + 1` is a unit in `Λ = ℤ[q, q⁻¹]_t`. -/
noncomputable def tUnit : LambdaRingˣ :=
  (IsLocalization.Away.algebraMap_isUnit tLaurent).unit

@[simp, grind =]
theorem val_tUnit : (tUnit : LambdaRing) = tElem := by rfl

/-- Canonical embedding `ℤ[q, q⁻¹] →+* ℚ(q)` sending `T n ↦ RatFunc.X ^ n`. -/
noncomputable def laurentToRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)

@[grind =]
theorem laurentToRatFunc_C (c : ℤ) : laurentToRatFunc (C c) = RatFunc.C (c : ℚ) := by
  simp [laurentToRatFunc]

@[simp, grind =]
theorem laurentToRatFunc_T (n : ℤ) : laurentToRatFunc (T n) = (RatFunc.X : RatFunc ℚ) ^ n := by
  simp [laurentToRatFunc]

theorem laurentToRatFunc_toLaurent (p : ℤ[X]) :
    laurentToRatFunc (Polynomial.toLaurent p) =
      algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  rw [laurentToRatFunc, LaurentPolynomial.eval₂_toLaurent]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n c => simp [Polynomial.eval₂_monomial]

theorem laurentToRatFunc_injective : Function.Injective laurentToRatFunc := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨m, p, hp⟩ := f.exists_T_pow
  have hp0 : laurentToRatFunc (Polynomial.toLaurent p) = 0 := by
    have hmul := congrArg (· * (RatFunc.X : RatFunc ℚ) ^ m) hf
    rw [zero_mul, ← zpow_natCast (RatFunc.X : RatFunc ℚ) m, ← laurentToRatFunc_T (m : ℤ),
      ← map_mul, ← hp] at hmul
    exact hmul
  rw [laurentToRatFunc_toLaurent] at hp0
  have hmap0 : p.map (Int.castRingHom ℚ) = 0 :=
    (FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ)) (by simpa using hp0)
  have hp_zero : p = 0 := by
    ext n
    have hc := congrArg (fun r : ℚ[X] ↦ r.coeff n) hmap0
    simpa using hc
  rw [hp_zero, map_zero] at hp
  have hu := LaurentPolynomial.isUnit_T (R := ℤ) m
  exact (hu.mul_left_eq_zero).mp hp.symm

theorem laurentToRatFunc_tLaurent_ne_zero : laurentToRatFunc tLaurent ≠ 0 :=
  fun h ↦ tLaurent_ne_zero (laurentToRatFunc_injective (h.trans (map_zero _).symm))

/-- Canonical embedding `Λ →+* ℚ(q)` realizing `Λ ⊂ ℚ(q)`. -/
noncomputable def toRatFunc : LambdaRing →+* RatFunc ℚ :=
  IsLocalization.Away.lift tLaurent (g := laurentToRatFunc)
    (IsUnit.mk0 _ laurentToRatFunc_tLaurent_ne_zero)

@[simp, grind =]
theorem toRatFunc_laurentToLambda (p : ℤ[T;T⁻¹]) :
    toRatFunc (laurentToLambda p) = laurentToRatFunc p := by
  simp [toRatFunc, laurentToLambda]

@[simp, grind =]
theorem toRatFunc_qElem : toRatFunc qElem = RatFunc.X := by
  rw [qElem_def, toRatFunc_laurentToLambda, laurentToRatFunc_T, zpow_one]

@[grind =]
theorem toRatFunc_tElem : toRatFunc tElem = RatFunc.X ^ 2 - RatFunc.X + 1 := by
  simp [tElem, tLaurent]

/-- `QDef.toRatFunc : Λ →+* ℚ(q)` is injective. -/
theorem toRatFunc_injective : Function.Injective toRatFunc := by
  intro x y hxy
  obtain ⟨⟨a, s, hs⟩, ha⟩ := IsLocalization.surj (Submonoid.powers tLaurent) x
  obtain ⟨⟨b, r, hr⟩, hb⟩ := IsLocalization.surj (Submonoid.powers tLaurent) y
  have ha' : x * laurentToLambda s = laurentToLambda a := ha
  have hb' : y * laurentToLambda r = laurentToLambda b := hb
  have h1 : laurentToRatFunc (a * r) = laurentToRatFunc (b * s) := by
    have hx' : toRatFunc x * toRatFunc (laurentToLambda s) = laurentToRatFunc a := by
      rw [← map_mul, ha', toRatFunc_laurentToLambda]
    have hy' : toRatFunc y * toRatFunc (laurentToLambda r) = laurentToRatFunc b := by
      rw [← map_mul, hb', toRatFunc_laurentToLambda]
    rw [map_mul, map_mul]
    calc
      laurentToRatFunc a * laurentToRatFunc r
          = (toRatFunc x * toRatFunc (laurentToLambda s)) * toRatFunc (laurentToLambda r) := by
            rw [hx', toRatFunc_laurentToLambda]
      _ = (toRatFunc y * toRatFunc (laurentToLambda r)) * toRatFunc (laurentToLambda s) := by
            rw [hxy]; ring
      _ = laurentToRatFunc b * laurentToRatFunc s := by
            rw [hy', toRatFunc_laurentToLambda]
  have hab : a * r = b * s := laurentToRatFunc_injective h1
  have hx_eq : x = IsLocalization.mk' LambdaRing a ⟨s, hs⟩ := by
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]; exact ha.symm
  have hy_eq : y = IsLocalization.mk' LambdaRing b ⟨r, hr⟩ := by
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]; exact hb.symm
  rw [hx_eq, hy_eq, IsLocalization.mk'_eq_iff_eq]
  change algebraMap ℤ[T;T⁻¹] LambdaRing (r * a) = algebraMap ℤ[T;T⁻¹] LambdaRing (s * b)
  rw [mul_comm r a, mul_comm s b, hab]

/-! ### 2. Classification of Units of $\mathbb{Z}[q, q^{-1}]$ and $\Lambda$ -/

/-- Every unit of `ℤ[q, q⁻¹]` is `± q ^ n` for some `n : ℤ`. -/
theorem isUnit_laurent_iff {f : ℤ[T;T⁻¹]} :
    IsUnit f ↔ ∃ n : ℤ, f = T n ∨ f = -T n :=
  LaurentPolynomial.isUnit_iff_exists_eq_T_or_neg_T

/-- Every unit of `Λ = ℤ[q, q⁻¹]_t` has the form `± q ^ m * t ^ n` for some `m, n : ℤ`. -/
theorem isUnit_lambda_iff {u : LambdaRing} :
    IsUnit u ↔ ∃ (m n : ℤ), u = ((qUnit ^ m * tUnit ^ n : LambdaRingˣ) : LambdaRing) ∨
      u = -((qUnit ^ m * tUnit ^ n : LambdaRingˣ) : LambdaRing) := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨⟨a, s, k, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers tLaurent) u
    obtain ⟨⟨b, r, l, rfl⟩, hb⟩ := IsLocalization.surj (Submonoid.powers tLaurent) v
    have hmul : a * b = tLaurent ^ (k + l) := by
      apply laurentToLambda_injective
      change algebraMap ℤ[T;T⁻¹] LambdaRing (a * b) =
        algebraMap ℤ[T;T⁻¹] LambdaRing (tLaurent ^ (k + l))
      simp only [map_mul, map_pow]
      have ha' : u * (algebraMap ℤ[T;T⁻¹] LambdaRing tLaurent) ^ k =
          algebraMap ℤ[T;T⁻¹] LambdaRing a := by simpa using ha
      have hb' : v * (algebraMap ℤ[T;T⁻¹] LambdaRing tLaurent) ^ l =
          algebraMap ℤ[T;T⁻¹] LambdaRing b := by simpa using hb
      calc
        algebraMap ℤ[T;T⁻¹] LambdaRing a * algebraMap ℤ[T;T⁻¹] LambdaRing b
            = (u * v) * (algebraMap ℤ[T;T⁻¹] LambdaRing tLaurent) ^ (k + l) := by
              rw [← ha', ← hb', pow_add]; ring
        _ = (algebraMap ℤ[T;T⁻¹] LambdaRing tLaurent) ^ (k + l) := by rw [hv, one_mul]
    have hsplit : ∀ m : ℕ, ∀ x y : ℤ[T;T⁻¹], x * y = tLaurent ^ m →
        ∃ (j : ℕ) (w : ℤ[T;T⁻¹]), IsUnit w ∧ x = w * tLaurent ^ j := by
      intro m
      induction m with
      | zero =>
        intro x y hxy
        exact ⟨0, x, isUnit_iff_exists_inv.mpr ⟨y, by simpa using hxy⟩, by simp⟩
      | succ m ih =>
        intro x y hxy
        have hd : tLaurent ∣ x * y := ⟨tLaurent ^ m, by rw [hxy, pow_succ']⟩
        rcases tLaurent_prime.dvd_or_dvd hd with ⟨x', rfl⟩ | ⟨y', rfl⟩
        · have hxy' : x' * y = tLaurent ^ m := mul_left_cancel₀ tLaurent_ne_zero <| by
            calc
              tLaurent * (x' * y) = (tLaurent * x') * y := by ring
              _ = tLaurent ^ (m + 1) := hxy
              _ = tLaurent * tLaurent ^ m := pow_succ' _ _
          obtain ⟨j, w, hw, rfl⟩ := ih x' y hxy'
          exact ⟨j + 1, w, hw, by rw [pow_succ']; ring⟩
        · have hxy' : x * y' = tLaurent ^ m := mul_left_cancel₀ tLaurent_ne_zero <| by
            calc
              tLaurent * (x * y') = x * (tLaurent * y') := by ring
              _ = tLaurent ^ (m + 1) := hxy
              _ = tLaurent * tLaurent ^ m := pow_succ' _ _
          obtain ⟨j, w, hw, rfl⟩ := ih x y' hxy'
          exact ⟨j, w, hw, rfl⟩
    obtain ⟨j, w, hw, rfl⟩ := hsplit (k + l) a b hmul
    obtain ⟨m, hm⟩ := isUnit_laurent_iff.mp hw
    have hu_eq : u = laurentToLambda w * ((tUnit ^ ((j : ℤ) - k) : LambdaRingˣ) : LambdaRing) := by
      have ht : laurentToLambda tLaurent = (tUnit : LambdaRing) := rfl
      have ha' : u * (laurentToLambda tLaurent) ^ k = laurentToLambda (w * tLaurent ^ j) := by
        simpa [laurentToLambda_def] using ha
      have hha : u * (tUnit : LambdaRing) ^ k = laurentToLambda w * (tUnit : LambdaRing) ^ j := by
        simpa only [map_mul, map_pow, ht] using ha'
      have htk1 :
          (tUnit : LambdaRing) ^ k * ((tUnit ^ (-(k : ℤ)) : LambdaRingˣ) : LambdaRing) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
          add_neg_cancel, zpow_zero, Units.val_one]
      have htk2 : (tUnit : LambdaRing) ^ j * ((tUnit ^ (-(k : ℤ)) : LambdaRingˣ) : LambdaRing) =
          ((tUnit ^ ((j : ℤ) - k) : LambdaRingˣ) : LambdaRing) := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
          ← sub_eq_add_neg]
      calc
        u = (u * (tUnit : LambdaRing) ^ k) * ((tUnit ^ (-(k : ℤ)) : LambdaRingˣ) : LambdaRing) := by
          rw [mul_assoc, htk1, mul_one]
        _ = (laurentToLambda w * (tUnit : LambdaRing) ^ j) *
              ((tUnit ^ (-(k : ℤ)) : LambdaRingˣ) : LambdaRing) := by rw [hha]
        _ = laurentToLambda w * ((tUnit ^ ((j : ℤ) - k) : LambdaRingˣ) : LambdaRing) := by
          rw [mul_assoc, htk2]
    refine ⟨m, (j : ℤ) - k, ?_⟩
    rcases hm with rfl | rfl
    · left
      rw [hu_eq, laurentToLambda_T, Units.val_mul]
    · right
      rw [hu_eq, map_neg, laurentToLambda_T, neg_mul, Units.val_mul]
  · rintro ⟨m, n, rfl | rfl⟩
    · exact Units.isUnit _
    · exact (Units.isUnit _).neg

/-! ### 3. Specialization at $q = 1$ -/

/-- Specialization homomorphism `evalOneLaurent : ℤ[q, q⁻¹] →+* ℤ` at `q = 1`. -/
noncomputable def evalOneLaurent : ℤ[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) 1

@[grind =]
theorem evalOneLaurent_C (c : ℤ) : evalOneLaurent (C c) = c := by simp [evalOneLaurent]

@[simp, grind =]
theorem evalOneLaurent_T (n : ℤ) : evalOneLaurent (T n) = 1 := by simp [evalOneLaurent]

@[simp, grind =]
theorem evalOneLaurent_tLaurent : evalOneLaurent tLaurent = 1 := by
  simp [tLaurent, map_sub, map_add]

/-- Specialization homomorphism `evalOneLambda : Λ →+* ℤ` at `q = 1`. -/
noncomputable def evalOneLambda : LambdaRing →+* ℤ :=
  IsLocalization.Away.lift tLaurent (g := evalOneLaurent) (by simp)

@[simp, grind =]
theorem evalOneLambda_laurentToLambda (p : ℤ[T;T⁻¹]) :
    evalOneLambda (laurentToLambda p) = evalOneLaurent p := by
  simp [evalOneLambda, laurentToLambda]

@[simp, grind =]
theorem evalOneLambda_q : evalOneLambda qElem = 1 := by
  rw [qElem_def, evalOneLambda_laurentToLambda, evalOneLaurent_T]

@[grind =]
theorem evalOneLambda_t : evalOneLambda tElem = 1 := by
  rw [tElem_def, evalOneLambda_laurentToLambda, evalOneLaurent_tLaurent]

theorem evalOneLambda_comp_intCast :
    evalOneLambda.comp (Int.castRingHom LambdaRing) = RingHom.id ℤ := by
  ext; simp

/-- Every unit of `Λ` specializes to `±1` at `q = 1`. -/
theorem evalOneLambda_unit (u : LambdaRingˣ) :
    evalOneLambda (u : LambdaRing) = 1 ∨ evalOneLambda (u : LambdaRing) = -1 := by
  have hq : ∀ m : ℤ, evalOneLambda ((qUnit ^ m : LambdaRingˣ) : LambdaRing) = 1 := fun m ↦ by
    rw [← laurentToLambda_T m, evalOneLambda_laurentToLambda, evalOneLaurent_T]
  have ht : ∀ n : ℤ, evalOneLambda ((tUnit ^ n : LambdaRingˣ) : LambdaRing) = 1 := fun n ↦ by
    have h1 : evalOneLambda (tUnit : LambdaRing) = 1 := evalOneLambda_t
    have hpow : evalOneLambda ((tUnit ^ n : LambdaRingˣ) : LambdaRing) =
        ((Units.map evalOneLambda.toMonoidHom tUnit ^ n : ℤˣ) : ℤ) := by
      have hcoe : ((Units.map evalOneLambda.toMonoidHom (tUnit ^ n) : ℤˣ) : ℤ) =
          evalOneLambda ((tUnit ^ n : LambdaRingˣ) : LambdaRing) := rfl
      rw [← hcoe, map_zpow]
    have hu1 : Units.map evalOneLambda.toMonoidHom tUnit = 1 := Units.ext h1
    rw [hpow, hu1, one_zpow, Units.val_one]
  rcases isUnit_lambda_iff.mp u.isUnit with ⟨m, n, h | h⟩
  · left
    rw [h, Units.val_mul, map_mul, hq m, ht n, one_mul]
  · right
    rw [h, map_neg, Units.val_mul, map_mul, hq m, ht n, one_mul]

/-- The rational-polynomial denominator of any `f : RatFunc ℚ` in the image of `toRatFunc` does
not vanish at `q = 1`. -/
theorem ratFunc_denom_eval_one_ne_zero (x : LambdaRing) :
    Polynomial.eval (1 : ℚ) (toRatFunc x).denom ≠ 0 := by
  obtain ⟨⟨a, s, hs⟩, ha⟩ := IsLocalization.surj (Submonoid.powers tLaurent) x
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨m, p, hp⟩ := a.exists_T_pow
  have hrf : toRatFunc x *
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ m * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ k)) =
      algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
    have hha : toRatFunc x * toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing (tLaurent ^ k)) =
        toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing a) := by
      rw [← map_mul, ha]
    have ht_rf : toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing (tLaurent ^ k)) =
        algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.X ^ 2 - Polynomial.X + 1 : ℚ[X]) ^ k) := by
      rw [← laurentToLambda_def, toRatFunc_laurentToLambda, map_pow, tLaurent]
      simp [map_pow, map_sub, map_add, laurentToRatFunc_T]
    have ha_rf : toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing a) *
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ m) =
        algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
      rw [← laurentToLambda_def, toRatFunc_laurentToLambda, map_pow, RatFunc.algebraMap_X,
        ← zpow_natCast, ← laurentToRatFunc_T (m : ℤ), ← map_mul, ← hp,
        laurentToRatFunc_toLaurent]
    calc
      toRatFunc x * algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.X ^ m * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ k)
          = (toRatFunc x * toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing (tLaurent ^ k))) *
              algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ m) := by
            rw [map_mul, ht_rf]; ring
      _ = algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
            rw [hha, ha_rf]
  have hden_pos : (Polynomial.X ^ m * (Polynomial.X ^ 2 - Polynomial.X + 1 : ℚ[X]) ^ k) ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    apply pow_ne_zero
    intro h0
    have h1 := congrArg (Polynomial.eval (1 : ℚ)) h0
    norm_num at h1
  have hdvd : (toRatFunc x).denom ∣
      Polynomial.X ^ m * (Polynomial.X ^ 2 - Polynomial.X + 1 : ℚ[X]) ^ k := by
    have hdiv_eq : toRatFunc x = algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) /
        algebraMap ℚ[X] (RatFunc ℚ)
          (Polynomial.X ^ m * (Polynomial.X ^ 2 - Polynomial.X + 1 : ℚ[X]) ^ k) :=
      eq_div_of_mul_eq (RatFunc.algebraMap_ne_zero hden_pos) hrf
    rw [hdiv_eq]
    exact (RatFunc.denom_dvd hden_pos).mpr ⟨_, rfl⟩
  intro hz
  have hprod0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz
  norm_num [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add] at hprod0

/-- Specialization at `q = 1` on `ℚ(q)`: sends `f = P/Q` (with `Q(1) ≠ 0`) to `(P(1)/Q(1) : ℚ)`,
and elements with `Q(1) = 0` to `∞` in `OnePoint ℚ`. -/
noncomputable def evalOneRatFunc (f : RatFunc ℚ) : OnePoint ℚ :=
  if f.denom.eval 1 = 0 then OnePoint.infty
  else ((RatFunc.eval (RingHom.id ℚ) 1 f : ℚ) : OnePoint ℚ)

theorem evalOneRatFunc_def (f : RatFunc ℚ) :
    evalOneRatFunc f =
      if f.denom.eval 1 = 0 then OnePoint.infty
      else ((RatFunc.eval (RingHom.id ℚ) 1 f : ℚ) : OnePoint ℚ) := by
  rfl

/-- Evaluation at `q = 1` on `ℚ(q)` restricted to the subring `Λ ⊆ ℚ(q)` agrees with
`evalOneLambda`. -/
theorem ratFunc_eval_one_toRatFunc (x : LambdaRing) :
    RatFunc.eval (RingHom.id ℚ) (1 : ℚ) (toRatFunc x) = (evalOneLambda x : ℚ) := by
  obtain ⟨⟨a, s, hs⟩, ha⟩ := IsLocalization.surj (Submonoid.powers tLaurent) x
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨m, p, hp⟩ := a.exists_T_pow
  let D : ℚ[X] := Polynomial.X ^ m * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ k
  have hrf : toRatFunc x * algebraMap ℚ[X] (RatFunc ℚ) D =
      algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
    have hha : toRatFunc x * toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing (tLaurent ^ k)) =
        toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing a) := by
      rw [← map_mul, ha]
    have ht_rf : toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing (tLaurent ^ k)) =
        algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.X ^ 2 - Polynomial.X + 1 : ℚ[X]) ^ k) := by
      rw [← laurentToLambda_def, toRatFunc_laurentToLambda, map_pow, tLaurent]
      simp [map_pow, map_sub, map_add, laurentToRatFunc_T]
    have ha_rf : toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing a) *
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ m) =
        algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
      rw [← laurentToLambda_def, toRatFunc_laurentToLambda, map_pow, RatFunc.algebraMap_X,
        ← zpow_natCast, ← laurentToRatFunc_T (m : ℤ), ← map_mul, ← hp,
        laurentToRatFunc_toLaurent]
    calc
      toRatFunc x * algebraMap ℚ[X] (RatFunc ℚ) D
          = (toRatFunc x * toRatFunc (algebraMap ℤ[T;T⁻¹] LambdaRing (tLaurent ^ k))) *
              algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ m) := by
            simp only [D, map_mul, ht_rf]; ring
      _ = algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
            rw [hha, ha_rf]
  have hD_den : (algebraMap ℚ[X] (RatFunc ℚ) D).denom.eval₂ (RingHom.id ℚ) 1 ≠ 0 := by
    rw [RatFunc.denom_algebraMap]
    simp only [Polynomial.eval₂_one, ne_eq, one_ne_zero, not_false_eq_true]
  have hden_x : (toRatFunc x).denom.eval₂ (RingHom.id ℚ) 1 ≠ 0 := by
    have h0 := ratFunc_denom_eval_one_ne_zero x
    rwa [Polynomial.eval] at h0
  have hev_prod : RatFunc.eval (RingHom.id ℚ) (1 : ℚ) (toRatFunc x) * D.eval 1 =
      (p.map (Int.castRingHom ℚ)).eval 1 := by
    have hev := congrArg (RatFunc.eval (RingHom.id ℚ) (1 : ℚ)) hrf
    rw [RatFunc.eval_mul (f := RingHom.id ℚ) (a := 1) hden_x hD_den,
      RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hev
    change RatFunc.eval (RingHom.id ℚ) (1 : ℚ) (toRatFunc x) * D.eval₂ (RingHom.id ℚ) 1 =
      (p.map (Int.castRingHom ℚ)).eval₂ (RingHom.id ℚ) 1 at hev
    rwa [← Polynomial.eval, ← Polynomial.eval] at hev
  have hev_D : D.eval 1 = 1 := by simp [D]
  have hev_p : (p.map (Int.castRingHom ℚ)).eval 1 = (evalOneLaurent a : ℚ) := by
    have hpa : evalOneLaurent (Polynomial.toLaurent p) =
        evalOneLaurent a * evalOneLaurent (T (m : ℤ)) := by
      simpa only [map_mul] using congrArg evalOneLaurent hp
    rw [evalOneLaurent_T, mul_one] at hpa
    have hpoly : ∀ r : ℤ[X], (evalOneLaurent (Polynomial.toLaurent r) : ℚ) =
        (r.map (Int.castRingHom ℚ)).eval 1 := fun r ↦ by
      rw [evalOneLaurent, LaurentPolynomial.eval₂_toLaurent]
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [Polynomial.eval₂_add, Polynomial.map_add, Polynomial.eval_add, Int.cast_add]
        rw [hr₁, hr₂]
      | monomial n c => simp [Polynomial.eval_monomial]
    rw [← hpa, hpoly p]
  have hev_x : (evalOneLambda x : ℚ) = (evalOneLaurent a : ℚ) := by
    have hx_ev := congrArg evalOneLambda ha
    simp only [map_mul, ← laurentToLambda_def, evalOneLambda_laurentToLambda, map_pow,
      evalOneLaurent_tLaurent, one_pow, mul_one] at hx_ev
    exact congrArg Int.cast hx_ev
  rw [hev_D, mul_one] at hev_prod
  rw [hev_prod, hev_p, hev_x]

@[simp, grind =]
theorem evalOneRatFunc_toRatFunc (x : LambdaRing) :
    evalOneRatFunc (toRatFunc x) = ((evalOneLambda x : ℚ) : OnePoint ℚ) := by
  rw [evalOneRatFunc_def, ite_eq_right (ratFunc_denom_eval_one_ne_zero x),
    ratFunc_eval_one_toRatFunc]

@[simp, grind =]
theorem evalOneRatFunc_div (p q : ℚ[X]) (hq : q.eval 1 ≠ 0) :
    evalOneRatFunc (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) =
      ((p.eval 1 / q.eval 1 : ℚ) : OnePoint ℚ) := by
  have hden0 : q ≠ 0 := fun h ↦ by simp [h] at hq
  have hdvd : (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q).denom ∣ q :=
    (RatFunc.denom_dvd hden0).mpr ⟨p, rfl⟩
  have hden_ne : (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q).denom.eval 1 ≠ 0 :=
    fun hz ↦ hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hz)
  rw [evalOneRatFunc_def, ite_eq_right hden_ne]
  have hq_den : (algebraMap ℚ[X] (RatFunc ℚ) q).denom.eval₂ (RingHom.id ℚ) 1 ≠ 0 := by
    rw [RatFunc.denom_algebraMap]; simp
  have hden_ne' :
      (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q).denom.eval₂
        (RingHom.id ℚ) 1 ≠ 0 := by
    rwa [Polynomial.eval] at hden_ne
  have heq : (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) *
      algebraMap ℚ[X] (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) p :=
    div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hden0)
  have hev := congrArg (RatFunc.eval (RingHom.id ℚ) (1 : ℚ)) heq
  rw [RatFunc.eval_mul (f := RingHom.id ℚ) (a := 1) hden_ne' hq_den,
    RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at hev
  change RatFunc.eval (RingHom.id ℚ) (1 : ℚ)
        (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) *
      q.eval₂ (RingHom.id ℚ) 1 = p.eval₂ (RingHom.id ℚ) 1 at hev
  rw [← Polynomial.eval, ← Polynomial.eval] at hev
  congr 1
  exact (eq_div_iff hq).mpr hev

/-- Evaluation at `q = 1` on `PP^1(ℚ(q)) = OnePoint (RatFunc ℚ) → OnePoint ℚ`. -/
noncomputable def evalOneP1 : OnePoint (RatFunc ℚ) → OnePoint ℚ
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some f => evalOneRatFunc f

@[simp, grind =] theorem evalOneP1_infty : evalOneP1 OnePoint.infty = OnePoint.infty := by rfl
@[simp, grind =] theorem evalOneP1_coe (f : RatFunc ℚ) : evalOneP1 (f : OnePoint (RatFunc ℚ)) =
    evalOneRatFunc f := by rfl

end Papers.arxiv_2503_02122
