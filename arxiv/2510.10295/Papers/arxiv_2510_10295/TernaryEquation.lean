module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/


public import Papers.arxiv_2510_10295.QuarticResidues
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol

/-!
# Ternary Diophantine Equation and $C_4$ Reduction for $\mathbb{Q}(\sqrt{2p})$

This module formalizes the ternary Diophantine equation $e u^2 = t^2 + 2 p s^2$ (`\label{EDZ1}`,
`\label{E2p1}`), its Hasse-norm solvability in primitive positive odd integers (Lemma 5), and its
lowest-terms denominator-clearing reduction to primitive $C_4$ integer triples (`\eqref{EqC4}`),
including the composite-$e$ obstruction and resolution for $p = 2593$ and Table 2 benchmarks.

## Main declarations

- `IsTernarySol`, `IsPrimPosTernarySol`, `odd_and_coprime_of_isPrimPosTernarySol`,
  `exists_isPrimPosTernarySol`, `exists_odd_isTernarySol`: Hasse-norm solvability of
  $e u^2 = t^2 + 2 p s^2$ in odd integers.
- `denomG`, `numGR`, `IsC4IntTriple`, `isC4IntTriple_of_isPrimPosTernarySol`,
  `exists_isTernarySol_congr_mod_e`: lowest-terms denominator clearing and congruence modulo $e$.
- `not_exists_nonzero_isTernarySol_p17`, `p2593_composite_e_obstruction_and_resolution`,
  `table2_benchmarks`: errata witness for $e < 0$, composite-$e$ example, and Table 2 verification.

## Source correspondence

- `Hcf-2p.tex`:
  - Section 2 (`\label{EqC4}`, `\label{EDZ1}`, `\label{E2p1}`, L290–374, L458–466):
    `IsTernarySol`, `IsPrimPosTernarySol`, `odd_and_coprime_of_isPrimPosTernarySol`,
    `exists_isPrimPosTernarySol`, `exists_odd_isTernarySol`, `denomG`, `numGR`, `IsC4IntTriple`,
    `isC4IntTriple_of_isPrimPosTernarySol`, `exists_isTernarySol_congr_mod_e`,
    `p2593_composite_e_obstruction_and_resolution`, `table2_benchmarks`.

## Formalization notes

See `README.md#formalization-notes` for statement discrepancies in `arXiv:2510.10295v1` on
`\label{E2p1}` (`not_exists_nonzero_isTernarySol_p17`).
-/

public section

namespace Papers.arxiv_2510_10295

private lemma sq_emod_eight_of_odd {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  have hev : 4 * (k * (k + 1)) % 8 = 0 := by
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rw [hm] <;> ring_nf <;> omega
  rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega

/-! ### 3. Ternary equation $e u^2 = t^2 + 2 p s^2$, Lemma 5, and `\eqref{EqC4}` reduction -/

/-- Integer solution predicate for the ternary Diophantine equation
$e u^2 = t^2 + 2 p s^2$ (`\label{EDZ1}`, `\label{E2p1}`). -/
def IsTernarySol (p : ℕ) (e u t s : ℤ) : Prop :=
  e * u ^ 2 = t ^ 2 + 2 * (p : ℤ) * s ^ 2

/-- Definitional formula for `IsTernarySol`. -/
theorem isTernarySol_def (p : ℕ) (e u t s : ℤ) :
    IsTernarySol p e u t s = (e * u ^ 2 = t ^ 2 + 2 * (p : ℤ) * s ^ 2) := by rfl

@[simp, grind =]
theorem isTernarySol_iff {p : ℕ} {e u t s : ℤ} :
    IsTernarySol p e u t s ↔ e * u ^ 2 = t ^ 2 + 2 * (p : ℤ) * s ^ 2 := by rfl

/-- Primitive positive-$u$ integer solution predicate for $e u^2 = t^2 + 2 p s^2$. -/
def IsPrimPosTernarySol (p : ℕ) (e u t s : ℤ) : Prop :=
  IsTernarySol p e u t s ∧ 0 < u ∧ Int.gcd u (Int.gcd t s) = 1

/-- Definitional formula for `IsPrimPosTernarySol`. -/
theorem isPrimPosTernarySol_def (p : ℕ) (e u t s : ℤ) :
    IsPrimPosTernarySol p e u t s =
      (IsTernarySol p e u t s ∧ 0 < u ∧ Int.gcd u (Int.gcd t s) = 1) := by rfl

@[simp, grind =]
theorem isPrimPosTernarySol_iff {p : ℕ} {e u t s : ℤ} :
    IsPrimPosTernarySol p e u t s ↔
      IsTernarySol p e u t s ∧ 0 < u ∧ Int.gcd u (Int.gcd t s) = 1 := by rfl

/-- Every primitive positive-$u$ ternary solution to $e u^2 = t^2 + 2 p s^2$ for a prime
$p \equiv 1 \pmod 8$ and $e \equiv 3 \pmod 8$ has $u, t, s$ all odd and $\gcd(p, |u|) = 1$. -/
theorem odd_and_coprime_of_isPrimPosTernarySol {p : ℕ} {e u t s : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (he8 : e % 8 = 3)
    (hsol : IsPrimPosTernarySol p e u t s) :
    Odd u ∧ Odd t ∧ Odd s ∧ Nat.Coprime p u.natAbs := by
  obtain ⟨htern, _, hgcd⟩ := hsol
  rw [isTernarySol_iff] at htern
  have hu_odd : Odd u := by
    by_contra hu_not_odd
    obtain ⟨ku, hku⟩ := Int.not_odd_iff_even.mp hu_not_odd
    have ht_even : Even t := by
      by_contra ht_not_odd
      obtain ⟨kt, rfl⟩ := Int.not_even_iff_odd.mp ht_not_odd
      have hmod2 := congr_arg (· % 2) htern
      rw [hku, show (e * (ku + ku) ^ 2) % 2 = 0 by ring_nf; omega,
        show ((2 * kt + 1) ^ 2 + 2 * (p : ℤ) * s ^ 2) % 2 = 1 by ring_nf; omega] at hmod2
      omega
    obtain ⟨kt, hkt⟩ := ht_even
    have hs_even : Even s := by
      by_contra hs_not_odd
      obtain ⟨ks, hks⟩ := Int.not_even_iff_odd.mp hs_not_odd
      have hmod4 := congr_arg (· % 4) htern
      have hlhs : (e * u ^ 2) % 4 = 0 := by
        rw [hku, show e * (ku + ku) ^ 2 = 4 * (e * ku ^ 2) by ring]; simp
      have hrhs : (t ^ 2 + 2 * (p : ℤ) * s ^ 2) % 4 = 2 := by
        have ht4 : t ^ 2 % 4 = 0 := by rw [hkt, show (kt + kt) ^ 2 = 4 * kt ^ 2 by ring]; simp
        have hs4 : (2 * (p : ℤ) * s ^ 2) % 4 = 2 := by
          rw [hks, show 2 * (p : ℤ) * (2 * ks + 1) ^ 2 =
            2 * (p : ℤ) + 4 * (2 * (p : ℤ) * (ks ^ 2 + ks)) by ring,
            Int.add_mul_emod_self_left]
          omega
        omega
      omega
    obtain ⟨ks, hks⟩ := hs_even
    have h2gcd : (2 : ℤ) ∣ (Int.gcd u (Int.gcd t s) : ℤ) :=
      Int.dvd_coe_gcd ⟨ku, by omega⟩ (Int.dvd_coe_gcd ⟨kt, by omega⟩ ⟨ks, by omega⟩)
    rw [hgcd, Nat.cast_one] at h2gcd
    omega
  have hlhs_8 : (e * u ^ 2) % 8 = 3 := by
    rw [Int.mul_emod, he8, sq_emod_eight_of_odd hu_odd]; decide
  have ht_odd : Odd t := by
    by_contra ht_not_odd
    obtain ⟨kt, hkt⟩ := Int.not_odd_iff_even.mp ht_not_odd
    have hmod2 := congr_arg (· % 2) htern
    have hlhs2 : (e * u ^ 2) % 2 = 1 := by omega
    have hrhs2 : (t ^ 2 + 2 * (p : ℤ) * s ^ 2) % 2 = 0 := by
      rw [hkt, show ((kt + kt) ^ 2 + 2 * (p : ℤ) * s ^ 2) = 2 * (2 * kt ^ 2 + (p : ℤ) * s ^ 2)
        by ring]; simp
    omega
  have hs_odd : Odd s := by
    by_contra hs_not_odd
    obtain ⟨ks, hks⟩ := Int.not_odd_iff_even.mp hs_not_odd
    have hs2_8 : (2 * (p : ℤ) * s ^ 2) % 8 = 0 := by
      rw [hks, show 2 * (p : ℤ) * (ks + ks) ^ 2 = 8 * ((p : ℤ) * ks ^ 2) by ring]; simp
    have ht2_8 : t ^ 2 % 8 = 1 := sq_emod_eight_of_odd ht_odd
    have hrhs_8 : (t ^ 2 + 2 * (p : ℤ) * s ^ 2) % 8 = 1 := by omega
    omega
  refine ⟨hu_odd, ht_odd, hs_odd, hp.coprime_iff_not_dvd.mpr fun hpu ↦ ?_⟩
  obtain ⟨ku, hku⟩ : (p : ℤ) ∣ u := (Int.natCast_dvd_natCast.mpr hpu).trans Int.natAbs_dvd_self
  have hpt2 : (p : ℤ) ∣ t ^ 2 := ⟨e * (p : ℤ) * ku ^ 2 - 2 * s ^ 2, by
    rw [hku] at htern; linear_combination -htern⟩
  have hp_int := Nat.prime_iff_prime_int.mp hp
  obtain ⟨kt, hkt⟩ := hp_int.dvd_of_dvd_pow hpt2
  have hps2 : (p : ℤ) ∣ 2 * s ^ 2 := ⟨e * ku ^ 2 - kt ^ 2,
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by
      rw [hku, hkt] at htern; linear_combination -htern)⟩
  rcases hp_int.dvd_or_dvd hps2 with h2 | hs2
  · exact (by omega : p ≠ 2)
      ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2) |>.resolve_left hp.ne_one)
  · have hpgcd : (p : ℤ) ∣ (Int.gcd u (Int.gcd t s) : ℤ) :=
      Int.dvd_coe_gcd ⟨ku, hku⟩ (Int.dvd_coe_gcd ⟨kt, hkt⟩ (hp_int.dvd_of_dvd_pow hs2))
    rw [hgcd, Nat.cast_one] at hpgcd
    exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hpgcd))

private lemma hilbertSymbol_padic_odd_eq_one (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    {p : ℕ} {e f : ℤ} (hp : p.Prime) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he8 : e % 8 = 3) (hf : f % 4 = 2) :
    TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom
        (Units.mk0 (-2 * (p : ℚ)) (by have := hp.pos; positivity)))
      (Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom
        (Units.mk0 (e : ℚ) (by exact_mod_cast he_pos.ne'))) = 1 := by
  set d_unit : ℚ_[q]ˣ := Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom
    (Units.mk0 (-2 * (p : ℚ)) (by have := hp.pos; positivity))
  set a_unit : ℚ_[q]ˣ := Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom
    (Units.mk0 (e : ℚ) (by exact_mod_cast he_pos.ne'))
  have hd_val : (d_unit : ℚ_[q]) = ((-2 * (p : ℤ) : ℤ) : ℚ_[q]) := by simp [d_unit]
  have ha_val : (a_unit : ℚ_[q]) = ((e : ℤ) : ℚ_[q]) := by simp [a_unit]
  have hq_prime : q.Prime := Fact.out
  have hp8 : p % 8 = 1 := by
    have := mod_sixteen_eq_one_iff_mod_eight_eq_three hef (by omega) hf |>.mpr he8; omega
  by_cases hqp : q = p
  · subst hqp
    obtain ⟨hcoprime_ef, hnot_p_dvd_e, _⟩ := normRep_coprime hp hq2 hef
    have hleg_e : legendreSym q e = 1 := by
      rw [← TauCeti.kroneckerSym_eq_legendreSym e q hq2]
      have he_nat : e = (e.natAbs : ℤ) := (Int.ofNat_natAbs_of_nonneg he_pos.le).symm
      have he_abs_odd : Odd e.natAbs := Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega))
      rw [he_nat, ← TauCeti.kroneckerSym_reciprocity_one_mod_four_left (by omega) he_abs_odd]
      have hp_congr : (q : ℤ) % (e.natAbs : ℤ) = (-2 * f ^ 2) % (e.natAbs : ℤ) := by
        have hsub : (q : ℤ) = -2 * f ^ 2 + (e.natAbs : ℤ) * (e.natAbs : ℤ) := by
          rw [hef, ← he_nat]; ring
        rw [hsub, Int.add_mul_emod_self_left]
      rw [TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd, jacobiSym.mod_left' hp_congr,
        ← TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd]
      have hcop_fe : f.gcd (e.natAbs : ℤ) = 1 := by
        rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
        exact hcoprime_ef.symm
      rw [TauCeti.kroneckerSym_mul_sq (by omega : f ≠ 0) hcop_fe, ← he_nat,
        TauCeti.kroneckerSym_neg_two_of_odd (Int.odd_iff.mpr (by omega)),
        ite_eq_left (Or.inr he8)]
    obtain ⟨z, hz⟩ :=
      (TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hq2 hnot_p_dvd_e).mpr hleg_e
    refine (TauCeti.hilbertSymbol_eq_one_iff _ _).mpr ⟨z, 0, ?_⟩
    rw [ha_val, hz, sq]; ring
  · have hnot_dvd_2p : ¬ (q : ℤ) ∣ -2 * (p : ℤ) := by
      intro hdvd
      rcases (Nat.prime_iff_prime_int.mp hq_prime).dvd_or_dvd hdvd with h2 | hp_dvd
      · exact hq2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp (dvd_neg.mp h2))
          |>.resolve_left hq_prime.ne_one)
      · exact hqp ((hp.dvd_iff_eq hq_prime.ne_one).mp (Int.ofNat_dvd_left.mp hp_dvd)).symm
    by_cases hqe : (q : ℤ) ∣ e
    · have hleg_2p : legendreSym q (-2 * (p : ℤ)) = 1 := by
        obtain ⟨ke, hke⟩ := hqe
        have hcongr : ((-2 * (p : ℤ) : ℤ) : ZMod q) = ((2 * f : ℤ) : ZMod q) ^ 2 := by
          have h1 : (-2 * (p : ℤ) : ℤ) = (2 * f) ^ 2 - 2 * ((q : ℤ) * ke) ^ 2 := by
            rw [← hke, hef]; ring
          have h2 := congr_arg (Int.cast : ℤ → ZMod q) h1
          simpa using h2
        refine (legendreSym.eq_one_iff q ?_).mpr ⟨((2 * f : ℤ) : ZMod q), by rw [← sq, hcongr]⟩
        exact (CharP.intCast_eq_zero_iff (ZMod q) q (-2 * (p : ℤ))).not.mpr hnot_dvd_2p
      obtain ⟨c, hc⟩ :=
        (TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hq2 hnot_dvd_2p).mpr hleg_2p
      have hc_sq : c * c = (d_unit : ℚ_[q]) := by rw [hd_val, hc]
      have hd_ne_z : (-2 * (p : ℤ) : ℤ) ≠ 0 := by have := hp.pos; omega
      have hd_ne_q : (d_unit : ℚ_[q]) ≠ 0 := by rw [hd_val]; exact_mod_cast hd_ne_z
      have hc_ne : c ≠ 0 := fun hr ↦ hd_ne_q (by rw [← hc_sq, hr, zero_mul])
      have h2_ne : (2 : ℚ_[q]) ≠ 0 := by exact_mod_cast (by decide : (2 : ℤ) ≠ 0)
      have h2c_ne : 2 * c ≠ 0 := mul_ne_zero h2_ne hc_ne
      set xq : ℚ_[q] := ((a_unit : ℚ_[q]) + 1) * (2 : ℚ_[q])⁻¹
      set yq : ℚ_[q] := ((a_unit : ℚ_[q]) - 1) * (2 * c)⁻¹
      refine (TauCeti.hilbertSymbol_eq_one_iff _ _).mpr ⟨xq, yq, ?_⟩
      apply mul_right_cancel₀ (mul_ne_zero h2c_ne h2c_ne)
      have hid1 : xq * (2 * c) = ((a_unit : ℚ_[q]) + 1) * c := by
        dsimp [xq]; rw [mul_assoc, ← mul_assoc (2 : ℚ_[q])⁻¹, inv_mul_cancel₀ h2_ne, one_mul]
      have hid2 : yq * (2 * c) = (a_unit : ℚ_[q]) - 1 := by
        dsimp [yq]; rw [mul_assoc, inv_mul_cancel₀ h2c_ne, mul_one]
      calc
        (a_unit : ℚ_[q]) * ((2 * c) * (2 * c))
          = ((a_unit : ℚ_[q]) + 1) ^ 2 * (c * c) - (c * c) * ((a_unit : ℚ_[q]) - 1) ^ 2 := by ring
        _ = (xq * (2 * c)) ^ 2 - (d_unit : ℚ_[q]) * (yq * (2 * c)) ^ 2 := by
            rw [hid1, hid2, ← hc_sq]; ring
        _ = (xq ^ 2 - (d_unit : ℚ_[q]) * yq ^ 2) * ((2 * c) * (2 * c)) := by ring
    · have hgood := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one hq2 hnot_dvd_2p hqe
      convert hgood using 2 <;> ext <;> [exact hd_val; exact ha_val]

private lemma hilbertSymbol_padic_ternary_eq_one {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he8 : e % 8 = 3) (hf : f % 4 = 2) (ℓ : Nat.Primes) :
    TauCeti.hilbertSymbol
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom
        (Units.mk0 (-2 * (p : ℚ)) (by have := hp.pos; positivity)))
      (Units.map (algebraMap ℚ ℚ_[ℓ]).toMonoidHom
        (Units.mk0 (e : ℚ) (by exact_mod_cast he_pos.ne'))) = 1 := by
  rcases ℓ with ⟨q, hq⟩
  have : Fact q.Prime := ⟨hq⟩
  by_cases hq2 : q = 2
  · subst hq2
    have hp8 : p % 8 = 1 := by
      have := mod_sixteen_eq_one_iff_mod_eight_eq_three hef (by omega) hf |>.mpr he8; omega
    set m : ℤ := e - 2 * (p : ℤ)
    have hm_unit : IsUnit (m : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr (by dsimp [m]; omega)
    have htoZMod : PadicInt.toZModPow 3 (m : ℤ_[2]) = PadicInt.toZModPow 3 (1 : ℤ_[2]) := by
      rw [map_intCast, map_one, show m = 8 * (m / 8) + 1 by dsimp [m]; omega]
      push_cast
      simp [show (8 : ZMod (2 ^ 3)) = 0 from rfl]
    obtain ⟨z, hz⟩ : IsSquare (m : ℤ_[2]) := by
      simpa using (PadicInt.isSquare_mul_iff_toZModPow_three_eq hm_unit isUnit_one).mpr htoZMod
    refine (TauCeti.hilbertSymbol_eq_one_iff _ _).mpr ⟨(z : ℚ_[2]), 1, ?_⟩
    have hz_q : ((m : ℤ_[2]) : ℚ_[2]) = (z : ℚ_[2]) ^ 2 := by rw [hz, PadicInt.coe_mul, sq]
    have hm_q : ((m : ℤ_[2]) : ℚ_[2]) = (e : ℚ_[2]) - 2 * (p : ℚ_[2]) := by
      dsimp [m]; push_cast; ring
    rw [hm_q] at hz_q
    simp only [Units.coe_map, Units.val_mk0, one_pow, mul_one, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, eq_ratCast]
    push_cast
    linear_combination hz_q
  · exact hilbertSymbol_padic_odd_eq_one q hq2 hp hef he_pos he8 hf

/-- **Lemma 5 (primitive positive-$u$ form)**: for any prime $p$ with $p = e^2 - 2 f^2$,
$e > 0$, $e \equiv 3 \pmod 8$, and $f \equiv 2 \pmod 4$, there exists a primitive integer
solution $(u, t, s)$ with $u > 0$ and $\gcd(u, \gcd(t, s)) = 1$ to $e u^2 = t^2 + 2 p s^2$. -/
theorem exists_isPrimPosTernarySol {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he8 : e % 8 = 3) (hf : f % 4 = 2) :
    ∃ u t s : ℤ, IsPrimPosTernarySol p e u t s := by
  set d : ℚ := -2 * (p : ℚ)
  have hd_neg : d < 0 := by
    dsimp [d]; have hp_q : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos; linarith
  have hd_nsq : ¬ IsSquare d := fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]
  set d_u : ℚˣ := Units.mk0 d hd_neg.ne
  set a_u : ℚˣ := Units.mk0 (e : ℚ) (by exact_mod_cast he_pos.ne')
  obtain ⟨x, y, hxy⟩ :=
    (TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hd_nsq a_u).mpr
      ⟨fun v ↦ by
        set ℓ : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
        have hv_eq :
            (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ℓ = v :=
          Equiv.symm_apply_apply _ v
        have hsym : TauCeti.hilbertSymbol (v.unitAtFinitePlace d_u) (v.unitAtFinitePlace a_u) = 1 :=
          by rw [← hv_eq, TauCeti.hilbertSymbol_unitAtFinitePlace_rat ℓ d_u a_u]
             exact hilbertSymbol_padic_ternary_eq_one hp hef he_pos he8 hf ℓ
        obtain ⟨x, y, hxy⟩ := (TauCeti.hilbertSymbol_eq_one_iff _ _).mp hsym
        rw [IsDedekindDomain.HeightOneSpectrum.unitAtFinitePlace_apply,
          IsDedekindDomain.HeightOneSpectrum.unitAtFinitePlace_apply] at hxy
        exact ⟨x, y, hxy⟩,
      fun w ↦ by
        rcases w.isReal_or_isComplex with hw | hw
        · have hsym : TauCeti.hilbertSymbol
              (Units.map (algebraMap ℚ w.Completion).toMonoidHom d_u)
              (Units.map (algebraMap ℚ w.Completion).toMonoidHom a_u) = 1 := by
            rw [TauCeti.hilbertSymbol_completion_eq_unitAtRealPlace ⟨w, hw⟩,
              TauCeti.hilbertSymbol_unitAtRealPlace_eq_one_iff]
            right
            have hemb : NumberField.InfinitePlace.embedding_of_isReal hw (a_u : ℚ) = (e : ℝ) := by
              simp [a_u]
            rw [hemb]
            exact_mod_cast he_pos
          obtain ⟨xw, yw, hxyw⟩ := (TauCeti.hilbertSymbol_eq_one_iff _ _).mp hsym
          exact ⟨xw, yw, hxyw⟩
        · have hsym : TauCeti.hilbertSymbol
              (Units.map (algebraMap ℚ w.Completion).toMonoidHom d_u)
              (Units.map (algebraMap ℚ w.Completion).toMonoidHom a_u) = 1 :=
            TauCeti.hilbertSymbol_completion_eq_one_of_isComplex hw _ _
          obtain ⟨xw, yw, hxyw⟩ := (TauCeti.hilbertSymbol_eq_one_iff _ _).mp hsym
          exact ⟨xw, yw, hxyw⟩⟩
  set u₀ : ℤ := ((x.den * y.den : ℕ) : ℤ)
  have hu₀_pos : 0 < u₀ := by dsimp [u₀]; positivity
  set t₀ : ℤ := x.num * (y.den : ℤ)
  set s₀ : ℤ := y.num * (x.den : ℤ)
  have htern₀ : e * u₀ ^ 2 = t₀ ^ 2 + 2 * (p : ℤ) * s₀ ^ 2 := by
    have hx_eq : x * (x.den : ℚ) = x.num := Rat.mul_den_eq_num x
    have hy_eq : y * (y.den : ℚ) = y.num := Rat.mul_den_eq_num y
    have hxy' : (e : ℚ) = x ^ 2 + 2 * (p : ℚ) * y ^ 2 := by simpa [a_u, d] using hxy
    have hq : (e : ℚ) * (u₀ : ℚ) ^ 2 = (t₀ : ℚ) ^ 2 + 2 * (p : ℚ) * (s₀ : ℚ) ^ 2 := by
      dsimp [u₀, t₀, s₀]; push_cast
      calc
        (e : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) ^ 2
          = (x ^ 2 + 2 * (p : ℚ) * y ^ 2) * ((x.den : ℚ) * (y.den : ℚ)) ^ 2 := by rw [hxy']
        _ = (x * (x.den : ℚ)) ^ 2 * (y.den : ℚ) ^ 2 +
              2 * (p : ℚ) * ((y * (y.den : ℚ)) ^ 2 * (x.den : ℚ) ^ 2) := by ring
        _ = ((x.num : ℚ) * (y.den : ℚ)) ^ 2 +
              2 * (p : ℚ) * ((y.num : ℚ) * (x.den : ℚ)) ^ 2 := by rw [hx_eq, hy_eq]; ring
    exact_mod_cast hq
  set g₀ : ℕ := Int.gcd u₀ (Int.gcd t₀ s₀)
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hu₀_pos.ne')
  have hg₀_z_pos : (0 : ℤ) < (g₀ : ℤ) := Int.natCast_pos.mpr hg₀_pos
  have hg₀_u : (g₀ : ℤ) ∣ u₀ := Int.gcd_dvd_left u₀ (Int.gcd t₀ s₀)
  have hg₀_t : (g₀ : ℤ) ∣ t₀ :=
    dvd_trans (Int.gcd_dvd_right u₀ (Int.gcd t₀ s₀)) (Int.gcd_dvd_left t₀ s₀)
  have hg₀_s : (g₀ : ℤ) ∣ s₀ :=
    dvd_trans (Int.gcd_dvd_right u₀ (Int.gcd t₀ s₀)) (Int.gcd_dvd_right t₀ s₀)
  obtain ⟨u, hu⟩ := hg₀_u
  obtain ⟨t, ht⟩ := hg₀_t
  obtain ⟨s, hs⟩ := hg₀_s
  have htern_uts : e * u ^ 2 = t ^ 2 + 2 * (p : ℤ) * s ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg₀_z_pos.ne')
    calc
      (g₀ : ℤ) ^ 2 * (e * u ^ 2) = e * ((g₀ : ℤ) * u) ^ 2 := by ring
      _ = e * u₀ ^ 2 := by rw [← hu]
      _ = t₀ ^ 2 + 2 * (p : ℤ) * s₀ ^ 2 := htern₀
      _ = ((g₀ : ℤ) * t) ^ 2 + 2 * (p : ℤ) * ((g₀ : ℤ) * s) ^ 2 := by rw [ht, hs]
      _ = (g₀ : ℤ) ^ 2 * (t ^ 2 + 2 * (p : ℤ) * s ^ 2) := by ring
  refine ⟨u, t, s, isTernarySol_iff.mpr htern_uts,
    pos_of_mul_pos_right (hu ▸ hu₀_pos) hg₀_z_pos.le, ?_⟩
  set h : ℕ := Int.gcd u (Int.gcd t s)
  obtain ⟨k, hk⟩ : (g₀ * h : ℕ) ∣ g₀ := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_mul]
    exact Int.dvd_coe_gcd (hu ▸ mul_dvd_mul_left (g₀ : ℤ) (Int.gcd_dvd_left u (Int.gcd t s)))
      (Int.dvd_coe_gcd
        (ht ▸ mul_dvd_mul_left (g₀ : ℤ)
          (dvd_trans (Int.gcd_dvd_right u (Int.gcd t s)) (Int.gcd_dvd_left t s)))
        (hs ▸ mul_dvd_mul_left (g₀ : ℤ)
          (dvd_trans (Int.gcd_dvd_right u (Int.gcd t s)) (Int.gcd_dvd_right t s))))
  exact Nat.eq_one_of_mul_eq_one_right (by nlinarith [hg₀_pos] : h * k = 1)

/-- **Lemma 5 (`\label{EDZ1}`)**: if $p$ is prime with $p = e^2 - 2 f^2$, $e > 0$,
$e \equiv 3 \pmod 8$, and $f \equiv 2 \pmod 4$, then $e u^2 = t^2 + 2 p s^2$ is solvable in odd
integers $s, t, u$. -/
theorem exists_odd_isTernarySol {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he8 : e % 8 = 3) (hf : f % 4 = 2) :
    ∃ s t u : ℤ, Odd s ∧ Odd t ∧ Odd u ∧ IsTernarySol p e u t s := by
  have hp8 : p % 8 = 1 := by
    have := mod_sixteen_eq_one_iff_mod_eight_eq_three hef (by omega) hf |>.mpr he8; omega
  obtain ⟨u, t, s, hprim⟩ := exists_isPrimPosTernarySol hp hef he_pos he8 hf
  obtain ⟨hu_odd, ht_odd, hs_odd, _⟩ := odd_and_coprime_of_isPrimPosTernarySol hp hp8 he8 hprim
  exact ⟨s, t, u, hs_odd, ht_odd, hu_odd, hprim.1⟩

/-- Counterexample showing that $e > 0$ cannot be omitted in Theorem 6 (`\label{E2p1}`) of
`arXiv:2510.10295v1`: for $p = 17 \equiv 1 \pmod 8$, $e = -5 \equiv 3 \pmod 8$, and
$f = 2 \equiv 2 \pmod 4$ (`IsNormRep 17 (-5) 2`), every integer solution to
$-5 u^2 = t^2 + 34 s^2$ is $(0, 0, 0)$. -/
theorem not_exists_nonzero_isTernarySol_p17 {u t s : ℤ}
    (h : IsTernarySol 17 (-5) u t s) :
    u = 0 ∧ t = 0 ∧ s = 0 := by
  rw [isTernarySol_iff] at h
  have hpush : -5 * u ^ 2 = t ^ 2 + 34 * s ^ 2 := by simpa using h
  have hu2 : u * u = 0 := by nlinarith [mul_self_nonneg u, mul_self_nonneg t, mul_self_nonneg s]
  have ht2 : t * t = 0 := by nlinarith [mul_self_nonneg u, mul_self_nonneg t, mul_self_nonneg s]
  have hs2 : s * s = 0 := by nlinarith [mul_self_nonneg u, mul_self_nonneg t, mul_self_nonneg s]
  exact ⟨mul_self_eq_zero.mp hu2, mul_self_eq_zero.mp ht2, mul_self_eq_zero.mp hs2⟩

/-- The lowest-terms denominator $g = |e| / \gcd(|e|, |t - 2 f s|)$ of $r = (t - 2 f s) / e$. -/
def denomG (e f t s : ℤ) : ℕ := e.natAbs / Nat.gcd e.natAbs (t - 2 * f * s).natAbs

/-- Definitional formula for `denomG`. -/
theorem denomG_def (e f t s : ℤ) :
    denomG e f t s = e.natAbs / Nat.gcd e.natAbs (t - 2 * f * s).natAbs := by rfl

/-- The lowest-terms numerator $g r = (t - 2 f s) / \gcd(|e|, |t - 2 f s|)$ when $e > 0$. -/
def numGR (e f t s : ℤ) : ℤ := (t - 2 * f * s) / (Nat.gcd e.natAbs (t - 2 * f * s).natAbs : ℤ)

/-- Definitional formula for `numGR`. -/
theorem numGR_def (e f t s : ℤ) :
    numGR e f t s = (t - 2 * f * s) / (Nat.gcd e.natAbs (t - 2 * f * s).natAbs : ℤ) := by rfl

/-- Cleared-denominator integer triple $(g_u, g_r, g_s)$ solving the $C_4$ quadratic equation
$g_u^2 = e g_r^2 + 4 f g_r g_s + 2 e g_s^2$ (`\eqref{EqC4}`) with $g_u > 0$, all three coordinates
odd, and $\gcd(g_u, \gcd(g_r, g_s)) = 1$. -/
def IsC4IntTriple (e f gu gr gs : ℤ) : Prop :=
  gu ^ 2 = e * gr ^ 2 + 4 * f * gr * gs + 2 * e * gs ^ 2 ∧
    0 < gu ∧ Odd gu ∧ Odd gr ∧ Odd gs ∧ Int.gcd gu (Int.gcd gr gs) = 1

/-- Definitional formula for `IsC4IntTriple`. -/
theorem isC4IntTriple_def (e f gu gr gs : ℤ) :
    IsC4IntTriple e f gu gr gs =
      (gu ^ 2 = e * gr ^ 2 + 4 * f * gr * gs + 2 * e * gs ^ 2 ∧
        0 < gu ∧ Odd gu ∧ Odd gr ∧ Odd gs ∧ Int.gcd gu (Int.gcd gr gs) = 1) := by rfl

@[simp, grind =]
theorem isC4IntTriple_iff {e f gu gr gs : ℤ} :
    IsC4IntTriple e f gu gr gs ↔
      gu ^ 2 = e * gr ^ 2 + 4 * f * gr * gs + 2 * e * gs ^ 2 ∧
        0 < gu ∧ Odd gu ∧ Odd gr ∧ Odd gs ∧ Int.gcd gu (Int.gcd gr gs) = 1 := by rfl

/-- Lowest-terms `\eqref{EqC4}` reduction: every primitive positive-$u$ ternary solution
$(u, t, s)$ to $e u^2 = t^2 + 2 p s^2$ induces a primitive odd $C_4$ integer triple
$(g u, \mathrm{numGR}(e, f, t, s), g s)$ for $g = \mathrm{denomG}(e, f, t, s)$ with
$\gcd(p, |g u|) = 1$. -/
theorem isC4IntTriple_of_isPrimPosTernarySol {p : ℕ} {e f u t s : ℤ}
    (hp : p.Prime) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he8 : e % 8 = 3) (hf : f % 4 = 2)
    (hsol : IsPrimPosTernarySol p e u t s) :
    let g : ℤ := (denomG e f t s : ℤ)
    IsC4IntTriple e f (g * u) (numGR e f t s) (g * s) ∧
      Nat.Coprime p (g * u).natAbs ∧
      0 < denomG e f t s ∧
      ((numGR e f t s : ℚ) / (denomG e f t s : ℚ) = ((t - 2 * f * s : ℤ) : ℚ) / (e : ℚ) ∧
        (((t - 2 * f * s : ℤ) : ℚ) / (e : ℚ)).den = denomG e f t s) := by
  have hp8 : p % 8 = 1 := by
    have := mod_sixteen_eq_one_iff_mod_eight_eq_three hef (by omega) hf |>.mpr he8; omega
  obtain ⟨hu_odd, ht_odd, hs_odd, hcop_pu⟩ :=
    odd_and_coprime_of_isPrimPosTernarySol hp hp8 he8 hsol
  obtain ⟨htern, hu_pos, hprim_uts⟩ := hsol
  rw [isTernarySol_iff] at htern
  set d : ℕ := Nat.gcd e.natAbs (t - 2 * f * s).natAbs
  have he_abs_pos : 0 < e.natAbs := Int.natAbs_pos.mpr he_pos.ne'
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ he_abs_pos
  have hd_dvd_e_nat : d ∣ e.natAbs := Nat.gcd_dvd_left _ _
  have he_eq_abs : (e.natAbs : ℤ) = e := Int.ofNat_natAbs_of_nonneg he_pos.le
  have hd_dvd_num : (d : ℤ) ∣ (t - 2 * f * s) :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans Int.natAbs_dvd_self
  have hg_pos : 0 < denomG e f t s :=
    denomG_def e f t s ▸ Nat.div_pos (Nat.le_of_dvd he_abs_pos hd_dvd_e_nat) hd_pos
  set g : ℤ := (denomG e f t s : ℤ)
  have hg_z_pos : 0 < g := Int.natCast_pos.mpr hg_pos
  have hgd_eq_e : g * (d : ℤ) = e := by
    dsimp [g]; rw [denomG_def, ← Nat.cast_mul, Nat.div_mul_cancel hd_dvd_e_nat, he_eq_abs]
  set gr : ℤ := numGR e f t s
  have hgrd_eq : gr * (d : ℤ) = t - 2 * f * s := by
    dsimp [gr]; rw [numGR_def]; exact Int.ediv_mul_cancel hd_dvd_num
  have hcop_g_gr : Nat.Coprime (denomG e f t s) gr.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : denomG e f t s * d = e.natAbs := by
      rw [denomG_def]; exact Nat.div_mul_cancel hd_dvd_e_nat
    have h2 : gr.natAbs * d = (t - 2 * f * s).natAbs := by
      simpa [Int.natAbs_mul] using congr_arg Int.natAbs hgrd_eq
    have h3 : Nat.gcd (denomG e f t s) gr.natAbs * d = d := by
      rw [← Nat.gcd_mul_right, h1, h2]
    nlinarith [hd_pos]
  have hteq : e * gr + 2 * f * g * s = g * t :=
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd_pos.ne' : (d : ℤ) ≠ 0)
      (by linear_combination e * hgrd_eq + 2 * f * s * hgd_eq_e - t * hgd_eq_e)
  have hc4_eq : (g * u) ^ 2 = e * gr ^ 2 + 4 * f * gr * (g * s) + 2 * e * (g * s) ^ 2 :=
    mul_left_cancel₀ he_pos.ne' (by
      linear_combination g ^ 2 * htern - (e * gr + 2 * f * g * s + g * t) * hteq +
        2 * (g * s) ^ 2 * hef)
  have hg_odd : Odd g := by
    have he_odd : Odd e := Int.odd_iff.mpr (by omega)
    exact (Int.odd_mul.mp (hgd_eq_e.symm ▸ he_odd)).1
  have hgr_odd : Odd gr := by
    have hnum_odd : Odd (t - 2 * f * s) := ht_odd.sub_even ⟨f * s, by ring⟩
    exact (Int.odd_mul.mp (hgrd_eq.symm ▸ hnum_odd)).1
  have hprim_c4 : Int.gcd (g * u) (Int.gcd gr (g * s)) = 1 := by
    by_contra hne1
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hq_gu : (q : ℤ) ∣ g * u :=
      (Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_left _ _))).trans
        Int.natAbs_dvd_self
    have hq_grgs : (q : ℤ) ∣ (Int.gcd gr (g * s) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))
    have hq_gr : (q : ℤ) ∣ gr := dvd_trans hq_grgs (Int.gcd_dvd_left gr (g * s))
    have hq_gs : (q : ℤ) ∣ g * s := dvd_trans hq_grgs (Int.gcd_dvd_right gr (g * s))
    have hq_int := Nat.prime_iff_prime_int.mp hq_prime
    by_cases hq_g : (q : ℤ) ∣ g
    · exact hq_prime.ne_one (Nat.dvd_one.mp (hcop_g_gr.gcd_eq_one ▸
        Nat.dvd_gcd (Int.ofNat_dvd.mp hq_g) (Int.ofNat_dvd_left.mp hq_gr)))
    · have hq_u : (q : ℤ) ∣ u := (hq_int.dvd_or_dvd hq_gu).resolve_left hq_g
      have hq_s : (q : ℤ) ∣ s := (hq_int.dvd_or_dvd hq_gs).resolve_left hq_g
      have hq_t : (q : ℤ) ∣ t := (hq_int.dvd_or_dvd (hteq ▸ dvd_add
        (dvd_mul_of_dvd_right hq_gr e) (dvd_mul_of_dvd_right hq_s (2 * f * g)))).resolve_left hq_g
      have hq_uts : (q : ℤ) ∣ (Int.gcd u (Int.gcd t s) : ℤ) :=
        Int.dvd_coe_gcd hq_u (Int.dvd_coe_gcd hq_t hq_s)
      rw [hprim_uts, Nat.cast_one] at hq_uts
      exact hq_prime.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hq_uts))
  have hcop_pg : Nat.Coprime p (denomG e f t s) := by
    obtain ⟨_, hnot_p_dvd_e, _⟩ := normRep_coprime hp (by omega) hef
    exact hp.coprime_iff_not_dvd.mpr fun hpg ↦ hnot_p_dvd_e
      (hgd_eq_e ▸ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpg) (d : ℤ))
  have hcop_pgu : Nat.Coprime p (g * u).natAbs := by
    rw [Int.natAbs_mul, show g.natAbs = denomG e f t s from Int.natAbs_natCast _]
    exact hcop_pg.mul_right hcop_pu
  have hrat_eq : (gr : ℚ) / (denomG e f t s : ℚ) = ((t - 2 * f * s : ℤ) : ℚ) / (e : ℚ) := by
    have hd_q_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hgd_q : (denomG e f t s : ℚ) * (d : ℚ) = (e : ℚ) := by exact_mod_cast hgd_eq_e
    have hgrd_q : (gr : ℚ) * (d : ℚ) = ((t - 2 * f * s : ℤ) : ℚ) := by exact_mod_cast hgrd_eq
    rw [← hgd_q, ← hgrd_q, mul_div_mul_right _ _ hd_q_ne]
  have hrat_den : (((t - 2 * f * s : ℤ) : ℚ) / (e : ℚ)).den = denomG e f t s := by
    rw [← hrat_eq]
    have hden_z : (((gr : ℚ) / (g : ℚ)).den : ℤ) = g :=
      Rat.den_div_eq_of_coprime hg_z_pos
        (by simpa [g, Int.natAbs_natCast] using hcop_g_gr.symm)
    exact Int.ofNat_inj.mp (by simpa [g] using hden_z)
  exact ⟨⟨hc4_eq, mul_pos hg_z_pos hu_pos, hg_odd.mul hu_odd, hgr_odd, hg_odd.mul hs_odd,
    hprim_c4⟩, hcop_pgu, hg_pos, hrat_eq, hrat_den⟩

/-- **Theorem 6 congruence (`\label{E2p1}`, L463–465)**: for any prime $p$ with $p = e^2 - 2 f^2$,
$e > 0$, $e \equiv 3 \pmod 8$, and $f \equiv 2 \pmod 4$:
1. There always exist nonzero integers $(u, t, s)$ with $u > 0$ solving $e u^2 = t^2 + 2 p s^2$
   with $t \equiv 2 f s \pmod e$.
2. If $|e|$ is prime, then for every primitive positive-$u$ ternary solution $(u, t, s)$ there
   exists $\varepsilon_s \in \{1, -1\}$ such that $(u, t, \varepsilon_s s)$ is a primitive
   positive-$u$ ternary solution with $t \equiv 2 f (\varepsilon_s s) \pmod e$ and
   $\mathrm{denomG}(e, f, t, \varepsilon_s s) = 1$. -/
theorem exists_isTernarySol_congr_mod_e {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he8 : e % 8 = 3) (hf : f % 4 = 2) :
    (∃ u t s : ℤ, 0 < u ∧ u ≠ 0 ∧ t ≠ 0 ∧ s ≠ 0 ∧
      IsTernarySol p e u t s ∧ t ≡ 2 * f * s [ZMOD e]) ∧
    (e.natAbs.Prime → ∀ {u t s : ℤ}, IsPrimPosTernarySol p e u t s →
      ∃ ε_s ∈ ({1, -1} : Set ℤ),
        IsPrimPosTernarySol p e u t (ε_s * s) ∧
        t ≡ 2 * f * (ε_s * s) [ZMOD e] ∧
        denomG e f t (ε_s * s) = 1) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, t, s, hprim⟩ := exists_isPrimPosTernarySol hp hef he_pos he8 hf
    obtain ⟨hc4, _, _, _, _⟩ := isC4IntTriple_of_isPrimPosTernarySol hp hef he_pos he8 hf hprim
    obtain ⟨hc4_eq, hgu_pos, _, hgr_odd, hgs_odd, _⟩ := isC4IntTriple_iff.mp hc4
    set gu : ℤ := (denomG e f t s : ℤ) * u
    set gr : ℤ := numGR e f t s
    set gs : ℤ := (denomG e f t s : ℤ) * s
    set t' : ℤ := e * gr + 2 * f * gs
    have ht'_odd : Odd t' :=
      ((Int.odd_iff.mpr (by omega) : Odd e).mul hgr_odd).add_even ⟨f * gs, by ring⟩
    refine ⟨gu, t', gs, hgu_pos, hgu_pos.ne',
      fun h0 ↦ Int.not_odd_zero (h0 ▸ ht'_odd),
      fun h0 ↦ Int.not_odd_zero (h0 ▸ hgs_odd),
      isTernarySol_iff.mpr (by dsimp [t']; linear_combination e * hc4_eq - 2 * gs ^ 2 * hef),
      Int.modEq_iff_dvd.mpr ⟨-gr, by dsimp [t']; ring⟩⟩
  · intro he_prime u t s ⟨htern, hu_pos, hgcd⟩
    rw [isTernarySol_iff] at htern
    have hprod_dvd : e ∣ (t - 2 * f * s) * (t + 2 * f * s) :=
      ⟨u ^ 2 - 2 * e * s ^ 2, by linear_combination -htern - 2 * s ^ 2 * hef⟩
    have he_eq_abs : (e.natAbs : ℤ) = e := Int.ofNat_natAbs_of_nonneg he_pos.le
    have he_int_prime : Prime e := he_eq_abs ▸ Nat.prime_iff_prime_int.mp he_prime
    have hdvd_natAbs : ∀ {z : ℤ}, e ∣ z → e.natAbs ∣ z.natAbs := fun ⟨k, hk⟩ ↦
      ⟨k.natAbs, by simpa [Int.natAbs_mul] using congr_arg Int.natAbs hk⟩
    rcases he_int_prime.dvd_or_dvd hprod_dvd with hdvd_sub | hdvd_add
    · obtain ⟨k, hk⟩ := hdvd_sub
      exact ⟨1, by simp,
        by rw [one_mul]; exact ⟨isTernarySol_iff.mpr htern, hu_pos, hgcd⟩,
        by rw [one_mul, Int.modEq_iff_dvd]; exact ⟨-k, by linarith⟩,
        by rw [one_mul, denomG_def, Nat.gcd_eq_left (hdvd_natAbs ⟨k, hk⟩),
             Nat.div_self (Int.natAbs_pos.mpr he_pos.ne')]⟩
    · obtain ⟨k, hk⟩ := hdvd_add
      refine ⟨-1, by simp,
        ⟨isTernarySol_iff.mpr (by linear_combination htern), hu_pos, ?_⟩,
        Int.modEq_iff_dvd.mpr ⟨-k, by linear_combination -hk⟩, ?_⟩
      · rwa [neg_one_mul, Int.gcd_neg]
      · rw [denomG_def, show t - 2 * f * (-1 * s) = t + 2 * f * s by ring,
          Nat.gcd_eq_left (hdvd_natAbs ⟨k, hk⟩), Nat.div_self (Int.natAbs_pos.mpr he_pos.ne')]

/-- Composite-$e$ obstruction and denominator-clearing resolution (`p = 2593, e = 51, f = 2`,
`Hcf-2p.tex` L364–373): `(19, 115, 1)` and `(353, 47, 35)` have no sign making
$t \equiv 2 f s \pmod{51}$, `(75, 181, 7)` has integral $r = 3$, and clearing denominators on
`(19, 115, -1)` yields `denomG = 3`, `numGR = 7`, and the primitive odd $C_4$ triple
`(57, 7, -3)`. -/
theorem p2593_composite_e_obstruction_and_resolution :
    Nat.Prime 2593 ∧ IsNormRep 2593 51 2 ∧
      (IsPrimPosTernarySol 2593 51 19 115 1 ∧
        Int.gcd (115 - 2 * 2 * 1) 51 = 3 ∧ Int.gcd (115 + 2 * 2 * 1) 51 = 17 ∧
        ¬ (51 : ℤ) ∣ (115 - 2 * 2 * 1) ∧ ¬ (51 : ℤ) ∣ (115 + 2 * 2 * 1)) ∧
      (IsPrimPosTernarySol 2593 51 353 47 35 ∧
        ¬ (51 : ℤ) ∣ (47 - 2 * 2 * 35) ∧ ¬ (51 : ℤ) ∣ (47 + 2 * 2 * 35)) ∧
      (IsPrimPosTernarySol 2593 51 75 181 7 ∧
        denomG 51 2 181 7 = 1 ∧ numGR 51 2 181 7 = 3 ∧
        IsC4IntTriple 51 2 75 3 7) ∧
      (IsPrimPosTernarySol 2593 51 19 115 (-1) ∧
        denomG 51 2 115 (-1) = 3 ∧ numGR 51 2 115 (-1) = 7 ∧
        ((3 : ℤ) * 19, numGR 51 2 115 (-1), (3 : ℤ) * (-1)) = (57, 7, -3) ∧
        IsC4IntTriple 51 2 57 7 (-3)) := by
  simp only [isNormRep_iff, isPrimPosTernarySol_iff, isTernarySol_iff, denomG_def, numGR_def,
    isC4IntTriple_iff, Int.odd_iff]
  decide +kernel

/-- Arithmetic verification of all nine benchmark rows `(p, e, f, u, t, s, r)` of Table 2
(`Hcf-2p.tex` L339–353) for `p = 113, 257, 337, 353, 1201, 1217, 1601, 1777, 2113`. -/
theorem table2_benchmarks :
    let checkRow (p : ℕ) (e f u t s r : ℤ) : Prop :=
      p.Prime ∧ IsNormRep p e f ∧ e % 8 = 3 ∧ IsPrimPosTernarySol p e u t s ∧
        denomG e f t s = 1 ∧ numGR e f t s = r ∧ t = e * r + 2 * f * s ∧
        IsC4IntTriple e f u r s
    checkRow 113 11 2 5 7 (-1) 1 ∧ checkRow 257 35 22 11 61 (-1) 3 ∧
      checkRow 337 27 14 5 1 1 (-1) ∧ checkRow 353 19 2 7 15 (-1) 1 ∧
      checkRow 1201 43 18 37 193 (-3) 7 ∧ checkRow 1217 35 2 19 101 (-1) 3 ∧
      checkRow 1601 67 38 7 9 1 (-1) ∧ checkRow 1777 43 6 47 251 3 5 ∧
      checkRow 2113 99 62 7 25 1 (-1) := by
  let step : ∀ {p : ℕ} {e f u t s r : ℤ}, p.Prime →
      ((p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f ∧ e % 8 = 3 ∧
        e * u ^ 2 = t ^ 2 + 2 * (p : ℤ) * s ^ 2 ∧ 0 < u ∧ Int.gcd u (Int.gcd t s) = 1 ∧
        denomG e f t s = 1 ∧ numGR e f t s = r ∧ t = e * r + 2 * f * s ∧
        u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2 ∧
        u % 2 = 1 ∧ r % 2 = 1 ∧ s % 2 = 1 ∧ Int.gcd u (Int.gcd r s) = 1) →
      p.Prime ∧ IsNormRep p e f ∧ e % 8 = 3 ∧ IsPrimPosTernarySol p e u t s ∧
        denomG e f t s = 1 ∧ numGR e f t s = r ∧ t = e * r + 2 * f * s ∧ IsC4IntTriple e f u r s :=
    fun hp ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ ↦
      ⟨hp, isNormRep_iff.mpr ⟨h1, h2, h3, h4⟩, h5, ⟨h6, h7, h8⟩, h9, h10, h11,
        ⟨h12, h7, Int.odd_iff.mpr h13, Int.odd_iff.mpr h14, Int.odd_iff.mpr h15, h16⟩⟩
  refine ⟨step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide),
    step (by decide +kernel) (by rw [denomG_def, numGR_def]; decide)⟩


end Papers.arxiv_2510_10295

end
