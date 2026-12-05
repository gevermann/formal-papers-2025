module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxing Xu, Minjia Shi, Patrick Sole, "The
   covering radius of Butson Hadamard codes for the homogeneous metric", arXiv:2508.12859,
   https://arxiv.org/abs/2508.12859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_12859/README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2508_12859.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3: Exponential-Sum Representation, Cyclotomic Trace, and Bent Lower Bounds

Formalizes Section 3 of *The covering radius of Butson Hadamard codes for the homogeneous metric*
(`arXiv:2508.12859`, `main.tex:136–182`):
- **Theorem 1** (`main.tex:138–146`): Honold's character-sum formula for `homogeneousWeight`, the
  repaired prime-power CRT product formula with `ζ_{p_i^{e_i}}`, exact agreement with the literal
  `ζ_{p_i}` formula when `q` is squarefree, and a compiling counterexample at `q = 4, x = 2`
  refuting the literal `ζ_{p_i}` statement for non-squarefree `q`.
- **Lemma 2** (`\label{lemma:2}`, `main.tex:147–163`): Expressing the `φ(q)`-scaled homogeneous
  distance `d(L(v), L(w))` as `n * φ(q) - T(⟨v, w⟩)` via the canonical cyclotomic field trace
  `T : ℚ(ζ_q) →ₗ[ℚ] ℚ`.
- **Theorem 3** (`\label{thm:3}`, `main.tex:167–172`): Lower bound `r(C_H) ≥ φ(q) * (n - √n)`
  when `H ∈ BH(n, q)` admits a bent vector, proved in full generality via Galois-conjugate modulus
  preservation on `ℚ(ζ_q)`, together with the prime-power specialization
  `r(C_H) ≥ (p^(k-1) - p^(k-2)) * (n - √n)` (`q = p^k`, `k ≥ 2`).

## Main definitions

- `Papers.arxiv_2508_12859.literalTheoremOneExpr`
- `Papers.arxiv_2508_12859.cyclotomicSubfield`
- `Papers.arxiv_2508_12859.cyclotomicTrace`

## Main results

- `Papers.arxiv_2508_12859.homogeneousWeight_eq_honold_sum`
- `Papers.arxiv_2508_12859.homogeneousWeight_eq_crt_primePow_sum`
- `Papers.arxiv_2508_12859.homogeneousWeight_eq_literalTheoremOneExpr_of_squarefree`
- `Papers.arxiv_2508_12859.theorem_one_literal_counterexample`
- `Papers.arxiv_2508_12859.homogeneousDist_vecRootLog_eq_sub_trace`
- `Papers.arxiv_2508_12859.coveringRadius_butsonCode_ge_of_isBentVector`
- `Papers.arxiv_2508_12859.coveringRadius_butsonCode_primePow_ge_of_isBentVector`
-/

public section

namespace Papers.arxiv_2508_12859

open scoped BigOperators

/-! ### 1. Honold's Character Sum and Theorem 1 (`main.tex:138–146`) -/

private lemma star_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  apply mul_right_cancel₀ (ZMod.stdAddChar.val_isUnit x).ne_zero
  calc star (ZMod.stdAddChar x) * ZMod.stdAddChar x = 1 := by
        rw [RCLike.star_def, RCLike.conj_mul, AddChar.norm_apply, RCLike.ofReal_one, one_pow]
    _ = ZMod.stdAddChar (-x) * ZMod.stdAddChar x := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

private lemma sum_units_stdAddChar_im_eq_zero {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x)).im = 0 := by
  have hconj : star (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x)) =
      ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x) := by
    rw [star_sum]
    refine Finset.sum_equiv (Equiv.mulLeft (-1 : (ZMod q)ˣ)) (fun _ ↦ by simp) fun a _ ↦ ?_
    rw [star_stdAddChar]
    change ZMod.stdAddChar (-((a : ZMod q) * x)) =
      ZMod.stdAddChar ((((-1 : (ZMod q)ˣ) * a : (ZMod q)ˣ) : ZMod q) * x)
    rw [Units.val_mul, Units.val_neg, Units.val_one]
    congr 1; ring
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma dvd_val_of_mem_ideal_image {q : ℕ} [NeZero q] {x z : ZMod q}
    (hz : z ∈ Finset.image (· * x) Finset.univ) : Nat.gcd q x.val ∣ z.val := by
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
  rw [ZMod.val_mul]
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left q x.val)).mpr
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right q x.val) _)

private lemma gcd_eq_of_unit_mul_divisor {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (u : (ZMod q)ˣ) {x : ZMod q} (hx : x = (u : ZMod q) * (d : ZMod q)) :
    Nat.gcd q x.val = d := by
  have hq : 0 < q := NeZero.pos q
  have hd_gcd : Nat.gcd q ((d : ℕ) : ZMod q).val = d := by
    rw [ZMod.val_natCast]
    by_cases hlt : d < q
    · rw [Nat.mod_eq_of_lt hlt, Nat.gcd_eq_right hd]
    · have hqeq : d = q := le_antisymm (Nat.le_of_dvd hq hd) (Nat.le_of_not_lt hlt)
      subst hqeq; simp
  have hd_mem : ((d : ℕ) : ZMod q) ∈ Finset.image (· * x) Finset.univ := by
    refine Finset.mem_image.mpr ⟨(u⁻¹ : (ZMod q)ˣ), Finset.mem_univ _, ?_⟩
    rw [hx, ← mul_assoc, Units.inv_mul, one_mul]
  have hd_dvd_x : d ∣ x.val := by
    rw [hx, ZMod.val_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hd).mpr (dvd_mul_of_dvd_right ((Nat.dvd_mod_iff hd).mpr dvd_rfl) _)
  have hx_dvd_d : Nat.gcd q x.val ∣ d := by
    have h1 := dvd_val_of_mem_ideal_image hd_mem
    have h2 := Nat.dvd_gcd (Nat.gcd_dvd_left q x.val) h1
    rwa [hd_gcd] at h2
  exact Nat.dvd_antisymm hx_dvd_d (Nat.dvd_gcd hd hd_dvd_x)

private lemma sum_units_stdAddChar_eq_of_ideal_eq {q : ℕ} [NeZero q] {x y : ZMod q}
    (hxy : Finset.image (· * x) Finset.univ = Finset.image (· * y) Finset.univ) :
    ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x) =
      ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * y) := by
  obtain ⟨dx, hdx_dvd, ux, hux, hx_eq⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨dy, hdy_dvd, uy, huy, hy_eq⟩ := ZMod.eq_unit_mul_divisor y
  obtain ⟨ux', rfl⟩ := hux
  obtain ⟨uy', rfl⟩ := huy
  have hdx_eq : Nat.gcd q x.val = dx := gcd_eq_of_unit_mul_divisor hdx_dvd ux' hx_eq
  have hdy_eq : Nat.gcd q y.val = dy := gcd_eq_of_unit_mul_divisor hdy_dvd uy' hy_eq
  have hgcd_xy : Nat.gcd q x.val = Nat.gcd q y.val := by
    have hx_in : x ∈ Finset.image (· * y) Finset.univ := by
      rw [← hxy]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_mul x⟩
    have hy_in : y ∈ Finset.image (· * x) Finset.univ := by
      rw [hxy]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_mul y⟩
    exact Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_val_of_mem_ideal_image hy_in))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_val_of_mem_ideal_image hx_in))
  have hd_eq : dx = dy := hdx_eq.symm.trans (hgcd_xy.trans hdy_eq)
  subst hd_eq
  have hy_ux : y = ((uy' * ux'⁻¹ : (ZMod q)ˣ) : ZMod q) * x := by
    rw [hx_eq, hy_eq, Units.val_mul]
    calc (uy' : ZMod q) * (dx : ZMod q)
        = (uy' : ZMod q) * (1 * (dx : ZMod q)) := by rw [one_mul]
      _ = (uy' : ZMod q) * (((ux'⁻¹ : (ZMod q)ˣ) : ZMod q) * (ux' : ZMod q) * (dx : ZMod q)) := by
            rw [Units.inv_mul]
      _ = (uy' : ZMod q) * ((ux'⁻¹ : (ZMod q)ˣ) : ZMod q) * ((ux' : ZMod q) * (dx : ZMod q)) := by
            ring
  rw [hy_ux]
  refine Finset.sum_equiv (Equiv.mulRight (uy' * ux'⁻¹)).symm (fun _ ↦ by simp) fun a _ ↦ ?_
  change ZMod.stdAddChar ((a : ZMod q) * x) =
    ZMod.stdAddChar (((a * (uy' * ux'⁻¹)⁻¹ : (ZMod q)ˣ) : ZMod q) *
      (((uy' * ux'⁻¹ : (ZMod q)ˣ) : ZMod q) * x))
  rw [← mul_assoc, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]

private lemma sum_ideal_stdAddChar_eq_zero {q : ℕ} [NeZero q] {x : ZMod q} (hx : x ≠ 0) :
    ∑ y ∈ Finset.image (· * x) Finset.univ, ZMod.stdAddChar y = 0 := by
  let S := Finset.image (· * x) Finset.univ
  have hshift : S.image (· + x) = S := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      exact ⟨r + 1, by ring⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(r - 1) * x, ⟨r - 1, rfl⟩, by ring⟩
  have hmul : ZMod.stdAddChar x * ∑ y ∈ S, ZMod.stdAddChar y = ∑ y ∈ S, ZMod.stdAddChar y := by
    rw [Finset.mul_sum]
    calc ∑ y ∈ S, ZMod.stdAddChar x * ZMod.stdAddChar y
        = ∑ y ∈ S, ZMod.stdAddChar (y + x) := Finset.sum_congr rfl fun y _ ↦ by
            rw [AddChar.map_add_eq_mul, mul_comm]
      _ = ∑ z ∈ S.image (· + x), ZMod.stdAddChar z :=
            (Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)).symm
      _ = ∑ z ∈ S, ZMod.stdAddChar z := by rw [hshift]
  have hne : ZMod.stdAddChar x ≠ 1 := fun h ↦
    hx (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  have hfac : (ZMod.stdAddChar x - 1) * ∑ y ∈ S, ZMod.stdAddChar y = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- **Honold's exponential-sum formula for the homogeneous weight** (`main.tex`, Theorem 1 proof,
line 143): for any `q > 0`, `lam : ℝ`, and `x : ZMod q`,
`wt(x) = lam * (1 - (1 / φ(q)) * ∑_{a ∈ (ZMod q)ˣ} ζ_q^{a x})`. -/
theorem homogeneousWeight_eq_honold_sum {q : ℕ} [NeZero q] (lam : ℝ) (x : ZMod q) :
    (homogeneousWeight q lam x : ℂ) =
      (lam : ℂ) * (1 - (1 / (Nat.totient q : ℂ)) *
        ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x)) := by
  have hq_pos : 0 < q := NeZero.pos q
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq_pos
  have hcard_units : (Fintype.card (ZMod q)ˣ : ℝ) = (Nat.totient q : ℝ) := by
    exact_mod_cast ZMod.card_units_eq_totient q
  let w : ZMod q → ℝ := fun y ↦
    lam * (1 - (1 / (Nat.totient q : ℝ)) *
      (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * y)).re)
  have hw_is : IsHomogeneousWeight q lam w := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [w, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Complex.natCast_re, hcard_units]
      field_simp
      ring
    · intro y₁ y₂ hy
      dsimp only [w]
      rw [sum_units_stdAddChar_eq_of_ideal_eq hy]
    · intro y hy
      let S := Finset.image (· * y) Finset.univ
      have hre_sum : ∑ z ∈ S, (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * z)).re = 0 := by
        rw [← Complex.re_sum, Finset.sum_comm]
        have hinner : ∀ a : (ZMod q)ˣ,
            ∑ z ∈ S, ZMod.stdAddChar ((a : ZMod q) * z) = 0 := fun a ↦ by
          have himg : S.image (fun z ↦ (a : ZMod q) * z) = S := by
            ext u
            simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
            constructor
            · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
              exact ⟨(a : ZMod q) * r, by ring⟩
            · rintro ⟨r, rfl⟩
              exact ⟨((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (r * y),
                ⟨((a⁻¹ : (ZMod q)ˣ) : ZMod q) * r, by ring⟩,
                by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
          have hinj : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
              (a : ZMod q) * z₁ = (a : ZMod q) * z₂ → z₁ = z₂ := fun z₁ _ z₂ _ h ↦ by
            have h' := congrArg (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * ·) h
            simpa [← mul_assoc] using h'
          calc ∑ z ∈ S, ZMod.stdAddChar ((a : ZMod q) * z)
              = ∑ u ∈ S.image (fun z ↦ (a : ZMod q) * z), ZMod.stdAddChar u :=
                  (Finset.sum_image hinj).symm
            _ = ∑ u ∈ S, ZMod.stdAddChar u := by rw [himg]
            _ = 0 := sum_ideal_stdAddChar_eq_zero hy
        simp [hinner]
      change ∑ z ∈ S, w z = lam * (S.card : ℝ)
      simp only [w, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hre_sum, mul_zero, sub_zero]
      ring
  have hw_eq := congrFun hw_is.eq_homogeneousWeight x
  have hsum_real : (∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x)) =
      (((∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using sum_units_stdAddChar_im_eq_zero x)
  rw [← hw_eq]
  dsimp only [w]
  rw [hsum_real]
  push_cast
  rfl

/-- Kluyver's Ramanujan-sum identity: for `q > 0` and `x : ZMod q`,
`∑_{a ∈ (ZMod q)ˣ} ζ_q^{a x} = φ(q) - wt_{φ(q)}(x)`. -/
theorem sum_units_stdAddChar_eq_totient_sub_weight {q : ℕ} [NeZero q] (x : ZMod q) :
    ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x) =
      ((Nat.totient q : ℝ) - homogeneousWeight q (Nat.totient q : ℝ) x : ℝ) := by
  have h := homogeneousWeight_eq_honold_sum (q := q) (Nat.totient q : ℝ) x
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [Complex.ofReal_natCast] at h
  have hsimp : (homogeneousWeight q (Nat.totient q : ℝ) x : ℂ) =
      (Nat.totient q : ℂ) - ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x) := by
    rw [h]
    field_simp
  rw [Complex.ofReal_sub, Complex.ofReal_natCast, hsimp]
  ring

private lemma stdAddChar_sum_eq_prod {α : Type*} {q : ℕ} [NeZero q]
    (s : Finset α) (f : α → ZMod q) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **Repaired Theorem 1** (`main.tex:138–146`): using the prime-power roots of unity
`ζ_{p_i^{e_i}}` in the prime-power decomposition `q = ∏_{p ∈ q.primeFactors} p^{e_p}` (correcting
the missing exponent `e_i` in `main.tex:139`), the homogeneous weight on `ZMod q` satisfies
`wt(x) = λ * (1 - (1 / φ(q)) * ∑_{a ∈ (ZMod q)ˣ} ∏_{p ∣ q} ζ_{p^{e_p}}^{a_p x_p})`. -/
theorem homogeneousWeight_eq_crt_primePow_sum {q : ℕ} [NeZero q] (lam : ℝ) (x : ZMod q) :
    (homogeneousWeight q lam x : ℂ) =
      (lam : ℂ) * (1 - (1 / (Nat.totient q : ℂ)) *
        ∑ a : (ZMod q)ˣ, ∏ p ∈ q.primeFactors,
          Complex.zetaRoot (p ^ q.factorization p) ^ ((a : ZMod q).val * x.val)) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq_pos : 0 < q := NeZero.pos q
  let M : ℕ → ℕ := fun p ↦ q / p ^ q.factorization p
  let c : ℕ := ∑ p ∈ q.primeFactors, M p
  have hcop : c.Coprime q := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hr_q : r ∣ q := dvd_trans hr_dvd (Nat.gcd_dvd_left q c)
    have hr_c : r ∣ c := dvd_trans hr_dvd (Nat.gcd_dvd_right q c)
    have hr_mem : r ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_q, hq0⟩
    have hr_other : ∀ p ∈ q.primeFactors.erase r, r ∣ M p := fun p hp ↦ by
      obtain ⟨hpr, hp_mem⟩ := Finset.mem_erase.mp hp
      have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
      have hp_dvd : p ^ q.factorization p ∣ q := Nat.ordProj_dvd q p
      have hcop_rp : r.Coprime (p ^ q.factorization p) :=
        (hr_prime.coprime_iff_not_dvd.mpr fun h ↦
          hpr ((Nat.prime_dvd_prime_iff_eq hr_prime hp_prime).mp h).symm).pow_right _
      have hr_mul : r ∣ p ^ q.factorization p * M p := by
        rwa [Nat.mul_div_cancel' hp_dvd]
      exact hcop_rp.dvd_of_dvd_mul_left hr_mul
    have hr_sum_other : r ∣ ∑ p ∈ q.primeFactors.erase r, M p :=
      Finset.dvd_sum hr_other
    have hsplit : M r + ∑ p ∈ q.primeFactors.erase r, M p = c :=
      Finset.add_sum_erase q.primeFactors M hr_mem
    have hr_Mr : r ∣ M r := (Nat.dvd_add_left hr_sum_other).mp (hsplit.symm ▸ hr_c)
    have hpow_succ : r ^ (q.factorization r + 1) ∣ q := by
      have hmul := Nat.mul_dvd_mul_left (r ^ q.factorization r) hr_Mr
      rwa [← pow_succ, Nat.mul_div_cancel' (Nat.ordProj_dvd q r)] at hmul
    exact (Nat.pow_succ_factorization_not_dvd hq0 hr_prime) hpow_succ
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime c hcop
  have hprod_eq : ∀ a : (ZMod q)ˣ,
      ∏ p ∈ q.primeFactors,
        Complex.zetaRoot (p ^ q.factorization p) ^ ((a : ZMod q).val * x.val) =
        ZMod.stdAddChar (((u * a : (ZMod q)ˣ) : ZMod q) * x) := fun a ↦ by
    have hterm : ∀ p ∈ q.primeFactors,
        Complex.zetaRoot (p ^ q.factorization p) ^ ((a : ZMod q).val * x.val) =
          ZMod.stdAddChar (N := q) (((M p * ((a : ZMod q).val * x.val) : ℕ) : ZMod q)) := by
      intro p hp
      have hp_dvd : p ^ q.factorization p ∣ q := Nat.ordProj_dvd q p
      have hpm_eq : p ^ q.factorization p * M p = q := Nat.mul_div_cancel' hp_dvd
      have hpm_ne : (p ^ q.factorization p : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.pos_of_dvd_of_pos hp_dvd hq_pos).ne'
      have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
      rw [← Complex.zetaRoot_pow_nat_eq_stdAddChar, Complex.zetaRoot_def, Complex.zetaRoot_def,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      have hpm_c : (p ^ q.factorization p : ℂ) * (M p : ℂ) = (q : ℂ) := by exact_mod_cast hpm_eq
      have hM_ne : (M p : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hq_pos hp_dvd)
          (Nat.pos_of_dvd_of_pos hp_dvd hq_pos)).ne'
      push_cast
      rw [← hpm_c]
      field_simp
    rw [Finset.prod_congr rfl hterm, ← stdAddChar_sum_eq_prod]
    congr 1
    simp only [Nat.cast_mul, ← Finset.sum_mul, ← Nat.cast_sum]
    have hu_val : ((u : ZMod q)) = (c : ZMod q) := ZMod.coe_unitOfCoprime c hcop
    rw [Units.val_mul, hu_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_assoc]
  rw [homogeneousWeight_eq_honold_sum]
  congr 3
  rw [Finset.sum_congr rfl fun a _ ↦ hprod_eq a]
  refine Finset.sum_equiv (Equiv.mulLeft u).symm (fun _ ↦ by simp) fun a _ ↦ ?_
  change ZMod.stdAddChar ((a : ZMod q) * x) =
    ZMod.stdAddChar (((u * (u⁻¹ * a) : (ZMod q)ˣ) : ZMod q) * x)
  rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- The literal right-hand side written in `main.tex:139`, which uses the `p`-th root `ζ_p`
rather than the prime-power root `ζ_{p^{e_p}}` in the prime factorization of `q`. -/
noncomputable def literalTheoremOneExpr (q : ℕ) [NeZero q] (lam : ℝ) (x : ZMod q) : ℂ :=
  (lam : ℂ) * (1 - (1 / (Nat.totient q : ℂ)) *
    ∑ a : (ZMod q)ˣ, ∏ p ∈ q.primeFactors,
      Complex.zetaRoot p ^ ((a : ZMod q).val * x.val))

/-- When `q > 0` is squarefree (every exponent `e_i = 1`), the literal formula of `main.tex:139`
agrees with `homogeneousWeight q lam x`. -/
theorem homogeneousWeight_eq_literalTheoremOneExpr_of_squarefree {q : ℕ} [NeZero q]
    (hsq : Squarefree q) (lam : ℝ) (x : ZMod q) :
    (homogeneousWeight q lam x : ℂ) = literalTheoremOneExpr q lam x := by
  rw [homogeneousWeight_eq_crt_primePow_sum, literalTheoremOneExpr]
  congr 3
  refine Finset.sum_congr rfl fun a _ ↦ Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
  have hfac_pos : 0 < q.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime (NeZero.ne q) hp_dvd
  have hfac_le : q.factorization p ≤ 1 := by
    by_contra hgt
    have hsq_dvd : p * p ∣ q := by
      have : p ^ 2 ∣ q := dvd_trans (Nat.pow_dvd_pow p (by omega)) (Nat.ordProj_dvd q p)
      rwa [sq] at this
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hsq p hsq_dvd))
  have hfac_eq : q.factorization p = 1 := by omega
  rw [hfac_eq, pow_one]

/-- **Counterexample to the literal statement of Theorem 1** (`main.tex:139`): for `q = 4 = 2^2`,
`x = 2 ∈ ZMod 4`, and any `lam > 0`, `literalTheoremOneExpr 4 lam 2 = 0` whereas
`homogeneousWeight 4 lam 2 = 2 * lam ≠ 0` (and for `lam = 1`, the weight is `2`). -/
theorem theorem_one_literal_counterexample {lam : ℝ} (hlam : 0 < lam) :
    literalTheoremOneExpr 4 lam (2 : ZMod 4) = 0 ∧
      homogeneousWeight 4 lam (2 : ZMod 4) = 2 * lam ∧
      (homogeneousWeight 4 lam (2 : ZMod 4) : ℂ) ≠ literalTheoremOneExpr 4 lam (2 : ZMod 4) := by
  have hpf : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 (by decide),
      Nat.Prime.primeFactors Nat.prime_two]
  have hzeta2 : Complex.zetaRoot 2 = -1 := by
    rw [Complex.zetaRoot_def,
      show (2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  have hlit : literalTheoremOneExpr 4 lam (2 : ZMod 4) = 0 := by
    rw [literalTheoremOneExpr, hpf]
    have hterm : ∀ a : (ZMod 4)ˣ,
        ∏ p ∈ ({2} : Finset ℕ), Complex.zetaRoot p ^ ((a : ZMod 4).val * (2 : ZMod 4).val) = 1 := by
      intro a
      rw [Finset.prod_singleton, hzeta2, show (2 : ZMod 4).val = 2 by rfl, mul_comm, pow_mul]
      norm_num
    rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient 4]
    have hphi4 : Nat.totient 4 = 2 := by decide
    rw [hphi4]
    norm_num
  have hwt : homogeneousWeight 4 lam (2 : ZMod 4) = 2 * lam := by
    rw [homogeneousWeight_eq_of_ne_zero (by decide)]
    have hm : 4 / Nat.gcd 4 (2 : ZMod 4).val = 2 := by decide
    rw [hm, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
      Nat.totient_prime Nat.prime_two]
    norm_num
    ring
  refine ⟨hlit, hwt, ?_⟩
  rw [hlit, hwt]
  exact_mod_cast (by linarith : 2 * lam ≠ 0)

/-! ### 2. Cyclotomic Subfield Trace and Lemma 2 (`main.tex:147–163`) -/

/-- The `q`-th cyclotomic subfield `ℚ(ζ_q)` as an intermediate field of `ℂ / ℚ`. -/
noncomputable def cyclotomicSubfield (q : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.zetaRoot q}

/-- The canonical field trace `T : ℚ(ζ_q) →ₗ[ℚ] ℚ` (`main.tex`, Lemma 2). -/
noncomputable def cyclotomicTrace (q : ℕ) : cyclotomicSubfield q →ₗ[ℚ] ℚ :=
  Algebra.trace ℚ (cyclotomicSubfield q)

private lemma isCyclotomicExtension_cyclotomicSubfield {q : ℕ} [NeZero q] :
    IsCyclotomicExtension {q} ℚ (cyclotomicSubfield q) :=
  (Complex.isPrimitiveRoot_zetaRoot (NeZero.ne q)).intermediateField_adjoin_isCyclotomicExtension
    (K := ℚ) (L := ℂ)

/-- Every `q`-th root of unity in `ℂ` lies in `cyclotomicSubfield q`. -/
theorem mem_cyclotomicSubfield_of_pow_eq_one {q : ℕ} [NeZero q] {z : ℂ} (hz : z ^ q = 1) :
    z ∈ cyclotomicSubfield q := by
  obtain ⟨a, rfl⟩ := (Complex.pow_eq_one_iff_exists_zmod q).mp hz
  rw [← ZMod.natCast_zmod_val a, ← Complex.zetaRoot_pow_nat_eq_stdAddChar]
  exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) a.val

/-- The Hermitian inner product `v ⬝ᵥ star w` of two vectors of `q`-th roots of unity lies in
`cyclotomicSubfield q`. -/
theorem hermitianInner_mem_cyclotomicSubfield {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    {v w : ι → ℂ} (hv : ∀ i, v i ^ q = 1) (hw : ∀ i, w i ^ q = 1) :
    v ⬝ᵥ star w ∈ cyclotomicSubfield q := by
  rw [dotProduct]
  refine sum_mem fun i _ ↦ mul_mem (mem_cyclotomicSubfield_of_pow_eq_one (hv i)) ?_
  refine mem_cyclotomicSubfield_of_pow_eq_one ?_
  rw [Pi.star_apply, ← star_pow, hw i, star_one]

/-- On a `q`-th root of unity `z ∈ ℚ(ζ_q)`, the cyclotomic trace equals the sum
`∑_{a ∈ (ZMod q)ˣ} z^{a.val}`. -/
theorem cyclotomicTrace_of_pow_eq_one {q : ℕ} [NeZero q] (z : cyclotomicSubfield q)
    (hz : (z : ℂ) ^ q = 1) :
    ((cyclotomicTrace q z : ℚ) : ℂ) =
      ∑ a : (ZMod q)ˣ, (z : ℂ) ^ (a : ZMod q).val := by
  have : IsCyclotomicExtension {q} ℚ (cyclotomicSubfield q) :=
    isCyclotomicExtension_cyclotomicSubfield
  have : FiniteDimensional ℚ (cyclotomicSubfield q) :=
    IsCyclotomicExtension.finiteDimensional {q} ℚ (cyclotomicSubfield q)
  have : IsGalois ℚ (cyclotomicSubfield q) :=
    IsCyclotomicExtension.isGalois {q} ℚ (cyclotomicSubfield q)
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos q)
  let e : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q) ≃* (ZMod q)ˣ :=
    IsCyclotomicExtension.autEquivPow (cyclotomicSubfield q) hirr
  have htr : ((cyclotomicTrace q z : ℚ) : ℂ) =
      ∑ σ : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q), (σ z : ℂ) := by
    have h := trace_eq_sum_automorphisms (K := ℚ) (L := cyclotomicSubfield q) z
    have hcoe := congrArg (fun x : cyclotomicSubfield q ↦ (x : ℂ)) h
    simpa [cyclotomicTrace, IntermediateField.coe_sum] using hcoe
  have hz_sub : z ^ q = 1 := Subtype.ext (by simpa using hz)
  rw [htr]
  refine Finset.sum_equiv e.toEquiv (fun _ ↦ by simp) fun σ _ ↦ ?_
  have hσ := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one
    (L := cyclotomicSubfield q) hirr σ hz_sub
  have hcoe := congrArg (fun x : cyclotomicSubfield q ↦ (x : ℂ)) hσ
  simpa [e] using hcoe

/-- On `ZMod.stdAddChar x ∈ ℚ(ζ_q)`, the cyclotomic trace equals the Ramanujan sum
`∑_{a ∈ (ZMod q)ˣ} ZMod.stdAddChar (a * x)`. -/
theorem cyclotomicTrace_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    ((cyclotomicTrace q ⟨ZMod.stdAddChar x,
      mem_cyclotomicSubfield_of_pow_eq_one
        ((Complex.pow_eq_one_iff_exists_zmod q).mpr ⟨x, rfl⟩)⟩ : ℚ) : ℂ) =
      ∑ a : (ZMod q)ˣ, ZMod.stdAddChar ((a : ZMod q) * x) := by
  rw [cyclotomicTrace_of_pow_eq_one _ ((Complex.pow_eq_one_iff_exists_zmod q).mpr ⟨x, rfl⟩)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- **Lemma 2** (`\label{lemma:2}`, `main.tex:147–163`): for `v, w ∈ ⟨ζ_q⟩^n`, the `φ(q)`-scaled
homogeneous distance between `L(v)` and `L(w)` satisfies
`d(L(v), L(w)) = n * φ(q) - T(⟨v, w⟩)`. -/
theorem homogeneousDist_vecRootLog_eq_sub_trace {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    {v w : ι → ℂ} (hv : ∀ i, v i ^ q = 1) (hw : ∀ i, w i ^ q = 1) :
    homogeneousDist q (Nat.totient q : ℝ) (Complex.vecRootLog q v) (Complex.vecRootLog q w) =
      (Fintype.card ι : ℝ) * (Nat.totient q : ℝ) -
        (cyclotomicTrace q ⟨v ⬝ᵥ star w, hermitianInner_mem_cyclotomicSubfield hv hw⟩ : ℝ) := by
  apply Complex.ofReal_injective
  have hterm : ∀ i : ι,
      (homogeneousWeight q (Nat.totient q : ℝ)
        (Complex.vecRootLog q v i - Complex.vecRootLog q w i) : ℂ) =
        (Nat.totient q : ℂ) -
          (cyclotomicTrace q ⟨v i * star (w i),
            mul_mem (mem_cyclotomicSubfield_of_pow_eq_one (hv i))
              (mem_cyclotomicSubfield_of_pow_eq_one
                (by rw [← star_pow, hw i, star_one]))⟩ : ℂ) := fun i ↦ by
    have hchar : ZMod.stdAddChar (Complex.vecRootLog q v i - Complex.vecRootLog q w i) =
        v i * star (w i) := by
      rw [Complex.vecRootLog_apply, Complex.vecRootLog_apply, sub_eq_add_neg,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
        Complex.stdAddChar_rootLog (hv i), Complex.stdAddChar_rootLog (hw i),
        Complex.star_eq_inv_of_pow_eq_one (NeZero.ne q) (hw i)]
    have htr := cyclotomicTrace_stdAddChar (q := q)
      (Complex.vecRootLog q v i - Complex.vecRootLog q w i)
    have hsub_eq : (⟨ZMod.stdAddChar (Complex.vecRootLog q v i - Complex.vecRootLog q w i),
        mem_cyclotomicSubfield_of_pow_eq_one
          ((Complex.pow_eq_one_iff_exists_zmod q).mpr ⟨_, rfl⟩)⟩ : cyclotomicSubfield q) =
        ⟨v i * star (w i), mul_mem (mem_cyclotomicSubfield_of_pow_eq_one (hv i))
          (mem_cyclotomicSubfield_of_pow_eq_one (by rw [← star_pow, hw i, star_one]))⟩ :=
      Subtype.ext hchar
    rw [hsub_eq] at htr
    have hhon := homogeneousWeight_eq_honold_sum (q := q) (Nat.totient q : ℝ)
      (Complex.vecRootLog q v i - Complex.vecRootLog q w i)
    have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    rw [hhon, Complex.ofReal_natCast, ← htr]
    field_simp
  have hsum_sub : (⟨v ⬝ᵥ star w, hermitianInner_mem_cyclotomicSubfield hv hw⟩ :
      cyclotomicSubfield q) =
      ∑ i : ι, ⟨v i * star (w i), mul_mem (mem_cyclotomicSubfield_of_pow_eq_one (hv i))
        (mem_cyclotomicSubfield_of_pow_eq_one (by rw [← star_pow, hw i, star_one]))⟩ := by
    apply Subtype.ext
    simp [dotProduct]
  rw [homogeneousDist_eq_vecHomogeneousWeight, vecHomogeneousWeight_eq_sum, Complex.ofReal_sum]
  simp_rw [Pi.sub_apply, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [hsum_sub, map_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Rat.cast_sum, Complex.ofReal_sum]
  simp

/-! ### 3. Galois Modulus Preservation and Theorem 3 (`main.tex:167–172`) -/

/-- If `z ∈ ℚ(ζ_q)` has squared complex modulus equal to a natural number `m` (`‖z‖ = √m`),
then every Galois conjugate `σ z` has modulus `√m`, and hence `|T(z)| ≤ φ(q) * √m`. -/
theorem abs_cyclotomicTrace_le_of_norm_eq_sqrt {q m : ℕ} [NeZero q]
    (z : cyclotomicSubfield q) (hz : ‖(z : ℂ)‖ = Real.sqrt m) :
    |(cyclotomicTrace q z : ℝ)| ≤ (Nat.totient q : ℝ) * Real.sqrt m := by
  have : IsCyclotomicExtension {q} ℚ (cyclotomicSubfield q) :=
    isCyclotomicExtension_cyclotomicSubfield
  have : FiniteDimensional ℚ (cyclotomicSubfield q) :=
    IsCyclotomicExtension.finiteDimensional {q} ℚ (cyclotomicSubfield q)
  have : IsGalois ℚ (cyclotomicSubfield q) :=
    IsCyclotomicExtension.isGalois {q} ℚ (cyclotomicSubfield q)
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos q)
  let e : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q) ≃* (ZMod q)ˣ :=
    IsCyclotomicExtension.autEquivPow (cyclotomicSubfield q) hirr
  obtain ⟨conjAut, hconjAut⟩ :
      ∃ σ : cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q, e σ = -1 :=
    ⟨e.symm (-1), e.apply_symm_apply (-1)⟩
  have hconj_eq : ∀ w : cyclotomicSubfield q, (conjAut w : ℂ) = star (w : ℂ) := by
    intro ⟨w, hw⟩
    refine IntermediateField.adjoin_induction ℚ (s := {Complex.zetaRoot q})
      (motive := fun x hx ↦
        (conjAut (⟨x, hx⟩ : cyclotomicSubfield q) : ℂ) = star x)
      ?_ ?_ ?_ ?_ ?_ hw
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      let ζK : cyclotomicSubfield q := ⟨Complex.zetaRoot q,
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
      have hζ_pow : ζK ^ q = 1 :=
        Subtype.ext (by simpa [ζK] using Complex.zetaRoot_pow_eq_one (NeZero.ne q))
      have hact := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one
        (L := cyclotomicSubfield q) hirr conjAut hζ_pow
      have hval : (e conjAut : ZMod q) = (-1 : ZMod q) := by
        rw [hconjAut]; rfl
      have hcoe := congrArg (fun t : cyclotomicSubfield q ↦ (t : ℂ)) hact
      change (conjAut ζK : ℂ) = star (Complex.zetaRoot q)
      rw [hcoe]
      change (Complex.zetaRoot q) ^ (e conjAut : ZMod q).val = star (Complex.zetaRoot q)
      rw [hval, Complex.zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val,
        ← star_stdAddChar (1 : ZMod q), ← Nat.cast_one (R := ZMod q),
        ← Complex.zetaRoot_pow_nat_eq_stdAddChar, pow_one]
    · intro r
      have hr : (⟨algebraMap ℚ ℂ r, IntermediateField.algebraMap_mem _ r⟩ :
          cyclotomicSubfield q) = algebraMap ℚ (cyclotomicSubfield q) r := rfl
      rw [hr, AlgEquiv.commutes]
      simp
    · intro x y hx hy ihx ihy
      have hadd : (⟨x + y, add_mem hx hy⟩ : cyclotomicSubfield q) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [hadd, map_add, IntermediateField.coe_add, ihx, ihy, star_add]
    · intro x hx ihx
      have hinv : (⟨x⁻¹, inv_mem hx⟩ : cyclotomicSubfield q) =
          (⟨x, hx⟩ : cyclotomicSubfield q)⁻¹ := rfl
      rw [hinv, map_inv₀, IntermediateField.coe_inv, ihx, star_inv₀]
    · intro x y hx hy ihx ihy
      have hmul : (⟨x * y, mul_mem hx hy⟩ : cyclotomicSubfield q) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [hmul, map_mul, IntermediateField.coe_mul, ihx, ihy, star_mul, mul_comm]
  have hnorm_sq : z * conjAut z = (m : cyclotomicSubfield q) := by
    apply Subtype.ext
    push_cast
    rw [hconj_eq z, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz,
      Real.sq_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
  have hcomm : ∀ σ : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q),
      σ (conjAut z) = conjAut (σ z) := fun σ ↦ by
    have hmul : σ * conjAut = conjAut * σ := by
      apply e.injective
      rw [map_mul, map_mul, mul_comm]
    exact congrFun (congrArg DFunLike.coe hmul) z
  have hσ_norm : ∀ σ : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q),
      ‖(σ z : ℂ)‖ = Real.sqrt m := fun σ ↦ by
    have hsq : ‖(σ z : ℂ)‖ ^ 2 = (m : ℝ) := by
      have h1 : (σ z : ℂ) * star (σ z : ℂ) = (m : ℂ) := by
        rw [← hconj_eq (σ z), ← hcomm σ, ← IntermediateField.coe_mul, ← map_mul, hnorm_sq,
          map_natCast]
        exact map_natCast (cyclotomicSubfield q).val m
      have hre := congrArg Complex.re h1
      rwa [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.natCast_re] at hre
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have htr_eq : ((cyclotomicTrace q z : ℚ) : ℂ) =
      ∑ σ : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q), (σ z : ℂ) := by
    have h := trace_eq_sum_automorphisms (K := ℚ) (L := cyclotomicSubfield q) z
    have hcoe := congrArg (fun x : cyclotomicSubfield q ↦ (x : ℂ)) h
    simpa [cyclotomicTrace, IntermediateField.coe_sum] using hcoe
  have htr_norm : |(cyclotomicTrace q z : ℝ)| = ‖((cyclotomicTrace q z : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [htr_norm, htr_eq]
  have hcard : (Fintype.card (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q) : ℝ) =
      (Nat.totient q : ℝ) := by
    rw [Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient]
  calc ‖∑ σ : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q), (σ z : ℂ)‖
      ≤ ∑ σ : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q), ‖(σ z : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ _σ : (cyclotomicSubfield q ≃ₐ[ℚ] cyclotomicSubfield q), Real.sqrt m :=
        Finset.sum_congr rfl fun σ _ ↦ hσ_norm σ
    _ = (Nat.totient q : ℝ) * Real.sqrt m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-- **Theorem 3** (`\label{thm:3}`, `main.tex:167–172`): if `H ∈ BH(n, q)` admits a bent vector
`v` (for any `q > 0` and nonempty finite index type `ι`), then the `φ(q)`-scaled homogeneous
covering radius of `C_H` satisfies `r(C_H) ≥ φ(q) * (n - √n)`. -/
theorem coveringRadius_butsonCode_ge_of_isBentVector {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q : ℕ} {H : Matrix ι ι ℂ} {v : ι → ℂ} (hv : IsBentVector q H v) :
    (Nat.totient q : ℝ) * ((Fintype.card ι : ℝ) - Real.sqrt (Fintype.card ι)) ≤
      homogeneousCoveringRadius q (Nat.totient q : ℝ) (butsonCode q H) := by
  have : NeZero q := hv.isButson.neZero_phase
  let u : ι → ℂ := star v
  have hu_pow : ∀ j : ι, u j ^ q = 1 := fun j ↦ by
    dsimp only [u]
    rw [Pi.star_apply, ← star_pow, hv.pow_eq_one j, star_one]
  refine le_homogeneousCoveringRadius_of_forall_le (Nat.totient q : ℝ) (butsonCode_nonempty q H)
    (Complex.vecRootLog q u) fun c hc ↦ ?_
  obtain ⟨r, α, rfl⟩ := mem_butsonCode.mp hc
  let w : ι → ℂ := fun j ↦ H r j * ZMod.stdAddChar α
  have hw_pow : ∀ j : ι, w j ^ q = 1 := fun j ↦ by
    rw [mul_pow, hv.isButson.pow_eq_one r j, one_mul,
      (Complex.pow_eq_one_iff_exists_zmod q).mpr ⟨α, rfl⟩]
  have hw_log : Complex.vecRootLog q w = Matrix.butsonLog q H r + Function.const ι α := by
    ext j
    simp only [Complex.vecRootLog_apply, w, Pi.add_apply, Matrix.butsonLog_apply,
      Function.const_apply]
    rw [Complex.rootLog_mul (hv.isButson.pow_eq_one r j)
      ((Complex.pow_eq_one_iff_exists_zmod q).mpr ⟨α, rfl⟩), Complex.rootLog_stdAddChar]
  rw [← hw_log, homogeneousDist_vecRootLog_eq_sub_trace hu_pow hw_pow]
  let z : cyclotomicSubfield q := ⟨u ⬝ᵥ star w, hermitianInner_mem_cyclotomicSubfield hu_pow hw_pow⟩
  have hz_eq : (z : ℂ) = star (ZMod.stdAddChar α * Matrix.mulVec H v r) := by
    simp only [z, u, w, dotProduct, Matrix.mulVec, Pi.star_apply, star_mul, star_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hz_norm : ‖(z : ℂ)‖ = Real.sqrt (Fintype.card ι) := by
    rw [hz_eq, norm_star, norm_mul, AddChar.norm_apply, one_mul, hv.norm_mulVec r]
  have htr_le : (cyclotomicTrace q z : ℝ) ≤ (Nat.totient q : ℝ) * Real.sqrt (Fintype.card ι) :=
    (le_abs_self _).trans (abs_cyclotomicTrace_le_of_norm_eq_sqrt z hz_norm)
  linarith

/-- **Theorem 3, prime-power specialization** (`\label{thm:3}`, `main.tex:168`): when `q = p ^ k`
for prime `p` and `k ≥ 2`, if `H ∈ BH(n, p ^ k)` admits a bent vector, then under the Heng–Yue
scaling `λ = p ^ (k - 1) - p ^ (k - 2)` we have
`r(C_H) ≥ (p ^ (k - 1) - p ^ (k - 2)) * (n - √n)`. -/
theorem coveringRadius_butsonCode_primePow_ge_of_isBentVector {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {H : Matrix ι ι ℂ} {v : ι → ℂ} (hv : IsBentVector (p ^ k) H v) :
    ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) * ((Fintype.card ι : ℝ) - Real.sqrt (Fintype.card ι)) ≤
      homogeneousCoveringRadius (p ^ k) ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2))
        (butsonCode (p ^ k) H) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hmain := coveringRadius_butsonCode_ge_of_isBentVector hv
  have hphi : (Nat.totient (p ^ k) : ℝ) = (p : ℝ) * ((p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2)) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < k), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.one_le, Nat.cast_one]
    have hpow : (p : ℝ) ^ (k - 1) = (p : ℝ) * (p : ℝ) ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    rw [hpow]; ring
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hscale : (p : ℝ) ^ (k - 1) - (p : ℝ) ^ (k - 2) =
      (1 / (p : ℝ)) * (Nat.totient (p ^ k) : ℝ) := by
    rw [hphi]; field_simp
  rw [hscale, homogeneousCoveringRadius_mul_lam (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hmain (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
  linarith

end Papers.arxiv_2508_12859
