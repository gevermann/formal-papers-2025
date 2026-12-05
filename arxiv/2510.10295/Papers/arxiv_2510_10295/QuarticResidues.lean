module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/


public import PaperLib.NumberTheory.LegendreSymbol.KroneckerReciprocity
import PaperLib.NumberTheory.Zsqrtd.GaussDivision
import Mathlib.FieldTheory.Finite.Basic

/-!
# Norm Representations and Rational Quartic Residue Symbols for $\mathbb{Q}(\sqrt{2p})$

This module formalizes the binary norm representations $p = e^2 - 2 f^2$ and the rational quartic
residue symbols $(2 / p)_4$ and $(p / 2)_4$ (including Lemma 3 and its sharp sign-repaired form
together with explicit counterexamples) for primes $p \equiv 1 \pmod{8}$.

## Main declarations

- `IsNormRep`, `exists_isNormRep`, `normRep_shift_three_add_two_sqrt_two`, `normRep_pos_iff`,
  `normRep_neg_iff`, `normRep_mod_eight_eq`, `mod_sixteen_eq_one_iff_mod_eight_eq_three`,
  `mod_sixteen_eq_nine_iff_mod_eight_eq_seven`: normalized representations $p = e^2 - 2 f^2$ and
  canonical invariance of the sign and residue modulo $8$ of $e$.
- `ratFourthPowerTwo`, `ratFourthPowerAtTwo`, `ratFourthPowerTwo_eq_kroneckerSym_natAbs`,
  `ratFourthPowerAtTwo_eq_kroneckerSym`, `ratFourthPowerAtTwo_eq_ratFourthPowerTwo_iff`,
  `lemma3_quarticSym_repaired`, `ratFourthPowerTwo_eq_one_iff_mod_eight_eq_three`: rational
  quartic symbols $(2 / p)_4$ and $(p / 2)_4$ and their Kronecker-symbol evaluations.

## Source correspondence

- `Hcf-2p.tex`:
  - Section 1 (`\label{HC2}`, L94–96, L133–135, L225–231): `IsNormRep`,
    `normRep_shift_three_add_two_sqrt_two`, `exists_isNormRep`, `normRep_pos_iff`,
    `normRep_neg_iff`, `normRep_mod_eight_eq`, `mod_sixteen_eq_one_iff_mod_eight_eq_three`,
    `mod_sixteen_eq_nine_iff_mod_eight_eq_seven`.
  - `\label{Lem1}` (L218–237): `ratFourthPowerTwo`, `ratFourthPowerAtTwo`,
    `ratFourthPowerTwo_eq_kroneckerSym_natAbs`, `ratFourthPowerAtTwo_eq_kroneckerSym`,
    `ratFourthPowerAtTwo_eq_ratFourthPowerTwo_iff`, `lemma3_quarticSym_repaired`,
    `ratFourthPowerTwo_eq_one_iff_mod_eight_eq_three`.

## Formalization notes

See `README.md#formalization-notes` for statement discrepancies in `arXiv:2510.10295v1` on
`\label{Lem1}` (`lemma3_counterexample_p73`, `lemma3_counterexample_p113_neg`,
`lemma3_counterexample_p17_neg`).
-/

public section

namespace Papers.arxiv_2510_10295

/-- A normalized representation $p = e^2 - 2 f^2$ with $e \equiv 3 \pmod 4$,
$f \equiv 2 \pmod 4$, and $f > 0$. -/
def IsNormRep (p : ℕ) (e f : ℤ) : Prop :=
  (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f

/-- Definitional formula for `IsNormRep`. -/
theorem isNormRep_def (p : ℕ) (e f : ℤ) :
    IsNormRep p e f = ((p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f) := by rfl

@[simp, grind =]
theorem isNormRep_iff {p : ℕ} {e f : ℤ} :
    IsNormRep p e f ↔ (p : ℤ) = e ^ 2 - 2 * f ^ 2 ∧ e % 4 = 3 ∧ f % 4 = 2 ∧ 0 < f := by rfl

/-! ### 1. Norm representations $p = e^2 - 2 f^2$ and canonical invariance -/

/-- Shifting $e + f \sqrt{2}$ by the norm-$1$ unit $3 + 2 \sqrt{2}$ preserves $e^2 - 2 f^2$ and
turns an odd $e$ and a multiple $f$ of $4$ into $f' = 2 e + 3 f \equiv 2 \pmod 4$. -/
theorem normRep_shift_three_add_two_sqrt_two {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he : Odd e) (hf : 4 ∣ f) :
    (p : ℤ) = (3 * e + 4 * f) ^ 2 - 2 * (2 * e + 3 * f) ^ 2 ∧ (2 * e + 3 * f) % 4 = 2 := by
  obtain ⟨k, rfl⟩ := he; obtain ⟨m, rfl⟩ := hf
  exact ⟨by linear_combination hef, by omega⟩

private lemma sq_emod_eight_of_odd {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  have hev : 4 * (k * (k + 1)) % 8 = 0 := by
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rw [hm] <;> ring_nf <;> omega
  rw [show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring]; omega

private lemma zsqrtdTwo_div_mod_lt (a : ℤ√2) {b : ℤ√2} (hb : b ≠ 0) :
    ∃ q r : ℤ√2, a = b * q + r ∧ r.norm.natAbs < b.norm.natAbs := by
  have hb_norm_ne : b.norm ≠ 0 := by
    intro h0
    have hre2 : b.re * b.re = 2 * (b.im * b.im) := by rw [Zsqrtd.norm_def] at h0; linarith
    have him0 : b.im = 0 := by
      by_contra him
      have h1 : (b.re.natAbs : ℕ) ^ 2 = 2 * (b.im.natAbs : ℕ) ^ 2 := by
        zify; simpa [sq, Int.natAbs_mul_self] using hre2
      have hfac := congr_arg (fun n : ℕ ↦ n.factorization 2) h1
      have hre_ne : b.re.natAbs ≠ 0 := by
        intro hr0
        have hr0' : b.re = 0 := Int.natAbs_eq_zero.mp hr0
        rw [hr0', zero_mul] at hre2
        exact him (mul_self_eq_zero.mp (by linarith))
      have him_ne : b.im.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr him
      rw [Nat.factorization_pow, Nat.factorization_mul (by decide) (pow_ne_zero 2 him_ne),
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, smul_eq_mul] at hfac
      omega
    have hre0 : b.re = 0 := mul_self_eq_zero.mp (by rw [him0] at hre2; linarith)
    exact hb (by ext <;> assumption)
  set N : ℤ := (b.norm.natAbs : ℤ)
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hb_norm_ne)
  set ε : ℤ := if 0 ≤ b.norm then 1 else -1
  have hε_mul : ε * b.norm = N := by
    dsimp [ε, N]
    split_ifs with h
    · simp [Int.natAbs_of_nonneg h]
    · push Not at h
      have := Int.ofNat_natAbs_of_nonpos h.le
      omega
  set c : ℤ√2 := star b * a
  set q : ℤ√2 := ⟨GaussianInt.gaussRound (ε * c.re) N, GaussianInt.gaussRound (ε * c.im) N⟩
  set r : ℤ√2 := a - b * q
  refine ⟨q, r, by simp [r], ?_⟩
  have hbb : star b * b = (b.norm : ℤ√2) := by
    ext <;> simp [Zsqrtd.norm_def] <;> ring
  have hcr : star b * r = c - (b.norm : ℤ√2) * q := by
    dsimp [r, c]
    rw [mul_sub, ← mul_assoc, hbb]
  have hre_bound := GaussianInt.two_mul_abs_sub_gaussRound_mul_le (ε * c.re) hN_pos
  have him_bound := GaussianInt.two_mul_abs_sub_gaussRound_mul_le (ε * c.im) hN_pos
  set u : ℤ := ε * c.re - GaussianInt.gaussRound (ε * c.re) N * N
  set v : ℤ := ε * c.im - GaussianInt.gaussRound (ε * c.im) N * N
  have hε_sq : ε * ε = 1 := by dsimp [ε]; split_ifs <;> norm_num
  have hcr_re : ε * (star b * r).re = u := by
    have hmul_re : ((b.norm : ℤ√2) * q).re = b.norm * q.re := by simp
    rw [hcr, Zsqrtd.re_sub, hmul_re]
    dsimp [q, u]
    linear_combination -GaussianInt.gaussRound (ε * c.re) N * hε_mul
  have hcr_im : ε * (star b * r).im = v := by
    have hmul_im : ((b.norm : ℤ√2) * q).im = b.norm * q.im := by simp
    rw [hcr, Zsqrtd.im_sub, hmul_im]
    dsimp [q, v]
    linear_combination -GaussianInt.gaussRound (ε * c.im) N * hε_mul
  have hu2 : 4 * u ^ 2 ≤ N ^ 2 := by
    have : (2 * |u|) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hre_bound 2
    simpa [mul_pow, sq_abs] using this
  have hv2 : 4 * v ^ 2 ≤ N ^ 2 := by
    have : (2 * |v|) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) him_bound 2
    simpa [mul_pow, sq_abs] using this
  have hnorm_prod : (star b * r).norm = b.norm * r.norm := by
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have hnorm_uv : b.norm * r.norm = u ^ 2 - 2 * v ^ 2 := by
    rw [← hnorm_prod, Zsqrtd.norm_def, ← hcr_re, ← hcr_im]
    linear_combination -((star b * r).re ^ 2 - 2 * (star b * r).im ^ 2) * hε_sq
  have habs_lt : |b.norm * r.norm| < N ^ 2 := by
    rw [hnorm_uv, abs_lt]
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg u, sq_nonneg v, hv2, hN_pos]
    · nlinarith [sq_nonneg u, sq_nonneg v, hu2, hN_pos]
  have hbn_abs : |b.norm| = N := (Int.natCast_natAbs b.norm).symm
  rw [abs_mul, hbn_abs, sq] at habs_lt
  have hr_lt : |r.norm| < N := lt_of_mul_lt_mul_left habs_lt hN_pos.le
  have hr_nat : (r.norm.natAbs : ℤ) < (b.norm.natAbs : ℤ) := by
    simpa [Int.natCast_natAbs, N] using hr_lt
  exact Int.ofNat_lt.mp hr_nat

private lemma zsqrtdTwo_gcd_dvd (a b : ℤ√2) :
    ∃ g : ℤ√2, g ∣ a ∧ g ∣ b ∧ ∃ x y : ℤ√2, g = a * x + b * y := by
  suffices h : ∀ n : ℕ, ∀ a b : ℤ√2, b.norm.natAbs = n →
      ∃ g : ℤ√2, g ∣ a ∧ g ∣ b ∧ ∃ x y : ℤ√2, g = a * x + b * y from h b.norm.natAbs a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hbn
    by_cases hb : b = 0
    · subst hb
      exact ⟨a, dvd_rfl, dvd_zero a, 1, 0, by simp⟩
    · obtain ⟨q, r, haq, hr_lt⟩ := zsqrtdTwo_div_mod_lt a hb
      rw [hbn] at hr_lt
      obtain ⟨g, hgb, hgr, x, y, hgxy⟩ := ih r.norm.natAbs hr_lt b r rfl
      refine ⟨g, ?_, hgb, y, x - q * y, ?_⟩
      · rw [haq]
        exact dvd_add (dvd_mul_of_dvd_left hgb q) hgr
      · rw [hgxy, haq]
        ring

private lemma exists_raw_norm_rep {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ e₀ f₀ : ℤ, (p : ℤ) = e₀ ^ 2 - 2 * f₀ ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hpdvd : (p : ℤ) ∣ (c.val : ℤ) ^ 2 - 2 := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hc, sub_self]
  set α : ℤ√2 := ⟨p, 0⟩
  set β : ℤ√2 := ⟨c.val, 1⟩
  obtain ⟨g, hgα, hgβ, x, y, hgxy⟩ := zsqrtdTwo_gcd_dvd α β
  have hp_dvd_βnorm : (p : ℤ) ∣ β.norm := by
    simpa [β, Zsqrtd.norm_def, sq] using hpdvd
  have hp_dvd_gnorm : (p : ℤ) ∣ g.norm := by
    obtain ⟨k, hk⟩ := hp_dvd_βnorm
    have hgn : g.norm = (α * x + β * y).norm := by rw [hgxy]
    have hexp : ∀ z w : ℤ√2,
        (z + w).norm = z.norm + 2 * (z.re * w.re - 2 * z.im * w.im) + w.norm := by
      intro z w; simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add]; ring
    have hαx_re : (α * x).re = (p : ℤ) * x.re := by simp [α]
    have hαx_im : (α * x).im = (p : ℤ) * x.im := by simp [α]
    have hαx_norm : (α * x).norm = (p : ℤ) ^ 2 * x.norm := by
      rw [Zsqrtd.norm_mul]; simp [α, Zsqrtd.norm_def, sq]
    have hβy_norm : (β * y).norm = (p : ℤ) * k * y.norm := by
      rw [Zsqrtd.norm_mul, hk, mul_assoc]
    rw [hgn, hexp, hαx_norm, hαx_re, hαx_im, hβy_norm]
    refine ⟨(p : ℤ) * x.norm + 2 * (x.re * (β * y).re - 2 * x.im * (β * y).im) + k * y.norm, ?_⟩
    ring
  obtain ⟨u, hu⟩ := hgα
  have hgnorm_dvd_p2 : g.norm.natAbs ∣ p ^ 2 := by
    have h1 : α.norm = (p : ℤ) ^ 2 := by simp [α, Zsqrtd.norm_def, sq]
    have h2 : g.norm * u.norm = (p : ℤ) ^ 2 := by rw [← Zsqrtd.norm_mul, ← hu, h1]
    have h3 : g.norm.natAbs * u.norm.natAbs = p ^ 2 := by
      have := congr_arg Int.natAbs h2
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact ⟨u.norm.natAbs, h3.symm⟩
  have hp_dvd_gnat : p ∣ g.norm.natAbs := Int.ofNat_dvd_left.mp hp_dvd_gnorm
  have hgnat_ne_p2 : g.norm.natAbs ≠ p ^ 2 := by
    intro heq
    have hu_abs : u.norm.natAbs = 1 := by
      have h1 : α.norm = (p : ℤ) ^ 2 := by simp [α, Zsqrtd.norm_def, sq]
      have h2 : g.norm.natAbs * u.norm.natAbs = p ^ 2 := by
        have := congr_arg Int.natAbs (show g.norm * u.norm = (p : ℤ) ^ 2 by
          rw [← Zsqrtd.norm_mul, ← hu, h1])
        simpa [Int.natAbs_mul, Int.natAbs_pow] using this
      rw [heq] at h2
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have hu_norm_unit : u.norm = 1 ∨ u.norm = -1 := Int.natAbs_eq_natAbs_iff.mp hu_abs
    have hα_dvd_g : α ∣ g := by
      have hu_inv : u * ((u.norm : ℤ√2) * star u) = 1 := by
        have hst : u * star u = (u.norm : ℤ√2) := by
          ext <;> simp [Zsqrtd.norm_def] <;> ring
        calc
          u * ((u.norm : ℤ√2) * star u) = (u.norm : ℤ√2) * (u * star u) := by ring
          _ = ((u.norm * u.norm : ℤ) : ℤ√2) := by rw [hst, Int.cast_mul]
          _ = 1 := by rcases hu_norm_unit with h1 | h1 <;> simp [h1]
      exact ⟨(u.norm : ℤ√2) * star u, by rw [hu, mul_assoc, hu_inv, mul_one]⟩
    obtain ⟨w, hw⟩ := dvd_trans hα_dvd_g hgβ
    have him : (1 : ℤ) = (p : ℤ) * w.im := by
      have := congr_arg Zsqrtd.im hw
      simpa [α, β] using this
    have : p ∣ 1 := Int.ofNat_dvd.mp ⟨w.im, him⟩
    exact hp.ne_one (Nat.dvd_one.mp this)
  have hgnat_eq_p : g.norm.natAbs = p := by
    obtain ⟨i, hi, hpow⟩ := (Nat.dvd_prime_pow hp).mp hgnorm_dvd_p2
    interval_cases i
    · rw [pow_zero] at hpow; rw [hpow] at hp_dvd_gnat
      exact absurd (Nat.dvd_one.mp hp_dvd_gnat) hp.ne_one
    · simpa using hpow
    · exact absurd hpow hgnat_ne_p2
  set γ : ℤ√2 := if 0 ≤ g.norm then g else g * ⟨1, 1⟩
  have hγ_norm : γ.norm = (p : ℤ) := by
    dsimp [γ]; split_ifs with hpos
    · have := Int.natAbs_of_nonneg hpos; omega
    · rw [Zsqrtd.norm_mul, show (⟨1, 1⟩ : ℤ√2).norm = -1 by decide]
      have := Int.ofNat_natAbs_of_nonpos (not_le.mp hpos).le; omega
  exact ⟨γ.re, γ.im, by rw [← hγ_norm, Zsqrtd.norm_def]; ring⟩

/-- Every prime $p \equiv 1 \pmod 8$ admits a normalized representation $p = e^2 - 2 f^2$ with
$e \equiv 3 \pmod 4$, $f \equiv 2 \pmod 4$, and $f > 0$. -/
theorem exists_isNormRep {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    ∃ e f : ℤ, IsNormRep p e f := by
  obtain ⟨e₀, f₀, hef₀⟩ := exists_raw_norm_rep hp hp8
  have he₀_odd : Odd e₀ := by
    rw [Int.odd_iff]
    rcases Int.emod_two_eq_zero_or_one e₀ with h0 | h1
    · exfalso; have hsq : e₀ ^ 2 % 2 = 1 := by omega
      rw [sq, Int.mul_emod, h0] at hsq; omega
    · exact h1
  have hf₀_even : Even f₀ := by
    by_contra hf_odd
    have h1 := sq_emod_eight_of_odd he₀_odd
    have h2 := sq_emod_eight_of_odd (Int.not_even_iff_odd.mp hf_odd)
    omega
  obtain ⟨e₁, f₁, hef₁, hf₁_mod⟩ : ∃ e₁ f₁ : ℤ, (p : ℤ) = e₁ ^ 2 - 2 * f₁ ^ 2 ∧ f₁ % 4 = 2 := by
    by_cases hf4 : (4 : ℤ) ∣ f₀
    · obtain ⟨hef', hf'⟩ := normRep_shift_three_add_two_sqrt_two hef₀ he₀_odd hf4
      exact ⟨3 * e₀ + 4 * f₀, 2 * e₀ + 3 * f₀, hef', hf'⟩
    · obtain ⟨k, hk⟩ := hf₀_even
      refine ⟨e₀, f₀, hef₀, ?_⟩
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact absurd ⟨m, by rw [hk, hm]; ring⟩ hf4
      · rw [hk, hm]; omega
  have he₁_odd : e₁ % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one e₁ with h0 | h1
    · exfalso; have hsq : e₁ ^ 2 % 2 = 1 := by omega
      rw [sq, Int.mul_emod, h0] at hsq; omega
    · exact h1
  refine ⟨if e₁ % 4 = 3 then e₁ else -e₁, |f₁|, ?_, by split_ifs <;> omega, ?_,
    abs_pos.mpr (by omega)⟩
  · rw [sq_abs]; split_ifs <;> linear_combination hef₁
  · rcases le_or_gt 0 f₁ with hnn | hneg
    · rwa [abs_of_nonneg hnn]
    · rw [abs_of_neg hneg]; omega

/-- Any integer solution $(X, Y)$ to $X^2 - 2 Y^2 = 1$ with $X > 0$ satisfies either
$X \equiv 1 \pmod 8$ and $4 \mid Y$, or $X \equiv 3 \pmod 8$ and $Y \equiv 2 \pmod 4$. -/
private lemma pell_two_pos_mod_eight {X Y : ℤ} (hsol : X ^ 2 - 2 * Y ^ 2 = 1) (hX : 0 < X) :
    (X % 8 = 1 ∧ 4 ∣ Y) ∨ (X % 8 = 3 ∧ Y % 4 = 2) := by
  suffices h : ∀ n : ℕ, ∀ X Y : ℤ, Y.natAbs = n → X ^ 2 - 2 * Y ^ 2 = 1 → 0 < X →
      (X % 8 = 1 ∧ 4 ∣ Y) ∨ (X % 8 = 3 ∧ Y % 4 = 2) from h Y.natAbs X Y rfl hsol hX
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X Y hn hXY hXp
    by_cases hY0 : Y = 0
    · subst hY0
      have hX1 : X = 1 := by nlinarith
      subst hX1
      exact Or.inl ⟨by decide, ⟨0, by simp⟩⟩
    · set Y' : ℤ := |Y|
      have hY'_pos : 0 < Y' := abs_pos.mpr hY0
      have hXY' : X ^ 2 - 2 * Y' ^ 2 = 1 := by dsimp [Y']; rwa [sq_abs]
      set X₁ : ℤ := 3 * X - 4 * Y'
      set Y₁ : ℤ := 3 * Y' - 2 * X
      have hX₁Y₁ : X₁ ^ 2 - 2 * Y₁ ^ 2 = 1 := by dsimp [X₁, Y₁]; linear_combination hXY'
      have hX₁_pos : 0 < X₁ := by
        have hsq : (4 * Y') ^ 2 < (3 * X) ^ 2 := by nlinarith
        nlinarith [hXp, hY'_pos]
      have hY₁_nonneg : 0 ≤ Y₁ := by
        have h2 : 2 ≤ Y' := by
          by_contra! hlt
          have hY1 : Y' = 1 := by omega
          rw [hY1] at hXY'
          have hX2 : X ^ 2 = 3 := by omega
          rcases le_or_gt X 1 with hle | hgt
          · nlinarith [hXp]
          · nlinarith
        have hY'4 : 4 ≤ Y' ^ 2 := by simpa [sq] using mul_le_mul h2 h2 (by omega) (by omega)
        have h4X : 4 * X ^ 2 = 8 * Y' ^ 2 + 4 := by linear_combination 4 * hXY'
        by_contra! hneg
        have h3 : (3 * Y') * (3 * Y') < (2 * X) * (2 * X) :=
          mul_self_lt_mul_self (by omega) (by omega : 3 * Y' < 2 * X)
        have h4 : 9 * Y' ^ 2 < 4 * X ^ 2 := by
          calc 9 * Y' ^ 2 = (3 * Y') * (3 * Y') := by ring
            _ < (2 * X) * (2 * X) := h3
            _ = 4 * X ^ 2 := by ring
        linarith
      have hY₁_lt : Y₁ < Y' := by
        have hsq : (2 * Y') ^ 2 < (2 * X) ^ 2 := by nlinarith
        nlinarith [hXp, hY'_pos]
      have hn₁ : Y₁.natAbs < n := by
        have hnat : (Y₁.natAbs : ℤ) < (Y.natAbs : ℤ) := by
          rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg hY₁_nonneg]
          exact hY₁_lt
        rw [← hn]
        exact Int.ofNat_lt.mp hnat
      have hrec_X : X = 3 * X₁ + 4 * Y₁ := by dsimp [X₁, Y₁]; ring
      have hrec_Y : Y' = 2 * X₁ + 3 * Y₁ := by dsimp [X₁, Y₁]; ring
      have hmod_trans : (X % 8 = 1 ∧ 4 ∣ Y') ∨ (X % 8 = 3 ∧ Y' % 4 = 2) := by
        rcases ih Y₁.natAbs hn₁ X₁ Y₁ rfl hX₁Y₁ hX₁_pos with ⟨hX1, k, hk⟩ | ⟨hX3, hY2⟩
        · exact Or.inr ⟨by rw [hrec_X, hk]; omega, by rw [hrec_Y, hk]; omega⟩
        · refine Or.inl ⟨?_, ⟨(X₁ + 3 * (Y₁ / 2)) / 2, by rw [hrec_Y]; omega⟩⟩
          rw [hrec_X, show Y₁ = 4 * (Y₁ / 4) + 2 by omega]; omega
      rcases hmod_trans with ⟨h1, hdvd⟩ | ⟨h3, hmod⟩
      · refine Or.inl ⟨h1, ?_⟩
        dsimp [Y'] at hdvd
        rcases le_or_gt 0 Y with hnn | hneg
        · rwa [abs_of_nonneg hnn] at hdvd
        · exact dvd_neg.mp (abs_of_neg hneg ▸ hdvd)
      · refine Or.inr ⟨h3, ?_⟩
        dsimp [Y'] at hmod
        rcases le_or_gt 0 Y with hnn | hneg
        · rwa [abs_of_nonneg hnn] at hmod
        · rw [abs_of_neg hneg] at hmod; omega

private lemma normRep_transition {p : ℕ} {e₁ f₁ e₂ f₂ : ℤ}
    (hp : p.Prime) (hef₁ : (p : ℤ) = e₁ ^ 2 - 2 * f₁ ^ 2)
    (hef₂ : (p : ℤ) = e₂ ^ 2 - 2 * f₂ ^ 2)
    (he₁ : e₁ % 4 = 3) (he₂ : e₂ % 4 = 3) (hf₁ : f₁ % 4 = 2) (hf₂ : f₂ % 4 = 2) :
    ∃ X Y : ℤ, 0 < X ∧ X ^ 2 - 2 * Y ^ 2 = 1 ∧ X % 8 = 1 ∧ 4 ∣ Y ∧
      e₂ = X * e₁ + 2 * Y * f₁ := by
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := hp_pos.ne'
  have hprod_dvd : (p : ℤ) ∣ (e₁ * f₂ - f₁ * e₂) * (e₁ * f₂ + f₁ * e₂) := by
    refine ⟨f₂ ^ 2 - f₁ ^ 2, ?_⟩
    linear_combination -f₂ ^ 2 * hef₁ + f₁ ^ 2 * hef₂
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨f₂', hf₂'_sq, hf₂'_mod, hpdvd_diff⟩ :
      ∃ f₂' : ℤ, f₂' ^ 2 = f₂ ^ 2 ∧ f₂' % 4 = 2 ∧ (p : ℤ) ∣ (e₁ * f₂' - f₁ * e₂) := by
    rcases hp_int.dvd_or_dvd hprod_dvd with h1 | h2
    · exact ⟨f₂, rfl, hf₂, h1⟩
    · refine ⟨-f₂, by ring, by omega, ?_⟩
      convert dvd_neg.mpr h2 using 1
      ring
  have hef₂' : (p : ℤ) = e₂ ^ 2 - 2 * f₂' ^ 2 := by rw [hf₂'_sq]; exact hef₂
  obtain ⟨Y, hY⟩ := hpdvd_diff
  have hbrahmagupta :
      (e₁ * e₂ - 2 * f₁ * f₂') ^ 2 - 2 * (e₁ * f₂' - f₁ * e₂) ^ 2 = (p : ℤ) ^ 2 := by
    linear_combination -(e₂ ^ 2 - 2 * f₂' ^ 2) * hef₁ - (p : ℤ) * hef₂'
  have hp2_dvd : (p : ℤ) ^ 2 ∣ (e₁ * e₂ - 2 * f₁ * f₂') ^ 2 :=
    ⟨1 + 2 * Y ^ 2, by rw [hY] at hbrahmagupta; linear_combination hbrahmagupta⟩
  obtain ⟨X, hX⟩ := hp_int.dvd_of_dvd_pow
    (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hp2_dvd)
  have hXY : X ^ 2 - 2 * Y ^ 2 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hp_ne)
      (by rw [hX, hY] at hbrahmagupta; linear_combination hbrahmagupta)
  have he₂_eq : e₂ = X * e₁ + 2 * Y * f₁ :=
    mul_left_cancel₀ hp_ne (by linear_combination e₂ * hef₁ + e₁ * hX + 2 * f₁ * hY)
  have hf₂'_eq : f₂' = X * f₁ + Y * e₁ :=
    mul_left_cancel₀ hp_ne (by linear_combination f₂' * hef₁ + f₁ * hX + e₁ * hY)
  have hX_ne : X ≠ 0 := fun h0 ↦ by rw [h0] at hXY; nlinarith [sq_nonneg Y]
  rcases lt_or_gt_of_ne hX_ne with hX_neg | hX_pos
  · exfalso
    have hsol_neg : (-X) ^ 2 - 2 * Y ^ 2 = 1 := by linear_combination hXY
    rcases pell_two_pos_mod_eight hsol_neg (by omega) with ⟨hX1, k, hk⟩ | ⟨hX3, hY2⟩
    · have hX4 : X % 4 = 3 := by omega
      have h8k : (X * e₁ + 2 * (4 * k) * f₁) % 4 = (X * e₁) % 4 := by
        rw [show X * e₁ + 2 * (4 * k) * f₁ = X * e₁ + 4 * (2 * k * f₁) by ring,
          Int.add_mul_emod_self_left]
      have hmod4 : e₂ % 4 = (X * e₁) % 4 := by rw [he₂_eq, hk, h8k]
      rw [Int.mul_emod, hX4, he₁] at hmod4
      omega
    · have hX4 : X % 4 = 1 := by omega
      have hmod4 : f₂' % 4 = (X * f₁ + Y * e₁) % 4 := congr_arg (· % 4) hf₂'_eq
      rw [Int.add_emod, Int.mul_emod X f₁, Int.mul_emod Y e₁, hX4, hf₁, hY2, he₁] at hmod4
      omega
  · rcases pell_two_pos_mod_eight hXY hX_pos with ⟨hX1, hY4⟩ | ⟨hX3, hY2⟩
    · exact ⟨X, Y, hX_pos, hXY, hX1, hY4, he₂_eq⟩
    · exfalso
      have hX4 : X % 4 = 3 := by omega
      have hmod4 : f₂' % 4 = (X * f₁ + Y * e₁) % 4 := congr_arg (· % 4) hf₂'_eq
      rw [Int.add_emod, Int.mul_emod X f₁, Int.mul_emod Y e₁, hX4, hf₁, hY2, he₁] at hmod4
      omega

/-- Canonical sign invariance (`0 < e`): across all normalized representations
$p = e^2 - 2 f^2$ with $e \equiv 3 \pmod 4$ and $f \equiv 2 \pmod 4$ of a prime
$p \equiv 1 \pmod 8$, positivity of $e$ is independent of the choice of $(e, f)$. -/
theorem normRep_pos_iff {p : ℕ} {e₁ f₁ e₂ f₂ : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1)
    (hef₁ : (p : ℤ) = e₁ ^ 2 - 2 * f₁ ^ 2) (hef₂ : (p : ℤ) = e₂ ^ 2 - 2 * f₂ ^ 2)
    (he₁ : e₁ % 4 = 3) (he₂ : e₂ % 4 = 3) (hf₁ : f₁ % 4 = 2) (hf₂ : f₂ % 4 = 2) :
    0 < e₁ ↔ 0 < e₂ := by
  have hp_ge9 : 9 ≤ p := by have := hp.two_le; omega
  have hdir : ∀ {a₁ b₁ a₂ b₂ : ℤ},
      (p : ℤ) = a₁ ^ 2 - 2 * b₁ ^ 2 → (p : ℤ) = a₂ ^ 2 - 2 * b₂ ^ 2 →
      a₁ % 4 = 3 → a₂ % 4 = 3 → b₁ % 4 = 2 → b₂ % 4 = 2 → 0 < a₁ → 0 < a₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ ha₂ hmod_a₁ hmod_a₂ hmod_b₁ hmod_b₂ ha₁_pos
    obtain ⟨X, Y, hX_pos, hXY, _, _, ha₂_eq⟩ :=
      normRep_transition hp ha₁ ha₂ hmod_a₁ hmod_a₂ hmod_b₁ hmod_b₂
    have hsq_gt : (2 * Y * b₁) ^ 2 < (X * a₁) ^ 2 := by
      have hid : (X * a₁) ^ 2 - (2 * Y * b₁) ^ 2 = X ^ 2 * (p : ℤ) + 2 * b₁ ^ 2 := by
        linear_combination -X ^ 2 * ha₁ + 2 * b₁ ^ 2 * hXY
      nlinarith [sq_nonneg b₁, mul_pos (pow_pos hX_pos 2) (by omega : (0 : ℤ) < p)]
    have hXa₁_pos : 0 < X * a₁ := mul_pos hX_pos ha₁_pos
    rw [ha₂_eq]
    nlinarith [abs_lt.mp (sq_lt_sq.mp hsq_gt), le_abs_self (2 * Y * b₁), neg_le_abs (2 * Y * b₁),
      abs_of_pos hXa₁_pos]
  exact ⟨hdir hef₁ hef₂ he₁ he₂ hf₁ hf₂, hdir hef₂ hef₁ he₂ he₁ hf₂ hf₁⟩

/-- Canonical negativity invariance (`e < 0`) across all normalized representations
$p = e^2 - 2 f^2$ ($e \equiv 3 \pmod 4$, $f \equiv 2 \pmod 4$) of a prime $p \equiv 1 \pmod 8$. -/
theorem normRep_neg_iff {p : ℕ} {e₁ f₁ e₂ f₂ : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1)
    (hef₁ : (p : ℤ) = e₁ ^ 2 - 2 * f₁ ^ 2) (hef₂ : (p : ℤ) = e₂ ^ 2 - 2 * f₂ ^ 2)
    (he₁ : e₁ % 4 = 3) (he₂ : e₂ % 4 = 3) (hf₁ : f₁ % 4 = 2) (hf₂ : f₂ % 4 = 2) :
    e₁ < 0 ↔ e₂ < 0 := by
  have he₁_ne : e₁ ≠ 0 := by omega
  have he₂_ne : e₂ ≠ 0 := by omega
  have hpos := normRep_pos_iff hp hp8 hef₁ hef₂ he₁ he₂ hf₁ hf₂
  omega

/-- Canonical residue invariance modulo $8$ (`e₁ % 8 = e₂ % 8`) across all normalized
representations $p = e^2 - 2 f^2$ ($e \equiv 3 \pmod 4$, $f \equiv 2 \pmod 4$) of a prime
$p \equiv 1 \pmod 8$. -/
theorem normRep_mod_eight_eq {p : ℕ} {e₁ f₁ e₂ f₂ : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1)
    (hef₁ : (p : ℤ) = e₁ ^ 2 - 2 * f₁ ^ 2) (hef₂ : (p : ℤ) = e₂ ^ 2 - 2 * f₂ ^ 2)
    (he₁ : e₁ % 4 = 3) (he₂ : e₂ % 4 = 3) (hf₁ : f₁ % 4 = 2) (hf₂ : f₂ % 4 = 2) :
    e₁ % 8 = e₂ % 8 := by
  have hp_ge9 : 9 ≤ p := by have := hp.two_le; omega
  obtain ⟨X, Y, _, _, hX8, ⟨k, hk⟩, he₂_eq⟩ :=
    normRep_transition hp hef₁ hef₂ he₁ he₂ hf₁ hf₂
  rw [he₂_eq, hk]
  have h1 : (X - 1) % 8 = 0 := by omega
  obtain ⟨m, hm⟩ : 8 ∣ X - 1 := Int.dvd_of_emod_eq_zero h1
  have hdiff : (X * e₁ + 2 * (4 * k) * f₁) - e₁ = 8 * (m * e₁ + k * f₁) := by
    linear_combination e₁ * hm
  omega

private lemma sq_sub_two_mul_sq_mod_sixteen {e f : ℤ} (he : e % 4 = 3) (hf : f % 4 = 2) :
    (e ^ 2 - 2 * f ^ 2) % 16 = if e % 8 = 3 then 1 else 9 := by
  set a : ℤ := (e - 3) / 4; set b : ℤ := (f - 2) / 4
  have h1 : e ^ 2 = 16 * (a ^ 2 + a) + 8 * a + 9 := by rw [show e = 4 * a + 3 by omega]; ring
  have h2 : 2 * f ^ 2 = 16 * (2 * b ^ 2 + 2 * b) + 8 := by rw [show f = 4 * b + 2 by omega]; ring
  split_ifs with he8
  · obtain ⟨m, hm⟩ : 2 ∣ a := Int.dvd_of_emod_eq_zero (by omega)
    rw [hm] at h1
    have : e ^ 2 - 2 * f ^ 2 = 16 * (4 * m ^ 2 + 3 * m - 2 * b ^ 2 - 2 * b) + 1 := by
      linear_combination h1 - h2
    omega
  · rw [show a = 2 * (a / 2) + 1 by omega] at h1
    have : e ^ 2 - 2 * f ^ 2 = 16 * (4 * (a / 2) ^ 2 + 7 * (a / 2) + 2 - 2 * b ^ 2 - 2 * b) + 9 :=
      by linear_combination h1 - h2
    omega

/-- Under a representation $p = e^2 - 2 f^2$ with $e \equiv 3 \pmod 4$ and $f \equiv 2 \pmod 4$,
$p \equiv 1 \pmod{16}$ holds if and only if $e \equiv 3 \pmod 8$. -/
theorem mod_sixteen_eq_one_iff_mod_eight_eq_three {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he : e % 4 = 3) (hf : f % 4 = 2) :
    p % 16 = 1 ↔ e % 8 = 3 := by
  have h16 := hef ▸ sq_sub_two_mul_sq_mod_sixteen he hf; split_ifs at h16 with he8 <;> omega

/-- Under a representation $p = e^2 - 2 f^2$ with $e \equiv 3 \pmod 4$ and $f \equiv 2 \pmod 4$,
$p \equiv 9 \pmod{16}$ holds if and only if $e \equiv 7 \pmod 8$. -/
theorem mod_sixteen_eq_nine_iff_mod_eight_eq_seven {p : ℕ} {e f : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he : e % 4 = 3) (hf : f % 4 = 2) :
    p % 16 = 9 ↔ e % 8 = 7 := by
  have h16 := hef ▸ sq_sub_two_mul_sq_mod_sixteen he hf; split_ifs at h16 with he8 <;> omega

/-! ### 2. Rational quartic residue symbols and Lemma 3 -/

/-- Indicator in $\{1, -1\}$ of whether $2$ is a fourth power in $\mathbb{Z}/p\mathbb{Z}$; for
primes $p \equiv 1 \pmod 8$ (where $2$ is a quadratic residue modulo $p$), this coincides with the
rational quartic residue symbol $(2 / p)_4 \equiv 2^{(p - 1) / 4} \pmod p$. -/
noncomputable def ratFourthPowerTwo (p : ℕ) : ℤ := by
  classical
  exact if ∃ x : ZMod p, x ^ 4 = 2 then 1 else -1

/-- Definitional formula for `ratFourthPowerTwo`. -/
theorem ratFourthPowerTwo_def (p : ℕ) :
    ratFourthPowerTwo p = by classical exact if ∃ x : ZMod p, x ^ 4 = 2 then 1 else -1 := by rfl

@[simp]
theorem ratFourthPowerTwo_eq_one_iff {p : ℕ} :
    ratFourthPowerTwo p = 1 ↔ ∃ x : ZMod p, x ^ 4 = 2 := by
  classical
  rw [ratFourthPowerTwo_def]
  split_ifs with h <;> simp [h]

theorem ratFourthPowerTwo_eq_neg_one_iff {p : ℕ} :
    ratFourthPowerTwo p = -1 ↔ ¬ ∃ x : ZMod p, x ^ 4 = 2 := by
  classical
  rw [ratFourthPowerTwo_def]
  split_ifs with h <;> simp [h]

private lemma zmod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    (2 : ZMod p) ≠ 0 := by
  have hp2 : p ≠ 2 := by omega
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)

private lemma zmod_neg_one_ne_one {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by linear_combination -h
  exact zmod_two_ne_zero hp hp8 h2

/-- Quartic Euler criterion (`= 1`) for $(2 / p)_4$ when $p \equiv 1 \pmod 8$ is prime. -/
theorem two_pow_div_four_eq_one_iff_ratFourthPowerTwo_eq_one {p : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) :
    (2 : ZMod p) ^ ((p - 1) / 4) = 1 ↔ ratFourthPowerTwo p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hc_sq : c ^ 2 = 2 := by rw [sq, ← hc]
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact zmod_two_ne_zero hp hp8 (by simpa using hc_sq.symm)
  have hexp : 2 * ((p - 1) / 4) = p / 2 := by omega
  have hpow : (2 : ZMod p) ^ ((p - 1) / 4) = c ^ (p / 2) := by
    rw [← hc_sq, ← pow_mul, hexp]
  rw [hpow, ← ZMod.euler_criterion p hc_ne, ratFourthPowerTwo_eq_one_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [show 4 = 2 + 2 by rfl, pow_add, sq, ← hy, ← sq, hc_sq]⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  have hx2 : (x ^ 2) ^ 2 = c ^ 2 := by
    rw [← pow_mul, show 2 * 2 = 4 by rfl, hx, hc_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx2 with h1 | h2
  · exact ⟨x, by rw [← sq, h1]⟩
  · have hp4 : p % 4 ≠ 3 := by omega
    obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hp4
    refine ⟨i * x, ?_⟩
    have hc_eq : c = -(x ^ 2) := by
      have : x ^ 2 + c = 0 := eq_neg_iff_add_eq_zero.mp h2
      exact (eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact this))
    calc
      c = -(x ^ 2) := hc_eq
      _ = (-1) * x ^ 2 := by ring
      _ = (i * i) * (x * x) := by rw [hi, sq]
      _ = (i * x) * (i * x) := by ring

/-- Quartic Euler criterion (`= -1`) for $(2 / p)_4$ when $p \equiv 1 \pmod 8$ is prime. -/
theorem two_pow_div_four_eq_neg_one_iff_ratFourthPowerTwo_eq_neg_one {p : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 1) :
    (2 : ZMod p) ^ ((p - 1) / 4) = -1 ↔ ratFourthPowerTwo p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
  have hc_sq : c ^ 2 = 2 := by rw [sq, ← hc]
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact zmod_two_ne_zero hp hp8 (by simpa using hc_sq.symm)
  have hpow : (2 : ZMod p) ^ ((p - 1) / 4) = c ^ (p / 2) := by
    rw [← hc_sq, ← pow_mul, show 2 * ((p - 1) / 4) = p / 2 by omega]
  have hdichot : (2 : ZMod p) ^ ((p - 1) / 4) = 1 ∨ (2 : ZMod p) ^ ((p - 1) / 4) = -1 := by
    rw [hpow]
    exact ZMod.pow_div_two_eq_neg_one_or_one p hc_ne
  have hne := zmod_neg_one_ne_one hp hp8
  rw [ratFourthPowerTwo_eq_neg_one_iff, ← ratFourthPowerTwo_eq_one_iff,
    ← two_pow_div_four_eq_one_iff_ratFourthPowerTwo_eq_one hp hp8]
  rcases hdichot with h1 | h2
  · simp [h1, hne.symm]
  · simp [h2, hne]

/-- The dyadic rational fourth-power symbol $(p / 2)_4 = (-1)^{(p - 1) / 8}$. -/
def ratFourthPowerAtTwo (p : ℕ) : ℤ := (-1 : ℤ) ^ ((p - 1) / 8)

/-- Definitional formula for `ratFourthPowerAtTwo`. -/
theorem ratFourthPowerAtTwo_def (p : ℕ) :
    ratFourthPowerAtTwo p = (-1 : ℤ) ^ ((p - 1) / 8) := by rfl

/-- For $p \equiv 1 \pmod 8$, $(p / 2)_4 = 1$ holds if and only if $p \equiv 1 \pmod{16}$. -/
theorem ratFourthPowerAtTwo_eq_one_iff {p : ℕ} (hp8 : p % 8 = 1) :
    ratFourthPowerAtTwo p = 1 ↔ p % 16 = 1 := by
  rw [ratFourthPowerAtTwo_def]
  by_cases h16 : p % 16 = 1
  · have hev : Even ((p - 1) / 8) := ⟨(p - 1) / 16, by omega⟩
    simp [h16, hev.neg_one_pow]
  · have hp9 : p % 16 = 9 := by omega
    have hodd : Odd ((p - 1) / 8) := ⟨(p - 9) / 16, by omega⟩
    simp [hp9, hodd.neg_one_pow]

/-- For $p \equiv 1 \pmod 8$, $(p / 2)_4 = -1$ holds if and only if $p \equiv 9 \pmod{16}$. -/
theorem ratFourthPowerAtTwo_eq_neg_one_iff {p : ℕ} (hp8 : p % 8 = 1) :
    ratFourthPowerAtTwo p = -1 ↔ p % 16 = 9 := by
  rw [ratFourthPowerAtTwo_def]
  by_cases h9 : p % 16 = 9
  · have hodd : Odd ((p - 1) / 8) := ⟨(p - 9) / 16, by omega⟩
    simp [h9, hodd.neg_one_pow]
  · have hp1 : p % 16 = 1 := by omega
    have hev : Even ((p - 1) / 8) := ⟨(p - 1) / 16, by omega⟩
    simp [hp1, hev.neg_one_pow]

/-- For an odd prime $p = e^2 - 2 f^2$, $|e|$ and $|f|$ are coprime and $p$ divides neither $e$
nor $f$. -/
theorem normRep_coprime {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    Nat.Coprime e.natAbs f.natAbs ∧ ¬ (p : ℤ) ∣ e ∧ ¬ (p : ℤ) ∣ f := by
  have hp_int := Nat.prime_iff_prime_int.mp hp
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnot_f : ¬ (p : ℤ) ∣ f := by
    rintro ⟨k, hk⟩
    have hdvd_e2 : (p : ℤ) ∣ e ^ 2 := ⟨1 + 2 * (p : ℤ) * k ^ 2, by
      rw [hk] at hef; linear_combination -hef⟩
    obtain ⟨m, hm⟩ := hp_int.dvd_of_dvd_pow hdvd_e2
    have hp1 : (p : ℤ) ∣ 1 := ⟨m ^ 2 - 2 * k ^ 2,
      mul_left_cancel₀ hp_ne (by rw [hm, hk] at hef; linear_combination hef)⟩
    exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hp1))
  have hnot_e : ¬ (p : ℤ) ∣ e := by
    rintro ⟨m, hm⟩
    have hdvd_2f2 : (p : ℤ) ∣ 2 * f ^ 2 := ⟨(p : ℤ) * m ^ 2 - 1, by
      rw [hm] at hef; linear_combination hef⟩
    rcases hp_int.dvd_or_dvd hdvd_2f2 with h2 | hf2
    · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2) |>.resolve_left hp.ne_one)
    · exact hnot_f (hp_int.dvd_of_dvd_pow hf2)
  refine ⟨Nat.coprime_iff_gcd_eq_one.mpr ?_, hnot_e, hnot_f⟩
  by_contra hngcd
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hngcd
  obtain ⟨ke, hke⟩ : (q : ℤ) ∣ e :=
    (Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_left _ _))).trans
      Int.natAbs_dvd_self
  obtain ⟨kf, hkf⟩ : (q : ℤ) ∣ f :=
    (Int.natCast_dvd_natCast.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))).trans
      Int.natAbs_dvd_self
  have hq2_dvd_p : q ^ 2 ∣ p := by
    rw [← Int.natCast_dvd_natCast]
    exact ⟨ke ^ 2 - 2 * kf ^ 2, by rw [hef, hke, hkf]; push_cast; ring⟩
  have hpq : p = q := (hp.dvd_iff_eq hq_prime.ne_one).mp
    (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2_dvd_p)
  subst hpq
  have : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hq2_dvd_p
  nlinarith [hp.two_le]

/-- Unconditional evaluation of $(2 / p)_4$ in Lemma 3 (`\label{Lem1}`): for any prime
$p \equiv 1 \pmod 8$ and any integers $e, f$ with $p = e^2 - 2 f^2$ and $f \equiv 2 \pmod 4$,
$(2 / p)_4 = \left(\frac{-2}{|e|}\right)$. -/
theorem ratFourthPowerTwo_eq_kroneckerSym_natAbs {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (hf : f % 4 = 2) :
    ratFourthPowerTwo p = TauCeti.kroneckerSym (-2) (e.natAbs : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨hcoprime_ef, hnot_p_dvd_e, hnot_p_dvd_f⟩ := normRep_coprime hp hp2 hef
  have he_odd : Odd e := by
    rw [Int.odd_iff]
    have hsq : e ^ 2 % 2 = 1 := by omega
    rcases Int.emod_two_eq_zero_or_one e with h0 | h1
    · exfalso; rw [sq, Int.mul_emod, h0] at hsq; omega
    · exact h1
  have hf_ne_zero_mod_p : (f : ZMod p) ≠ 0 :=
    (CharP.intCast_eq_zero_iff (ZMod p) p f).not.mpr hnot_p_dvd_f
  have he_ne_zero_mod_p : (e : ZMod p) ≠ 0 :=
    (CharP.intCast_eq_zero_iff (ZMod p) p e).not.mpr hnot_p_dvd_e
  set g : ℤ := f / 2
  have hfg : f = 2 * g := by omega
  have hg_odd : Odd g := by rw [Int.odd_iff]; omega
  have hg_abs_odd : Odd g.natAbs := Int.natAbs_odd.mpr hg_odd
  have hg_dvd_f : g.natAbs ∣ f.natAbs := ⟨2, by
    have := congr_arg Int.natAbs hfg
    simpa [Int.natAbs_mul, mul_comm] using this⟩
  have hg2_abs : g ^ 2 = (g.natAbs : ℤ) ^ 2 := by
    rw [← sq_abs, ← Int.natCast_natAbs]
  have hleg_f : legendreSym p f = 1 := by
    rw [← TauCeti.kroneckerSym_eq_legendreSym f p hp2, hfg,
      TauCeti.kroneckerSym_mul_left (by decide) (by intro hg0; omega),
      TauCeti.kroneckerSym_two_left_of_odd (Int.odd_natCast _ |>.mpr (hp.odd_of_ne_two hp2)),
      ZMod.χ₈_int_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_left (Or.inl (by omega)),
      one_mul]
    have hgp_eq : TauCeti.kroneckerSym g p = TauCeti.kroneckerSym (g.natAbs : ℤ) p := by
      rcases Int.natAbs_eq g with hg_eq | hg_eq
      · conv_lhs => rw [hg_eq]
      · conv_lhs => rw [hg_eq, neg_eq_neg_one_mul]
        rw [TauCeti.kroneckerSym_mul_left (by decide) (Nat.cast_ne_zero.mpr hg_abs_odd.pos.ne'),
          TauCeti.kroneckerSym_neg_one_left_of_odd
            (Int.odd_natCast _ |>.mpr (hp.odd_of_ne_two hp2)),
          Int.cast_natCast, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
    rw [hgp_eq, ← TauCeti.kroneckerSym_reciprocity_one_mod_four_left hp4 hg_abs_odd]
    have hp_congr : (p : ℤ) % (g.natAbs : ℤ) = (e ^ 2) % (g.natAbs : ℤ) := by
      have hsub : (p : ℤ) = e ^ 2 + (g.natAbs : ℤ) * (-8 * (g.natAbs : ℤ)) := by
        rw [hef, hfg]; linear_combination -8 * hg2_abs
      rw [hsub, Int.add_mul_emod_self_left]
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ hg_abs_odd, jacobiSym.mod_left' hp_congr,
      ← TauCeti.kroneckerSym_eq_jacobiSym _ hg_abs_odd]
    refine TauCeti.kroneckerSym_sq_one ?_
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact hcoprime_ef.coprime_dvd_right hg_dvd_f
  have hleg_e : legendreSym p e = TauCeti.kroneckerSym (-2) (e.natAbs : ℤ) := by
    rw [← TauCeti.kroneckerSym_eq_legendreSym e p hp2]
    have he_abs_odd_nat : Odd e.natAbs := Int.natAbs_odd.mpr he_odd
    have hpe_eq : TauCeti.kroneckerSym e p = TauCeti.kroneckerSym (e.natAbs : ℤ) p := by
      rcases Int.natAbs_eq e with he_eq | he_eq
      · conv_lhs => rw [he_eq]
      · conv_lhs => rw [he_eq, neg_eq_neg_one_mul]
        rw [TauCeti.kroneckerSym_mul_left (by decide) (Nat.cast_ne_zero.mpr he_abs_odd_nat.pos.ne'),
          TauCeti.kroneckerSym_neg_one_left_of_odd
            (Int.odd_natCast _ |>.mpr (hp.odd_of_ne_two hp2)),
          Int.cast_natCast, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
    rw [hpe_eq, ← TauCeti.kroneckerSym_reciprocity_one_mod_four_left hp4 he_abs_odd_nat]
    have hp_congr : (p : ℤ) % (e.natAbs : ℤ) = (-2 * f ^ 2) % (e.natAbs : ℤ) := by
      have he2 : e ^ 2 = (e.natAbs : ℤ) ^ 2 := by rw [← sq_abs, ← Int.natCast_natAbs]
      have hsub : (p : ℤ) = -2 * f ^ 2 + (e.natAbs : ℤ) * (e.natAbs : ℤ) := by
        rw [hef, he2]; ring
      rw [hsub, Int.add_mul_emod_self_left]
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd_nat, jacobiSym.mod_left' hp_congr,
      ← TauCeti.kroneckerSym_eq_jacobiSym _ he_abs_odd_nat]
    refine TauCeti.kroneckerSym_mul_sq (by omega : f ≠ 0) ?_
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact hcoprime_ef.symm
  -- Step 3: Relate `ratFourthPowerTwo p` to `legendreSym p e * legendreSym p f`.
  set w : ZMod p := (e : ZMod p) * (f : ZMod p)⁻¹
  have hw_sq : w ^ 2 = 2 := by
    have hp0 : ((p : ℤ) : ZMod p) = 0 := by simp
    have hef_mod : (e : ZMod p) ^ 2 - 2 * (f : ZMod p) ^ 2 = 0 := by
      have := congr_arg (Int.cast : ℤ → ZMod p) hef
      simpa [hp0] using this.symm
    dsimp [w]
    rw [mul_pow, inv_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 hf_ne_zero_mod_p)
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hf_ne_zero_mod_p), mul_one]
    linear_combination hef_mod
  have hw_ne : w ≠ 0 := mul_ne_zero he_ne_zero_mod_p (inv_ne_zero hf_ne_zero_mod_p)
  have hpow_w : (2 : ZMod p) ^ ((p - 1) / 4) = w ^ (p / 2) := by
    rw [← hw_sq, ← pow_mul, show 2 * ((p - 1) / 4) = p / 2 by omega]
  have hw_pow_eq : w ^ (p / 2) = (legendreSym p e : ZMod p) := by
    dsimp [w]
    rw [mul_pow, inv_pow, ← legendreSym.eq_pow p e, ← legendreSym.eq_pow p f, hleg_f, Int.cast_one,
      inv_one, mul_one]
  rw [← hleg_e]
  rcases legendreSym.eq_one_or_neg_one p he_ne_zero_mod_p with h1 | hneg1
  · rw [h1]
    exact (two_pow_div_four_eq_one_iff_ratFourthPowerTwo_eq_one hp hp8).mp
      (by rw [hpow_w, hw_pow_eq, h1, Int.cast_one])
  · rw [hneg1]
    exact (two_pow_div_four_eq_neg_one_iff_ratFourthPowerTwo_eq_neg_one hp hp8).mp
      (by rw [hpow_w, hw_pow_eq, hneg1, Int.cast_neg, Int.cast_one])

/-- Evaluation of $(p / 2)_4$ in Lemma 3 (`\label{Lem1}`): when $p = e^2 - 2 f^2 \equiv 1 \pmod 8$
with $e \equiv 3 \pmod 4$ and $f \equiv 2 \pmod 4$, $(p / 2)_4 = \left(\frac{-2}{e}\right)$. -/
theorem ratFourthPowerAtTwo_eq_kroneckerSym {p : ℕ} {e f : ℤ}
    (hp8 : p % 8 = 1) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he : e % 4 = 3) (hf : f % 4 = 2) :
    ratFourthPowerAtTwo p = TauCeti.kroneckerSym (-2) e := by
  have he_odd : Odd e := Int.odd_iff.mpr (by omega)
  rw [TauCeti.kroneckerSym_neg_two_of_odd he_odd]
  by_cases he8 : e % 8 = 3
  · rw [ite_eq_left (Or.inr he8)]
    exact (ratFourthPowerAtTwo_eq_one_iff hp8).mpr
      ((mod_sixteen_eq_one_iff_mod_eight_eq_three hef he hf).mpr he8)
  · have he7 : e % 8 = 7 := by omega
    rw [ite_eq_right (by omega)]
    exact (ratFourthPowerAtTwo_eq_neg_one_iff hp8).mpr
      ((mod_sixteen_eq_nine_iff_mod_eight_eq_seven hef he hf).mpr he7)

/-- Sign comparison between $(p / 2)_4$ and $(2 / p)_4$: for a prime $p \equiv 1 \pmod 8$ with
$p = e^2 - 2 f^2$, $e \equiv 3 \pmod 4$, and $f \equiv 2 \pmod 4$,
$(p / 2)_4 = (2 / p)_4$ holds if and only if $e > 0$. -/
theorem ratFourthPowerAtTwo_eq_ratFourthPowerTwo_iff {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he : e % 4 = 3) (hf : f % 4 = 2) :
    ratFourthPowerAtTwo p = ratFourthPowerTwo p ↔ 0 < e := by
  rw [ratFourthPowerAtTwo_eq_kroneckerSym hp8 hef he hf,
    ratFourthPowerTwo_eq_kroneckerSym_natAbs hp hp8 hef hf]
  have he_odd : Odd e := Int.odd_iff.mpr (by omega)
  rcases lt_or_gt_of_ne (by omega : e ≠ 0) with hneg | hpos
  · have habs : (e.natAbs : ℤ) = -e := by have := Int.ofNat_natAbs_of_nonpos hneg.le; omega
    rw [habs, TauCeti.kroneckerSym_neg_two_of_odd he_odd,
      TauCeti.kroneckerSym_neg_two_of_odd he_odd.neg]
    simp only [show ¬ 0 < e by omega, iff_false]
    by_cases he8 : e % 8 = 3
    · rw [ite_eq_left (Or.inr he8), ite_eq_right (by omega)]; decide
    · rw [ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]; decide
  · rw [Int.ofNat_natAbs_of_nonneg hpos.le]; simp [hpos]

/-- Sharp repaired Lemma 3 (`\label{Lem1}`): when $p = e^2 - 2 f^2 \equiv 1 \pmod 8$ is prime with
$e > 0$, $e \equiv 3 \pmod 4$, and $f \equiv 2 \pmod 4$,
$(p / 2)_4 = (2 / p)_4 = \left(\frac{-2}{e}\right)$. -/
theorem lemma3_quarticSym_repaired {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he : e % 4 = 3) (hf : f % 4 = 2) :
    ratFourthPowerAtTwo p = ratFourthPowerTwo p ∧
      ratFourthPowerTwo p = TauCeti.kroneckerSym (-2) e := by
  have heq := (ratFourthPowerAtTwo_eq_ratFourthPowerTwo_iff hp hp8 hef he hf).mpr he_pos
  exact ⟨heq, heq.symm.trans (ratFourthPowerAtTwo_eq_kroneckerSym hp8 hef he hf)⟩

/-- For a prime $p \equiv 1 \pmod 8$ with $p = e^2 - 2 f^2$, $e > 0$, $e \equiv 3 \pmod 4$, and
$f \equiv 2 \pmod 4$, $(2 / p)_4 = 1$ holds if and only if $e \equiv 3 \pmod 8$. -/
theorem ratFourthPowerTwo_eq_one_iff_mod_eight_eq_three {p : ℕ} {e f : ℤ}
    (hp : p.Prime) (hp8 : p % 8 = 1) (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2)
    (he_pos : 0 < e) (he : e % 4 = 3) (hf : f % 4 = 2) :
    ratFourthPowerTwo p = 1 ↔ e % 8 = 3 := by
  obtain ⟨heq, _⟩ := lemma3_quarticSym_repaired hp hp8 hef he_pos he hf
  rw [← heq, ratFourthPowerAtTwo_eq_one_iff hp8,
    mod_sixteen_eq_one_iff_mod_eight_eq_three hef he hf]

/-- Counterexample to Lemma 3 (`\label{Lem1}`) in `arXiv:2510.10295v1` when $e \equiv 1 \pmod 4$:
for $p = 73$, $e = 9 > 0$, and $f = 2$, $73 = 9^2 - 2 \cdot 2^2 \equiv 1 \pmod 8$ and
$f \equiv 2 \pmod 4$, yet $(73 / 2)_4 = -1 \ne 1 = \left(\frac{-2}{9}\right)$. -/
theorem lemma3_counterexample_p73 :
    Nat.Prime 73 ∧ 73 % 8 = 1 ∧ (73 : ℤ) = 9 ^ 2 - 2 * 2 ^ 2 ∧ (0 : ℤ) < 9 ∧ (2 : ℤ) % 4 = 2 ∧
      ratFourthPowerAtTwo 73 = -1 ∧ TauCeti.kroneckerSym (-2) 9 = 1 ∧
      ratFourthPowerAtTwo 73 ≠ TauCeti.kroneckerSym (-2) 9 := by
  rw [ratFourthPowerAtTwo_def, TauCeti.kroneckerSym_neg_two_of_odd (by decide : Odd (9 : ℤ))]
  decide

/-- Counterexample to Lemma 3 (`\label{Lem1}`) in `arXiv:2510.10295v1` when $e < 0$:
for $p = 113$, $e = -11$, and $f = 2$, $(113 / 2)_4 = 1$ and $(2 / 113)_4 = 1$, whereas
$\left(\frac{-2}{-11}\right) = -1$. -/
theorem lemma3_counterexample_p113_neg :
    Nat.Prime 113 ∧ 113 % 8 = 1 ∧ (113 : ℤ) = (-11) ^ 2 - 2 * 2 ^ 2 ∧ (2 : ℤ) % 4 = 2 ∧
      ratFourthPowerAtTwo 113 = 1 ∧ ratFourthPowerTwo 113 = 1 ∧
      TauCeti.kroneckerSym (-2) (-11) = -1 := by
  rw [ratFourthPowerAtTwo_def, ratFourthPowerTwo_eq_kroneckerSym_natAbs (e := -11) (f := 2)
      (by decide) (by decide) (by decide) (by decide),
    show ((-11 : ℤ).natAbs : ℤ) = 11 by rfl,
    TauCeti.kroneckerSym_neg_two_of_odd (by decide : Odd (11 : ℤ)),
    TauCeti.kroneckerSym_neg_two_of_odd (by decide : Odd (-11 : ℤ))]
  decide

/-- Counterexample to Lemma 3 (`\label{Lem1}`) in `arXiv:2510.10295v1` on a normalized
representation (`IsNormRep`) with $e < 0$: for $p = 17$, $e = -5$, and $f = 2$,
`IsNormRep 17 (-5) 2` holds, yet $(17 / 2)_4 = 1 \ne -1 = (2 / 17)_4$. -/
theorem lemma3_counterexample_p17_neg :
    IsNormRep 17 (-5) 2 ∧ ratFourthPowerAtTwo 17 = 1 ∧ ratFourthPowerTwo 17 = -1 ∧
      ratFourthPowerAtTwo 17 ≠ ratFourthPowerTwo 17 := by
  rw [isNormRep_iff, ratFourthPowerAtTwo_def,
    ratFourthPowerTwo_eq_kroneckerSym_natAbs (e := -5) (f := 2)
      (by decide) (by decide) (by decide) (by decide),
    show ((-5 : ℤ).natAbs : ℤ) = 5 by rfl,
    TauCeti.kroneckerSym_neg_two_of_odd (by decide : Odd (5 : ℤ))]
  decide


end Papers.arxiv_2510_10295

end
