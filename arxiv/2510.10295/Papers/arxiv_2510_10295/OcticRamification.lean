module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2510_10295.CyclicOcticExtension
import Mathlib.RingTheory.Ideal.NatInt
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Ramification
import TauCeti.NumberTheory.NumberField.IntegralSqrt

/-!
# Octic Ramification, Real/Complex Signatures, and Counterexample Witnesses for `ℚ(√(2p))`

This module completes the formalization of Section 2 of Franz Lemmermeyer, *Octic Hilbert 2-class
fields of $\mathbb{Q}(\sqrt{2p})$* (`arXiv:2510.10295`), establishing:
1. Lemmermeyer's dyadic congruence modulo $4$ for $((1 + \sqrt{\alpha})/\sqrt{2})^2$ when
   $e \equiv 3 \pmod 8, f \equiv 2 \pmod 4$, and the exact square congruence modulo $4\mathcal{O}_K$
   for the unit-shifted octic radicand $\mu = (u\sqrt{2} + (r + s\sqrt{2})\sqrt{\alpha})
   (1 + \mathrm{sgn} \cdot \sqrt{2})$ under the matching dyadic sign condition
   $u + r + s + f/2 \equiv 1 + \mathrm{sgn} \pmod 4$.
2. Finite-prime unramifiedness of $K_8 / k_{\mathrm{gen}}$ outside $2$ for *both* unit signs
   $\varepsilon = 1 \pm \sqrt{2}$ under primitivity $\gcd(u, \gcd(r, s)) = 1$, and global
   finite-prime unramifiedness of $K_8 / k$ (making $K_8$ the cyclic octic unramified 2-extension
   of $k = \mathbb{Q}(\sqrt{2p})$) under the matching dyadic sign $\varepsilon$.
3. The real/complex signature dichotomy of $K_8$: $K_8$ is totally real when
   $\varepsilon = 1 + \sqrt{2}$ (`sgn = 1`, i.e. $u + r + s + f/2 \equiv 2 \pmod 4$) and totally
   complex when $\varepsilon = 1 - \sqrt{2}$ (`sgn = -1`, i.e. $u + r + s + f/2 \equiv 0 \pmod 4$).
4. Formal counterexample witnesses for $p = 113, e = 11, f = 2$:
   - Without $u > 0$, $(-5, 1, -1)$ flips the signature of $\mu_0$ from `(++--)` to `(--++)`.
   - With $\varepsilon = 1$ (unit norm $+1$ instead of $-1$), $K(\sqrt{\mu_0})$ is not normal over
     $k = \mathbb{Q}(\sqrt{226})$.
   - Without primitivity $\gcd(u, \gcd(r, s)) = 1$, the scaled solution $(15, 3, -3)$ has
     denominator $g = 1$ yet $K(\sqrt{\mu})$ ramifies at every prime ideal above $3$.

## Main declarations

* `dyadicHalf_sq_congr_mod_four`: $((1 + \sqrt{\alpha})/\sqrt{2})^2 \equiv
  1 + \sqrt{\alpha} + (f/2)\sqrt{2} \pmod{4\mathcal{O}_K}$.
* `octicRadicand_sq_congr_mod_four`: $\mu \equiv x^2 \pmod{4\mathcal{O}_K}$ under
  the matching dyadic sign $\mathrm{sgn} \in \{1, -1\}$.
* `isUnramifiedIn_octicField_over_quartic_outside_two`: $K_8 / K$ is unramified at
  every odd prime ideal of $\mathcal{O}_K$ for both $\mathrm{sgn} = \pm 1$.
* `isUnramifiedIn_octicField_over_baseField`: $K_8 / k$ is unramified at all finite
  primes of $\mathcal{O}_k$ under the matching dyadic sign.
* `isTotallyReal_octicField_plus`,
  `isTotallyComplex_octicField_minus`: signature dichotomy of $K_8$.
* `counterexample_p113_neg_u_flips_signature`,
  `counterexample_p113_eps_one_not_normal_over_baseField`,
  `counterexample_p113_nonprimitive_ramifies_at_three`: formal errata witnesses.

## Source correspondence

* `Hcf-2p.tex`, Section 2 (L396–408 dyadic analysis, L457–477 main
  cyclic octic theorem, and Tables 3–4).

## Formalization notes

See `README.md#formalization-notes` for statement discrepancies in `arXiv:2510.10295v1` on
`\label{E2p1}` (`counterexample_p113_neg_u_flips_signature`,
`counterexample_p113_eps_one_not_normal_over_baseField`,
`counterexample_p113_nonprimitive_ramifies_at_three`).
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain
open scoped NumberField


/-! ### Part 6: Dyadic square congruence modulo `4 𝓞 K` and finite-prime unramifiedness -/

/-- Automatic oddness of $r$ and $s$ from $u$ odd, $e \equiv 3 \pmod 8$, and
$u^2 = e r^2 + 4 f r s + 2 e s^2$. -/
theorem odd_r_and_s_of_odd_u {e f u r s : ℤ} (he8 : e % 8 = 3)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) (hu : Odd u) :
    Odd r ∧ Odd s := by
  obtain ⟨ku, rfl⟩ := hu
  have hr_odd : Odd r := by
    rw [Int.odd_iff]
    by_contra hr0
    have hr2 : r % 2 = 0 := by omega
    obtain ⟨kr, rfl⟩ : ∃ kr, r = 2 * kr := ⟨r / 2, by omega⟩
    have hmod4 := congrArg (· % 4) hc4
    have hlhs : ((2 * ku + 1) ^ 2) % 4 = 1 := by
      have : (2 * ku + 1) ^ 2 = 1 + 4 * (ku ^ 2 + ku) := by ring
      rw [this]; omega
    have hrhs : (e * (2 * kr) ^ 2 + 4 * f * (2 * kr) * s + 2 * e * s ^ 2) % 4 ≠ 1 := by
      have h1 : e * (2 * kr) ^ 2 + 4 * f * (2 * kr) * s + 2 * e * s ^ 2 =
          2 * e * s ^ 2 + 4 * (e * kr ^ 2 + 2 * f * kr * s) := by ring
      rw [h1]
      rcases Int.even_or_odd s with ⟨ks, rfl⟩ | ⟨ks, rfl⟩
      · have h2 : 2 * e * (ks + ks) ^ 2 = 4 * (2 * e * ks ^ 2) := by ring
        rw [h2]; omega
      · have h2 : 2 * e * (2 * ks + 1) ^ 2 = 2 * e + 4 * (2 * e * (ks ^ 2 + ks)) := by ring
        rw [h2]; omega
    exact hrhs (hmod4 ▸ hlhs)
  refine ⟨hr_odd, ?_⟩
  obtain ⟨kr, rfl⟩ := hr_odd
  rw [Int.odd_iff]
  by_contra hs0
  have hs2 : s % 2 = 0 := by omega
  obtain ⟨ks, rfl⟩ : ∃ ks, s = 2 * ks := ⟨s / 2, by omega⟩
  have hmod8 := congrArg (· % 8) hc4
  have hlhs8 : ((2 * ku + 1) ^ 2) % 8 = 1 := by
    rcases Int.even_or_odd ku with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (2 * (m + m) + 1) ^ 2 = 1 + 8 * (2 * m ^ 2 + m) := by ring
      rw [this]; omega
    · have : (2 * (2 * m + 1) + 1) ^ 2 = 1 + 8 * (2 * m ^ 2 + 3 * m + 1) := by ring
      rw [this]; omega
  have hr2_8 : ((2 * kr + 1) ^ 2) % 8 = 1 := by
    rcases Int.even_or_odd kr with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (2 * (m + m) + 1) ^ 2 = 1 + 8 * (2 * m ^ 2 + m) := by ring
      rw [this]; omega
    · have : (2 * (2 * m + 1) + 1) ^ 2 = 1 + 8 * (2 * m ^ 2 + 3 * m + 1) := by ring
      rw [this]; omega
  have hrhs8 : (e * (2 * kr + 1) ^ 2 + 4 * f * (2 * kr + 1) * (2 * ks) +
      2 * e * (2 * ks) ^ 2) % 8 = 3 := by
    obtain ⟨ke, rfl⟩ : ∃ ke, e = 3 + 8 * ke := ⟨(e - 3) / 8, by omega⟩
    obtain ⟨qr, hqr⟩ : ∃ qr, (2 * kr + 1) ^ 2 = 1 + 8 * qr :=
      ⟨((2 * kr + 1) ^ 2 - 1) / 8, by omega⟩
    have h1 : (3 + 8 * ke) * (2 * kr + 1) ^ 2 + 4 * f * (2 * kr + 1) * (2 * ks) +
        2 * (3 + 8 * ke) * (2 * ks) ^ 2 =
        3 + 8 * (ke * (2 * kr + 1) ^ 2 + 3 * qr + f * (2 * kr + 1) * ks +
          (3 + 8 * ke) * ks ^ 2) := by
      linear_combination 3 * hqr
    rw [h1]; omega
  omega

/-- Integrality of $z = (1 + \sqrt{2} + \sqrt{\alpha}) / 2$ and $y = (1 + \sqrt{\alpha}) / \sqrt{2}$
in $\mathcal{O}_K$ when $e \equiv 3 \pmod 4$ and $f \equiv 2 \pmod 4$, together with
Lemmermeyer's dyadic congruence
$((1 + \sqrt{\alpha})/\sqrt{2})^2 \equiv 2 + \sqrt{\alpha} + (f/2)\sqrt{2} \pmod{4\mathcal{O}_K}$
when $e \equiv 3 \pmod 8$. -/
theorem dyadicHalf_sq_congr_mod_four {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he8 : e % 8 = 3) (hf4 : f % 4 = 2) :
    ∃ (w2O sqaO zO yO : 𝓞 (quarticClassField p e f)) (q : 𝓞 (quarticClassField p e f)),
      ((w2O : quarticClassField p e f) : ℂ) = sqrtTwoC ∧
      ((sqaO : quarticClassField p e f) : ℂ) = sqrtAlphaC e f ∧
      ((zO : quarticClassField p e f) : ℂ) = (1 + sqrtTwoC + sqrtAlphaC e f) / 2 ∧
      ((yO : quarticClassField p e f) : ℂ) = (1 + sqrtAlphaC e f) / sqrtTwoC ∧
      yO = w2O * zO - 1 ∧
      sqaO = 2 * zO - 1 - w2O ∧
      yO ^ 2 - (2 + sqaO + ((f / 2 : ℤ) : 𝓞 (quarticClassField p e f)) * w2O) = 4 * q := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  let K := quarticClassField p e f
  let w2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
  let sqaK : K := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  have hw2_sq : w2K ^ 2 = algebraMap ℤ K 2 := by
    apply Subtype.ext; change sqrtTwoC ^ 2 = 2; exact sqrtTwoC_sq
  let w2O : 𝓞 K := NumberField.integralSqrt hw2_sq
  have hw2O_coe : algebraMap (𝓞 K) K w2O = w2K := NumberField.algebraMap_integralSqrt hw2_sq
  have hw2O_C : ((w2O : K) : ℂ) = sqrtTwoC := congrArg Subtype.val hw2O_coe
  have hsqa_int : IsIntegral ℤ sqaK := by
    have hintO : IsIntegral (𝓞 K) sqaK :=
      IsIntegral.of_pow two_pos (by
        have h : sqaK ^ 2 = algebraMap (𝓞 K) K ((e : 𝓞 K) + (f : 𝓞 K) * w2O) := by
          apply Subtype.ext
          change (sqrtAlphaC e f) ^ 2 = (e : ℂ) + (f : ℂ) * ((w2O : K) : ℂ)
          rw [sqrtAlphaC_sq, alphaC_eq, hw2O_C]
        exact h ▸ isIntegral_algebraMap)
    exact isIntegral_trans (R := ℤ) _ hintO
  let sqaO : 𝓞 K := ⟨sqaK, hsqa_int⟩
  obtain ⟨ke, hke⟩ : ∃ ke : ℤ, e = 3 + 8 * ke := ⟨(e - 3) / 8, by omega⟩
  obtain ⟨kf, hkf⟩ : ∃ kf : ℤ, f = 2 + 4 * kf := ⟨(f - 2) / 4, by omega⟩
  let zK : K := (1 + w2K + sqaK) / 2
  let cO : 𝓞 K := (-2 * ke : ℤ) + (-kf : ℤ) * w2O
  have hz_quad : zK ^ 2 - (1 + w2K) * zK + algebraMap (𝓞 K) K cO = 0 := by
    apply Subtype.ext
    dsimp [cO]
    change ((1 + sqrtTwoC + sqrtAlphaC e f) / 2) ^ 2 -
      (1 + sqrtTwoC) * ((1 + sqrtTwoC + sqrtAlphaC e f) / 2) +
      (((-2 * ke : ℤ) : ℂ) + ((-kf : ℤ) : ℂ) * ((w2O : K) : ℂ)) = 0
    rw [hw2O_C]; push_cast
    calc ((1 + sqrtTwoC + sqrtAlphaC e f) / 2) ^ 2 -
            (1 + sqrtTwoC) * ((1 + sqrtTwoC + sqrtAlphaC e f) / 2) +
            (-2 * ke + -kf * sqrtTwoC)
        = ((sqrtAlphaC e f) ^ 2 - (1 + sqrtTwoC) ^ 2 +
            4 * (-2 * ke + -kf * sqrtTwoC)) / 4 := by ring
      _ = 0 := by
          rw [sqrtAlphaC_sq, alphaC_eq, hke, hkf]
          push_cast; linear_combination -sqrtTwoC_sq / 4
  let pz : (𝓞 K)[X] := X ^ 2 - C (1 + w2O) * X + C cO
  have hz_intO : IsIntegral (𝓞 K) zK := ⟨pz, by dsimp [pz]; monicity!, by
    have heval : eval₂ (algebraMap (𝓞 K) K) zK pz =
        zK ^ 2 - (1 + algebraMap (𝓞 K) K w2O) * zK + algebraMap (𝓞 K) K cO := by
      simp [pz, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    rw [heval, hw2O_coe]; exact hz_quad⟩
  let zO : 𝓞 K := ⟨zK, isIntegral_trans (R := ℤ) _ hz_intO⟩
  let yO : 𝓞 K := w2O * zO - 1
  have hyO_coe : ((yO : K) : ℂ) = (1 + sqrtAlphaC e f) / sqrtTwoC := by
    change ((w2O : K) : ℂ) * ((1 + sqrtTwoC + sqrtAlphaC e f) / 2) - 1 = _
    rw [hw2O_C]; apply mul_left_cancel₀ sqrtTwoC_ne_zero
    have hrhs : sqrtTwoC * ((1 + sqrtAlphaC e f) / sqrtTwoC) = 1 + sqrtAlphaC e f :=
      mul_div_cancel₀ _ sqrtTwoC_ne_zero
    rw [hrhs]; linear_combination (sqrtTwoC + 1 + sqrtAlphaC e f) * sqrtTwoC_sq / 2
  have hsqa_eq : sqaO = 2 * zO - 1 - w2O := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    apply Subtype.ext
    change sqrtAlphaC e f = 2 * ((1 + sqrtTwoC + sqrtAlphaC e f) / 2) - 1 - ((w2O : K) : ℂ)
    rw [hw2O_C]; ring
  let qO : 𝓞 K := ke
  have hcongr : yO ^ 2 - (2 + sqaO + ((f / 2 : ℤ) : 𝓞 K) * w2O) = 4 * qO := by
    have hf_div : f / 2 = 1 + 2 * kf := by omega
    rw [hf_div]
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    apply Subtype.ext
    change ((yO : K) : ℂ) ^ 2 - (2 + sqrtAlphaC e f + ((1 + 2 * kf : ℤ) : ℂ) * ((w2O : K) : ℂ)) =
      4 * (ke : ℂ)
    rw [hyO_coe, hw2O_C]
    have hy2 : ((1 + sqrtAlphaC e f) / sqrtTwoC) ^ 2 =
        (1 + 2 * sqrtAlphaC e f + (e + f * sqrtTwoC)) / 2 := by
      rw [div_pow, sqrtTwoC_sq]
      congr 1
      calc (1 + sqrtAlphaC e f) ^ 2 = 1 + 2 * sqrtAlphaC e f + (sqrtAlphaC e f) ^ 2 := by ring
        _ = _ := by rw [sqrtAlphaC_sq, alphaC_eq]
    rw [hy2, hke, hkf]; push_cast; ring
  exact ⟨w2O, sqaO, zO, yO, qO, hw2O_C, rfl, rfl, hyO_coe, rfl, hsqa_eq, hcongr⟩

/-- **Exact square congruence modulo $4\mathcal{O}_K$ for the octic radicand**: when
$e \equiv 3 \pmod 8$, $f \equiv 2 \pmod 4$, $u, r, s$ are odd, and $\mathrm{sgn} \in \{1, -1\}$
satisfies $(u + r + s + f/2) \equiv 1 + \mathrm{sgn} \pmod 4$ (i.e. `sgn = 1` when
$u + r + s + f/2 \equiv 2 \pmod 4$ and `sgn = -1` when $u + r + s + f/2 \equiv 0 \pmod 4$), the
unit-shifted radicand $\mu = (u\sqrt{2} + (r + s\sqrt{2})\sqrt{\alpha})(1 + \mathrm{sgn}\sqrt{2})$
lies in $\mathcal{O}_K$ and is a square modulo $4\mathcal{O}_K$. -/
theorem octicRadicand_sq_congr_mod_four {p : ℕ} (hp : p.Prime)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (he8 : e % 8 = 3) (hf4 : f % 4 = 2)
    (hu : Odd u) (hr : Odd r) (hs : Odd s)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcond : (u + r + s + f / 2) % 4 = (1 + sgn) % 4) :
    ∃ (μO xO qO : 𝓞 (quarticClassField p e f)),
      ((μO : quarticClassField p e f) : ℂ) = octicRadicandC e f u r s sgn ∧
      xO ^ 2 - μO = 4 * qO := by
  let K := quarticClassField p e f
  obtain ⟨w2O, sqaO, zO, _, _, hw2_coe, hsqa_coe, hz_coe, _, _, hsqa_eq, _⟩ :=
    dyadicHalf_sq_congr_mod_four hp hef he8 hf4
  let μO : 𝓞 K :=
    ((u : 𝓞 K) * w2O + ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) * (1 + (sgn : 𝓞 K) * w2O)
  have hμO_coe : ((μO : K) : ℂ) = octicRadicandC e f u r s sgn := by
    rw [octicRadicandC_eq he_pos hp hef]
    change (((u : ℂ) * ((w2O : K) : ℂ) +
        ((r : ℂ) + (s : ℂ) * ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ)) *
      (1 + (sgn : ℂ) * ((w2O : K) : ℂ))) = _
    rw [hw2_coe, hsqa_coe]
  obtain ⟨ke, hke⟩ : ∃ ke : ℤ, e = 3 + 8 * ke := ⟨(e - 3) / 8, by omega⟩
  obtain ⟨kf, hkf⟩ : ∃ kf : ℤ, f = 2 + 4 * kf := ⟨(f - 2) / 4, by omega⟩
  obtain ⟨ku, hku⟩ : ∃ ku : ℤ, u = 1 + 2 * ku := ⟨(u - 1) / 2, by obtain ⟨k, rfl⟩ := hu; omega⟩
  obtain ⟨kr, hkr⟩ : ∃ kr : ℤ, r = 1 + 2 * kr := ⟨(r - 1) / 2, by obtain ⟨k, rfl⟩ := hr; omega⟩
  obtain ⟨ks, hks⟩ : ∃ ks : ℤ, s = 1 + 2 * ks := ⟨(s - 1) / 2, by obtain ⟨k, rfl⟩ := hs; omega⟩
  have hf_half : f / 2 = 1 + 2 * kf := by omega
  have hw2_sq : w2O ^ 2 = 2 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
    change ((w2O : K) : ℂ) ^ 2 = 2; rw [hw2_coe, sqrtTwoC_sq]
  have hz_sq : zO ^ 2 = (2 * ke : 𝓞 K) + (kf : 𝓞 K) * w2O + zO + w2O * zO := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
    change ((zO : K) : ℂ) ^ 2 =
      2 * (ke : ℂ) + (kf : ℂ) * ((w2O : K) : ℂ) + ((zO : K) : ℂ) +
        ((w2O : K) : ℂ) * ((zO : K) : ℂ)
    rw [hz_coe, hw2_coe]
    calc ((1 + sqrtTwoC + sqrtAlphaC e f) / 2) ^ 2
        = ((1 + sqrtTwoC) ^ 2 + 2 * (1 + sqrtTwoC) * sqrtAlphaC e f +
            (sqrtAlphaC e f) ^ 2) / 4 := by ring
      _ = _ := by
          rw [sqrtAlphaC_sq, alphaC_eq, hke, hkf]; push_cast
          linear_combination -sqrtTwoC_sq / 4
  have hsq_b : ∀ b : ℤ,
      ((-1 : 𝓞 K) + ((b - 1 : ℤ) : 𝓞 K) * w2O + 2 * zO + w2O * zO) ^ 2 =
        ((3 - 4 * b + 2 * b ^ 2 + 12 * ke + 8 * kf : ℤ) : 𝓞 K) +
          ((2 - 2 * b + 8 * ke + 6 * kf : ℤ) : 𝓞 K) * w2O +
          ((6 + 4 * b : ℤ) : 𝓞 K) * zO +
          ((4 + 4 * b : ℤ) : 𝓞 K) * (w2O * zO) := by
    intro b; push_cast
    linear_combination
      (((b : 𝓞 K) - 1) ^ 2 + 2 * ((b : 𝓞 K) + 1) * zO + zO ^ 2 + 4 * (kf : 𝓞 K)) * hw2_sq +
      (6 + 4 * w2O) * hz_sq
  have hμ_basis : μO =
      ((-r - 2 * s + 2 * sgn * u - 2 * sgn * r - 2 * sgn * s : ℤ) : 𝓞 K) +
        ((u - r - s - sgn * r - 2 * sgn * s : ℤ) : 𝓞 K) * w2O +
        ((2 * r + 4 * sgn * s : ℤ) : 𝓞 K) * zO +
        ((2 * s + 2 * sgn * r : ℤ) : 𝓞 K) * (w2O * zO) := by
    dsimp [μO]; rw [hsqa_eq]; push_cast
    linear_combination
      (-(s : 𝓞 K) + (sgn : 𝓞 K) * (u : 𝓞 K) - (sgn : 𝓞 K) * (r : 𝓞 K) -
        (sgn : 𝓞 K) * (s : 𝓞 K) - (sgn : 𝓞 K) * (s : 𝓞 K) * w2O +
        2 * (sgn : 𝓞 K) * (s : 𝓞 K) * zO) * hw2_sq
  have hlin : ∀ (b q0 q1 q2 q3 : ℤ),
      (3 - 4 * b + 2 * b ^ 2 + 12 * ke + 8 * kf) -
          (-r - 2 * s + 2 * sgn * u - 2 * sgn * r - 2 * sgn * s) = 4 * q0 →
      (2 - 2 * b + 8 * ke + 6 * kf) - (u - r - s - sgn * r - 2 * sgn * s) = 4 * q1 →
      (6 + 4 * b) - (2 * r + 4 * sgn * s) = 4 * q2 →
      (4 + 4 * b) - (2 * s + 2 * sgn * r) = 4 * q3 →
      ∃ xO qO : 𝓞 K, xO ^ 2 - μO = 4 * qO := by
    intro b q0 q1 q2 q3 h0 h1 h2 h3
    refine ⟨(-1 : 𝓞 K) + ((b - 1 : ℤ) : 𝓞 K) * w2O + 2 * zO + w2O * zO,
      (q0 : 𝓞 K) + (q1 : 𝓞 K) * w2O + (q2 : 𝓞 K) * zO + (q3 : 𝓞 K) * (w2O * zO), ?_⟩
    rw [hsq_b b, hμ_basis]
    have c0 : ((3 - 4 * b + 2 * b ^ 2 + 12 * ke + 8 * kf : ℤ) : 𝓞 K) -
        ((-r - 2 * s + 2 * sgn * u - 2 * sgn * r - 2 * sgn * s : ℤ) : 𝓞 K) = 4 * (q0 : 𝓞 K) := by
      exact_mod_cast h0
    have c1 : ((2 - 2 * b + 8 * ke + 6 * kf : ℤ) : 𝓞 K) -
        ((u - r - s - sgn * r - 2 * sgn * s : ℤ) : 𝓞 K) = 4 * (q1 : 𝓞 K) := by
      exact_mod_cast h1
    have c2 : ((6 + 4 * b : ℤ) : 𝓞 K) - ((2 * r + 4 * sgn * s : ℤ) : 𝓞 K) = 4 * (q2 : 𝓞 K) := by
      exact_mod_cast h2
    have c3 : ((4 + 4 * b : ℤ) : 𝓞 K) - ((2 * s + 2 * sgn * r : ℤ) : 𝓞 K) = 4 * (q3 : 𝓞 K) := by
      exact_mod_cast h3
    linear_combination c0 + w2O * c1 + zO * c2 + (w2O * zO) * c3
  have hb_cases : (∃ m : ℤ, kr = 2 * m) ∨ (∃ m : ℤ, kr = 2 * m + 1) := by
    rcases Int.even_or_odd kr with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨m, by ring⟩
    · exact Or.inr ⟨m, rfl⟩
  rcases hb_cases with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rcases hsgn with rfl | rfl
  · obtain ⟨l, hl⟩ : ∃ l : ℤ, ks = 2 * l + 1 - ku - kr - kf :=
      ⟨(ku + kr + ks + kf - 1) / 2, by omega⟩
    obtain ⟨xO, qO, hxq⟩ := hlin 0
      (4 + 3 * ke - 3 * ku - m + 4 * l) (3 + 2 * ke - 2 * ku - m + 3 * l)
      (-2 + 2 * kf + 2 * ku + 2 * m - 4 * l) (-1 + kf + ku - 2 * l)
      (by rw [hku, hkr, hks, hl, hm]; ring) (by rw [hku, hkr, hks, hl, hm]; ring)
      (by rw [hkr, hks, hl, hm]; ring) (by rw [hkr, hks, hl, hm]; ring)
    exact ⟨μO, xO, qO, hμO_coe, hxq⟩
  · obtain ⟨l, hl⟩ : ∃ l : ℤ, ks = 2 * l - ku - kr - kf :=
      ⟨(ku + kr + ks + kf) / 2, by omega⟩
    obtain ⟨xO, qO, hxq⟩ := hlin 0
      (1 + 3 * ke + 2 * kf + ku - m) (2 * ke + 2 * kf + m - l)
      (2 - 2 * kf - 2 * ku - 6 * m + 4 * l) (1 + kf + ku + 4 * m - 2 * l)
      (by rw [hku, hkr, hks, hl, hm]; ring) (by rw [hku, hkr, hks, hl, hm]; ring)
      (by rw [hkr, hks, hl, hm]; ring) (by rw [hkr, hks, hl, hm]; ring)
    exact ⟨μO, xO, qO, hμO_coe, hxq⟩
  · obtain ⟨l, hl⟩ : ∃ l : ℤ, ks = 2 * l + 1 - ku - kr - kf :=
      ⟨(ku + kr + ks + kf - 1) / 2, by omega⟩
    obtain ⟨xO, qO, hxq⟩ := hlin 1
      (3 + 3 * ke - 3 * ku - m + 4 * l) (2 + 2 * ke - 2 * ku - m + 3 * l)
      (2 * kf + 2 * ku + 2 * m - 4 * l) (kf + ku - 2 * l)
      (by rw [hku, hkr, hks, hl, hm]; ring) (by rw [hku, hkr, hks, hl, hm]; ring)
      (by rw [hkr, hks, hl, hm]; ring) (by rw [hkr, hks, hl, hm]; ring)
    exact ⟨μO, xO, qO, hμO_coe, hxq⟩
  · obtain ⟨l, hl⟩ : ∃ l : ℤ, ks = 2 * l - ku - kr - kf :=
      ⟨(ku + kr + ks + kf) / 2, by omega⟩
    obtain ⟨xO, qO, hxq⟩ := hlin 1
      (3 * ke + 2 * kf + ku - m) (2 * ke + 2 * kf + m - l)
      (-2 * kf - 2 * ku - 6 * m + 4 * l) (4 + kf + ku + 4 * m - 2 * l)
      (by rw [hku, hkr, hks, hl, hm]; ring) (by rw [hku, hkr, hks, hl, hm]; ring)
      (by rw [hkr, hks, hl, hm]; ring) (by rw [hkr, hks, hl, hm]; ring)
    exact ⟨μO, xO, qO, hμO_coe, hxq⟩

/-- Integral generators $\sqrt{2}, \sqrt{\alpha}, \sqrt{\alpha'} \in \mathcal{O}_K$ of
`quarticClassField p e f`. -/
private lemma quartic_integral_generators {p : ℕ} (hp : p.Prime)
    {e f : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) :
    ∃ (w2O sqaO sqapO : 𝓞 (quarticClassField p e f)),
      ((w2O : quarticClassField p e f) : ℂ) = sqrtTwoC ∧
      ((sqaO : quarticClassField p e f) : ℂ) = sqrtAlphaC e f ∧
      ((sqapO : quarticClassField p e f) : ℂ) = sqrtAlphaConjC e f := by
  let K := quarticClassField p e f
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  let w2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
  let sqaK : K := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let sqapK : K := ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf⟩
  have hw2_sq : w2K ^ 2 = algebraMap ℤ K 2 := by
    apply Subtype.ext; change sqrtTwoC ^ 2 = 2; exact sqrtTwoC_sq
  let w2O : 𝓞 K := NumberField.integralSqrt hw2_sq
  have hw2O_C : ((w2O : K) : ℂ) = sqrtTwoC :=
    congrArg Subtype.val (NumberField.algebraMap_integralSqrt hw2_sq)
  have hsqa_int : IsIntegral ℤ sqaK := isIntegral_trans (R := ℤ) _
    (IsIntegral.of_pow two_pos (by
      have h : sqaK ^ 2 = algebraMap (𝓞 K) K ((e : 𝓞 K) + (f : 𝓞 K) * w2O) := by
        apply Subtype.ext; change (sqrtAlphaC e f) ^ 2 = (e : ℂ) + (f : ℂ) * ((w2O : K) : ℂ)
        rw [sqrtAlphaC_sq, alphaC_eq, hw2O_C]
      exact h ▸ isIntegral_algebraMap))
  have hsqap_int : IsIntegral ℤ sqapK := isIntegral_trans (R := ℤ) _
    (IsIntegral.of_pow two_pos (by
      have h : sqapK ^ 2 = algebraMap (𝓞 K) K ((e : 𝓞 K) - (f : 𝓞 K) * w2O) := by
        apply Subtype.ext; change (sqrtAlphaConjC e f) ^ 2 = (e : ℂ) - (f : ℂ) * ((w2O : K) : ℂ)
        rw [sqrtAlphaConjC_sq, alphaConjC_eq, hw2O_C]
      exact h ▸ isIntegral_algebraMap))
  exact ⟨w2O, ⟨sqaK, hsqa_int⟩, ⟨sqapK, hsqap_int⟩, hw2O_C, rfl, rfl⟩

/-- Key ideal-coprimality lemma in $\mathcal{O}_K$: for any prime ideal $\mathfrak{P} \subset
\mathcal{O}_K$ of a primitive $C_4$ solution $\gcd(u, \gcd(r, s)) = 1$ with $2 \notin \mathfrak{P}$,
at least one of the two conjugate radicands $\mu_1$ or $\mu_2 = \sigma(\mu_1)$ avoids
$\mathfrak{P}$. -/
private lemma exists_unramified_octic_generator_at_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hprim : Int.gcd u (Int.gcd r s) = 1)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (𝔓 : Ideal (𝓞 (quarticClassField p e f))) [𝔓.IsPrime]
    (h2_notMem : (2 : 𝓞 (quarticClassField p e f)) ∉ 𝔓) :
    Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s sgn)) 𝔓 := by
  let K := quarticClassField p e f
  let K8 := octicField p e f u r s sgn
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  let w2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
  let sqpK : K := ⟨sqrtPrimeC p, sqrtPrimeC_mem_quarticClassField p hf⟩
  let sqaK : K := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let sqapK : K := ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf⟩
  obtain ⟨w2O, sqaO, sqapO, hw2O_C, hsqaO_C, hsqapO_C⟩ := quartic_integral_generators hp hef
  let eps1O : 𝓞 K := 1 + (sgn : 𝓞 K) * w2O
  let eps2O : 𝓞 K := 1 - (sgn : 𝓞 K) * w2O
  have heps_unit : eps1O * eps2O = -1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
    change (1 + (sgn : ℂ) * ((w2O : K) : ℂ)) * (1 - (sgn : ℂ) * ((w2O : K) : ℂ)) = -1
    rw [hw2O_C]; rcases hsgn with rfl | rfl <;> linear_combination -sqrtTwoC_sq
  let μ1O : 𝓞 K := ((u : 𝓞 K) * w2O + ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) * eps1O
  let μ2O : 𝓞 K := (-(u : 𝓞 K) * w2O + ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) * eps2O
  let μ3O : 𝓞 K := ((u : 𝓞 K) * w2O - ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) * eps1O
  let μ4O : 𝓞 K := (-(u : 𝓞 K) * w2O - ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) * eps2O
  obtain ⟨hz1_mem, hz2_mem, _, _⟩ := octic_roots_mem_octicField hp hef he_pos hu_pos hc4 hsgn
  obtain ⟨hz1_ne, hz2_ne, _, _⟩ := octic_roots_ne_zero hp hef he_pos hu_pos hc4 hsgn
  let γ1 : K8 := ⟨cSqrtReal (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)), hz1_mem⟩
  let γ2 : K8 := ⟨cSqrtReal (octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)), hz2_mem⟩
  have hγ1_sq : γ1 ^ 2 = algebraMap (𝓞 K) K8 μ1O := by
    apply Subtype.ext
    change (cSqrtReal (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2))) ^ 2 =
      ((μ1O : K) : ℂ)
    rw [cSqrtReal_sq]
    have h1 : (((octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) : ℝ)) : ℂ) =
        octicRadicandC e f u r s sgn := by
      rw [octicRadicandC_def, octicRadicandReal1_def]
    rw [h1, octicRadicandC_eq he_pos hp hef]
    dsimp [μ1O, eps1O]
    change _ = (((u : ℂ) * ((w2O : K) : ℂ) +
        ((r : ℂ) + (s : ℂ) * ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ)) *
      (1 + (sgn : ℂ) * ((w2O : K) : ℂ)))
    rw [hw2O_C, hsqaO_C]
  obtain ⟨ha_pos, hap_pos, _⟩ := alphaReal_pos_of_pos hp hef he_pos
  have hγ2_sq : γ2 ^ 2 = algebraMap (𝓞 K) K8 μ2O := by
    apply Subtype.ext
    change (cSqrtReal (octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2))) ^ 2 =
      ((μ2O : K) : ℂ)
    rw [cSqrtReal_sq, octicRawReal2_def]
    dsimp [μ2O, eps2O]
    change _ = ((-(u : ℂ) * ((w2O : K) : ℂ) +
        ((r : ℂ) - (s : ℂ) * ((w2O : K) : ℂ)) * ((sqapO : K) : ℂ)) *
      (1 - (sgn : ℂ) * ((w2O : K) : ℂ)))
    rw [hw2O_C, hsqapO_C, sqrtAlphaConjC_def, cSqrtReal_of_nonneg hap_pos.le, sqrtTwoC_def]
    push_cast; rfl
  have hγ1_gen : IntermediateField.adjoin K {γ1} = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    set N := ((IntermediateField.adjoin K {γ1}).restrictScalars ℚ).map K8.val
    have hLN : octicField p e f u r s sgn ≤ N := by
      rw [octicField_def, adjoin_le_iff]
      rintro w (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, IntermediateField.mem_map]
      · exact ⟨algebraMap K K8 w2K, IntermediateField.algebraMap_mem _ w2K, rfl⟩
      · exact ⟨algebraMap K K8 sqpK, IntermediateField.algebraMap_mem _ sqpK, rfl⟩
      · exact ⟨algebraMap K K8 sqaK, IntermediateField.algebraMap_mem _ sqaK, rfl⟩
      · exact ⟨γ1, mem_adjoin_simple_self K γ1, by
          change cSqrtReal (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)) = _
          rw [sqrtOcticC_def, octicRadicandReal1_def]⟩
    have hyN : y.1 ∈ N := hLN y.2
    rw [IntermediateField.mem_map] at hyN
    obtain ⟨w, hw, hwy⟩ := hyN
    exact (Subtype.ext hwy : w = y) ▸ hw
  have hγ2_gen : IntermediateField.adjoin K {γ2} = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    let WK : K := (u : K) + (((r : K) + (s : K) * w2K) * sqaK -
      ((r : K) - (s : K) * w2K) * sqapK) / w2K
    obtain ⟨hW_sq, _⟩ := octic_cocycle_sq_eq hp hef he_pos hc4 hsgn
    have h12_sq : (γ1 * γ2) ^ 2 = (algebraMap K K8 WK) ^ 2 := by
      apply Subtype.ext
      change (cSqrtReal _ * cSqrtReal _) ^ 2 = (WK : ℂ) ^ 2
      rw [mul_pow, cSqrtReal_sq, cSqrtReal_sq]
      exact hW_sq.symm
    have hγ2_ne : γ2 ≠ 0 := fun h0 => hz2_ne (congrArg Subtype.val h0)
    have hγ1_mem : γ1 ∈ IntermediateField.adjoin K {γ2} := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h12_sq with h12 | h12
      · have hdiv := div_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin K {γ2}) WK)
          (mem_adjoin_simple_self K γ2)
        rwa [← h12, mul_div_cancel_right₀ _ hγ2_ne] at hdiv
      · have hdiv := div_mem
          (neg_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin K {γ2}) WK))
          (mem_adjoin_simple_self K γ2)
        have hmul : -algebraMap K K8 WK / γ2 = γ1 := by
          have hW' : -algebraMap K K8 WK = γ1 * γ2 := by linear_combination -h12
          rw [hW']; exact mul_div_cancel_right₀ γ1 hγ2_ne
        rwa [hmul] at hdiv
    have hsub : IntermediateField.adjoin K {γ1} ≤ IntermediateField.adjoin K {γ2} := by
      rw [adjoin_simple_le_iff]; exact hγ1_mem
    exact hsub (hγ1_gen ▸ mem_top)
  -- Show that `μ1O ∈ 𝔓` and `μ2O ∈ 𝔓` cannot both hold!
  have hnot_both : ¬ (μ1O ∈ 𝔓 ∧ μ2O ∈ 𝔓) := by
    rintro ⟨h1, h2⟩
    have hw2_sqO : w2O ^ 2 = 2 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
      change ((w2O : K) : ℂ) ^ 2 = 2; rw [hw2O_C, sqrtTwoC_sq]
    have hw2_notMem : w2O ∉ 𝔓 := fun hw =>
      h2_notMem (hw2_sqO ▸ (sq w2O ▸ Ideal.mul_mem_left 𝔓 w2O hw))
    have hraw1 : (u : 𝓞 K) * w2O + ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO ∈ 𝔓 := by
      have hm := Ideal.mul_mem_right eps2O 𝔓 h1
      have heq : μ1O * eps2O =
          -((u : 𝓞 K) * w2O + ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) := by
        dsimp [μ1O]; linear_combination
          ((u : 𝓞 K) * w2O + ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) * heps_unit
      rw [heq] at hm; exact (Ideal.neg_mem_iff 𝔓).mp hm
    have hraw2 : -(u : 𝓞 K) * w2O + ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO ∈ 𝔓 := by
      have hm := Ideal.mul_mem_right eps1O 𝔓 h2
      have heq : μ2O * eps1O =
          -(-(u : 𝓞 K) * w2O + ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) := by
        dsimp [μ2O]; linear_combination
          (-(u : 𝓞 K) * w2O + ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) * heps_unit
      rw [heq] at hm; exact (Ideal.neg_mem_iff 𝔓).mp hm
    have hcocycO : ((2 : 𝓞 K) * (u : 𝓞 K) + w2O * (((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO -
        ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO)) ^ 2 =
        -4 * ((u : 𝓞 K) * w2O + ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) *
          (-(u : 𝓞 K) * w2O + ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) := by
      obtain ⟨hW_sq, _⟩ := octic_cocycle_sq_eq hp hef he_pos hc4 hsgn
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
      change ((2 : ℂ) * (u : ℂ) + ((w2O : K) : ℂ) *
          (((r : ℂ) + (s : ℂ) * ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ) -
            ((r : ℂ) - (s : ℂ) * ((w2O : K) : ℂ)) * ((sqapO : K) : ℂ))) ^ 2 =
        -4 * ((u : ℂ) * ((w2O : K) : ℂ) +
            ((r : ℂ) + (s : ℂ) * ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ)) *
          (-(u : ℂ) * ((w2O : K) : ℂ) +
            ((r : ℂ) - (s : ℂ) * ((w2O : K) : ℂ)) * ((sqapO : K) : ℂ))
      rw [hw2O_C, hsqaO_C, hsqapO_C]
      have hm1C : ((octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) =
          ((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
            (1 + (sgn : ℂ) * sqrtTwoC) := by
        rw [octicRawReal1_def, sqrtAlphaC_def, cSqrtReal_of_nonneg ha_pos.le, sqrtTwoC_def]
        push_cast; rfl
      have hm2C : ((octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) =
          (-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
            (1 - (sgn : ℂ) * sqrtTwoC) := by
        rw [octicRawReal2_def, sqrtAlphaConjC_def, cSqrtReal_of_nonneg hap_pos.le, sqrtTwoC_def]
        push_cast; rfl
      rw [hm1C, hm2C] at hW_sq
      have hepsC : (1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC) = -1 := by
        rcases hsgn with rfl | rfl <;> linear_combination -sqrtTwoC_sq
      have hW2 : ((2 : ℂ) * (u : ℂ) + sqrtTwoC *
          (((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f -
            ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f)) =
          2 * ((u : ℂ) + (((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f -
            ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) / sqrtTwoC) := by
        field_simp [sqrtTwoC_ne_zero]
        linear_combination
          (((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f -
            ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) * sqrtTwoC_sq
      rw [hW2, mul_pow, hW_sq]
      calc (2 : ℂ) ^ 2 * ((((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
                (1 + (sgn : ℂ) * sqrtTwoC)) *
              ((-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
                (1 - (sgn : ℂ) * sqrtTwoC)))
          = 4 * ((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
              (-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
              ((1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC)) := by ring
        _ = _ := by rw [hepsC]; ring
    have h2u_mem : (2 : 𝓞 K) * (u : 𝓞 K) ∈ 𝔓 := by
      have hsq_mem : ((2 : 𝓞 K) * (u : 𝓞 K) + w2O * (((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO -
          ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO)) ^ 2 ∈ 𝔓 := by
        rw [hcocycO]; exact Ideal.mul_mem_right _ 𝔓 (Ideal.mul_mem_left _ _ hraw1)
      have hlin_mem : (2 : 𝓞 K) * (u : 𝓞 K) + w2O * (((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO -
          ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) ∈ 𝔓 :=
        Ideal.IsPrime.mem_of_pow_mem ‹_› 2 hsq_mem
      have hid : (2 : 𝓞 K) * (u : 𝓞 K) =
          w2O * ((u : 𝓞 K) * w2O + ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) -
          w2O * (-(u : 𝓞 K) * w2O + ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) -
          ((2 : 𝓞 K) * (u : 𝓞 K) + w2O * (((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO -
            ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO)) := by
        linear_combination -2 * (u : 𝓞 K) * hw2_sqO
      rw [hid]
      exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ hraw1) (Ideal.mul_mem_left _ _ hraw2)) hlin_mem
    have hu_mem : (u : 𝓞 K) ∈ 𝔓 := (Ideal.IsPrime.mem_or_mem ‹_› h2u_mem).resolve_left h2_notMem
    have hB_sqa_mem : ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO ∈ 𝔓 := by
      have := sub_mem hraw1 (Ideal.mul_mem_right w2O 𝔓 hu_mem)
      simpa using this
    have hC_sqap_mem : ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO ∈ 𝔓 := by
      have := add_mem hraw2 (Ideal.mul_mem_right w2O 𝔓 hu_mem)
      simpa using this
    have hp_ndvd_u : ¬ (p : ℤ) ∣ u := by
      rintro ⟨cu, hcu⟩
      have hidA : e * ((p : ℤ) * cu) ^ 2 - 2 * (p : ℤ) * s ^ 2 = (e * r + 2 * f * s) ^ 2 := by
        rw [← hcu]; linear_combination e * hc4 - 2 * s ^ 2 * hef
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_lin : (p : ℤ) ∣ (e * r + 2 * f * s) := by
        apply hpZ.dvd_of_dvd_pow (n := 2)
        rw [← hidA]
        exact ⟨e * (p : ℤ) * cu ^ 2 - 2 * s ^ 2, by ring⟩
      obtain ⟨cl, hcl⟩ := hp_dvd_lin
      have hp2_s' : 2 * (p : ℤ) * s ^ 2 = (p : ℤ) ^ 2 * (e * cu ^ 2 - cl ^ 2) := by
        calc 2 * (p : ℤ) * s ^ 2 = e * ((p : ℤ) * cu) ^ 2 - (e * r + 2 * f * s) ^ 2 := by
              linear_combination -hidA
          _ = e * ((p : ℤ) * cu) ^ 2 - ((p : ℤ) * cl) ^ 2 := by rw [hcl]
          _ = _ := by ring
      have hp_ne0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h2s2 : (p : ℤ) ∣ 2 * s ^ 2 := ⟨e * cu ^ 2 - cl ^ 2, by
        apply mul_left_cancel₀ hp_ne0
        calc (p : ℤ) * (2 * s ^ 2) = 2 * (p : ℤ) * s ^ 2 := by ring
          _ = (p : ℤ) ^ 2 * (e * cu ^ 2 - cl ^ 2) := hp2_s'
          _ = (p : ℤ) * ((p : ℤ) * (e * cu ^ 2 - cl ^ 2)) := by ring⟩
      have hndvd2 : ¬ (p : ℤ) ∣ 2 := fun hd => by
        have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hd
        have hge : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        have : p = 2 := by omega
        exact hp2 this
      have hp_s2 : (p : ℤ) ∣ s ^ 2 := (hpZ.dvd_or_dvd h2s2).resolve_left hndvd2
      have hp_s : (p : ℤ) ∣ s := hpZ.dvd_of_dvd_pow hp_s2
      obtain ⟨cs, hcs⟩ := hp_s
      have hp_er : (p : ℤ) ∣ e * r := ⟨cl - 2 * f * cs, by rw [hcs] at hcl; linarith⟩
      have hndvde : ¬ (p : ℤ) ∣ e := fun ⟨ce, hce⟩ => by
        have h2f2 : (p : ℤ) ∣ 2 * f ^ 2 := ⟨(p : ℤ) * ce ^ 2 - 1, by
          calc 2 * f ^ 2 = e ^ 2 - (p : ℤ) := by linarith [hef]
            _ = ((p : ℤ) * ce) ^ 2 - (p : ℤ) := by rw [hce]
            _ = (p : ℤ) * ((p : ℤ) * ce ^ 2 - 1) := by ring⟩
        have hp_f : (p : ℤ) ∣ f := hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h2f2).resolve_left hndvd2)
        obtain ⟨cf, hcf⟩ := hp_f
        have hp1 : (p : ℤ) ∣ 1 := ⟨ce ^ 2 - 2 * cf ^ 2, by
          apply mul_left_cancel₀ hp_ne0
          calc (p : ℤ) * 1 = (p : ℤ) := mul_one _
            _ = e ^ 2 - 2 * f ^ 2 := hef
            _ = ((p : ℤ) * ce) ^ 2 - 2 * ((p : ℤ) * cf) ^ 2 := by rw [hce, hcf]
            _ = (p : ℤ) * ((p : ℤ) * (ce ^ 2 - 2 * cf ^ 2)) := by ring⟩
        have : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hp1
        have : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
        linarith
      have hp_r : (p : ℤ) ∣ r := (hpZ.dvd_or_dvd hp_er).resolve_left hndvde
      have hp_rs : (p : ℤ) ∣ (Int.gcd r s : ℤ) := Int.dvd_coe_gcd hp_r ⟨cs, hcs⟩
      have hp_g : (p : ℤ) ∣ (Int.gcd u (Int.gcd r s) : ℤ) := Int.dvd_coe_gcd ⟨cu, hcu⟩ hp_rs
      rw [hprim] at hp_g
      have : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one (by simpa using hp_g)
      have : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
      linarith
    have hp_notMem : (p : 𝓞 K) ∉ 𝔓 := fun hp_in => by
      let qZ : Ideal ℤ := Ideal.comap (algebraMap ℤ (𝓞 K)) 𝔓
      have hq_prime : qZ.IsPrime := Ideal.comap_isPrime (algebraMap ℤ (𝓞 K)) 𝔓
      have hp_qZ : (p : ℤ) ∈ qZ := by simpa [qZ] using hp_in
      have hu_qZ : u ∈ qZ := by simpa [qZ] using hu_mem
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
      have hle : Ideal.span {(p : ℤ)} ≤ qZ := (Ideal.span_singleton_le_iff_mem qZ).mpr hp_qZ
      have heq_qZ : Ideal.span {(p : ℤ)} = qZ := hmax.eq_of_le hq_prime.ne_top hle
      exact hp_ndvd_u (Ideal.mem_span_singleton.mp (heq_qZ.symm ▸ hu_qZ))
    have hprod_ap : sqaO ^ 2 * sqapO ^ 2 = (p : 𝓞 K) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
      change ((sqaO : K) : ℂ) ^ 2 * ((sqapO : K) : ℂ) ^ 2 = (p : ℂ)
      rw [hsqaO_C, hsqapO_C, sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]
      have hefC : (p : ℂ) = (e : ℂ) ^ 2 - 2 * (f : ℂ) ^ 2 := by exact_mod_cast hef
      linear_combination -hefC - (f : ℂ) ^ 2 * sqrtTwoC_sq
    have hsqa_notMem : sqaO ∉ 𝔓 := fun ha => by
      have ha2 : sqaO ^ 2 ∈ 𝔓 := by rw [sq]; exact Ideal.mul_mem_left 𝔓 sqaO ha
      exact hp_notMem (hprod_ap ▸ Ideal.mul_mem_right _ 𝔓 ha2)
    have hsqap_notMem : sqapO ∉ 𝔓 := fun hap => by
      have hap2 : sqapO ^ 2 ∈ 𝔓 := by rw [sq]; exact Ideal.mul_mem_left 𝔓 sqapO hap
      exact hp_notMem (hprod_ap ▸ Ideal.mul_mem_left _ _ hap2)
    have hB_mem : (r : 𝓞 K) + (s : 𝓞 K) * w2O ∈ 𝔓 :=
      (Ideal.IsPrime.mem_or_mem ‹_› hB_sqa_mem).resolve_right hsqa_notMem
    have hC_mem : (r : 𝓞 K) - (s : 𝓞 K) * w2O ∈ 𝔓 :=
      (Ideal.IsPrime.mem_or_mem ‹_› hC_sqap_mem).resolve_right hsqap_notMem
    have hr_mem : (r : 𝓞 K) ∈ 𝔓 := by
      have h2r : (2 : 𝓞 K) * (r : 𝓞 K) ∈ 𝔓 := by
        simpa [← two_mul] using add_mem hB_mem hC_mem
      exact (Ideal.IsPrime.mem_or_mem ‹_› h2r).resolve_left h2_notMem
    have hs_mem : (s : 𝓞 K) ∈ 𝔓 := by
      have h2sw : (2 : 𝓞 K) * (s : 𝓞 K) * w2O ∈ 𝔓 := by
        have hsub := sub_mem hB_mem hC_mem
        have heq : ((r : 𝓞 K) + (s : 𝓞 K) * w2O) - ((r : 𝓞 K) - (s : 𝓞 K) * w2O) =
            (2 : 𝓞 K) * (s : 𝓞 K) * w2O := by ring
        rwa [heq] at hsub
      have h2s : (2 : 𝓞 K) * (s : 𝓞 K) ∈ 𝔓 :=
        (Ideal.IsPrime.mem_or_mem ‹_› h2sw).resolve_right hw2_notMem
      exact (Ideal.IsPrime.mem_or_mem ‹_› h2s).resolve_left h2_notMem
    -- Now `u, r, s ∈ 𝔓`, contradicting `gcd(u, gcd(r, s)) = 1` via Bezout!
    let g1 := Int.gcd r s
    have hg1_mem : (g1 : 𝓞 K) ∈ 𝔓 := by
      have hbez1 : (g1 : ℤ) = r * Int.gcdA r s + s * Int.gcdB r s := Int.gcd_eq_gcd_ab r s
      have hbez1O : ((g1 : ℤ) : 𝓞 K) =
          (r : 𝓞 K) * (Int.gcdA r s : 𝓞 K) + (s : 𝓞 K) * (Int.gcdB r s : 𝓞 K) := by
        exact_mod_cast hbez1
      have hm := add_mem (Ideal.mul_mem_right (Int.gcdA r s : 𝓞 K) 𝔓 hr_mem)
        (Ideal.mul_mem_right (Int.gcdB r s : 𝓞 K) 𝔓 hs_mem)
      rw [← hbez1O] at hm; simpa using hm
    have h1_in : (1 : 𝓞 K) ∈ 𝔓 := by
      have hbez2 : ((Int.gcd u (Int.gcd r s) : ℕ) : ℤ) =
          u * Int.gcdA u (Int.gcd r s) + (g1 : ℤ) * Int.gcdB u (Int.gcd r s) :=
        Int.gcd_eq_gcd_ab u (Int.gcd r s)
      rw [hprim] at hbez2
      have hbez2O : (1 : 𝓞 K) =
          (u : 𝓞 K) * (Int.gcdA u (Int.gcd r s) : 𝓞 K) +
            (g1 : 𝓞 K) * (Int.gcdB u (Int.gcd r s) : 𝓞 K) := by
        exact_mod_cast hbez2
      rw [hbez2O]
      exact add_mem (Ideal.mul_mem_right _ 𝔓 hu_mem) (Ideal.mul_mem_right _ 𝔓 hg1_mem)
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem 𝔓 h1_in isUnit_one)
  by_cases h1 : μ1O ∈ 𝔓
  · have h2 : μ2O ∉ 𝔓 := fun h2 => hnot_both ⟨h1, h2⟩
    have h2μ2 : (2 : 𝓞 K) * μ2O ∉ 𝔓 := fun hm =>
      (Ideal.IsPrime.mem_or_mem ‹_› hm).elim h2_notMem h2
    exact isUnramifiedIn_quadratic_of_sq_congr_four hγ2_gen hγ2_sq (Or.inl h2μ2)
  · have h2μ1 : (2 : 𝓞 K) * μ1O ∉ 𝔓 := fun hm =>
      (Ideal.IsPrime.mem_or_mem ‹_› hm).elim h2_notMem h1
    exact isUnramifiedIn_quadratic_of_sq_congr_four hγ1_gen hγ1_sq (Or.inl h2μ1)

/-- Dyadic coprimality of $\mu$ to any prime ideal $\mathfrak{P} \subset \mathcal{O}_K$ above $2$
when $u$ is odd (automatic when $p \equiv 1 \pmod 8$, $e \equiv 3 \pmod 8$, $f \equiv 2 \pmod 4$,
and $\gcd(u, \gcd(r, s)) = 1$): since $N_{K/\mathbb{Q}}(\mu_0 \varepsilon) = p (r^2 - 2 s^2)^2$ is
odd ($p$ odd and $r$ odd), $\mu \notin \mathfrak{P}$ for every prime ideal $\mathfrak{P}$ containing
$2$. -/
private lemma octicRadicand_notMem_dyadic_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hr : Odd r) (hsgn : sgn = 1 ∨ sgn = -1)
    (μO : 𝓞 (quarticClassField p e f))
    (hμ_coe : ((μO : quarticClassField p e f) : ℂ) = octicRadicandC e f u r s sgn)
    (𝔓 : Ideal (𝓞 (quarticClassField p e f))) [𝔓.IsPrime]
    (h2_mem : (2 : 𝓞 (quarticClassField p e f)) ∈ 𝔓) :
    μO ∉ 𝔓 := by
  intro hμ_mem
  let K := quarticClassField p e f
  obtain ⟨w2O, sqaO, sqapO, hw2O_C, hsqaO_C, hsqapO_C⟩ := quartic_integral_generators hp hef
  let restO : 𝓞 K :=
    (((u : 𝓞 K) * w2O - ((r : 𝓞 K) + (s : 𝓞 K) * w2O) * sqaO) * (1 + (sgn : 𝓞 K) * w2O)) *
    (((-(u : 𝓞 K) * w2O + ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) * (1 - (sgn : 𝓞 K) * w2O)) *
      ((-(u : 𝓞 K) * w2O - ((r : 𝓞 K) - (s : 𝓞 K) * w2O) * sqapO) * (1 - (sgn : 𝓞 K) * w2O)))
  have hnorm_eq : μO * restO = ((p : ℤ) * (r ^ 2 - 2 * s ^ 2) ^ 2 : ℤ) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
    rw [map_intCast]
    change ((μO : K) : ℂ) * ((restO : K) : ℂ) = (((p : ℤ) * (r ^ 2 - 2 * s ^ 2) ^ 2 : ℤ) : ℂ)
    rw [hμ_coe, octicRadicandC_eq he_pos hp hef]
    dsimp [restO]
    change (((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
        (1 + (sgn : ℂ) * sqrtTwoC)) *
      ((((u : ℂ) * ((w2O : K) : ℂ) - ((r : ℂ) + (s : ℂ) * ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ)) *
          (1 + (sgn : ℂ) * ((w2O : K) : ℂ))) *
        (((-(u : ℂ) * ((w2O : K) : ℂ) +
            ((r : ℂ) - (s : ℂ) * ((w2O : K) : ℂ)) * ((sqapO : K) : ℂ)) *
            (1 - (sgn : ℂ) * ((w2O : K) : ℂ))) *
          ((-(u : ℂ) * ((w2O : K) : ℂ) -
            ((r : ℂ) - (s : ℂ) * ((w2O : K) : ℂ)) * ((sqapO : K) : ℂ)) *
            (1 - (sgn : ℂ) * ((w2O : K) : ℂ))))) = _
    rw [hw2O_C, hsqaO_C, hsqapO_C]
    have hepsC : (1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC) = -1 := by
      rcases hsgn with rfl | rfl <;> linear_combination -sqrtTwoC_sq
    have hc4C : (u : ℂ) ^ 2 = (e : ℂ) * (r : ℂ) ^ 2 + 4 * (f : ℂ) * (r : ℂ) * (s : ℂ) +
        2 * (e : ℂ) * (s : ℂ) ^ 2 := by exact_mod_cast hc4
    have hefC : (p : ℂ) = (e : ℂ) ^ 2 - 2 * (f : ℂ) ^ 2 := by exact_mod_cast hef
    have hp13 : ((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
        ((u : ℂ) * sqrtTwoC - ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) =
        (sqrtAlphaConjC e f) ^ 2 * ((r : ℂ) - (s : ℂ) * sqrtTwoC) ^ 2 := by
      calc _ = ((u : ℂ) * sqrtTwoC) ^ 2 -
              ((r : ℂ) + (s : ℂ) * sqrtTwoC) ^ 2 * (sqrtAlphaC e f) ^ 2 := by ring
        _ = _ := by
            rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]
            linear_combination 2 * hc4C + (u : ℂ) ^ 2 * sqrtTwoC_sq -
              (2 * (e : ℂ) * (s : ℂ) ^ 2 + 4 * (f : ℂ) * (r : ℂ) * (s : ℂ)) * sqrtTwoC_sq
    have hp24 : (-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
        (-(u : ℂ) * sqrtTwoC - ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) =
        (sqrtAlphaC e f) ^ 2 * ((r : ℂ) + (s : ℂ) * sqrtTwoC) ^ 2 := by
      calc _ = (-(u : ℂ) * sqrtTwoC) ^ 2 -
              ((r : ℂ) - (s : ℂ) * sqrtTwoC) ^ 2 * (sqrtAlphaConjC e f) ^ 2 := by ring
        _ = _ := by
            rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]
            linear_combination 2 * hc4C + (u : ℂ) ^ 2 * sqrtTwoC_sq -
              (2 * (e : ℂ) * (s : ℂ) ^ 2 + 4 * (f : ℂ) * (r : ℂ) * (s : ℂ)) * sqrtTwoC_sq
    have haa_eq : (sqrtAlphaC e f) ^ 2 * (sqrtAlphaConjC e f) ^ 2 = (p : ℂ) := by
      rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]
      linear_combination -hefC - (f : ℂ) ^ 2 * sqrtTwoC_sq
    have hBC_eq : ((r : ℂ) + (s : ℂ) * sqrtTwoC) * ((r : ℂ) - (s : ℂ) * sqrtTwoC) =
        (r : ℂ) ^ 2 - 2 * (s : ℂ) ^ 2 := by
      linear_combination -(s : ℂ) ^ 2 * sqrtTwoC_sq
    calc _ = (((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
              ((u : ℂ) * sqrtTwoC - ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f)) *
            ((-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
              (-(u : ℂ) * sqrtTwoC - ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f)) *
            ((1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC)) ^ 2 := by ring
      _ = ((sqrtAlphaC e f) ^ 2 * (sqrtAlphaConjC e f) ^ 2) *
            (((r : ℂ) + (s : ℂ) * sqrtTwoC) * ((r : ℂ) - (s : ℂ) * sqrtTwoC)) ^ 2 := by
          rw [hp13, hp24, hepsC]; ring
      _ = _ := by rw [haa_eq, hBC_eq]; push_cast; ring
  have hodd_N : Odd ((p : ℤ) * (r ^ 2 - 2 * s ^ 2) ^ 2) := by
    have hp_odd : Odd (p : ℤ) := by exact_mod_cast hp.odd_of_ne_two hp2
    obtain ⟨kr, rfl⟩ := hr
    have hr2_odd : Odd ((2 * kr + 1) ^ 2 - 2 * s ^ 2) :=
      ⟨2 * kr ^ 2 + 2 * kr - s ^ 2, by ring⟩
    exact hp_odd.mul (hr2_odd.pow)
  obtain ⟨kN, hkN⟩ := hodd_N
  have hN_mem : (((p : ℤ) * (r ^ 2 - 2 * s ^ 2) ^ 2 : ℤ) : 𝓞 K) ∈ 𝔓 :=
    hnorm_eq ▸ Ideal.mul_mem_right restO 𝔓 hμ_mem
  rw [hkN] at hN_mem
  have h1_mem : (1 : 𝓞 K) ∈ 𝔓 := by
    have hsub := sub_mem hN_mem (Ideal.mul_mem_right (kN : 𝓞 K) 𝔓 h2_mem)
    simpa using hsub
  exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem 𝔓 h1_mem isUnit_one)

/-- **Unramifiedness of $K_8 / K$ outside $2$ for BOTH unit signs $\varepsilon = 1 \pm \sqrt{2}$**:
for any odd prime $p = e^2 - 2f^2$ with $e > 0$ and any primitive solution $(u, r, s)$ with $u > 0$,
every prime ideal $\mathfrak{P} \subset \mathcal{O}_K$ with $2 \notin \mathfrak{P}$ is unramified in
$K_8 = k_{\mathrm{gen}}(\sqrt{\mu_0 \varepsilon})$ regardless of whether $\mathrm{sgn} = 1$ or
$\mathrm{sgn} = -1$. -/
theorem isUnramifiedIn_octicField_over_quartic_outside_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hprim : Int.gcd u (Int.gcd r s) = 1)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (𝔓 : Ideal (𝓞 (quarticClassField p e f))) [𝔓.IsPrime]
    (h2_notMem : (2 : 𝓞 (quarticClassField p e f)) ∉ 𝔓) :
    Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s sgn)) 𝔓 :=
  exists_unramified_octic_generator_at_prime hp hp2 hef he_pos hu_pos hc4 hprim hsgn 𝔓 h2_notMem

/-- **Global finite-prime unramifiedness of $K_8 / K$** under Lemmermeyer's Section 2 hypotheses
($p \equiv 1 \pmod 8$, $e \equiv 3 \pmod 8$, $f \equiv 2 \pmod 4$, $e > 0, u > 0$, primitive
$C_4$ solution, and matching dyadic unit sign
$(u + r + s + f/2) \equiv 1 + \mathrm{sgn} \pmod 4$). -/
theorem isUnramifiedIn_octicField_over_quarticClassField {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (he8 : e % 8 = 3) (hf4 : f % 4 = 2)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hprim : Int.gcd u (Int.gcd r s) = 1)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcond : (u + r + s + f / 2) % 4 = (1 + sgn) % 4)
    (𝔓 : Ideal (𝓞 (quarticClassField p e f))) [𝔓.IsPrime] :
    Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s sgn)) 𝔓 := by
  have hp2 : p ≠ 2 := by omega
  let K := quarticClassField p e f
  let K8 := octicField p e f u r s sgn
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  by_cases h2 : (2 : 𝓞 K) ∈ 𝔓
  · -- First deduce `Odd u` from `hc4` and `hprim`!
    have hu_odd : Odd u := by
      rw [Int.odd_iff]
      by_contra hu_even
      have hu2 : u % 2 = 0 := by omega
      obtain ⟨ku, hku⟩ : ∃ ku, u = 2 * ku := ⟨u / 2, by omega⟩
      have hr_even : r % 2 = 0 := by
        by_contra hr1
        have hr_o : Odd r := Int.odd_iff.mpr (by omega)
        obtain ⟨kr, rfl⟩ := hr_o
        have hmod2 := congrArg (· % 2) hc4
        rw [hku] at hmod2
        have hl : ((2 * ku) ^ 2) % 2 = 0 := by
          have : (2 * ku) ^ 2 = 2 * (2 * ku ^ 2) := by ring
          rw [this]; omega
        have hr2 : (e * (2 * kr + 1) ^ 2 + 4 * f * (2 * kr + 1) * s + 2 * e * s ^ 2) % 2 = 1 := by
          have : e * (2 * kr + 1) ^ 2 + 4 * f * (2 * kr + 1) * s + 2 * e * s ^ 2 =
              e + 2 * (2 * e * (kr ^ 2 + kr) + 2 * f * (2 * kr + 1) * s + e * s ^ 2) := by ring
          rw [this]; omega
        omega
      obtain ⟨kr, hkr⟩ : ∃ kr, r = 2 * kr := ⟨r / 2, by omega⟩
      have hs_even : s % 2 = 0 := by
        by_contra hs1
        have hs_o : Odd s := Int.odd_iff.mpr (by omega)
        obtain ⟨ks, rfl⟩ := hs_o
        have hmod4 := congrArg (· % 4) hc4
        rw [hku, hkr] at hmod4
        have hl4 : ((2 * ku) ^ 2) % 4 = 0 := by
          have : (2 * ku) ^ 2 = 4 * ku ^ 2 := by ring
          rw [this]; omega
        have hr4 : (e * (2 * kr) ^ 2 + 4 * f * (2 * kr) * (2 * ks + 1) +
            2 * e * (2 * ks + 1) ^ 2) % 4 = 2 := by
          have : e * (2 * kr) ^ 2 + 4 * f * (2 * kr) * (2 * ks + 1) +
              2 * e * (2 * ks + 1) ^ 2 =
              2 * e + 4 * (e * kr ^ 2 + 2 * f * kr * (2 * ks + 1) +
                2 * e * (ks ^ 2 + ks)) := by ring
          rw [this]; omega
        omega
      obtain ⟨ks, hks⟩ : ∃ ks, s = 2 * ks := ⟨s / 2, by omega⟩
      have h2_rs : (2 : ℤ) ∣ (Int.gcd r s : ℤ) := Int.dvd_coe_gcd ⟨kr, hkr⟩ ⟨ks, hks⟩
      have h2_g : (2 : ℤ) ∣ (Int.gcd u (Int.gcd r s) : ℤ) := Int.dvd_coe_gcd ⟨ku, hku⟩ h2_rs
      rw [hprim] at h2_g; norm_num at h2_g
    obtain ⟨hr_odd, hs_odd⟩ := odd_r_and_s_of_odd_u he8 hc4 hu_odd
    obtain ⟨μO, xO, qO, hμ_coe, hxq⟩ :=
      octicRadicand_sq_congr_mod_four hp hef he_pos he8 hf4 hu_odd hr_odd hs_odd hsgn hcond
    have hμ_notMem : μO ∉ 𝔓 :=
      octicRadicand_notMem_dyadic_prime hp hp2 hef he_pos hc4 hr_odd hsgn μO hμ_coe 𝔓 h2
    let γ1 : K8 := ⟨sqrtOcticC e f u r s sgn, by
      change sqrtOcticC e f u r s sgn ∈ octicField p e f u r s sgn
      rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)⟩
    have hγ1_sq : γ1 ^ 2 = algebraMap (𝓞 K) K8 μO := by
      apply Subtype.ext
      change (sqrtOcticC e f u r s sgn) ^ 2 = ((μO : K) : ℂ)
      rw [sqrtOcticC_sq, hμ_coe]
    have hγ1_gen : IntermediateField.adjoin K {γ1} = ⊤ := by
      apply eq_top_iff.mpr; intro y _
      set N := ((IntermediateField.adjoin K {γ1}).restrictScalars ℚ).map K8.val
      let w2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
      let sqpK : K := ⟨sqrtPrimeC p, sqrtPrimeC_mem_quarticClassField p hf⟩
      let sqaK : K := ⟨sqrtAlphaC e f, by
        change sqrtAlphaC e f ∈ quarticClassField p e f
        rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
      have hLN : octicField p e f u r s sgn ≤ N := by
        rw [octicField_def, adjoin_le_iff]
        rintro w (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, IntermediateField.mem_map]
        · exact ⟨algebraMap K K8 w2K, IntermediateField.algebraMap_mem _ w2K, rfl⟩
        · exact ⟨algebraMap K K8 sqpK, IntermediateField.algebraMap_mem _ sqpK, rfl⟩
        · exact ⟨algebraMap K K8 sqaK, IntermediateField.algebraMap_mem _ sqaK, rfl⟩
        · exact ⟨γ1, mem_adjoin_simple_self K γ1, rfl⟩
      have hyN : y.1 ∈ N := hLN y.2
      rw [IntermediateField.mem_map] at hyN
      obtain ⟨w, hw, hwy⟩ := hyN
      exact (Subtype.ext hwy : w = y) ▸ hw
    exact isUnramifiedIn_quadratic_of_sq_congr_four hγ1_gen hγ1_sq (Or.inr ⟨xO, qO, hxq, hμ_notMem⟩)
  · exact exists_unramified_octic_generator_at_prime hp hp2 hef he_pos hu_pos hc4 hprim hsgn 𝔓 h2

/-- **Main Octic Unramifiedness Theorem over $k = \mathbb{Q}(\sqrt{2p})$** (Lemmermeyer, Section 2):
for a prime $p \equiv 1 \pmod 8$ with $p = e^2 - 2f^2$, $e > 0$, $e \equiv 3 \pmod 8$,
$f \equiv 2 \pmod 4$, and a primitive integer solution $u^2 = e r^2 + 4 f r s + 2 e s^2$ with
$u > 0$, choosing the fundamental unit sign $\varepsilon = 1 + \mathrm{sgn} \cdot \sqrt{2}$ (`sgn`
$= \pm 1$) via $u + r + s + f/2 \equiv 1 + \mathrm{sgn} \pmod 4$, the field
$K_8 = k_{\mathrm{gen}}(\sqrt{\mu_0 \varepsilon})$ is unramified at **every** finite prime ideal
$\mathfrak{p} \subset \mathcal{O}_k$ of $k = \mathbb{Q}(\sqrt{2p})$. -/
theorem isUnramifiedIn_octicField_over_baseField {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (he8 : e % 8 = 3) (hf4 : f % 4 = 2)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hprim : Int.gcd u (Int.gcd r s) = 1)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hcond : (u + r + s + f / 2) % 4 = (1 + sgn) % 4)
    (𝔭 : Ideal (𝓞 (baseField p))) [𝔭.IsPrime] :
    Algebra.IsUnramifiedIn (𝓞 (octicField p e f u r s sgn)) 𝔭 := by
  have he4 : e % 4 = 3 := by omega
  exact isUnramifiedIn_tower (F := baseField p) (M := quarticClassField p e f)
    (L := octicField p e f u r s sgn)
    (isUnramifiedIn_quarticClassField_over_baseField hp hp8 hef he4 hf4 𝔭)
    (fun 𝔓 _ _ =>
      isUnramifiedIn_octicField_over_quarticClassField hp hp8 hef he_pos hu_pos he8 hf4 hc4 hprim
        hsgn hcond 𝔓)

/-! ### Part 7: Real / complex signature dichotomy of `K_8` -/

/-- **Totally real octic extension (`sgn = 1`, $\varepsilon = 1 + \sqrt{2}$)**: when $e > 0$ and
$u > 0$, $\mu_1 = \mu_0 (1 + \sqrt{2}) > 0$ (and all 4 conjugates of $\mu$ are positive by the
`(++--)` signature theorem), so $K_8 = k_{\mathrm{gen}}(\sqrt{\mu_0 (1 + \sqrt{2})})$ is **totally
real** (`IsTotallyReal`). -/
theorem isTotallyReal_octicField_plus {p : ℕ} (hp : p.Prime)
    {e f u r s : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) :
    IsTotallyReal (octicField p e f u r s 1) := by
  have _ : IsGalois ℚ (octicField p e f u r s 1) :=
    isGalois_octicField_over_rat hp hef he_pos hu_pos hc4 (Or.inl rfl)
  rw [isTotallyReal_iff_forall_im_eq_zero]
  let Rfix : IntermediateField ℚ ℂ := (Complex.ofRealAm.fieldRange).restrictScalars ℚ
  have hle : octicField p e f u r s 1 ≤ Rfix := by
    rw [octicField_def, adjoin_le_iff]
    rintro z (rfl | rfl | rfl | rfl)
    · change sqrtTwoC ∈ Complex.ofRealAm.fieldRange
      rw [sqrtTwoC_def]; exact ⟨Real.sqrt 2, rfl⟩
    · change sqrtPrimeC p ∈ Complex.ofRealAm.fieldRange
      rw [sqrtPrimeC_def]; exact ⟨Real.sqrt p, rfl⟩
    · change sqrtAlphaC e f ∈ Complex.ofRealAm.fieldRange
      have ha_pos : 0 ≤ alphaReal e f := (alphaReal_pos_of_pos hp hef he_pos).1.le
      rw [sqrtAlphaC_def, cSqrtReal_of_nonneg ha_pos]
      exact ⟨Real.sqrt (alphaReal e f), rfl⟩
    · change sqrtOcticC e f u r s 1 ∈ Complex.ofRealAm.fieldRange
      obtain ⟨hr1, _, _, _⟩ := octicSignature_ppmm hp hef he_pos hu_pos hc4
      have hpos : 0 ≤ octicRadicandReal1 e f u r s 1 := by
        rw [octicRadicandReal1_def]
        have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        exact mul_nonneg hr1.le (by push_cast; linarith)
      rw [sqrtOcticC_def, cSqrtReal_of_nonneg hpos]
      exact ⟨Real.sqrt (octicRadicandReal1 e f u r s 1), rfl⟩
  intro x
  obtain ⟨y, hy⟩ := hle x.2
  rw [← hy]
  exact Complex.ofReal_im y

/-- **Totally complex octic extension (`sgn = -1`, $\varepsilon = 1 - \sqrt{2}$)**: when $e > 0$
and $u > 0$, $\mu_1 = \mu_0 (1 - \sqrt{2}) < 0$ (and all 4 conjugates of $\mu$ are negative by the
`(++--)` signature theorem), so $K_8 = k_{\mathrm{gen}}(\sqrt{\mu_0 (1 - \sqrt{2})})$ is **totally
complex** (`IsTotallyComplex`). -/
theorem isTotallyComplex_octicField_minus {p : ℕ} (hp : p.Prime)
    {e f u r s : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2) :
    IsTotallyComplex (octicField p e f u r s (-1)) := by
  have _ : IsGalois ℚ (octicField p e f u r s (-1)) :=
    isGalois_octicField_over_rat hp hef he_pos hu_pos hc4 (Or.inr rfl)
  rw [isTotallyComplex_iff_exists_im_ne_zero]
  refine ⟨⟨sqrtOcticC e f u r s (-1), by
    rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)⟩, ?_⟩
  change (sqrtOcticC e f u r s (-1)).im ≠ 0
  obtain ⟨hr1, _, _, _⟩ := octicSignature_ppmm hp hef he_pos hu_pos hc4
  have hneg : octicRadicandReal1 e f u r s (-1) < 0 := by
    rw [octicRadicandReal1_def]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1m : (1 : ℝ) + ((-1 : ℤ) : ℝ) * Real.sqrt 2 < 0 := by push_cast; linarith
    exact mul_neg_of_pos_of_neg hr1 h1m
  rw [sqrtOcticC_def, cSqrtReal_of_neg hneg]
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul,
    zero_add]
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

/-! ### Part 8: Formal counterexample witnesses for `p = 113, e = 11, f = 2` (source
discrepancies) -/

/-- **Counterexample witness 1 (`u > 0` orientation for `(++--)`)**: for $p = 113, e = 11, f = 2$,
the tuple $(u, r, s) = (-5, 1, -1)$ satisfies $u^2 = e r^2 + 4 f r s + 2 e s^2$ ($25 = 11 - 8 + 22$)
with $\gcd(u, \gcd(r, s)) = 1$, yet without $u > 0$ the signature of $\mu_0$ is `(--++)` instead of
`(++--)`: both embeddings over $+\sqrt{2}$ are strictly negative while both embeddings over
$-\sqrt{2}$ are strictly positive. -/
theorem counterexample_p113_neg_u_flips_signature :
    ((-5 : ℤ) ^ 2 = 11 * (1 : ℤ) ^ 2 + 4 * 2 * 1 * (-1) + 2 * 11 * (-1) ^ 2) ∧
    Int.gcd (-5) (Int.gcd 1 (-1)) = 1 ∧
    octicRawReal1 11 2 (-5) 1 (-1) < 0 ∧
    octicRawReal3 11 2 (-5) 1 (-1) < 0 ∧
    0 < octicRawReal2 11 2 (-5) 1 (-1) ∧
    0 < octicRawReal4 11 2 (-5) 1 (-1) := by
  have hp113 : Nat.Prime 113 := by decide
  have hef113 : (113 : ℤ) = 11 ^ 2 - 2 * 2 ^ 2 := by decide
  have hc4_pos : (5 : ℤ) ^ 2 = 11 * (1 : ℤ) ^ 2 + 4 * 2 * 1 * (-1) + 2 * 11 * (-1) ^ 2 := by decide
  obtain ⟨h1, h3, h2, h4⟩ :=
    octicSignature_ppmm hp113 hef113 (by decide : (0 : ℤ) < 11) (by decide : (0 : ℤ) < 5) hc4_pos
  have eq1 : octicRawReal1 11 2 (-5) 1 (-1) = -octicRawReal3 11 2 5 1 (-1) := by
    rw [octicRawReal1_def, octicRawReal3_def]; push_cast; ring
  have eq3 : octicRawReal3 11 2 (-5) 1 (-1) = -octicRawReal1 11 2 5 1 (-1) := by
    rw [octicRawReal3_def, octicRawReal1_def]; push_cast; ring
  have eq2 : octicRawReal2 11 2 (-5) 1 (-1) = -octicRawReal4 11 2 5 1 (-1) := by
    rw [octicRawReal2_def, octicRawReal4_def]; push_cast; ring
  have eq4 : octicRawReal4 11 2 (-5) 1 (-1) = -octicRawReal2 11 2 5 1 (-1) := by
    rw [octicRawReal4_def, octicRawReal2_def]; push_cast; ring
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Counterexample witness 2 (unit sign in final octic theorem: $\varepsilon = 1$ fails
normality)**: in the final theorem display of Section 2, $\varepsilon = 1$ has norm $+1$ rather than
$-1$ (whereas $\varepsilon = 1 + \sqrt{2}$ has norm $-1$). For $p = 113, e = 11, f = 2,
(u, r, s) = (5, 1, -1)$, adjoining $\sqrt{\mu_0 \cdot 1} = \sqrt{5\sqrt{2} +
(1 - \sqrt{2})\sqrt{11 + 2\sqrt{2}}}$ to $K$ produces a **totally real** subfield of $\mathbb{C}$
that is **not normal** over $k = \mathbb{Q}(\sqrt{226})$ (nor over $\mathbb{Q}$), because the
conjugate root $\sqrt{-5\sqrt{2} + (1 + \sqrt{2})\sqrt{11 - 2\sqrt{2}}}$ over $-\sqrt{2}$ is
purely imaginary and nonzero. -/
theorem counterexample_p113_eps_one_not_normal_over_baseField :
    let μ0C : ℂ := ((octicRawReal1 11 2 5 1 (-1) : ℝ) : ℂ)
    let L : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ
        {sqrtTwoC, sqrtPrimeC 113, sqrtAlphaC 11 2, cSqrtReal (octicRawReal1 11 2 5 1 (-1))}
    let hle : baseField 113 ≤ L := by
      rw [baseField_def, adjoin_le_iff]
      rintro x rfl
      rw [sqrtTwoPrimeC_def]
      exact mul_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
    cSqrtReal (octicRawReal1 11 2 5 1 (-1)) ^ 2 = μ0C ∧
    ¬ Normal (baseField 113) (IntermediateField.extendScalars hle) := by
  intro μ0C L hle
  refine ⟨cSqrtReal_sq _, ?_⟩
  intro hnorm
  have hp113 : Nat.Prime 113 := by decide
  have hef113 : (113 : ℤ) = 11 ^ 2 - 2 * 2 ^ 2 := by decide
  have hc4 : (5 : ℤ) ^ 2 = 11 * (1 : ℤ) ^ 2 + 4 * 2 * 1 * (-1) + 2 * 11 * (-1) ^ 2 := by decide
  obtain ⟨hr1, _, hr2, _⟩ :=
    octicSignature_ppmm hp113 hef113 (by decide : (0 : ℤ) < 11) (by decide : (0 : ℤ) < 5) hc4
  let Rfix : IntermediateField ℚ ℂ := (Complex.ofRealAm.fieldRange).restrictScalars ℚ
  have hL_real : L ≤ Rfix := by
    dsimp [L]; rw [adjoin_le_iff]
    rintro z (rfl | rfl | rfl | rfl)
    · change sqrtTwoC ∈ Complex.ofRealAm.fieldRange; rw [sqrtTwoC_def]; exact ⟨_, rfl⟩
    · change sqrtPrimeC 113 ∈ Complex.ofRealAm.fieldRange; rw [sqrtPrimeC_def]; exact ⟨_, rfl⟩
    · change sqrtAlphaC 11 2 ∈ Complex.ofRealAm.fieldRange
      have ha : 0 ≤ alphaReal 11 2 := by
        rw [alphaReal_def]; push_cast
        have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        linarith
      rw [sqrtAlphaC_def, cSqrtReal_of_nonneg ha]; exact ⟨_, rfl⟩
    · change cSqrtReal (octicRawReal1 11 2 5 1 (-1)) ∈ Complex.ofRealAm.fieldRange
      rw [cSqrtReal_of_nonneg hr1.le]; exact ⟨_, rfl⟩
  set K := quarticClassField 113 11 2
  have hf2 : (2 : ℤ) ≠ 0 := by decide
  have hKL : K ≤ L := by
    change quarticClassField 113 11 2 ≤ L
    rw [quarticClassField_eq_adjoin_genus 113 hf2]
    dsimp [L]
    exact adjoin.mono ℚ _ _ (by intro x hx; simp at hx ⊢; tauto)
  obtain ⟨σ, _, hfix_base, hσ_sq2, _, hσ_z1, _⟩ :=
    exists_c4_generator_quarticClassField hp113 (by decide) hef113 (by decide)
  set E := IntermediateField.extendScalars hle
  set Kext := IntermediateField.extendScalars (baseField_le_quarticClassField 113 11 2)
  let _ : Algebra Kext E :=
    { smul := fun a x => ⟨a.1 * x.1, mul_mem (hKL a.2) x.2⟩
      algebraMap :=
        { toFun := fun a => ⟨a.1, hKL a.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun _ _ => rfl }
  have _ : IsScalarTower (baseField 113) Kext E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let σk : Kext ≃ₐ[baseField 113] Kext :=
    { toFun := fun x => ⟨(σ ⟨x.1, x.2⟩).1, (σ ⟨x.1, x.2⟩).2⟩
      invFun := fun x => ⟨(σ.symm ⟨x.1, x.2⟩).1, (σ.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (σ.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (σ.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y => Subtype.ext (congrArg Subtype.val (σ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y => Subtype.ext (congrArg Subtype.val (σ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun b => Subtype.ext (by
        have hb := congrArg Subtype.val (hfix_base b)
        exact hb) }
  let ρ : E ≃ₐ[baseField 113] E := σk.liftNormal E
  have hρ_comm : ∀ x : Kext, ρ ⟨x.1, hKL x.2⟩ = ⟨(σk x).1, hKL (σk x).2⟩ :=
    fun x => σk.liftNormal_commutes E x
  let γ : E := ⟨cSqrtReal (octicRawReal1 11 2 5 1 (-1)), by
    change cSqrtReal (octicRawReal1 11 2 5 1 (-1)) ∈ L
    dsimp [L]; exact subset_adjoin ℚ _ (by simp)⟩
  let w2K : Kext := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField 113 hf2⟩
  let z1K : Kext := ⟨sqrtAlphaC 11 2, by
    change sqrtAlphaC 11 2 ∈ quarticClassField 113 11 2
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let μ0K : Kext := 5 * w2K + (1 - w2K) * z1K
  have hγ_sq : γ ^ 2 = ⟨μ0K.1, hKL μ0K.2⟩ := by
    apply Subtype.ext
    change (cSqrtReal (octicRawReal1 11 2 5 1 (-1))) ^ 2 =
      5 * sqrtTwoC + (1 - sqrtTwoC) * sqrtAlphaC 11 2
    have ha : 0 ≤ alphaReal 11 2 := by
      rw [alphaReal_def]; push_cast
      have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    rw [cSqrtReal_sq, octicRawReal1_def, sqrtAlphaC_def, cSqrtReal_of_nonneg ha, sqrtTwoC_def]
    push_cast; ring
  have hργ_sq : ((ρ γ : E) : ℂ) ^ 2 = ((octicRawReal2 11 2 5 1 (-1) : ℝ) : ℂ) := by
    have h1 : (ρ γ) ^ 2 = ρ (γ ^ 2) := (map_pow ρ γ 2).symm
    rw [hγ_sq, hρ_comm μ0K] at h1
    have hσ_μ : ((σk μ0K : Kext) : ℂ) = ((octicRawReal2 11 2 5 1 (-1) : ℝ) : ℂ) := by
      have hw : ((σk w2K : Kext) : ℂ) = -sqrtTwoC := hσ_sq2
      have hz : ((σk z1K : Kext) : ℂ) = sqrtAlphaConjC 11 2 := hσ_z1
      have hmap : ((σk μ0K : Kext) : ℂ) =
          5 * ((σk w2K : Kext) : ℂ) + (1 - ((σk w2K : Kext) : ℂ)) * ((σk z1K : Kext) : ℂ) := by
        dsimp [μ0K]
        change ((σ (5 * ⟨w2K.1, w2K.2⟩ + (1 - ⟨w2K.1, w2K.2⟩) * ⟨z1K.1, z1K.2⟩) : K) : ℂ) = _
        simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
        rfl
      have hap : 0 ≤ alphaConjReal 11 2 := by
        rw [alphaConjReal_def]; push_cast
        have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      rw [hmap, hw, hz, octicRawReal2_def, sqrtAlphaConjC_def, cSqrtReal_of_nonneg hap,
        sqrtTwoC_def]
      push_cast; ring
    exact (congrArg Subtype.val h1).trans hσ_μ
  obtain ⟨t, ht⟩ := hL_real (ρ γ).2
  change (t : ℂ) = ((ρ γ : E) : ℂ) at ht
  rw [← ht, ← Complex.ofReal_pow] at hργ_sq
  have ht2 : t ^ 2 = octicRawReal2 11 2 5 1 (-1) := Complex.ofReal_injective hργ_sq
  nlinarith [sq_nonneg t]

/-- **Counterexample witness 3 (primitivity $\gcd(u, \gcd(r, s)) = 1$ is essential even when
denominator $g = 1$)**: for $p = 113, e = 11, f = 2$, scaling $(5, 1, -1)$ by $3$ gives the
integral solution $(u, r, s) = (15, 3, -3)$ of $u^2 = e r^2 + 4 f r s + 2 e s^2$ ($225 = 99 - 72 +
198$) with $u > 0$ and $(u + r + s + f/2) \bmod 4 = 16 \bmod 4 = 0$ (selecting `sgn = -1`, or for
either unit sign `sgn ∈ {1, -1}`): **every** prime ideal $\mathfrak{P} \subset \mathcal{O}_K$
above $3$ ramifies in $K_8 = K(\sqrt{\mu})$ (and in particular there exists such a ramified prime
ideal above $3$). -/
theorem counterexample_p113_nonprimitive_ramifies_at_three (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (15 : ℤ) ^ 2 = 11 * (3 : ℤ) ^ 2 + 4 * 2 * 3 * (-3) + 2 * 11 * (-3) ^ 2 ∧
    (∀ (𝔓 : Ideal (𝓞 (quarticClassField 113 11 2))),
      𝔓.IsPrime → (3 : 𝓞 (quarticClassField 113 11 2)) ∈ 𝔓 →
        ¬ Algebra.IsUnramifiedIn (𝓞 (octicField 113 11 2 15 3 (-3) sgn)) 𝔓) ∧
    (∃ (𝔓 : Ideal (𝓞 (quarticClassField 113 11 2))),
      𝔓.IsPrime ∧ (3 : 𝓞 (quarticClassField 113 11 2)) ∈ 𝔓 ∧
      ¬ Algebra.IsUnramifiedIn (𝓞 (octicField 113 11 2 15 3 (-3) sgn)) 𝔓) := by
  have hc4 : (15 : ℤ) ^ 2 = 11 * (3 : ℤ) ^ 2 + 4 * 2 * 3 * (-3) + 2 * 11 * (-3) ^ 2 := by decide
  have hp113 : Nat.Prime 113 := by decide
  have hef113 : (113 : ℤ) = 11 ^ 2 - 2 * 2 ^ 2 := by decide
  let K := quarticClassField 113 11 2
  let K8 := octicField 113 11 2 15 3 (-3) sgn
  have _ : IsScalarTower ℤ (𝓞 (baseField 113)) (𝓞 K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 K8) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p3 : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hp3_prime : p3.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_three
  have hforall : ∀ (𝔓 : Ideal (𝓞 K)),
      𝔓.IsPrime → (3 : 𝓞 K) ∈ 𝔓 → ¬ Algebra.IsUnramifiedIn (𝓞 K8) 𝔓 := by
    intro 𝔓 h𝔓_prime h3_in_𝔓 hunr
    have hp3_max : p3.IsMaximal :=
      hp3_prime.isMaximal (by simp [p3])
    have h𝔓_over : 𝔓.LiesOver p3 := ⟨by
      have hle : p3 ≤ 𝔓.under ℤ := (Ideal.span_singleton_le_iff_mem _).mpr (by
        change algebraMap ℤ (𝓞 K) 3 ∈ 𝔓; simpa using h3_in_𝔓)
      exact hp3_max.eq_of_le (Ideal.IsPrime.under ℤ 𝔓).ne_top hle⟩
    have hunr_B : Algebra.IsUnramifiedIn (𝓞 (baseField 113)) p3 := by
      let zB : baseField 113 := ⟨sqrtTwoPrimeC 113, by
        rw [baseField_def]; exact mem_adjoin_simple_self ℚ _⟩
      have hzB_sq : zB ^ 2 = algebraMap ℤ (baseField 113) 226 := by
        apply Subtype.ext; change (sqrtTwoPrimeC 113) ^ 2 = 226; rw [sqrtTwoPrimeC_sq]; norm_num
      let θB : 𝓞 (baseField 113) := NumberField.integralSqrt hzB_sq
      have hsf226 : Squarefree (226 : ℤ) := by
        have heq : (226 : ℤ) = 2 * 113 := by decide
        rw [heq]
        exact squarefree_mul_iff.mpr
          ⟨(Int.prime_two.coprime_iff_not_dvd.mpr (by decide)).isRelPrime,
            Int.prime_two.squarefree, (Nat.prime_iff_prime_int.mp hp113).squarefree⟩
      have hnsq226 : ¬ IsSquare ((226 : ℤ) : ℚ) :=
        not_isSquare_intCast_of_squarefree_of_ne_one hsf226 (by decide)
      have hminB : minpoly ℤ θB = X ^ 2 - C 226 := NumberField.minpoly_integralSqrt hzB_sq hnsq226
      have hgenB : Algebra.adjoin ℚ {(θB : baseField 113)} = ⊤ := by
        rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic _)]
        have htop : IntermediateField.adjoin ℚ {(θB : baseField 113)} = ⊤ := by
          apply eq_top_iff.mpr; intro y _
          have hyC : y.1 ∈ IntermediateField.adjoin ℚ {sqrtTwoPrimeC 113} := by
            rw [← baseField_def]; exact y.2
          have hmap :
              (IntermediateField.adjoin ℚ {(θB : baseField 113)}).map (baseField 113).val =
                IntermediateField.adjoin ℚ {sqrtTwoPrimeC 113} := by
            rw [IntermediateField.adjoin_map, Set.image_singleton]
            have hv : (baseField 113).val (θB : baseField 113) = sqrtTwoPrimeC 113 := by
              change ((algebraMap (𝓞 (baseField 113)) (baseField 113) θB) : ℂ) = _
              rw [NumberField.algebraMap_integralSqrt]
            rw [hv]
          have hyM : y.1 ∈
              (IntermediateField.adjoin ℚ {(θB : baseField 113)}).map (baseField 113).val :=
            hmap.symm ▸ hyC
          rw [IntermediateField.mem_map] at hyM
          obtain ⟨w, hw, hwy⟩ := hyM
          exact (Subtype.ext hwy : w = y) ▸ hw
        exact congrArg IntermediateField.toSubalgebra htop
      exact (TauCeti.Multiquadratic.isUnramifiedIn_iff_not_dvd_of_not_dvd_two hminB hgenB hsf226
        Int.prime_three (by decide)).mpr (by decide)
    let 𝔭B : Ideal (𝓞 (baseField 113)) := 𝔓.under (𝓞 (baseField 113))
    have h𝔓_B : 𝔓.LiesOver 𝔭B := ⟨rfl⟩
    have h𝔭B_p3 : 𝔭B.LiesOver p3 := ⟨by
      change p3 = Ideal.comap (algebraMap ℤ (𝓞 (baseField 113)))
        (Ideal.comap (algebraMap (𝓞 (baseField 113)) (𝓞 K)) 𝔓)
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq ℤ (𝓞 (baseField 113)) (𝓞 K)]
      exact h𝔓_over.over⟩
    have _ : Algebra.IsUnramifiedAt ℤ 𝔭B := hunr_B 𝔭B inferInstance h𝔭B_p3
    have _ : Algebra.IsUnramifiedAt (𝓞 (baseField 113)) 𝔓 :=
      (isUnramifiedIn_quarticClassField_over_baseField hp113 (by decide) hef113 (by decide)
        (by decide) 𝔭B) 𝔓 h𝔓_prime h𝔓_B
    have _ : Algebra.IsUnramifiedAt ℤ 𝔓 := Algebra.IsUnramifiedAt.comp (R := ℤ) 𝔭B 𝔓
    obtain ⟨Q, hQ_prime, hQ_over⟩ := (inferInstance : Nonempty (𝔓.primesOver (𝓞 K8)))
    have _ : Algebra.IsUnramifiedAt (𝓞 K) Q := hunr Q hQ_prime hQ_over
    have hQ_Z : Q.LiesOver p3 := .trans Q 𝔓 p3
    have _ : Algebra.IsUnramifiedAt ℤ Q := Algebra.IsUnramifiedAt.comp (R := ℤ) 𝔓 Q
    have heQ_one : Q.ramificationIdx ℤ = 1 := Q.ramificationIdx_eq_one ℤ
    obtain ⟨w2O, sqaO, sqapO, hw2O_C, hsqaO_C, hsqapO_C⟩ := quartic_integral_generators hp113 hef113
    let μpO : 𝓞 K := (5 * w2O + (1 - w2O) * sqaO) * (1 + (sgn : 𝓞 K) * w2O)
    have hμp_notMem_𝔓 : μpO ∉ 𝔓 := by
      intro hμ_in
      let restO : 𝓞 K :=
        ((5 * w2O - (1 - w2O) * sqaO) * (1 + (sgn : 𝓞 K) * w2O)) *
        (((-5 * w2O + (1 + w2O) * sqapO) * (1 - (sgn : 𝓞 K) * w2O)) *
          ((-5 * w2O - (1 + w2O) * sqapO) * (1 - (sgn : 𝓞 K) * w2O)))
      have hnorm113 : μpO * restO = (113 : 𝓞 K) := by
        apply FaithfulSMul.algebraMap_injective (𝓞 K) K; apply Subtype.ext
        change ((μpO : K) : ℂ) * ((restO : K) : ℂ) = 113
        dsimp [μpO, restO]
        change ((5 * ((w2O : K) : ℂ) + (1 - ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ)) *
            (1 + (sgn : ℂ) * ((w2O : K) : ℂ))) *
          (((5 * ((w2O : K) : ℂ) - (1 - ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ)) *
              (1 + (sgn : ℂ) * ((w2O : K) : ℂ))) *
            (((-5 * ((w2O : K) : ℂ) + (1 + ((w2O : K) : ℂ)) * ((sqapO : K) : ℂ)) *
                (1 - (sgn : ℂ) * ((w2O : K) : ℂ))) *
              ((-5 * ((w2O : K) : ℂ) - (1 + ((w2O : K) : ℂ)) * ((sqapO : K) : ℂ)) *
                (1 - (sgn : ℂ) * ((w2O : K) : ℂ))))) = 113
        rw [hw2O_C, hsqaO_C, hsqapO_C]
        have hepsC : (1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC) = -1 := by
          rcases hsgn with rfl | rfl <;> linear_combination -sqrtTwoC_sq
        have hp13 : (5 * sqrtTwoC + (1 - sqrtTwoC) * sqrtAlphaC 11 2) *
            (5 * sqrtTwoC - (1 - sqrtTwoC) * sqrtAlphaC 11 2) =
            (sqrtAlphaConjC 11 2) ^ 2 * (1 + sqrtTwoC) ^ 2 := by
          calc _ = (5 * sqrtTwoC) ^ 2 - (1 - sqrtTwoC) ^ 2 * (sqrtAlphaC 11 2) ^ 2 := by ring
            _ = _ := by
                rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]; push_cast
                linear_combination 11 * sqrtTwoC_sq
        have hp24 : (-5 * sqrtTwoC + (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) *
            (-5 * sqrtTwoC - (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) =
            (sqrtAlphaC 11 2) ^ 2 * (1 - sqrtTwoC) ^ 2 := by
          calc _ = (-5 * sqrtTwoC) ^ 2 - (1 + sqrtTwoC) ^ 2 * (sqrtAlphaConjC 11 2) ^ 2 := by
                ring
            _ = _ := by
                rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]; push_cast
                linear_combination 11 * sqrtTwoC_sq
        have haa : (sqrtAlphaC 11 2) ^ 2 * (sqrtAlphaConjC 11 2) ^ 2 = 113 := by
          rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]; push_cast
          linear_combination -4 * sqrtTwoC_sq
        have h12 : (1 + sqrtTwoC) * (1 - sqrtTwoC) = -1 := by linear_combination -sqrtTwoC_sq
        calc _ = ((5 * sqrtTwoC + (1 - sqrtTwoC) * sqrtAlphaC 11 2) *
                  (5 * sqrtTwoC - (1 - sqrtTwoC) * sqrtAlphaC 11 2)) *
                ((-5 * sqrtTwoC + (1 + sqrtTwoC) * sqrtAlphaConjC 11 2) *
                  (-5 * sqrtTwoC - (1 + sqrtTwoC) * sqrtAlphaConjC 11 2)) *
                ((1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC)) ^ 2 := by ring
          _ = ((sqrtAlphaC 11 2) ^ 2 * (sqrtAlphaConjC 11 2) ^ 2) *
                ((1 + sqrtTwoC) * (1 - sqrtTwoC)) ^ 2 := by rw [hp13, hp24, hepsC]; ring
          _ = 113 := by rw [haa, h12]; ring
      have h113_in : (113 : 𝓞 K) ∈ 𝔓 := hnorm113 ▸ Ideal.mul_mem_right restO 𝔓 hμ_in
      have h1_in : (1 : 𝓞 K) ∈ 𝔓 := by
        have hid : (1 : 𝓞 K) = 38 * (3 : 𝓞 K) - (113 : 𝓞 K) := by norm_num
        rw [hid]; exact sub_mem (Ideal.mul_mem_left _ 38 h3_in_𝔓) h113_in
      exact h𝔓_prime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔓 h1_in isUnit_one)
    let γ8 : K8 := ⟨sqrtOcticC 11 2 15 3 (-3) sgn, by
      change sqrtOcticC 11 2 15 3 (-3) sgn ∈ octicField 113 11 2 15 3 (-3) sgn
      rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)⟩
    have hγ8_sq : γ8 ^ 2 = algebraMap (𝓞 K) K8 (3 * μpO) := by
      apply Subtype.ext
      change (sqrtOcticC 11 2 15 3 (-3) sgn) ^ 2 = ((3 * μpO : 𝓞 K) : ℂ)
      rw [sqrtOcticC_sq, octicRadicandC_eq (by decide) hp113 hef113]
      dsimp [μpO]
      change _ = 3 * ((5 * ((w2O : K) : ℂ) + (1 - ((w2O : K) : ℂ)) * ((sqaO : K) : ℂ)) *
        (1 + (sgn : ℂ) * ((w2O : K) : ℂ)))
      rw [hw2O_C, hsqaO_C]; push_cast; ring
    let γO : 𝓞 K8 := ⟨γ8, isIntegral_trans (R := ℤ) _
      (IsIntegral.of_pow two_pos (hγ8_sq ▸ isIntegral_algebraMap))⟩
    have hγO_sq : γO ^ 2 = (3 : 𝓞 K8) * algebraMap (𝓞 K) (𝓞 K8) μpO := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K8) K8
      rw [map_mul, map_ofNat]
      change γ8 ^ 2 = 3 * algebraMap (𝓞 K) K8 μpO
      rw [hγ8_sq, map_mul, map_ofNat]
    have h3_in_Q : (3 : 𝓞 K8) ∈ Q := by
      have hmem : (3 : ℤ) ∈ Q.under ℤ := hQ_Z.over ▸ Ideal.mem_span_singleton_self 3
      simpa [Ideal.under] using hmem
    have hγO_in_Q : γO ∈ Q := by
      apply hQ_prime.mem_of_pow_mem 2
      rw [hγO_sq]; exact Ideal.mul_mem_right _ Q h3_in_Q
    have hμp_notMem_Q : algebraMap (𝓞 K) (𝓞 K8) μpO ∉ Q := fun hQ_in =>
      hμp_notMem_𝔓 (hQ_over.over ▸ Ideal.mem_comap.mpr hQ_in)
    have hQ2_dvd :
        Q ^ 2 ∣ Ideal.span {(3 : 𝓞 K8)} * Ideal.span {algebraMap (𝓞 K) (𝓞 K8) μpO} := by
      rw [Ideal.span_singleton_mul_span_singleton, ← hγO_sq, ← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem Q).mpr hγO_in_Q)) 2
    have hQ_ne_bot : Q ≠ ⊥ := fun hbot => by
      have : (3 : 𝓞 K8) = 0 := Ideal.mem_bot.mp (hbot ▸ h3_in_Q)
      have hC : (3 : ℂ) = 0 := congrArg Subtype.val (congrArg (algebraMap (𝓞 K8) K8) this)
      norm_num at hC
    have hQ_max : Q.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
    have hcop : IsCoprime (Q ^ 2) (Ideal.span {algebraMap (𝓞 K) (𝓞 K8) μpO}) := by
      apply IsCoprime.pow_left
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      have heqQ : Q = Q ⊔ Ideal.span {algebraMap (𝓞 K) (𝓞 K8) μpO} :=
        hQ_max.eq_of_le hne_top le_sup_left
      have hleQ : Ideal.span {algebraMap (𝓞 K) (𝓞 K8) μpO} ≤ Q := heqQ ▸ le_sup_right
      exact hμp_notMem_Q (hleQ (Ideal.mem_span_singleton_self _))
    have hQ2_dvd3 : Q ^ 2 ∣ p3.map (algebraMap ℤ (𝓞 K8)) := by
      have hmap3 : p3.map (algebraMap ℤ (𝓞 K8)) = Ideal.span {(3 : 𝓞 K8)} := by
        dsimp [p3]; rw [Ideal.map_span, Set.image_singleton, map_ofNat]
      rw [hmap3]
      exact hcop.dvd_of_dvd_mul_right hQ2_dvd
    have hmap3_ne_bot : p3.map (algebraMap ℤ (𝓞 K8)) ≠ ⊥ := by
      intro hbot
      have h3_mem : (3 : 𝓞 K8) ∈ p3.map (algebraMap ℤ (𝓞 K8)) := by
        dsimp [p3]; rw [Ideal.map_span, Set.image_singleton, map_ofNat]
        exact Ideal.mem_span_singleton_self _
      have : (3 : 𝓞 K8) = 0 := Ideal.mem_bot.mp (hbot ▸ h3_mem)
      have hC : (3 : ℂ) = 0 := congrArg Subtype.val (congrArg (algebraMap (𝓞 K8) K8) this)
      norm_num at hC
    obtain ⟨J, hJ⟩ := hQ2_dvd3
    have hJ_ne_zero : J ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hJ; exact hmap3_ne_bot hJ
    have hQ2_ne_zero : (Q ^ 2 : Ideal (𝓞 K8)) ≠ 0 := pow_ne_zero 2 hQ_ne_bot
    have hQ_norm : normalize Q = Q := normalize_eq Q
    have hcount : 2 ≤ (UniqueFactorizationMonoid.normalizedFactors
        (p3.map (algebraMap ℤ (𝓞 K8)))).count Q := by
      rw [hJ, UniqueFactorizationMonoid.normalizedFactors_mul hQ2_ne_zero hJ_ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_add, Multiset.count_nsmul]
      have h1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors Q).count Q := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible
          (Ideal.prime_of_isPrime hQ_ne_bot hQ_prime).irreducible, hQ_norm,
          Multiset.count_singleton_self]
      omega
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p3 Q hmap3_ne_bot]
      at heQ_one
    omega
  have _ : p3.IsPrime := hp3_prime
  obtain ⟨𝔓, h𝔓_prime, h𝔓_over⟩ := (inferInstance : Nonempty (p3.primesOver (𝓞 K)))
  have h3_in : (3 : 𝓞 K) ∈ 𝔓 := by
    have hmem : (3 : ℤ) ∈ 𝔓.under ℤ := h𝔓_over.over ▸ Ideal.mem_span_singleton_self 3
    simpa [Ideal.under] using hmem
  exact ⟨hc4, hforall, ⟨𝔓, h𝔓_prime, h3_in, hforall 𝔓 h𝔓_prime h3_in⟩⟩

end Papers.arxiv_2510_10295

end
