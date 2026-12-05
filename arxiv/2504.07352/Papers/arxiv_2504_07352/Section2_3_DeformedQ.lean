module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Interesting Deformed
   $q$-Series Involving The Central Fibonomial Coefficient", arXiv:2504.07352,
   https://arxiv.org/abs/2504.07352. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Deformed
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Sections 2–3: $q$-Calculus and Deformed Basic Hypergeometric Series (`arXiv:2504.07352v1`)

Formalization of Sections 2 and 3 (`main.tex` L86–331) of Ronald Orozco López, *Interesting
Deformed $q$-Series Involving The Central Fibonomial Coefficient* (`arXiv:2504.07352v1`), proved
under standard Lean axioms.

## Main declarations

* Section 2 ($q$-calculus and binomial preliminaries): `qPochhammer_eq_qPochhammerInf_div`,
  `qPochhammer_add_eq`, `qPochhammer_two_mul_repaired`, `qPochhammer_sq_sq_eq`,
  `one_sub_div_one_sub_pow_succ`, `choose_two_add`, `choose_two_sub`, `qBinomial_theorem`,
  `qDiff`, `qDiff_eq_one_sub_mul_qDeriv`, `mul_qDiff_pow`, `mul_qDiff_tsum`,
  `mul_qDiff_tsum_succ`, `jacksonIntegralInterval`, `jacksonIntegralInterval_zero_left`,
  `jacksonIntegral_zero_pow`, `jacksonIntegral_mul_const`, `jacksonIntegral_zero_tsum_pow`,
  `jacksonIntegral_zero_tsum`, `jacksonIntegral_zero_tsum_succ`,
  `jacksonIntegral_zero_tsum_two_mul`.
* Section 3 (deformed basic hypergeometric series, ${}_1\Phi_0$ expansion theorem, and Andrews
  corollaries): `deformedBasicHypergeom_eulerI`, `deformedBasicHypergeom_eulerII`,
  `deformedBasicHypergeom_rogersRamanujan`, `deformedBasicHypergeom_exton`,
  `deformedBasicHypergeom_exton_cpow`, `deformedQExp_eq_one_phi_zero`, `deformedQExp_one_mid`,
  `deformedQExp_self_mid`, `deformedQExp_sqrt_eq_phi11`, `deformedQExp_sq_mul_eq_rogersRamanujan`,
  `hasSum_theo_1Phi0`, `theo_1Phi0`, `cor_gAndrews_repaired`,
  `tsum_qPochhammer_div_mul_qPow_tri_all`, `andrews_identity_all`, `cor_gAndrewsq2`,
  `cor_gAndrewssqrtq`, `theo_1Phi0_nonvacuity_witness`.

## Source correspondence

* Section 2.1 (`arXiv:2504.07352v1`, `main.tex` L88–146): $q$-shifted factorials, binomial
  identities, $q$-binomial theorem, unnormalized $q$-differential operator $D_q$, and definite
  Jackson $q$-integral $\int_a^b f(x)\,d_q x = \int_0^b f(x)\,d_q x - \int_0^a f(x)\,d_q x$.
* Section 3 (`arXiv:2504.07352v1`, `main.tex` L148–331): deformed basic hypergeometric series,
  Euler-I/II, Rogers--Ramanujan, and Exton specializations, deformed $q$-exponentials, the
  ${}_1\Phi_0$ expansion theorem (`theo_1Phi0`), Corollaries `eqn_gAndrews`, `eqn_gAndrewsq2`,
  and `eqn_gAndrewssqrtq`, and Andrews's $q$-series identity for all $a \in \mathbb{C}$.
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

/-! ### Section 2: $q$-Calculus and Binomial Preliminaries -/

section Section2

section QPochhammerAndBinomial

/-- Finite $q$-shifted factorial as a ratio of infinite $q$-shifted factorials:
$(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ for $\lVert q \rVert < 1$ and
$(a q^n; q)_\infty \ne 0$. -/
theorem qPochhammer_eq_qPochhammerInf_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) (hn : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q :=
  eq_div_of_mul_eq hn (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n).symm

/-- Addition identity $(a; q)_{n + k} = (a; q)_n (a q^n; q)_k$ over any commutative ring. -/
theorem qPochhammer_add_eq {R : Type*} [CommRing R] (a q : R) (n k : ℕ) :
    TauCeti.qPochhammer a q (n + k) =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (a * q ^ n) q k :=
  TauCeti.qPochhammer_add a q n k

/-- Repaired duplication identity $(a; q)_{2 n} = (a; q^2)_n (a q; q^2)_n$ over any
commutative ring. -/
theorem qPochhammer_two_mul_repaired {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer a q (2 * n) =
      TauCeti.qPochhammer a (q ^ 2) n * TauCeti.qPochhammer (a * q) (q ^ 2) n :=
  QCalculus.qPochhammer_two_mul a q n

/-- Base-squaring identity $(a^2; q^2)_n = (a; q)_n (-a; q)_n$ over any commutative ring. -/
theorem qPochhammer_sq_sq_eq {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    TauCeti.qPochhammer (a ^ 2) (q ^ 2) n =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (-a) q n :=
  QCalculus.qPochhammer_sq_sq a q n

/-- Quotient identity $\frac{1 - q}{1 - q^{n + 1}} = \frac{(q; q)_n}{(q^2; q)_n}$ for
$\lVert q \rVert < 1$ over any normed field. -/
theorem one_sub_div_one_sub_pow_succ {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (n : ℕ) :
    (1 - q) / (1 - q ^ (n + 1)) =
      TauCeti.qPochhammer q q n / TauCeti.qPochhammer (q ^ 2) q n := by
  have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
    intro h
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hq2n : TauCeti.qPochhammer (q ^ 2) q n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ h
    have hlt : ‖q ^ 2 * q ^ k‖ < 1 := by
      rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hprod : TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) =
      (1 - q) * TauCeti.qPochhammer (q ^ 2) q n := by
    rw [pow_succ' q n, ← TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ_left, sq]
  rw [div_eq_div_iff h1qn hq2n]
  linear_combination -hprod

/-- Binomial identity $\binom{n + k}{2} = \binom{n}{2} + \binom{k}{2} + n k$ in $\mathbb{N}$. -/
theorem choose_two_add (n k : ℕ) :
    (n + k).choose 2 = n.choose 2 + k.choose 2 + n * k := by
  have h2 : 2 * (n + k).choose 2 = 2 * (n.choose 2 + k.choose 2 + n * k) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + k)).two_dvd,
      mul_add, mul_add, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd,
      Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    zify
    cases n with
    | zero => cases k with | zero => simp | succ m => simp
    | succ a => cases k with | zero => simp | succ b => simp; ring
  omega

/-- Binomial identity $\binom{n - k}{2} = \binom{n}{2} + \binom{k}{2} + k (1 - n)$ in
$\mathbb{Z}$ for $k \le n$. -/
theorem choose_two_sub {n k : ℕ} (hkn : k ≤ n) :
    ((n - k).choose 2 : ℤ) =
      (n.choose 2 : ℤ) + (k.choose 2 : ℤ) + (k : ℤ) * (1 - (n : ℤ)) := by
  have h := choose_two_add (n - k) k
  rw [Nat.sub_add_cancel hkn] at h
  have hz := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast [hkn] at hz
  have hk2 : 2 * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hk2z := congrArg (Nat.cast : ℕ → ℤ) hnat
    cases k with
    | zero => simp
    | succ u => push_cast at hk2z ⊢; linarith
  linear_combination -hz - hk2

/-- Cauchy's $q$-binomial theorem ${}_1\phi_0(a; -; q, z) = \frac{(a z; q)_\infty}{(z; q)_\infty}
= \sum_{n = 0}^\infty \frac{(a; q)_n}{(q; q)_n} z^n$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$. -/
theorem qBinomial_theorem {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (a : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    QCalculus.basicHypergeom ![a] ![] q z =
        TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q ∧
      TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q =
        ∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n :=
  ⟨QCalculus.basicHypergeom_one_zero a hq hz, (QCalculus.tsum_qBinomial a hq hz).symm⟩

end QPochhammerAndBinomial

section QDiffAndJacksonIntegral

/-- The unnormalized $q$-differential operator $(D_q f)(x) = (f(x) - f(q x)) / x$ over a
field `K`. -/
def qDiff {K : Type*} [Field K] (q : K) (f : K → K) (x : K) : K :=
  (f x - f (q * x)) / x

/-- Defining formula for `qDiff`. -/
theorem qDiff_def {K : Type*} [Field K] (q : K) (f : K → K) (x : K) :
    qDiff q f x = (f x - f (q * x)) / x := rfl

/-- Clearing the denominator: $x \, (D_q f)(x) = f(x) - f(q x)$ for all $x \in K$. -/
@[simp, grind =]
theorem mul_qDiff_eq {K : Type*} [Field K] (q : K) (f : K → K) (x : K) :
    x * qDiff q f x = f x - f (q * x) := by
  by_cases hx : x = 0
  · subst hx; simp [qDiff_def]
  · rw [qDiff_def, mul_div_cancel₀ _ hx]

/-- Constant functions have zero $q$-differential everywhere. -/
@[simp]
theorem qDiff_const {K : Type*} [Field K] (q c x : K) :
    qDiff q (fun _ ↦ c) x = 0 := by
  simp [qDiff_def]

/-- Additivity of `qDiff`. -/
theorem qDiff_add {K : Type*} [Field K] (q : K) (f g : K → K) (x : K) :
    qDiff q (fun t ↦ f t + g t) x = qDiff q f x + qDiff q g x := by
  simp only [qDiff_def, ← add_div]
  congr 1
  ring

/-- Subtractivity of `qDiff`. -/
theorem qDiff_sub {K : Type*} [Field K] (q : K) (f g : K → K) (x : K) :
    qDiff q (fun t ↦ f t - g t) x = qDiff q f x - qDiff q g x := by
  simp only [qDiff_def, ← sub_div]
  congr 1
  ring

/-- Left scalar linearity of `qDiff`. -/
theorem qDiff_const_mul {K : Type*} [Field K] (q c : K) (f : K → K) (x : K) :
    qDiff q (fun t ↦ c * f t) x = c * qDiff q f x := by
  simp only [qDiff_def, ← mul_sub, mul_div_assoc']

/-- Right scalar linearity of `qDiff`. -/
theorem qDiff_mul_const {K : Type*} [Field K] (q c : K) (f : K → K) (x : K) :
    qDiff q (fun t ↦ f t * c) x = qDiff q f x * c := by
  simp only [mul_comm _ c]; exact qDiff_const_mul q c f x

/-- Monomial action of $x D_q$: $x \, D_q(t \mapsto t^n)(x) = (1 - q^n) x^n$ for every $n \in
\mathbb{N}$ and $q, x \in K$. -/
theorem mul_qDiff_pow {K : Type*} [Field K] (q : K) (n : ℕ) (x : K) :
    x * qDiff q (fun t ↦ t ^ n) x = (1 - q ^ n) * x ^ n := by
  rw [mul_qDiff_eq, mul_pow]
  ring

/-- Termwise action of $x D_q$ on any convergent power series $f(t) = \sum_{n=0}^\infty c_n t^n$
at $x$ and $q x$: $x \, D_q f(x) = \sum_{n=0}^\infty c_n (1 - q^n) x^n$. -/
theorem mul_qDiff_tsum {𝕜 : Type*} [NormedField 𝕜] {q x : 𝕜} {c : ℕ → 𝕜}
    (hx : Summable fun n : ℕ ↦ c n * x ^ n) (hqx : Summable fun n : ℕ ↦ c n * (q * x) ^ n) :
    x * qDiff q (fun t ↦ ∑' n : ℕ, c n * t ^ n) x =
      ∑' n : ℕ, c n * (1 - q ^ n) * x ^ n := by
  rw [mul_qDiff_eq, ← hx.tsum_sub hqx]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow]
  ring

/-- Shifted termwise action of $x D_q$ dropping the vanishing $n = 0$ term:
$x \, D_q\big(t \mapsto \sum_{n=0}^\infty c_n t^n\big)(x) =
\sum_{n=0}^\infty c_{n + 1} (1 - q^{n + 1}) x^{n + 1}$. -/
theorem mul_qDiff_tsum_succ {𝕜 : Type*} [NormedField 𝕜] {q x : 𝕜} {c : ℕ → 𝕜}
    (hx : Summable fun n : ℕ ↦ c n * x ^ n) (hqx : Summable fun n : ℕ ↦ c n * (q * x) ^ n) :
    x * qDiff q (fun t ↦ ∑' n : ℕ, c n * t ^ n) x =
      ∑' n : ℕ, c (n + 1) * (1 - q ^ (n + 1)) * x ^ (n + 1) := by
  have hs : Summable fun n : ℕ ↦ c n * (1 - q ^ n) * x ^ n :=
    (hx.sub hqx).congr fun n ↦ by rw [mul_pow]; ring
  rw [mul_qDiff_tsum hx hqx, hs.tsum_eq_zero_add]
  simp

/-- Relation between the unnormalized $q$-differential operator `qDiff` and Jackson's $q$-derivative
`QCalculus.qDeriv` away from the origin: $(D_q f)(x) = (1 - q) \, (\mathrm{qDeriv}\; q\; f\; x)$
whenever $q \ne 1$ and $x \ne 0$. -/
theorem qDiff_eq_one_sub_mul_qDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {q x : 𝕜}
    (hq : q ≠ 1) (hx : x ≠ 0) (f : 𝕜 → 𝕜) :
    qDiff q f x = (1 - q) * QCalculus.qDeriv q f x := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [qDiff_def, QCalculus.qDeriv_of_ne_zero hx]
  field_simp [h1q, hx]

/-- Definite Jackson $q$-integral over $[a, b]$:
$\int_a^b f(x)\,d_q x = \int_0^b f(x)\,d_q x - \int_0^a f(x)\,d_q x$. -/
noncomputable def jacksonIntegralInterval {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜)
    (a b : 𝕜) : 𝕜 :=
  QCalculus.jacksonIntegral q f b - QCalculus.jacksonIntegral q f a

/-- Defining equation for `jacksonIntegralInterval`. -/
theorem jacksonIntegralInterval_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    jacksonIntegralInterval q f a b =
      QCalculus.jacksonIntegral q f b - QCalculus.jacksonIntegral q f a := rfl

/-- When the lower endpoint is $0$, `jacksonIntegralInterval` agrees with
`QCalculus.jacksonIntegral`. -/
@[simp, grind =]
theorem jacksonIntegralInterval_zero_left {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜)
    (b : 𝕜) :
    jacksonIntegralInterval q f 0 b = QCalculus.jacksonIntegral q f b := by
  simp [jacksonIntegralInterval_def]

/-- Jackson $q$-integral of a monomial: for $\lVert q \rVert < 1$, $n \in \mathbb{N}$, and
$a \in \mathbb{k}$,
$\int_0^a \theta^n \, d_q\theta = a^{n + 1} \frac{1 - q}{1 - q^{n + 1}}$. -/
theorem jacksonIntegral_zero_pow {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) (a : 𝕜) :
    QCalculus.jacksonIntegral q (fun t ↦ t ^ n) a = a ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1)) := by
  rw [QCalculus.jacksonIntegral_def]
  have hterm : (fun m : ℕ ↦ q ^ m * (a * q ^ m) ^ n) =
      fun m : ℕ ↦ a ^ n * (q ^ (n + 1)) ^ m := funext fun m ↦ by
    rw [mul_pow, ← pow_mul, pow_succ q n, mul_pow, ← pow_mul]
    ring
  have hqn1 : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hqn1, pow_succ a n]
  ring

/-- Additivity of the Jackson $q$-integral when both defining series are summable. -/
theorem jacksonIntegral_add {𝕜 : Type*} [NormedField 𝕜] {q a : 𝕜} {f g : 𝕜 → 𝕜}
    (hf : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hg : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n)) :
    QCalculus.jacksonIntegral q (fun t ↦ f t + g t) a =
      QCalculus.jacksonIntegral q f a + QCalculus.jacksonIntegral q g a := by
  simp only [QCalculus.jacksonIntegral_def, mul_add]
  rw [hf.tsum_add hg, mul_add]

/-- Subtractivity of the Jackson $q$-integral when both defining series are summable. -/
theorem jacksonIntegral_sub {𝕜 : Type*} [NormedField 𝕜] {q a : 𝕜} {f g : 𝕜 → 𝕜}
    (hf : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hg : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n)) :
    QCalculus.jacksonIntegral q (fun t ↦ f t - g t) a =
      QCalculus.jacksonIntegral q f a - QCalculus.jacksonIntegral q g a := by
  simp only [QCalculus.jacksonIntegral_def, mul_sub]
  rw [hf.tsum_sub hg, mul_sub]

/-- Left scalar linearity of the Jackson $q$-integral. -/
theorem jacksonIntegral_const_mul {𝕜 : Type*} [NormedField 𝕜] (q c a : 𝕜) (f : 𝕜 → 𝕜) :
    QCalculus.jacksonIntegral q (fun t ↦ c * f t) a =
      c * QCalculus.jacksonIntegral q f a := by
  simp only [QCalculus.jacksonIntegral_def]
  have h : (fun n : ℕ ↦ q ^ n * (c * f (a * q ^ n))) =
      fun n : ℕ ↦ c * (q ^ n * f (a * q ^ n)) := funext fun n ↦ by ring
  rw [h, tsum_mul_left]
  ring

/-- Right scalar linearity of the Jackson $q$-integral. -/
theorem jacksonIntegral_mul_const {𝕜 : Type*} [NormedField 𝕜] (q c a : 𝕜) (f : 𝕜 → 𝕜) :
    QCalculus.jacksonIntegral q (fun t ↦ f t * c) a =
      QCalculus.jacksonIntegral q f a * c := by
  simp only [mul_comm _ c]; exact jacksonIntegral_const_mul q c a f

/-- General termwise Jackson $q$-integration of a power series with exponent profile `e : ℕ → ℕ`:
if $\lVert q \rVert < 1$ and $\sum_{n=0}^\infty \lVert c_n a^{e(n)} \rVert < \infty$, then
$\int_0^a \big(\sum_{n=0}^\infty c_n \theta^{e(n)}\big) \, d_q\theta =
\sum_{n=0}^\infty c_n a^{e(n) + 1} \frac{1 - q}{1 - q^{e(n) + 1}}$. -/
theorem jacksonIntegral_zero_tsum_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q a : 𝕜} (hq : ‖q‖ < 1) {c : ℕ → 𝕜} (e : ℕ → ℕ)
    (hs : Summable fun n : ℕ ↦ ‖c n * a ^ (e n)‖) :
    QCalculus.jacksonIntegral q (fun t ↦ ∑' n : ℕ, c n * t ^ (e n)) a =
      ∑' n : ℕ, c n * a ^ (e n + 1) * (1 - q) / (1 - q ^ (e n + 1)) := by
  let F : ℕ → ℕ → 𝕜 := fun m n ↦ q ^ m * (c n * (a * q ^ m) ^ (e n))
  have hF_sum : Summable (Function.uncurry F) := by
    have hprod := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg hs
      (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    simp only [norm_mul, norm_pow, mul_pow, ← pow_mul]
    have hpow_le : ‖q‖ ^ (p.1 * e p.2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    calc ‖q‖ ^ p.1 * (‖c p.2‖ * (‖a‖ ^ e p.2 * ‖q‖ ^ (p.1 * e p.2)))
        ≤ ‖q‖ ^ p.1 * (‖c p.2‖ * (‖a‖ ^ e p.2 * 1)) := by gcongr
      _ = ‖q‖ ^ p.1 * (‖c p.2‖ * ‖a‖ ^ e p.2) := by ring
  have hrow : ∀ m : ℕ, (∑' n : ℕ, F m n) = q ^ m * ∑' n : ℕ, c n * (a * q ^ m) ^ (e n) :=
    fun m ↦ tsum_mul_left
  have hcol : ∀ n : ℕ, ((1 - q) * a) * (∑' m : ℕ, F m n) =
      c n * a ^ (e n + 1) * (1 - q) / (1 - q ^ (e n + 1)) := fun n ↦ by
    have hterm : (fun m : ℕ ↦ F m n) = fun m : ℕ ↦ (c n * a ^ (e n)) * (q ^ (e n + 1)) ^ m :=
      funext fun m ↦ by
        dsimp only [F]
        rw [mul_pow, ← pow_mul, pow_succ q (e n), mul_pow, ← pow_mul]
        ring
    have hqn1 : ‖q ^ (e n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hqn1, pow_succ a (e n)]
    ring
  rw [QCalculus.jacksonIntegral_def]
  calc (1 - q) * a * ∑' m : ℕ, q ^ m * ∑' n : ℕ, c n * (a * q ^ m) ^ (e n)
      = ((1 - q) * a) * ∑' m : ℕ, ∑' n : ℕ, F m n := by rw [tsum_congr hrow]
    _ = ((1 - q) * a) * ∑' n : ℕ, ∑' m : ℕ, F m n := by rw [hF_sum.tsum_comm]
    _ = ∑' n : ℕ, ((1 - q) * a) * ∑' m : ℕ, F m n := tsum_mul_left.symm
    _ = ∑' n : ℕ, c n * a ^ (e n + 1) * (1 - q) / (1 - q ^ (e n + 1)) := tsum_congr hcol

/-- Termwise Jackson $q$-integration of a power series $\sum_{n=0}^\infty c_n \theta^n$:
for $\lVert q \rVert < 1$ and $\sum_{n=0}^\infty \lVert c_n a^n \rVert < \infty$,
$\int_0^a \big(\sum_{n=0}^\infty c_n \theta^n\big) \, d_q\theta =
\sum_{n=0}^\infty c_n a^{n + 1} \frac{1 - q}{1 - q^{n + 1}}$. -/
theorem jacksonIntegral_zero_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q a : 𝕜} (hq : ‖q‖ < 1) {c : ℕ → 𝕜} (hs : Summable fun n : ℕ ↦ ‖c n * a ^ n‖) :
    QCalculus.jacksonIntegral q (fun t ↦ ∑' n : ℕ, c n * t ^ n) a =
      ∑' n : ℕ, c n * a ^ (n + 1) * (1 - q) / (1 - q ^ (n + 1)) :=
  jacksonIntegral_zero_tsum_pow hq id hs

/-- Termwise Jackson $q$-integration of $\sum_{n=0}^\infty c_n \theta^{n + 1}$. -/
theorem jacksonIntegral_zero_tsum_succ {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q a : 𝕜} (hq : ‖q‖ < 1) {c : ℕ → 𝕜} (hs : Summable fun n : ℕ ↦ ‖c n * a ^ (n + 1)‖) :
    QCalculus.jacksonIntegral q (fun t ↦ ∑' n : ℕ, c n * t ^ (n + 1)) a =
      ∑' n : ℕ, c n * a ^ (n + 2) * (1 - q) / (1 - q ^ (n + 2)) :=
  jacksonIntegral_zero_tsum_pow hq (fun n ↦ n + 1) hs

/-- Termwise Jackson $q$-integration of $\sum_{n=0}^\infty c_n \theta^{2 n}$. -/
theorem jacksonIntegral_zero_tsum_two_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q a : 𝕜} (hq : ‖q‖ < 1) {c : ℕ → 𝕜} (hs : Summable fun n : ℕ ↦ ‖c n * a ^ (2 * n)‖) :
    QCalculus.jacksonIntegral q (fun t ↦ ∑' n : ℕ, c n * t ^ (2 * n)) a =
      ∑' n : ℕ, c n * a ^ (2 * n + 1) * (1 - q) / (1 - q ^ (2 * n + 1)) :=
  jacksonIntegral_zero_tsum_pow hq (fun n ↦ 2 * n) hs

end QDiffAndJacksonIntegral

end Section2

/-! ### Section 3: Deformed Basic Hypergeometric Series -/

section Section3

section Reductions

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Euler-I reduction ($u = 1$): ${}_r\Phi_s(a; b; q, 1, z) = {}_r\phi_s(a; b; q, z)$. -/
theorem deformedBasicHypergeom_eulerI {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜) (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom a b q 1 z = QCalculus.basicHypergeom a b q z :=
  QCalculus.deformedBasicHypergeom_one_left a b q z

/-- Euler-II reduction ($u = q$):
${}_{r+1}\Phi_r(a; b; q, q, z) = {}_{r+1}\phi_{r+1}(a; b, 0; q, -z)$. -/
theorem deformedBasicHypergeom_eulerII {r : ℕ} (a : Fin (r + 1) → 𝕜) (b : Fin r → 𝕜)
    (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom a b q q z =
      QCalculus.basicHypergeom a (Fin.snoc b 0) q (-z) :=
  QCalculus.deformedBasicHypergeom_eq_basicHypergeom_of_eq_succ a b q z

/-- Rogers--Ramanujan reduction ($u = q^2$, $z \mapsto q z$):
${}_{r+1}\Phi_r(a; b; q, q^2, q z) = {}_{r+1}\phi_{r+2}(a; b, 0, 0; q, q z)$. -/
theorem deformedBasicHypergeom_rogersRamanujan {r : ℕ} (a : Fin (r + 1) → 𝕜) (b : Fin r → 𝕜)
    (q z : 𝕜) :
    QCalculus.deformedBasicHypergeom a b q (q ^ 2) (q * z) =
      QCalculus.basicHypergeom a (Fin.snoc (Fin.snoc b 0) 0) q (q * z) :=
  QCalculus.deformedBasicHypergeom_sq_mul_eq_basicHypergeom a b q z

/-- Exton reduction ($u = \sqrt{q}$): whenever `sqq ^ 2 = q`, `∀ i, sa i ^ 2 = a i`, and
`∀ j, sb j ^ 2 = b j`,
${}_{r+1}\Phi_r(a; b; q, \sqrt{q}, z) =
{}_{2r+2}\phi_{2r+2}(\pm\sqrt{a}; \pm\sqrt{b}, -\sqrt{q}, 0; \sqrt{q}, -z)$. -/
theorem deformedBasicHypergeom_exton {r : ℕ} {a : Fin (r + 1) → 𝕜} {b : Fin r → 𝕜}
    {q sqq : 𝕜} {sa : Fin (r + 1) → 𝕜} {sb : Fin r → 𝕜}
    (hsq : sqq ^ 2 = q) (hsa : ∀ i, sa i ^ 2 = a i) (hsb : ∀ j, sb j ^ 2 = b j) (z : 𝕜) :
    QCalculus.deformedBasicHypergeom a b q sqq z =
      QCalculus.basicHypergeom
        (fun i : Fin (2 * (r + 1)) ↦
          if i.1 % 2 = 0 then sa ⟨i.1 / 2, by omega⟩ else -sa ⟨i.1 / 2, by omega⟩)
        (Fin.snoc
          (Fin.snoc
            (fun j : Fin (2 * r) ↦
              if j.1 % 2 = 0 then sb ⟨j.1 / 2, by omega⟩ else -sb ⟨j.1 / 2, by omega⟩)
            (-sqq))
          0)
        sqq (-z) :=
  QCalculus.deformedBasicHypergeom_exton_eq_basicHypergeom hsq hsa hsb z

/-- Exton specialization over $\mathbb{C}$ using principal square roots. -/
theorem deformedBasicHypergeom_exton_cpow {r : ℕ} (a : Fin (r + 1) → ℂ) (b : Fin r → ℂ)
    (q z : ℂ) :
    QCalculus.deformedBasicHypergeom a b q (q ^ (1 / 2 : ℂ)) z =
      QCalculus.basicHypergeom
        (fun i : Fin (2 * (r + 1)) ↦
          if i.1 % 2 = 0 then a ⟨i.1 / 2, by omega⟩ ^ (1 / 2 : ℂ)
          else -(a ⟨i.1 / 2, by omega⟩ ^ (1 / 2 : ℂ)))
        (Fin.snoc
          (Fin.snoc
            (fun j : Fin (2 * r) ↦
              if j.1 % 2 = 0 then b ⟨j.1 / 2, by omega⟩ ^ (1 / 2 : ℂ)
              else -(b ⟨j.1 / 2, by omega⟩ ^ (1 / 2 : ℂ)))
            (-(q ^ (1 / 2 : ℂ))))
          0)
        (q ^ (1 / 2 : ℂ)) (-z) := by
  let sqq : ℂ := q ^ (1 / 2 : ℂ)
  let sa : Fin (r + 1) → ℂ := fun i ↦ a i ^ (1 / 2 : ℂ)
  let sb : Fin r → ℂ := fun j ↦ b j ^ (1 / 2 : ℂ)
  have hsq : sqq ^ 2 = q := by rw [← Complex.cpow_nat_mul]; norm_num
  have hsa : ∀ i, sa i ^ 2 = a i := fun i ↦ by rw [← Complex.cpow_nat_mul]; norm_num
  have hsb : ∀ j, sb j ^ 2 = b j := fun j ↦ by rw [← Complex.cpow_nat_mul]; norm_num
  exact deformedBasicHypergeom_exton (a := a) (b := b) (sa := sa) (sb := sb) hsq hsa hsb z

/-- Representation $\mathrm{e}_q(z, u) = {}_1\Phi_0(0; -; q, u, z)$. -/
theorem deformedQExp_eq_one_phi_zero (q u z : 𝕜) :
    QCalculus.deformedQExp q u z = QCalculus.deformedBasicHypergeom ![0] ![] q u z :=
  QCalculus.deformedQExp_eq_deformedBasicHypergeom_zero q u z

/-- Euler-I $q$-exponential specialization ($u = 1$). -/
theorem deformedQExp_one_mid [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    QCalculus.deformedQExp q 1 z = (TauCeti.qPochhammerInf z q)⁻¹ :=
  QCalculus.deformedQExp_one_mid hq hz

/-- Euler-II $q$-exponential specialization ($u = q$). -/
theorem deformedQExp_self_mid [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    QCalculus.deformedQExp q q (-z) = TauCeti.qPochhammerInf z q :=
  QCalculus.deformedQExp_self_mid hq z

/-- Exton $q$-exponential specialization ($u = \sqrt{q}$) over $\mathbb{C}$. -/
theorem deformedQExp_sqrt_eq_phi11 (q z : ℂ) :
    QCalculus.extonQExp q z =
      QCalculus.phi11 0 (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) (-z) :=
  QCalculus.extonQExp_eq_phi11 q z

/-- Rogers--Ramanujan $q$-exponential specialization ($u = q^2$). -/
theorem deformedQExp_sq_mul_eq_rogersRamanujan (q z : 𝕜) :
    QCalculus.deformedQExp q (q ^ 2) (q * z) = QCalculus.rogersRamanujanQExp q z :=
  rfl

end Reductions

section OnePhiZeroAndAndrews

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Repaired ${}_1\Phi_0$ expansion theorem (`HasSum` form, fixing index $q^j$ and convergence
hypotheses): for $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, and either $\lVert u \rVert < 1$ or
($\lVert u \rVert \le 1$ and $\lVert x \rVert < 1$),
$\sum_{j = 0}^\infty (a; q)_\infty \frac{a^j}{(q; q)_j} \mathrm{e}_q(q^j x, u) =
{}_1\Phi_0(a; -; q, u, x)$. -/
theorem hasSum_theo_1Phi0 {a q u x : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hux : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖x‖ < 1)) :
    HasSum
      (fun j : ℕ ↦ TauCeti.qPochhammerInf a q *
        ((a ^ j / TauCeti.qPochhammer q q j) * QCalculus.deformedQExp q u (q ^ j * x)))
      (QCalculus.deformedBasicHypergeom ![a] ![] q u x) := by
  let F : ℕ → ℕ → 𝕜 := fun j k ↦
    TauCeti.qPochhammerInf a q * (a ^ j / TauCeti.qPochhammer q q j) *
      QCalculus.deformedQExpTerm q u (q ^ j * x) k
  have hqpow : ∀ j : ℕ, ‖q ^ j‖ ≤ 1 := fun j ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have hsum_j :
      Summable fun j : ℕ ↦
        ‖TauCeti.qPochhammerInf a q‖ * ‖a ^ j / TauCeti.qPochhammer q q j‖ := by
    have hs := (QCalculus.summable_norm_qBinomial_term (0 : 𝕜) hq ha).mul_left
      ‖TauCeti.qPochhammerInf a q‖
    refine hs.congr fun j ↦ ?_
    simp only [TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]
  have hsum_k : Summable fun k : ℕ ↦ ‖QCalculus.deformedQExpTerm q u x k‖ :=
    QCalculus.summable_norm_deformedQExpTerm hq hux
  have hF_sum : Summable (Function.uncurry F) := by
    have hprod := hsum_j.mul_of_nonneg hsum_k (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, QCalculus.deformedQExpTerm_def, QCalculus.deformedQExpTerm_def,
      norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow, mul_pow, norm_mul, norm_pow]
    have hqle : ‖q ^ p.1‖ ^ p.2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hqpow p.1)
    have hcalc :
        ‖TauCeti.qPochhammerInf a q‖ * (‖a‖ ^ p.1 / ‖TauCeti.qPochhammer q q p.1‖) *
            (‖u‖ ^ (p.2.choose 2) *
              (‖q ^ p.1‖ ^ p.2 * ‖x ^ p.2‖ / ‖TauCeti.qPochhammer q q p.2‖)) ≤
          ‖TauCeti.qPochhammerInf a q‖ * (‖a‖ ^ p.1 / ‖TauCeti.qPochhammer q q p.1‖) *
            (‖u‖ ^ (p.2.choose 2) * (1 * ‖x ^ p.2‖ / ‖TauCeti.qPochhammer q q p.2‖)) := by
      gcongr
    simpa only [norm_div, norm_pow, one_mul] using hcalc
  have hrow : ∀ j : ℕ,
      (∑' k : ℕ, F j k) =
        TauCeti.qPochhammerInf a q *
          ((a ^ j / TauCeti.qPochhammer q q j) * QCalculus.deformedQExp q u (q ^ j * x)) :=
    fun j ↦ by
      dsimp only [F]
      rw [tsum_mul_left, ← QCalculus.deformedQExp_eq_tsum, mul_assoc]
  have hcol : ∀ k : ℕ,
      (∑' j : ℕ, F j k) = QCalculus.deformedBasicHypergeomTerm ![a] ![] q u x k := fun k ↦ by
    have hak : ‖a * q ^ k‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg a) (hqpow k)).trans_lt ha
    have hterm : (fun j : ℕ ↦ F j k) = fun j : ℕ ↦
        (TauCeti.qPochhammerInf a q * (u ^ (k.choose 2) * (x ^ k / TauCeti.qPochhammer q q k))) *
          ((a * q ^ k) ^ j / TauCeti.qPochhammer q q j) := funext fun j ↦ by
      dsimp only [F]
      rw [QCalculus.deformedQExpTerm_def, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j k]
      ring
    rw [hterm, tsum_mul_left, QCalculus.tsum_inv_qPochhammer_mul_pow hq hak]
    have hinf : TauCeti.qPochhammerInf (a * q ^ k) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hak
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a k, QCalculus.deformedBasicHypergeomTerm_def,
      QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
    have hexp : ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) := rfl
    simp only [hexp, zpow_zero, mul_one, Matrix.cons_val_zero]
    field_simp [hinf]
  have hrow_sum : Summable fun j : ℕ ↦ ∑' k : ℕ, F j k :=
    hF_sum.prod
  have hcomm : (∑' j : ℕ, ∑' k : ℕ, F j k) = ∑' k : ℕ, ∑' j : ℕ, F j k :=
    hF_sum.tsum_comm.symm
  have hEq :
      (∑' j : ℕ, TauCeti.qPochhammerInf a q *
          ((a ^ j / TauCeti.qPochhammer q q j) * QCalculus.deformedQExp q u (q ^ j * x))) =
        QCalculus.deformedBasicHypergeom ![a] ![] q u x := by
    calc (∑' j : ℕ, TauCeti.qPochhammerInf a q *
            ((a ^ j / TauCeti.qPochhammer q q j) * QCalculus.deformedQExp q u (q ^ j * x)))
        = ∑' j : ℕ, ∑' k : ℕ, F j k := (tsum_congr hrow).symm
      _ = ∑' k : ℕ, ∑' j : ℕ, F j k := hcomm
      _ = QCalculus.deformedBasicHypergeom ![a] ![] q u x :=
          (tsum_congr hcol).trans (QCalculus.deformedBasicHypergeom_def ![a] ![] q u x).symm
  rw [← hEq]
  exact (hrow_sum.congr hrow).hasSum

/-- Repaired ${}_1\Phi_0$ expansion theorem (fixing index $q^j$ and convergence hypotheses):
for $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, and either $\lVert u \rVert < 1$ or
($\lVert u \rVert \le 1$ and $\lVert x \rVert < 1$),
${}_1\Phi_0(a; -; q, u, x) =
(a; q)_\infty \sum_{j = 0}^\infty \frac{a^j}{(q; q)_j} \mathrm{e}_q(q^j x, u)$. -/
theorem theo_1Phi0 {a q u x : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hux : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖x‖ < 1)) :
    QCalculus.deformedBasicHypergeom ![a] ![] q u x =
      TauCeti.qPochhammerInf a q *
        ∑' j : ℕ, (a ^ j / TauCeti.qPochhammer q q j) * QCalculus.deformedQExp q u (q ^ j * x) := by
  have h := (hasSum_theo_1Phi0 hq ha hux).tsum_eq
  rwa [tsum_mul_left, eq_comm] at h

/-- Repaired Andrews-type ${}_1\phi_1$ corollary (with $-x$ on the left-hand side and
nonvanishing $(-x; q)_\infty \ne 0$): for $\lVert q \rVert < 1$, $\lVert a \rVert < 1$, and
$(-x; q)_\infty \ne 0$,
${}_1\phi_1(a; 0; q, -x) = (-x; q)_\infty (a; q)_\infty {}_2\phi_1(0, 0; -x; q, a)$. -/
theorem cor_gAndrews_repaired {a q x : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hx : TauCeti.qPochhammerInf (-x) q ≠ 0) :
    QCalculus.phi11 a 0 q (-x) =
      TauCeti.qPochhammerInf (-x) q * TauCeti.qPochhammerInf a q *
        QCalculus.phi21 0 0 (-x) q a := by
  have hmain := theo_1Phi0 (a := a) (q := q) (u := q) (x := x) hq ha (Or.inl hq)
  rw [QCalculus.deformedBasicHypergeom_eq_basicHypergeom_of_eq_succ] at hmain
  have hsnoc : Fin.snoc (α := fun _ ↦ 𝕜) (![] : Fin 0 → 𝕜) 0 = ![0] := by
    ext j; fin_cases j; rfl
  rw [hsnoc] at hmain
  change QCalculus.phi11 a 0 q (-x) = _ at hmain
  rw [hmain, QCalculus.phi21_eq_tsum, mul_assoc (TauCeti.qPochhammerInf (-x) q),
    mul_comm (TauCeti.qPochhammerInf (-x) q), mul_assoc]
  congr 1
  rw [← tsum_mul_right]
  refine tsum_congr fun j ↦ ?_
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-x) j
  have hxj_ne : TauCeti.qPochhammer (-x) q j ≠ 0 := left_ne_zero_of_mul (hshift ▸ hx)
  rw [show q ^ j * x = -((-x) * q ^ j) by ring, QCalculus.deformedQExp_self_mid hq,
    TauCeti.qPochhammer_zero_left, mul_one, hshift]
  field_simp [hxj_ne]

omit [CompleteSpace 𝕜] in
private lemma summable_norm_pow_choose_two_mul_pow_local {r : 𝕜} (hr : ‖r‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖r‖ ^ (k.choose 2) * ‖z‖ ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖r‖ ^ k * ‖z‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) hr).mul_const ‖z‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ ‖r‖ ^ (k.choose 2) * ‖z‖ ^ k := by positivity
  have hnn1 : 0 ≤ ‖r‖ ^ ((k + 1).choose 2) * ‖z‖ ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  calc ‖r‖ ^ (k.choose 2) * ‖r‖ ^ k * (‖z‖ ^ k * ‖z‖)
      = (‖r‖ ^ k * ‖z‖) * (‖r‖ ^ (k.choose 2) * ‖z‖ ^ k) := by ring
    _ ≤ (1 / 2) * (‖r‖ ^ (k.choose 2) * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

private lemma norm_inv_qPochhammer_self_le_local {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖(TauCeti.qPochhammer q q k)⁻¹‖ ≤
      2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖ := by
  have hinf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q k
  have hk_ne : TauCeti.qPochhammer q q k ≠ 0 := left_ne_zero_of_mul (hfac ▸ hinf_ne)
  have hdiv : (TauCeti.qPochhammer q q k)⁻¹ =
      TauCeti.qPochhammerInf (q * q ^ k) q / TauCeti.qPochhammerInf q q := by
    rw [hfac]; field_simp [hk_ne, right_ne_zero_of_mul (hfac ▸ hinf_ne)]
  rw [hdiv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have hqpow : ‖q * q ^ k‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
  have h1 : ‖1 - q * q ^ k‖ ≤ 2 :=
    (norm_sub_le (1 : 𝕜) (q * q ^ k)).trans (by rw [norm_one]; linarith [hqpow])
  have h2 : ‖q‖ * ‖q * q ^ k‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg q) (hqpow.trans hq.le))
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q * q ^ k)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))

private def natAntidiagSigmaEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨k, hk⟩⟩
    have hkn : k + (n - k) = n := by omega
    refine Sigma.ext hkn ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hkn)).mpr rfl
  right_inv p := by
    rcases p with ⟨k, m⟩
    exact Prod.ext rfl (Nat.add_sub_cancel_left k m)

/-- Extension of Andrews's $q$-series identity to ALL `a : 𝕜` (without restricting $\lVert a \rVert
< 1$) over any complete normed field `𝕜` with $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty \frac{(a; q)_n}{(q; q)_n} q^{n (n + 1) / 2} =
(-q; q)_\infty (a q; q^2)_\infty$. -/
theorem tsum_qPochhammer_div_mul_qPow_tri_all (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * q ^ (n * (n + 1) / 2)) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (a * q) (q ^ 2) := by
  let C : ℝ := 2 * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖
  have hC_nn : 0 ≤ C := by positivity
  let F : ℕ → ℕ → 𝕜 := fun k m ↦
    ((-1 : 𝕜) ^ k * q ^ (k ^ 2) * a ^ k / TauCeti.qPochhammer q q k) *
      (q ^ (k * m + m * (m + 1) / 2) / TauCeti.qPochhammer q q m)
  have hF_sum : Summable (Function.uncurry F) := by
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hsum1 : Summable fun k : ℕ ↦ C * (‖q ^ 2‖ ^ (k.choose 2) * ‖a * q‖ ^ k) :=
      (summable_norm_pow_choose_two_mul_pow_local hq2 (a * q)).mul_left C
    have hsum2 : Summable fun m : ℕ ↦ C * (‖q‖ ^ (m.choose 2) * ‖(1 : 𝕜)‖ ^ m) :=
      (summable_norm_pow_choose_two_mul_pow_local hq (1 : 𝕜)).mul_left C
    have hprod := hsum1.mul_of_nonneg hsum2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, F]
    have hk_eq : p.1 ^ 2 = 2 * p.1.choose 2 + p.1 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self p.1).two_dvd]
      cases p.1 with | zero => simp | succ u => simp only [Nat.add_sub_cancel]; ring
    have hm_le : p.2.choose 2 ≤ p.1 * p.2 + p.2 * (p.2 + 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdiv1 : p.2 * (p.2 - 1) / 2 ≤ p.2 * (p.2 + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left p.2 (by omega))
      omega
    have h1 : ‖(-1 : 𝕜) ^ p.1 * q ^ (p.1 ^ 2) * a ^ p.1 / TauCeti.qPochhammer q q p.1‖ ≤
        C * (‖q ^ 2‖ ^ (p.1.choose 2) * ‖a * q‖ ^ p.1) := by
      rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, norm_pow, norm_pow, hk_eq, pow_add, norm_mul, norm_pow, mul_pow, pow_mul,
        ← norm_pow q 2]
      calc ‖q ^ 2‖ ^ (p.1.choose 2) * ‖q‖ ^ p.1 * ‖a‖ ^ p.1 * ‖(TauCeti.qPochhammer q q p.1)⁻¹‖
          = ‖(TauCeti.qPochhammer q q p.1)⁻¹‖ *
              (‖q ^ 2‖ ^ (p.1.choose 2) * (‖a‖ ^ p.1 * ‖q‖ ^ p.1)) := by ring
        _ ≤ C * (‖q ^ 2‖ ^ (p.1.choose 2) * (‖a‖ ^ p.1 * ‖q‖ ^ p.1)) :=
            mul_le_mul_of_nonneg_right (norm_inv_qPochhammer_self_le_local hq p.1) (by positivity)
    have h2 : ‖q ^ (p.1 * p.2 + p.2 * (p.2 + 1) / 2) / TauCeti.qPochhammer q q p.2‖ ≤
        C * (‖q‖ ^ (p.2.choose 2) * ‖(1 : 𝕜)‖ ^ p.2) := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_one, one_pow, mul_one]
      calc ‖q‖ ^ (p.1 * p.2 + p.2 * (p.2 + 1) / 2) * ‖(TauCeti.qPochhammer q q p.2)⁻¹‖
          ≤ ‖q‖ ^ p.2.choose 2 * C := mul_le_mul
            (pow_le_pow_of_le_one (norm_nonneg q) hq.le hm_le)
            (norm_inv_qPochhammer_self_le_local hq p.2) (norm_nonneg _)
            (pow_nonneg (norm_nonneg q) _)
        _ = C * ‖q‖ ^ p.2.choose 2 := by ring
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hF_sig : Summable fun s : (Σ n : ℕ, Fin (n + 1)) ↦ F s.2.1 (s.1 - s.2.1) :=
    (hF_sum.comp_injective natAntidiagSigmaEquiv.injective).congr fun s ↦ rfl
  have hlhs_eq :
      (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * q ^ (n * (n + 1) / 2)) =
        ∑' k : ℕ, ∑' m : ℕ, F k m := by
    have hterm : ∀ n : ℕ,
        TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * q ^ (n * (n + 1) / 2) =
          ∑ k : Fin (n + 1), F k.1 (n - k.1) := fun n ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ F k (n - k)),
        QCalculus.qPochhammer_eq_sum_qBinom a q n, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hqk_ne : TauCeti.qPochhammer q q k ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
      have hqnk_ne : TauCeti.qPochhammer q q (n - k) ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - k)
      have hqn_ne : TauCeti.qPochhammer q q n ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkn]
      have hexp : k.choose 2 + n * (n + 1) / 2 =
          k ^ 2 + (k * (n - k) + (n - k) * (n - k + 1) / 2) := by
        have hm := Nat.sub_add_cancel hkn
        set m := n - k
        have hd1 : 2 * k.choose 2 = k * (k - 1) := by
          rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
        have hd2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
          have hev : 2 ∣ n * (n + 1) := by
            simpa [mul_comm] using (Nat.even_mul_pred_self (n + 1)).two_dvd
          exact Nat.mul_div_cancel' hev
        have hd3 : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
          have hev : 2 ∣ m * (m + 1) := by
            simpa [mul_comm] using (Nat.even_mul_pred_self (m + 1)).two_dvd
          exact Nat.mul_div_cancel' hev
        have hmul2 : 2 * (k.choose 2 + n * (n + 1) / 2) =
            2 * (k ^ 2 + (k * m + m * (m + 1) / 2)) := by
          rw [mul_add 2 (k.choose 2), hd1, hd2, mul_add 2 (k ^ 2), mul_add 2 (k * m), hd3]
          zify
          have hmz : (m : ℤ) + (k : ℤ) = (n : ℤ) := by exact_mod_cast hm
          have hkz : (k : ℤ) * ((k - 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - (k : ℤ) := by
            cases k with | zero => simp | succ u => simp; ring
          rw [hkz, ← hmz]
          ring
        omega
      dsimp only [F]
      calc (-1 : 𝕜) ^ k * q ^ (k.choose 2) *
              (TauCeti.qPochhammer q q n /
                (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k))) *
              a ^ k / TauCeti.qPochhammer q q n * q ^ (n * (n + 1) / 2)
          = (-1 : 𝕜) ^ k * a ^ k * (q ^ (k.choose 2) * q ^ (n * (n + 1) / 2)) /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) := by
            field_simp [hqk_ne, hqnk_ne, hqn_ne]
        _ = (-1 : 𝕜) ^ k * a ^ k * (q ^ (k ^ 2) * q ^ (k * (n - k) + (n - k) * (n - k + 1) / 2)) /
              (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (n - k)) := by
            rw [← pow_add, hexp, pow_add]
        _ = ((-1 : 𝕜) ^ k * q ^ (k ^ 2) * a ^ k / TauCeti.qPochhammer q q k) *
              (q ^ (k * (n - k) + (n - k) * (n - k + 1) / 2) /
                TauCeti.qPochhammer q q (n - k)) := by ring
    calc (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * q ^ (n * (n + 1) / 2))
        = ∑' n : ℕ, ∑ k : Fin (n + 1), F k.1 (n - k.1) := tsum_congr hterm
      _ = ∑' n : ℕ, ∑' k : Fin (n + 1), F k.1 (n - k.1) := by
          refine tsum_congr fun n ↦ (tsum_fintype _).symm
      _ = ∑' s : (Σ n : ℕ, Fin (n + 1)), F s.2.1 (s.1 - s.2.1) :=
          (hF_sig.tsum_sigma' fun _ ↦ Summable.of_finite).symm
      _ = ∑' p : ℕ × ℕ, F p.1 p.2 := natAntidiagSigmaEquiv.tsum_eq (fun p ↦ F p.1 p.2)
      _ = ∑' k : ℕ, ∑' m : ℕ, F k m := hF_sum.tsum_prod
  have hcol : ∀ k : ℕ, (∑' m : ℕ, F k m) =
      TauCeti.qPochhammerInf (-q) q *
        ((-1 : 𝕜) ^ k * (q ^ 2) ^ (k.choose 2) * (a * q) ^ k /
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) k) := fun k ↦ by
    have hinner : (∑' m : ℕ, q ^ (k * m + m * (m + 1) / 2) / TauCeti.qPochhammer q q m) =
        TauCeti.qPochhammerInf (-(q ^ (k + 1))) q := by
      rw [← QCalculus.tsum_euler_qPochhammerInf hq (-(q ^ (k + 1)))]
      refine tsum_congr fun m ↦ ?_
      have hm_tri : m.choose 2 + m = m * (m + 1) / 2 := by
        rw [Nat.choose_two_right]
        have hdiv : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
        have hmul : 2 * (m * (m - 1) / 2 + m) = m * (m + 1) := by
          rw [mul_add, Nat.mul_div_cancel' hdiv]
          cases m with | zero => simp | succ u => simp; ring
        omega
      have hneg1 : (-1 : 𝕜) ^ m * (-1 : 𝕜) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [neg_pow (q ^ (k + 1)) m, ← pow_mul, show (k + 1) * m = k * m + m by ring,
        pow_add q (k * m) m]
      calc q ^ (k * m + m * (m + 1) / 2) / TauCeti.qPochhammer q q m
          = (q ^ (m.choose 2) * (q ^ (k * m) * q ^ m)) / TauCeti.qPochhammer q q m := by
            rw [← hm_tri, ← pow_add, ← pow_add]; ring
        _ = ((-1 : 𝕜) ^ m * (-1 : 𝕜) ^ m * q ^ (m.choose 2) * (q ^ (k * m) * q ^ m)) /
              TauCeti.qPochhammer q q m := by rw [hneg1, one_mul]
        _ = (-1 : 𝕜) ^ m * q ^ (m.choose 2) * ((-1 : 𝕜) ^ m * (q ^ (k * m) * q ^ m)) /
              TauCeti.qPochhammer q q m := by ring
    have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-q) k
    have hnq_ne : TauCeti.qPochhammer (-q) q k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro j _ hj
      have hlt : ‖(-q) * q ^ j‖ < 1 := by
        rw [norm_mul, norm_neg, norm_pow, ← pow_succ']
        exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero j)
      rw [hj, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hqk_ne : TauCeti.qPochhammer q q k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have hq_exp : q ^ (k ^ 2) * a ^ k = (q ^ 2) ^ (k.choose 2) * (a * q) ^ k := by
      have hk_eq : k ^ 2 = 2 * k.choose 2 + k := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
        cases k with | zero => simp | succ u => simp only [Nat.add_sub_cancel]; ring
      rw [hk_eq, pow_add, pow_mul, mul_pow]
      ring
    have hinf_eq : TauCeti.qPochhammerInf (-(q ^ (k + 1))) q =
        TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammer (-q) q k := by
      apply eq_div_of_mul_eq hnq_ne
      rw [mul_comm, hshift, neg_mul, ← pow_succ']
    dsimp only [F]
    rw [tsum_mul_left, hinner, hinf_eq, QCalculus.qPochhammer_sq_sq q q k]
    field_simp [hqk_ne, hnq_ne]
    calc q ^ (k ^ 2) * a ^ k * TauCeti.qPochhammerInf (-q) q
        = TauCeti.qPochhammerInf (-q) q * (q ^ (k ^ 2) * a ^ k) := by ring
      _ = TauCeti.qPochhammerInf (-q) q * ((q ^ 2) ^ (k.choose 2) * (a * q) ^ k) := by rw [hq_exp]
      _ = TauCeti.qPochhammerInf (-q) q * (q ^ 2) ^ (k.choose 2) * (q * a) ^ k := by
            rw [mul_comm a q]; ring
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  rw [hlhs_eq, tsum_congr hcol, tsum_mul_left, QCalculus.tsum_euler_qPochhammerInf hq2 (a * q)]

/-- Andrews's $q$-series identity for ALL $a \in \mathbb{C}$ whenever $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty \frac{(a; q)_n}{(q; q)_n} q^{\binom{n + 1}{2}} =
(-q; q)_\infty (a q; q^2)_\infty$. -/
theorem andrews_identity_all (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * q ^ ((n + 1).choose 2)) =
      TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (a * q) (q ^ 2) := by
  have h := tsum_qPochhammer_div_mul_qPow_tri_all a hq
  refine (tsum_congr fun n ↦ ?_).trans h
  have hcho : (n + 1).choose 2 = n * (n + 1) / 2 := by
    rw [Nat.choose_two_right]; simp [mul_comm]
  rw [hcho]

/-- Rogers--Ramanujan corollary ($u = q^2$, $x \mapsto q x$): for $\lVert q \rVert < 1$ and
$\lVert a \rVert < 1$,
${}_1\phi_2(a; 0, 0; q, q x) =
(a; q)_\infty \sum_{j = 0}^\infty \frac{a^j}{(q; q)_j} \mathcal{R}_q(q^j x)$. -/
theorem cor_gAndrewsq2 {a q : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (x : 𝕜) :
    QCalculus.basicHypergeom ![a] ![0, 0] q (q * x) =
      TauCeti.qPochhammerInf a q *
        ∑' j : ℕ, (a ^ j / TauCeti.qPochhammer q q j) *
          QCalculus.rogersRamanujanQExp q (q ^ j * x) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hmain := theo_1Phi0 (a := a) (q := q) (u := q ^ 2) (x := q * x) hq ha (Or.inl hq2)
  rw [QCalculus.deformedBasicHypergeom_sq_mul_eq_basicHypergeom] at hmain
  have hsnoc : Fin.snoc (Fin.snoc (![] : Fin 0 → 𝕜) 0) 0 = ![0, 0] := by
    ext i; fin_cases i <;> rfl
  rw [hsnoc] at hmain
  rw [hmain]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [QCalculus.rogersRamanujanQExp_def, show q ^ j * (q * x) = q * (q ^ j * x) by ring]

/-- Exton corollary ($u = \sqrt{q}$): for $\lVert q \rVert < 1$, $\lVert a \rVert < 1$,
`sqa ^ 2 = a`, and `sqq ^ 2 = q`,
${}_2\phi_2(\sqrt{a}, -\sqrt{a}; -\sqrt{q}, 0; \sqrt{q}, -x) =
(a; q)_\infty \sum_{j = 0}^\infty \frac{a^j}{(q; q)_j} {}_1\phi_1(0; -\sqrt{q}; \sqrt{q},
-q^j x)$. -/
theorem cor_gAndrewssqrtq {a q sqa sqq : 𝕜} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hsqa : sqa ^ 2 = a) (hsqq : sqq ^ 2 = q) (x : 𝕜) :
    QCalculus.basicHypergeom ![sqa, -sqa] ![-sqq, 0] sqq (-x) =
      TauCeti.qPochhammerInf a q *
        ∑' j : ℕ, (a ^ j / TauCeti.qPochhammer q q j) *
          QCalculus.phi11 0 (-sqq) sqq (-(q ^ j * x)) := by
  have hsqq_lt : ‖sqq‖ < 1 := by
    have h2 : ‖sqq‖ ^ 2 < 1 := by simpa only [← norm_pow, hsqq] using hq
    nlinarith [norm_nonneg sqq]
  have hmain := theo_1Phi0 (a := a) (q := q) (u := sqq) (x := x) hq ha (Or.inl hsqq_lt)
  have hex := QCalculus.deformedBasicHypergeom_exton_eq_basicHypergeom hsqq
    (a := ![a]) (b := ![]) (sa := ![sqa]) (sb := ![])
    (fun i ↦ by fin_cases i; exact hsqa) (fun j ↦ Fin.elim0 j) x
  have ha_eq :
      (fun i : Fin (2 * (0 + 1)) ↦
          if i.1 % 2 = 0 then (![sqa] : Fin 1 → 𝕜) ⟨i.1 / 2, by omega⟩
          else -(![sqa] : Fin 1 → 𝕜) ⟨i.1 / 2, by omega⟩) = ![sqa, -sqa] := by
    ext i; fin_cases i <;> rfl
  have hb_eq :
      Fin.snoc (Fin.snoc
        (fun j : Fin (2 * 0) ↦
          if j.1 % 2 = 0 then (![] : Fin 0 → 𝕜) ⟨j.1 / 2, by omega⟩
          else -(![] : Fin 0 → 𝕜) ⟨j.1 / 2, by omega⟩) (-sqq)) 0 = ![-sqq, 0] := by
    ext j; fin_cases j <;> rfl
  rw [ha_eq, hb_eq] at hex
  rw [← hex, hmain]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [QCalculus.deformedQExp_of_sq_eq_phi11 hsqq]

/-- Joint non-vacuity witness for `theo_1Phi0` on $\mathbb{R}$ at
$(a, q, u, x) = (1/2, 1/2, 1/2, 1)$ (where $x = 1$ lies outside the classical unit disk yet
$\lvert u \rvert < 1$ ensures convergence to a value strictly exceeding $1$). -/
theorem theo_1Phi0_nonvacuity_witness :
    1 < QCalculus.deformedBasicHypergeom ![(1 / 2 : ℝ)] ![] (1 / 2) (1 / 2) 1 ∧
      QCalculus.deformedBasicHypergeom ![(1 / 2 : ℝ)] ![] (1 / 2) (1 / 2) 1 =
        TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) *
          ∑' j : ℕ, ((1 / 2 : ℝ) ^ j / TauCeti.qPochhammer (1 / 2) (1 / 2) j) *
            QCalculus.deformedQExp (1 / 2) (1 / 2) ((1 / 2) ^ j * 1) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  exact ⟨QCalculus.deformedBasicHypergeom_one_zero_gt_one, theo_1Phi0 hq hq (Or.inl hq)⟩

end OnePhiZeroAndAndrews

end Section3

end Papers.arxiv_2504_07352
