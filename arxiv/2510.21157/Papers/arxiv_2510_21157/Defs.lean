module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Definitions for Third-Order Mock Theta Functions and Appell–Lerch Completions

Core definitions for the formalization of Frank Garvan and Avi Mukhopadhyay,
*Transformation of third order mock theta functions and new $q$-series identities*
(`arXiv:2510.21157`, Sections 1–4):

- Euler's infinite product $E(q) = (q; q)_\infty$, Ramanujan's third-order mock theta functions
  $f(q)$, $\phi(q)$, $\omega(q)$, and Zwegers' vector $F(\tau) = (f_0(\tau), f_1(\tau),
  f_2(\tau))^T$ on the complex upper half-plane.
- Jacobi's theta series $\vartheta(z; \tau)$, Zwegers' complex error function $E(z)$,
  incomplete gamma complement $\beta(x)$, non-holomorphic correction $R(u; \tau)$, Appell–Lerch
  sum $\mu(u, v; \tau)$, completed Appell–Lerch function $\widetilde{\mu}(u, v; \tau)$, and
  weight-$3/2$ unary theta functions $g_{a,b}(\tau)$ and $g_0, g_1, g_2$.
- Period integrals $G(\tau) = (G_0(\tau), G_1(\tau), G_2(\tau))^T$ and Zwegers' completed
  vector-valued mock modular form $H(\tau) = F(\tau) - G(\tau) = (h_0(\tau), h_1(\tau),
  h_2(\tau))^T$.
- The $3$-dissection components $e_0(q), e_1(q), e_2(q)$ and $Y_j(q), Y_{jk}(q)$ used in the
  proof of the new $q$-series identities.

## Main declarations

* `Papers.arxiv_2510_21157.eulerProd`, `Papers.arxiv_2510_21157.mockThetaF`,
  `Papers.arxiv_2510_21157.mockThetaPhi`, `Papers.arxiv_2510_21157.mockThetaOmega`.
* `Papers.arxiv_2510_21157.F0`, `Papers.arxiv_2510_21157.F1`, `Papers.arxiv_2510_21157.F2`,
  `Papers.arxiv_2510_21157.FVec`, `Papers.arxiv_2510_21157.G0`, `Papers.arxiv_2510_21157.G1`,
  `Papers.arxiv_2510_21157.G2`, `Papers.arxiv_2510_21157.GVec`, `Papers.arxiv_2510_21157.h0`,
  `Papers.arxiv_2510_21157.h1`, `Papers.arxiv_2510_21157.h2`, `Papers.arxiv_2510_21157.HVec`.
* `Papers.arxiv_2510_21157.jacobiThetaZwegers`, `Papers.arxiv_2510_21157.zwegersErf`,
  `Papers.arxiv_2510_21157.zwegersBeta`, `Papers.arxiv_2510_21157.zwegersR`,
  `Papers.arxiv_2510_21157.appellLerchMu`, `Papers.arxiv_2510_21157.completedMu`,
  `Papers.arxiv_2510_21157.unaryTheta`, `Papers.arxiv_2510_21157.g0`,
  `Papers.arxiv_2510_21157.g1`, `Papers.arxiv_2510_21157.g2`,
  `Papers.arxiv_2510_21157.eichlerIntegral`.
* `Papers.arxiv_2510_21157.etaQuotientDissectE0`,
  `Papers.arxiv_2510_21157.etaQuotientDissectE1`,
  `Papers.arxiv_2510_21157.etaQuotientDissectE2`, `Papers.arxiv_2510_21157.appellSumY`,
  `Papers.arxiv_2510_21157.appellSumY00`, `Papers.arxiv_2510_21157.appellSumY01`,
  `Papers.arxiv_2510_21157.appellSumY02`, `Papers.arxiv_2510_21157.appellSumY10`,
  `Papers.arxiv_2510_21157.appellSumY11`, `Papers.arxiv_2510_21157.appellSumY12`.

## Source correspondence

Corresponds to Sections 1, 2, and 3 of `MockThetaWWatson.tex`
(`arXiv:2510.21157`):

* Section 1 (`sec:intro`): `mockThetaF`, `mockThetaPhi`, `mockThetaOmega`, `F0`, `F1`, `F2`,
  `FVec`, `g0`, `g1`, `g2`, `eichlerIntegral`, `G0`, `G1`, `G2`, `GVec`, `h0`, `h1`, `h2`,
  `HVec`.
* Section 2 (`sec:prelim`, `subsec:appell`): `eulerProd`, `jacobiThetaZwegers`, `zwegersErf`,
  `zwegersBeta`, `zwegersR`, `appellLerchMu`, `completedMu`, `unaryTheta`.
* Section 3 (`lem:eta3diss`, `lem:mudiss`): `etaQuotientDissectE0`, `etaQuotientDissectE1`,
  `etaQuotientDissectE2`, `appellSumY`, `appellSumY00`, `appellSumY01`, `appellSumY02`,
  `appellSumY10`, `appellSumY11`, `appellSumY12`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory
open scoped Real ModularForm

namespace Papers.arxiv_2510_21157

/-! ### 1. Euler Product and Ramanujan's Third-Order Mock Theta Functions -/

/-- Euler's infinite product $E(q) = (q; q)_\infty = \prod_{n=1}^{\infty} (1 - q^n)$. -/
noncomputable def eulerProd (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q

lemma eulerProd_def (q : ℂ) : eulerProd q = TauCeti.qPochhammerInf q q := by rfl

/-- Ramanujan's third-order mock theta function
$f(q) = \sum_{n=0}^{\infty} \frac{q^{n^2}}{(-q; q)_n^2}$. -/
noncomputable def mockThetaF (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / (TauCeti.qPochhammer (-q) q n) ^ 2

lemma mockThetaF_def (q : ℂ) :
    mockThetaF q = ∑' n : ℕ, q ^ (n ^ 2) / (TauCeti.qPochhammer (-q) q n) ^ 2 := by rfl

/-- Ramanujan's third-order mock theta function
$\phi(q) = \sum_{n=0}^{\infty} \frac{q^{n^2}}{(-q^2; q^2)_n}$. -/
noncomputable def mockThetaPhi (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n

lemma mockThetaPhi_def (q : ℂ) :
    mockThetaPhi q = ∑' n : ℕ, q ^ (n ^ 2) / TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n := by rfl

/-- Ramanujan's third-order mock theta function
$\omega(q) = \sum_{n=0}^{\infty} \frac{q^{2n(n+1)}}{(q; q^2)_{n+1}^2}$. -/
noncomputable def mockThetaOmega (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (2 * n * (n + 1)) / (TauCeti.qPochhammer q (q ^ 2) (n + 1)) ^ 2

lemma mockThetaOmega_def (q : ℂ) :
    mockThetaOmega q =
      ∑' n : ℕ, q ^ (2 * n * (n + 1)) / (TauCeti.qPochhammer q (q ^ 2) (n + 1)) ^ 2 := by rfl

/-- Roots of unity $\zeta_n = e^{2\pi i / n}$ for $n \in \mathbb{N}$. -/
noncomputable def rootOfUnity (n : ℕ) : ℂ :=
  Complex.exp (2 * π * I / (n : ℂ))

lemma rootOfUnity_def (n : ℕ) : rootOfUnity n = Complex.exp (2 * π * I / (n : ℂ)) := by rfl

/-! ### 2. Jacobi Theta, Zwegers' Error Function, Appell–Lerch Series, and Unary Theta Functions -/

/-- Zwegers' Jacobi theta series
$\vartheta(z; \tau) = \sum_{n \in \frac{1}{2} + \mathbb{Z}}
e^{\pi i n^2 \tau + 2\pi i n (z + 1/2)}$. -/
noncomputable def jacobiThetaZwegers (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
    2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2))

lemma jacobiThetaZwegers_def (z τ : ℂ) :
    jacobiThetaZwegers z τ = ∑' n : ℤ, Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by rfl

/-- Zwegers' rescaled complex error function
$E(z) = 2 \int_0^z e^{-\pi u^2}\,du = \sum_{n=0}^{\infty} \frac{(-\pi)^n z^{2n+1}}{n!(n + 1/2)}$. -/
noncomputable def zwegersErf (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-π : ℂ) ^ n * z ^ (2 * n + 1) / ((n.factorial : ℂ) * ((n : ℂ) + 1 / 2))

lemma zwegersErf_def (z : ℂ) :
    zwegersErf z =
      ∑' n : ℕ, (-π : ℂ) ^ n * z ^ (2 * n + 1) / ((n.factorial : ℂ) * ((n : ℂ) + 1 / 2)) := by rfl

/-- Incomplete gamma integral $\beta(x) = \int_x^{\infty} u^{-1/2} e^{-\pi u}\,du$ for $x \ge 0$. -/
noncomputable def zwegersBeta (x : ℝ) : ℝ :=
  ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u)

lemma zwegersBeta_def (x : ℝ) :
    zwegersBeta x = ∫ u in Set.Ioi x, u ^ (-(1 / 2 : ℝ)) * Real.exp (-π * u) := by rfl

/-- Zwegers' non-holomorphic correction series $R(u; \tau)$ for $u \in \mathbb{C}$ and
$\tau \in \mathbb{H}$. -/
noncomputable def zwegersR (u τ : ℂ) : ℂ :=
  let y : ℝ := τ.im
  let a : ℝ := u.im / y
  ∑' m : ℤ,
    (((if 0 ≤ m then (1 : ℂ) else -1) -
        zwegersErf (((m : ℝ) + 1 / 2 + a) * Real.sqrt (2 * y))) *
      (-1 : ℂ) ^ m *
      Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ -
        2 * π * I * ((m : ℂ) + 1 / 2) * u))

lemma zwegersR_def (u τ : ℂ) :
    zwegersR u τ =
      let y : ℝ := τ.im
      let a : ℝ := u.im / y
      ∑' m : ℤ,
        (((if 0 ≤ m then (1 : ℂ) else -1) -
            zwegersErf (((m : ℝ) + 1 / 2 + a) * Real.sqrt (2 * y))) *
          (-1 : ℂ) ^ m *
          Complex.exp (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ -
            2 * π * I * ((m : ℂ) + 1 / 2) * u)) := by rfl

/-- Appell–Lerch series
$\mu(u, v; \tau) = \frac{e^{\pi i u}}{\vartheta(v; \tau)} \sum_{n \in \mathbb{Z}}
\frac{(-1)^n e^{\pi i (n^2 + n)\tau + 2\pi i n v}}{1 - e^{2\pi i n \tau + 2\pi i u}}$. -/
noncomputable def appellLerchMu (u v τ : ℂ) : ℂ :=
  Complex.exp (π * I * u) / jacobiThetaZwegers v τ *
    ∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
      (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))

lemma appellLerchMu_def (u v τ : ℂ) :
    appellLerchMu u v τ =
      Complex.exp (π * I * u) / jacobiThetaZwegers v τ *
        ∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
          (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) := by rfl

/-- Zwegers' completed Appell–Lerch function
$\widetilde{\mu}(u, v; \tau) = \mu(u, v; \tau) + \frac{i}{2} R(u - v; \tau)$. -/
noncomputable def completedMu (u v τ : ℂ) : ℂ :=
  appellLerchMu u v τ + I / 2 * zwegersR (u - v) τ

lemma completedMu_def (u v τ : ℂ) :
    completedMu u v τ = appellLerchMu u v τ + I / 2 * zwegersR (u - v) τ := by rfl

/-- Weight-$3/2$ unary theta function
$g_{a, b}(\tau) = \sum_{n \in a + \mathbb{Z}} n e^{\pi i n^2 \tau + 2\pi i n b}$. -/
noncomputable def unaryTheta (a b τ : ℂ) : ℂ :=
  ∑' n : ℤ, ((n : ℂ) + a) *
    Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b)

lemma unaryTheta_def (a b τ : ℂ) :
    unaryTheta a b τ =
      ∑' n : ℤ, ((n : ℂ) + a) *
        Complex.exp (π * I * ((n : ℂ) + a) ^ 2 * τ + 2 * π * I * ((n : ℂ) + a) * b) := by rfl

/-- Unary theta function $g_0(z) = \sum_{n \in \mathbb{Z}} (-1)^n (n + 1/3)
e^{3\pi i (n + 1/3)^2 z}$. -/
noncomputable def g0 (z : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) *
    Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z)

lemma g0_def (z : ℂ) :
    g0 z = ∑' n : ℤ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 3) *
      Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z) := by rfl

/-- Unary theta function $g_1(z) = -\sum_{n \in \mathbb{Z}} (n + 1/6)
e^{3\pi i (n + 1/6)^2 z}$. -/
noncomputable def g1 (z : ℂ) : ℂ :=
  -∑' n : ℤ, ((n : ℂ) + 1 / 6) *
    Complex.exp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z)

lemma g1_def (z : ℂ) :
    g1 z = -∑' n : ℤ, ((n : ℂ) + 1 / 6) *
      Complex.exp (3 * π * I * ((n : ℂ) + 1 / 6) ^ 2 * z) := by rfl

/-- Unary theta function $g_2(z) = \sum_{n \in \mathbb{Z}} (n + 1/3)
e^{3\pi i (n + 1/3)^2 z}$. -/
noncomputable def g2 (z : ℂ) : ℂ :=
  ∑' n : ℤ, ((n : ℂ) + 1 / 3) *
    Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z)

lemma g2_def (z : ℂ) :
    g2 z = ∑' n : ℤ, ((n : ℂ) + 1 / 3) *
      Complex.exp (3 * π * I * ((n : ℂ) + 1 / 3) ^ 2 * z) := by rfl

/-- Non-holomorphic Eichler period integral
$\int_{-\overline{\tau}}^{i\infty} \frac{g(z)}{\sqrt{-i(z+\tau)}}\,dz =
i \int_{2\mathrm{Im}(\tau)}^{\infty} \frac{g(-\tau + i v)}{\sqrt{v}}\,dv$. -/
noncomputable def eichlerIntegral (g : ℂ → ℂ) (τ : ℂ) : ℂ :=
  I * ∫ v in Set.Ioi (2 * τ.im), g (-τ + I * (v : ℂ)) / (Real.sqrt v : ℂ)

lemma eichlerIntegral_def (g : ℂ → ℂ) (τ : ℂ) :
    eichlerIntegral g τ =
      I * ∫ v in Set.Ioi (2 * τ.im), g (-τ + I * (v : ℂ)) / (Real.sqrt v : ℂ) := by rfl

/-! ### 3. Zwegers' Vector-Valued Mock Modular Form $H(\tau) = F(\tau) - G(\tau)$ -/

/-- First component $f_0(\tau) = q^{-1/24} f(q)$ of the mock theta vector $F(\tau)$. -/
noncomputable def F0 (τ : ℂ) : ℂ :=
  Complex.exp (-2 * π * I * τ / 24) * mockThetaF (Complex.exp (2 * π * I * τ))

lemma F0_def (τ : ℂ) :
    F0 τ = Complex.exp (-2 * π * I * τ / 24) * mockThetaF (Complex.exp (2 * π * I * τ)) := by rfl

/-- Second component $f_1(\tau) = 2 q^{1/3} \omega(q^{1/2})$ of the mock theta vector $F(\tau)$. -/
noncomputable def F1 (τ : ℂ) : ℂ :=
  2 * Complex.exp (2 * π * I * τ / 3) * mockThetaOmega (Complex.exp (π * I * τ))

lemma F1_def (τ : ℂ) :
    F1 τ = 2 * Complex.exp (2 * π * I * τ / 3) * mockThetaOmega (Complex.exp (π * I * τ)) := by rfl

/-- Third component $f_2(\tau) = 2 q^{1/3} \omega(-q^{1/2})$ of the mock theta vector $F(\tau)$. -/
noncomputable def F2 (τ : ℂ) : ℂ :=
  2 * Complex.exp (2 * π * I * τ / 3) * mockThetaOmega (-Complex.exp (π * I * τ))

lemma F2_def (τ : ℂ) :
    F2 τ = 2 * Complex.exp (2 * π * I * τ / 3) * mockThetaOmega (-Complex.exp (π * I * τ)) := by rfl

/-- Vector $F(\tau) = (f_0(\tau), f_1(\tau), f_2(\tau))^T$ of third-order mock theta functions. -/
noncomputable def FVec (τ : ℂ) : Fin 3 → ℂ := ![F0 τ, F1 τ, F2 τ]

lemma FVec_def (τ : ℂ) : FVec τ = ![F0 τ, F1 τ, F2 τ] := by rfl

/-- First component $G_0(\tau) = 2 i \sqrt{3} \int_{-\overline{\tau}}^{i\infty}
\frac{g_1(z)}{\sqrt{-i(z+\tau)}}\,dz$ of Zwegers' period integral vector $G(\tau)$. -/
noncomputable def G0 (τ : ℂ) : ℂ :=
  2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g1 τ

lemma G0_def (τ : ℂ) : G0 τ = 2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g1 τ := by rfl

/-- Second component $G_1(\tau) = 2 i \sqrt{3} \int_{-\overline{\tau}}^{i\infty}
\frac{g_0(z)}{\sqrt{-i(z+\tau)}}\,dz$ of Zwegers' period integral vector $G(\tau)$. -/
noncomputable def G1 (τ : ℂ) : ℂ :=
  2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g0 τ

lemma G1_def (τ : ℂ) : G1 τ = 2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g0 τ := by rfl

/-- Third component $G_2(\tau) = -2 i \sqrt{3} \int_{-\overline{\tau}}^{i\infty}
\frac{g_2(z)}{\sqrt{-i(z+\tau)}}\,dz$ of Zwegers' period integral vector $G(\tau)$. -/
noncomputable def G2 (τ : ℂ) : ℂ :=
  -2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g2 τ

lemma G2_def (τ : ℂ) : G2 τ = -2 * I * (Real.sqrt 3 : ℂ) * eichlerIntegral g2 τ := by rfl

/-- Zwegers' period integral vector $G(\tau) = (G_0(\tau), G_1(\tau), G_2(\tau))^T$. -/
noncomputable def GVec (τ : ℂ) : Fin 3 → ℂ := ![G0 τ, G1 τ, G2 τ]

lemma GVec_def (τ : ℂ) : GVec τ = ![G0 τ, G1 τ, G2 τ] := by rfl

/-- First component $h_0(\tau) = f_0(\tau) - G_0(\tau)$ of Zwegers' completed vector $H(\tau)$. -/
noncomputable def h0 (τ : ℂ) : ℂ := F0 τ - G0 τ

lemma h0_def (τ : ℂ) : h0 τ = F0 τ - G0 τ := by rfl

/-- Second component $h_1(\tau) = f_1(\tau) - G_1(\tau)$ of Zwegers' completed vector $H(\tau)$. -/
noncomputable def h1 (τ : ℂ) : ℂ := F1 τ - G1 τ

lemma h1_def (τ : ℂ) : h1 τ = F1 τ - G1 τ := by rfl

/-- Third component $h_2(\tau) = f_2(\tau) - G_2(\tau)$ of Zwegers' completed vector $H(\tau)$. -/
noncomputable def h2 (τ : ℂ) : ℂ := F2 τ - G2 τ

lemma h2_def (τ : ℂ) : h2 τ = F2 τ - G2 τ := by rfl

/-- Zwegers' completed vector-valued mock modular form
$H(\tau) = F(\tau) - G(\tau) = (h_0(\tau), h_1(\tau), h_2(\tau))^T$. -/
noncomputable def HVec (τ : ℂ) : Fin 3 → ℂ := ![h0 τ, h1 τ, h2 τ]

lemma HVec_def (τ : ℂ) : HVec τ = ![h0 τ, h1 τ, h2 τ] := by rfl

@[simp] lemma FVec_zero (τ : ℂ) : FVec τ 0 = F0 τ := by rfl
@[simp] lemma FVec_one (τ : ℂ) : FVec τ 1 = F1 τ := by rfl
@[simp] lemma FVec_two (τ : ℂ) : FVec τ 2 = F2 τ := by rfl

@[simp] lemma GVec_zero (τ : ℂ) : GVec τ 0 = G0 τ := by rfl
@[simp] lemma GVec_one (τ : ℂ) : GVec τ 1 = G1 τ := by rfl
@[simp] lemma GVec_two (τ : ℂ) : GVec τ 2 = G2 τ := by rfl

@[simp] lemma HVec_zero (τ : ℂ) : HVec τ 0 = h0 τ := by rfl
@[simp] lemma HVec_one (τ : ℂ) : HVec τ 1 = h1 τ := by rfl
@[simp] lemma HVec_two (τ : ℂ) : HVec τ 2 = h2 τ := by rfl

lemma HVec_eq_FVec_sub_GVec (τ : ℂ) : HVec τ = FVec τ - GVec τ := by
  ext i
  fin_cases i <;> rfl

/-! ### 4. $3$-Dissection Components for Eta-Quotients and Appell–Lerch Sums -/

/-- The $0$-th $3$-dissection eta-quotient
$e_0(q) = \frac{E(q^6)^{10} E(q^4)^2 E(q)^2}{E(q^{12})^4 E(q^3)^4 E(q^2)^5}$. -/
noncomputable def etaQuotientDissectE0 (q : ℂ) : ℂ :=
  eulerProd (q ^ 6) ^ 10 * eulerProd (q ^ 4) ^ 2 * eulerProd q ^ 2 /
    (eulerProd (q ^ 12) ^ 4 * eulerProd (q ^ 3) ^ 4 * eulerProd (q ^ 2) ^ 5)

lemma etaQuotientDissectE0_def (q : ℂ) :
    etaQuotientDissectE0 q =
      eulerProd (q ^ 6) ^ 10 * eulerProd (q ^ 4) ^ 2 * eulerProd q ^ 2 /
        (eulerProd (q ^ 12) ^ 4 * eulerProd (q ^ 3) ^ 4 * eulerProd (q ^ 2) ^ 5) := by rfl

/-- The $1$-st $3$-dissection eta-quotient
$e_1(q) = \frac{E(q^6)^4 E(q^4) E(q)}{E(q^{12}) E(q^3) E(q^2)^3}$. -/
noncomputable def etaQuotientDissectE1 (q : ℂ) : ℂ :=
  eulerProd (q ^ 6) ^ 4 * eulerProd (q ^ 4) * eulerProd q /
    (eulerProd (q ^ 12) * eulerProd (q ^ 3) * eulerProd (q ^ 2) ^ 3)

lemma etaQuotientDissectE1_def (q : ℂ) :
    etaQuotientDissectE1 q =
      eulerProd (q ^ 6) ^ 4 * eulerProd (q ^ 4) * eulerProd q /
        (eulerProd (q ^ 12) * eulerProd (q ^ 3) * eulerProd (q ^ 2) ^ 3) := by rfl

/-- The $2$-nd $3$-dissection eta-quotient
$e_2(q) = \frac{E(q^{12})^2 E(q^3)^2}{E(q^6)^2 E(q^2)}$. -/
noncomputable def etaQuotientDissectE2 (q : ℂ) : ℂ :=
  eulerProd (q ^ 12) ^ 2 * eulerProd (q ^ 3) ^ 2 /
    (eulerProd (q ^ 6) ^ 2 * eulerProd (q ^ 2))

lemma etaQuotientDissectE2_def (q : ℂ) :
    etaQuotientDissectE2 q =
      eulerProd (q ^ 12) ^ 2 * eulerProd (q ^ 3) ^ 2 /
        (eulerProd (q ^ 6) ^ 2 * eulerProd (q ^ 2)) := by rfl

/-- The $n$-th summand $\frac{(-1)^n q^{n^2 + n}}{1 + q^{2n + 1}}$ of the Appell–Lerch series. -/
noncomputable def appellSumTerm (q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) / (1 + q ^ (2 * n + 1))

lemma appellSumTerm_def (q : ℂ) (n : ℤ) :
    appellSumTerm q n = (-1 : ℂ) ^ n * q ^ (n ^ 2 + n) / (1 + q ^ (2 * n + 1)) := by rfl

/-- The residue-class subseries
$Y_j(q) = \sum_{n \equiv j \pmod{3}} \frac{(-1)^n q^{n^2 + n}}{1 + q^{2n + 1}}$. -/
noncomputable def appellSumY (j : ℤ) (q : ℂ) : ℂ :=
  ∑' m : ℤ, appellSumTerm q (3 * m + j)

lemma appellSumY_def (j : ℤ) (q : ℂ) :
    appellSumY j q = ∑' m : ℤ, appellSumTerm q (3 * m + j) := by rfl

/-- The $(0, 0)$ $3$-dissection component $Y_{00}(q) = \sum_{n \in \mathbb{Z}}
\frac{(-1)^n q^{3n^2 + n}}{1 + q^{6n + 1}}$ of $Y_0(q)$. -/
noncomputable def appellSumY00 (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + n) / (1 + q ^ (6 * n + 1))

lemma appellSumY00_def (q : ℂ) :
    appellSumY00 q = ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + n) / (1 + q ^ (6 * n + 1)) := by rfl

/-- The $(0, 1)$ $3$-dissection component $Y_{01}(q) = -\sum_{n \in \mathbb{Z}}
\frac{(-1)^n q^{3n^2 + 3n}}{1 + q^{6n + 1}}$ of $Y_0(q)$. -/
noncomputable def appellSumY01 (q : ℂ) : ℂ :=
  -∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 1))

lemma appellSumY01_def (q : ℂ) :
    appellSumY01 q =
      -∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 1)) := by rfl

/-- The $(0, 2)$ $3$-dissection component $Y_{02}(q) = \sum_{n \in \mathbb{Z}}
\frac{(-1)^n q^{3n^2 + 5n}}{1 + q^{6n + 1}}$ of $Y_0(q)$. -/
noncomputable def appellSumY02 (q : ℂ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 5 * n) / (1 + q ^ (6 * n + 1))

lemma appellSumY02_def (q : ℂ) :
    appellSumY02 q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 5 * n) / (1 + q ^ (6 * n + 1)) := by rfl

/-- The $(1, 0)$ $3$-dissection component $Y_{10}(q) = 0$ of $Y_1(q)$. -/
def appellSumY10 (_q : ℂ) : ℂ := 0

lemma appellSumY10_def (q : ℂ) : appellSumY10 q = 0 := by rfl

/-- The $(1, 1)$ $3$-dissection component $Y_{11}(q) = 0$ of $Y_1(q)$. -/
def appellSumY11 (_q : ℂ) : ℂ := 0

lemma appellSumY11_def (q : ℂ) : appellSumY11 q = 0 := by rfl

/-- The $(1, 2)$ $3$-dissection component $Y_{12}(q) = -\sum_{n \in \mathbb{Z}}
\frac{(-1)^n q^{3n^2 + 3n}}{1 + q^{2n + 1}}$ of $Y_1(q)$. -/
noncomputable def appellSumY12 (q : ℂ) : ℂ :=
  -∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (2 * n + 1))

lemma appellSumY12_def (q : ℂ) :
    appellSumY12 q =
      -∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (2 * n + 1)) := by rfl

end Papers.arxiv_2510_21157
