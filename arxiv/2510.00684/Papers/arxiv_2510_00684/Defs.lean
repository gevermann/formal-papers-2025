module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Biswas, Rajib Mandal, "A unified
   framework for Bohr-type inequalities using multiple Schwarz functions", arXiv:2510.00684,
   https://arxiv.org/abs/2510.00684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.Bohr.Area
public import PaperLib.Analysis.Complex.Bohr.RefinedCoeff
public import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
public import PaperLib.Analysis.Complex.BohrPhenomenon.BohrRadius
public import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
public import PaperLib.Analysis.HarmonicMapping.Lewy
public import PaperLib.Analysis.HarmonicMapping.Quasiconformal

/-!
# Definitions, Preliminaries, and Key Lemmas for `arXiv:2510.00684`

This module formalizes Section 1 (*Introduction and preliminaries*, `Biswas.tex:84-134`) and
Section 2 (*Key lemmas*, `Biswas.tex:135-151`) of Raju Biswas and Rajib Mandal,
*A unified framework for Bohr-type inequalities using multiple Schwarz functions*
(`arXiv:2510.00684v1`).

## Main declarations

* `Papers.arxiv_2510_00684.IsHigherOrderSchwarz`: the higher-order Schwarz function class
  $\mathcal{B}_m = \{f \in \mathcal{B} : f(0) = f'(0) = \dots = f^{(m-1)}(0) = 0 \text{ and }
  f^{(m)}(0) \ne 0\}$ (`Biswas.tex:96`).
* `Papers.arxiv_2510_00684.SchwarzClassOrder`: the set $\mathcal{B}_m$ of order-$m$ Schwarz
  functions on the open unit disk $\mathbb{D}$ (`Biswas.tex:96`).
* `Papers.arxiv_2510_00684.schwarzMajorantSum`,
  `Papers.arxiv_2510_00684.schwarzTailMajorantSum`,
  `Papers.arxiv_2510_00684.schwarzQuadraticTailSum`,
  `Papers.arxiv_2510_00684.schwarzAreaSeriesSum`: the multi-Schwarz Bohr majorant series
  appearing in Theorems 3.1–3.4 (`Biswas.tex:155, 256, 345, 413-414`).
* `Papers.arxiv_2510_00684.classical_bohr_inequality` and
  `Papers.arxiv_2510_00684.classical_bohr_radius_sharp`: the classical Bohr inequality (1.1)
  (`\label{e2}`, `Biswas.tex:86-89`).
* `Papers.arxiv_2510_00684.theoremA_kayumov_ponnusamy`,
  `Papers.arxiv_2510_00684.theoremA_radius_sharp`,
  `Papers.arxiv_2510_00684.theoremA_coeff_sharp`: Theorem A (`Biswas.tex:101-104`).
* `Papers.arxiv_2510_00684.lemma2_1_schwarz_pick`,
  `Papers.arxiv_2510_00684.lemma2_2_iteratedDeriv_bound`,
  `Papers.arxiv_2510_00684.lemma2_2_taylorCoeff_bound`,
  `Papers.arxiv_2510_00684.lemma2_3_l2_coeff_domination`,
  `Papers.arxiv_2510_00684.lemma2_4_deriv_bohr_domination`,
  `Papers.arxiv_2510_00684.lemma2_5_refined_bohr_tail`: Lemmas 2.1–2.5 (`Biswas.tex:137-151`).
-/

public section

namespace Papers.arxiv_2510_00684

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

/-! ### 1. Higher-order Schwarz class $\mathcal{B}_m$ and multi-Schwarz majorant series -/

/-- A function `ω : ℂ → ℂ` belongs to the higher-order Schwarz class $\mathcal{B}_m$
(`Biswas.tex:96`) if `ω ∈ 𝓑` (i.e. `ω` is holomorphic on $\mathbb{D}$ with `‖ω(z)‖ ≤ 1` on
$\mathbb{D}$), $\omega(0) = \omega'(0) = \dots = \omega^{(m-1)}(0) = 0$, and
$\omega^{(m)}(0) \ne 0$. -/
def IsHigherOrderSchwarz (m : ℕ) (ω : ℂ → ℂ) : Prop :=
  IsDiskSchur ω ∧ (∀ j < m, iteratedDeriv j ω 0 = 0) ∧ iteratedDeriv m ω 0 ≠ 0

/-- Untagged unfolding lemma for `IsHigherOrderSchwarz`. -/
theorem isHigherOrderSchwarz_def (m : ℕ) (ω : ℂ → ℂ) :
    IsHigherOrderSchwarz m ω =
      (IsDiskSchur ω ∧ (∀ j < m, iteratedDeriv j ω 0 = 0) ∧ iteratedDeriv m ω 0 ≠ 0) := by rfl

/-- Definitional characterization of `IsHigherOrderSchwarz`. -/
@[simp]
theorem isHigherOrderSchwarz_iff {m : ℕ} {ω : ℂ → ℂ} :
    IsHigherOrderSchwarz m ω ↔
      IsDiskSchur ω ∧ (∀ j < m, iteratedDeriv j ω 0 = 0) ∧ iteratedDeriv m ω 0 ≠ 0 := Iff.rfl

/-- The set $\mathcal{B}_m$ of order-$m$ Schwarz functions on $\mathbb{D}$ (`Biswas.tex:96`). -/
def SchwarzClassOrder (m : ℕ) : Set (ℂ → ℂ) :=
  {ω : ℂ → ℂ | IsHigherOrderSchwarz m ω}

/-- Untagged unfolding lemma for `SchwarzClassOrder`. -/
theorem schwarzClassOrder_def (m : ℕ) :
    SchwarzClassOrder m = {ω : ℂ → ℂ | IsHigherOrderSchwarz m ω} := by rfl

/-- Membership in `SchwarzClassOrder m` is `IsHigherOrderSchwarz m`. -/
@[simp]
theorem mem_schwarzClassOrder_iff {m : ℕ} {ω : ℂ → ℂ} :
    ω ∈ SchwarzClassOrder m ↔ IsHigherOrderSchwarz m ω := Iff.rfl

/-- Projection to `Complex.IsDiskSchur` ($\omega \in \mathcal{B}$). -/
theorem IsHigherOrderSchwarz.isDiskSchur {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) : IsDiskSchur ω := hω.1

/-- Holomorphicity on $\mathbb{D}$ for $\omega \in \mathcal{B}_m$. -/
theorem IsHigherOrderSchwarz.differentiableOn {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) : DifferentiableOn ℂ ω (ball (0 : ℂ) 1) :=
  hω.1.differentiableOn

/-- Pointwise bound `‖ω z‖ ≤ 1` on $\mathbb{D}$ for $\omega \in \mathcal{B}_m$. -/
theorem IsHigherOrderSchwarz.norm_le_one {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖ω z‖ ≤ 1 :=
  hω.1.norm_le_one hz

/-- Vanishing of derivatives at the origin of order `< m` for $\omega \in \mathcal{B}_m$. -/
theorem IsHigherOrderSchwarz.iteratedDeriv_zero_eq_zero {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) {j : ℕ} (hj : j < m) : iteratedDeriv j ω 0 = 0 :=
  hω.2.1 j hj

/-- Non-vanishing of the $m$-th derivative at the origin for $\omega \in \mathcal{B}_m$. -/
theorem IsHigherOrderSchwarz.iteratedDeriv_zero_ne_zero {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) : iteratedDeriv m ω 0 ≠ 0 :=
  hω.2.2

/-- Every $\omega \in \mathcal{B}_m$ with $m \ge 1$ vanishes at the origin. -/
theorem IsHigherOrderSchwarz.apply_zero {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) (hm : 1 ≤ m) : ω 0 = 0 := by
  simpa using hω.iteratedDeriv_zero_eq_zero (j := 0) (by omega)

/-- Higher-order Schwarz lemma for $\omega \in \mathcal{B}_m$: `‖ω z‖ ≤ ‖z‖ ^ m` for all
`z ∈ ball (0 : ℂ) 1` (`Biswas.tex:169, 268`). -/
theorem IsHigherOrderSchwarz.norm_le_pow {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖ω z‖ ≤ ‖z‖ ^ m :=
  hω.1.norm_le_pow_of_iteratedDeriv_zero_eq_zero hω.2.1 hz

/-- Every $\omega \in \mathcal{B}_m$ with $m \ge 1$ maps $\mathbb{D}$ into $\mathbb{D}$. -/
theorem IsHigherOrderSchwarz.mapsTo_ball {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) (hm : 1 ≤ m) :
    MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  hω.1.mapsTo_ball_of_iteratedDeriv_zero_eq_zero hm hω.2.1

/-- Strict bound `‖ω z‖ < 1` on $\mathbb{D}$ for $\omega \in \mathcal{B}_m$ with $m \ge 1$. -/
theorem IsHigherOrderSchwarz.norm_lt_one {m : ℕ} {ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz m ω) (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖ω z‖ < 1 := by
  simpa [mem_ball_zero_iff] using hω.mapsTo_ball hm hz

/-- The monomial `z ↦ z ^ m` belongs to $\mathcal{B}_m$ for every `m : ℕ`
(used as the extremal Schwarz function in Theorems 3.1–3.4, `Biswas.tex:192, 302, 371, 454`). -/
theorem isHigherOrderSchwarz_pow (m : ℕ) :
    IsHigherOrderSchwarz m (fun z : ℂ ↦ z ^ m) := by
  refine ⟨isDiskSchur_monomial m, fun j hj ↦ ?_, ?_⟩
  · rw [iteratedDeriv_pow, zero_pow (Nat.sub_ne_zero_of_lt hj), mul_zero]
  · rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

/-- Negative non-vacuity check: the identically zero function is not in $\mathcal{B}_m$. -/
theorem not_isHigherOrderSchwarz_zero (m : ℕ) :
    ¬ IsHigherOrderSchwarz m (0 : ℂ → ℂ) := by
  intro h
  exact h.iteratedDeriv_zero_ne_zero (by simp)

/-- Full multi-Schwarz Bohr majorant series $\sum_{n=0}^\infty |a_n| |\omega(z)|^n$ for a
function `h : ℂ → ℂ` and a Schwarz function `ω : ℂ → ℂ` at `z : ℂ`. -/
noncomputable def schwarzMajorantSum (h ω : ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeffZero h n‖ * ‖ω z‖ ^ n

/-- Untagged unfolding lemma for `schwarzMajorantSum`. -/
theorem schwarzMajorantSum_def (h ω : ℂ → ℂ) (z : ℂ) :
    schwarzMajorantSum h ω z = ∑' n : ℕ, ‖taylorCoeffZero h n‖ * ‖ω z‖ ^ n := by rfl

/-- `schwarzMajorantSum h ω z` agrees with `Complex.bohrMajorantSum h ‖ω z‖`. -/
theorem schwarzMajorantSum_eq_bohrMajorantSum (h ω : ℂ → ℂ) (z : ℂ) :
    schwarzMajorantSum h ω z = bohrMajorantSum h ‖ω z‖ := by
  rw [schwarzMajorantSum_def, bohrMajorantSum_def]

/-- Non-negativity of `schwarzMajorantSum`. -/
theorem schwarzMajorantSum_nonneg (h ω : ℂ → ℂ) (z : ℂ) :
    0 ≤ schwarzMajorantSum h ω z :=
  tsum_nonneg fun _ ↦ by positivity

/-- Tail multi-Schwarz Bohr majorant series $\sum_{n=N}^\infty |b_n| |\omega(z)|^n$ starting at
index `N : ℕ`. -/
noncomputable def schwarzTailMajorantSum (g ω : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeffZero g (n + N)‖ * ‖ω z‖ ^ (n + N)

/-- Untagged unfolding lemma for `schwarzTailMajorantSum`. -/
theorem schwarzTailMajorantSum_def (g ω : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    schwarzTailMajorantSum g ω N z =
      ∑' n : ℕ, ‖taylorCoeffZero g (n + N)‖ * ‖ω z‖ ^ (n + N) := by rfl

/-- Non-negativity of `schwarzTailMajorantSum`. -/
theorem schwarzTailMajorantSum_nonneg (g ω : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    0 ≤ schwarzTailMajorantSum g ω N z :=
  tsum_nonneg fun _ ↦ by positivity

/-- Quadratic tail series $\sum_{n=1}^\infty |a_n|^2 |\omega(z)|^{2n}$ appearing in Theorem 3.4
(`Biswas.tex:413`). -/
noncomputable def schwarzQuadraticTailSum (h ω : ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖ω z‖ ^ (2 * (n + 1))

/-- Untagged unfolding lemma for `schwarzQuadraticTailSum`. -/
theorem schwarzQuadraticTailSum_def (h ω : ℂ → ℂ) (z : ℂ) :
    schwarzQuadraticTailSum h ω z =
      ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖ω z‖ ^ (2 * (n + 1)) := by rfl

/-- Non-negativity of `schwarzQuadraticTailSum`. -/
theorem schwarzQuadraticTailSum_nonneg (h ω : ℂ → ℂ) (z : ℂ) :
    0 ≤ schwarzQuadraticTailSum h ω z :=
  tsum_nonneg fun _ ↦ by positivity

/-- Weighted area-type series $\sum_{n=1}^\infty n |a_n|^2 |\omega(z)|^{2n}$ appearing in
Theorem 3.4 (`Biswas.tex:414`). -/
noncomputable def schwarzAreaSeriesSum (h ω : ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖ω z‖ ^ (2 * (n + 1))

/-- Untagged unfolding lemma for `schwarzAreaSeriesSum`. -/
theorem schwarzAreaSeriesSum_def (h ω : ℂ → ℂ) (z : ℂ) :
    schwarzAreaSeriesSum h ω z =
      ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * ‖ω z‖ ^ (2 * (n + 1)) := by rfl

/-- Non-negativity of `schwarzAreaSeriesSum`. -/
theorem schwarzAreaSeriesSum_nonneg (h ω : ℂ → ℂ) (z : ℂ) :
    0 ≤ schwarzAreaSeriesSum h ω z :=
  tsum_nonneg fun _ ↦ by positivity

/-- For holomorphic `h` on $\mathbb{D}$ and `‖ω z‖ < 1`, `schwarzAreaSeriesSum h ω z` equals the
normalized planar subdisk area integral `subdiskAreaIntegral h ‖ω z‖ / π` (`Biswas.tex:99`). -/
theorem schwarzAreaSeriesSum_eq_subdiskAreaIntegral_div_pi {h ω : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hωz : ‖ω z‖ < 1) :
    schwarzAreaSeriesSum h ω z = subdiskAreaIntegral h ‖ω z‖ / Real.pi :=
  (subdiskAreaIntegral_div_pi_eq_tsum hh (norm_nonneg (ω z)) hωz).symm

/-- Decomposition of `schwarzMajorantSum h ω z` into the constant term `‖h 0‖` and the tail
`schwarzTailMajorantSum h ω 1 z` whenever `h` is holomorphic on $\mathbb{D}$ and `‖ω z‖ < 1`. -/
theorem schwarzMajorantSum_eq_norm_zero_add_tail {h ω : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) (hωz : ‖ω z‖ < 1) :
    schwarzMajorantSum h ω z = ‖h 0‖ + schwarzTailMajorantSum h ω 1 z := by
  have hsumm := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hh (norm_nonneg (ω z)) hωz
  rw [schwarzMajorantSum_def, hsumm.tsum_eq_zero_add, taylorCoeffZero_zero, pow_zero, mul_one,
    schwarzTailMajorantSum_def]

/-- Monotonicity of the tail majorant series $\sum_{n=N}^\infty |c_n| \rho^n$ in the radius
$\rho \in [0, 1)$. -/
theorem tsum_norm_taylorCoeffZero_add_mul_pow_mono {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (N : ℕ) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero g (n + N)‖ * ρ₁ ^ (n + N)) ≤
      ∑' n : ℕ, ‖taylorCoeffZero g (n + N)‖ * ρ₂ ^ (n + N) := by
  have hs₁ := (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hg hρ₁
    (h₁₂.trans_lt hρ₂)).comp_injective (add_left_injective N)
  have hs₂ := (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hg (hρ₁.trans h₁₂)
    hρ₂).comp_injective (add_left_injective N)
  exact hs₁.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ₁ h₁₂ (n + N)) (norm_nonneg _)) hs₂

/-- For $\omega_p \in \mathcal{B}_p$ ($p \ge 1$) and $z \in \mathbb{D}$,
`schwarzTailMajorantSum g ω_p N z` is bounded by the radial series at `‖z‖ ^ p`. -/
theorem IsHigherOrderSchwarz.schwarzTailMajorantSum_le_pow {p : ℕ} {g ω : ℂ → ℂ}
    (hω : IsHigherOrderSchwarz p ω) (hp : 1 ≤ p)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (N : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    schwarzTailMajorantSum g ω N z ≤
      ∑' n : ℕ, ‖taylorCoeffZero g (n + N)‖ * (‖z‖ ^ p) ^ (n + N) := by
  have hzp1 : ‖z‖ ^ p < 1 := pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz)
    (Nat.one_le_iff_ne_zero.mp hp)
  exact tsum_norm_taylorCoeffZero_add_mul_pow_mono hg N (norm_nonneg (ω z))
    (hω.norm_le_pow hz) hzp1

/-! ### 2. Section 1: Classical Bohr Inequality, Theorem A, and Harmonic Mappings -/

/-- **Classical Bohr inequality** (eq. (1.1), `Biswas.tex:86-89`): for any bounded
analytic function $f \in H_\infty(\mathbb{D})$ and $0 \le r \le 1/3$,
$\sum_{n=0}^\infty |a_n| r^n \le \Vert f \Vert_\infty$. -/
theorem classical_bohr_inequality {f : ℂ → ℂ}
    (hf : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n) ≤
      BoundedHolomorphicAlg.supNorm (ball (0 : ℂ) 1) f :=
  hf.bohr_inequality_one_third hr0 hr

/-- **Sharpness of the classical Bohr radius $1/3$** (`Biswas.tex:88`): for every
$r \in (1/3, 1)$, there exists a bounded analytic function $f \in \mathcal{B}$ mapping
$\mathbb{D}$ into $\mathbb{D}$ (so $\Vert f \Vert_\infty \le 1$) such that
$\sum_{n=0}^\infty |a_n| r^n > 1$. -/
theorem classical_bohr_radius_sharp {r : ℝ} (hr : r ∈ Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1) ∧
      1 < ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n := by
  simpa [bohrMajorantSum_def] using exists_isDiskSchur_one_lt_bohrMajorantSum hr

/-- **Planar area integral series expansion** (`Biswas.tex:98-99`): for an analytic function $h$
in $\mathbb{D}$ and $r \in [0, 1)$,
$S_r(h)/\pi = \frac{1}{\pi} \int_{\mathbb{D}_r} |h'(z)|^2 dA(z) =
\sum_{n=1}^\infty n |a_n|^2 r^{2n}$. -/
theorem subdiskArea_div_pi_eq_series {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    subdiskAreaIntegral h r / Real.pi =
      ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) :=
  subdiskAreaIntegral_div_pi_eq_tsum hh hr0 hr1

/-- **Univalent image area** (`Biswas.tex:99`): when $h$ is analytic and univalent on
$\mathbb{D}$, $S_r(h)$ equals the area of the image $h(\mathbb{D}_r)$ for $r \in (0, 1)$. -/
theorem subdiskArea_eq_image_area_of_injOn {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hinj : InjOn h (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    subdiskAreaIntegral h r = (MeasureTheory.volume (h '' ball (0 : ℂ) r)).toReal := by
  rw [subdiskAreaIntegral_def, ← diskDirichletArea_def]
  exact diskDirichletArea_eq_volume_image hh hr (hinj.mono (ball_subset_ball hr.2.le))

private lemma taylorCoeffAtZero_eq_taylorCoeffZero (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffAtZero f n = taylorCoeffZero f n := by
  rw [taylorCoeffAtZero_def, taylorCoeffZero_def, div_eq_inv_mul]

private lemma bohrMajorant_eq_bohrMajorantSum (f : ℂ → ℂ) (r : ℝ) :
    bohrMajorant f r = bohrMajorantSum f r := by
  simp_rw [bohrMajorant_def, bohrMajorantSum_def, taylorCoeffAtZero_eq_taylorCoeffZero]

private lemma isDiskSchur_iff_isBoundedByOneOnDisc {f : ℂ → ℂ} :
    IsDiskSchur f ↔ IsBoundedByOneOnDisc f := by
  rw [isDiskSchur_iff, isBoundedByOneOnDisc_iff]
  refine and_congr_right' ⟨fun h z hz ↦ mem_closedBall_zero_iff.mpr (h z hz),
    fun h z hz ↦ mem_closedBall_zero_iff.mp (h hz)⟩

/-- **Theorem A (Kayumov–Ponnusamy, 2018)** (`\begin{theoA}`, `Biswas.tex:101-104`): for any
analytic function $f$ in $\mathbb{D}$ with $|f(z)| \le 1$ in $\mathbb{D}$ (`IsDiskSchur f`) and
$0 \le r \le 1/3$,
$\sum_{n=0}^\infty |a_n| r^n + \frac{16}{9} \left(\frac{S_r(f)}{\pi}\right) \le 1$. -/
theorem theoremA_kayumov_ponnusamy {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n) +
      (16 / 9 : ℝ) * (subdiskAreaIntegral f r / Real.pi) ≤ 1 := by
  have hfb : IsBoundedByOneOnDisc f := isDiskSchur_iff_isBoundedByOneOnDisc.mp hf
  have h := hfb.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one hr0 hr
  rw [bohrMajorant_eq_bohrMajorantSum, bohrMajorantSum_def, discSubdiskArea_def,
    ← subdiskAreaIntegral_def] at h
  linarith [show (16 / 9 : ℝ) * (subdiskAreaIntegral f r / Real.pi) =
    16 / (9 * Real.pi) * subdiskAreaIntegral f r by ring]

/-- **Sharpness of the radius $1/3$ in Theorem A** (`Biswas.tex:104`): for every
$r \in (1/3, 1)$, there exists an analytic function $f \in \mathcal{B}$ mapping $\mathbb{D}$ into
$\mathbb{D}$ such that
$\sum_{n=0}^\infty |a_n| r^n + \frac{16}{9} \left(\frac{S_r(f)}{\pi}\right) > 1$. -/
theorem theoremA_radius_sharp {r : ℝ} (hr3 : 1 / 3 < r) (hr1 : r < 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n) +
        (16 / 9 : ℝ) * (subdiskAreaIntegral f r / Real.pi) := by
  obtain ⟨f, hf, hgt⟩ := exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_area hr3 hr1
  refine ⟨f, isDiskSchur_iff_isBoundedByOneOnDisc.mpr hf.isBoundedByOneOnDisc, ?_⟩
  rw [bohrMajorant_eq_bohrMajorantSum, bohrMajorantSum_def, discSubdiskArea_def,
    ← subdiskAreaIntegral_def] at hgt
  linarith [show (16 / 9 : ℝ) * (subdiskAreaIntegral f r / Real.pi) =
    16 / (9 * Real.pi) * subdiskAreaIntegral f r by ring]

/-- **Sharpness of the constant $16/9$ in Theorem A** (`Biswas.tex:104`): for every
$\lambda > 16/9$, there exists an analytic function $f \in \mathcal{B}$ such that at $r = 1/3$,
$\sum_{n=0}^\infty |a_n| (1/3)^n + \lambda \left(\frac{S_{1/3}(f)}{\pi}\right) > 1$. -/
theorem theoremA_coeff_sharp {lam : ℝ} (hlam : 16 / 9 < lam) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧
      1 < (∑' n : ℕ, ‖taylorCoeffZero f n‖ * (1 / 3 : ℝ) ^ n) +
        lam * (subdiskAreaIntegral f (1 / 3) / Real.pi) := by
  obtain ⟨f, hf, hgt⟩ :=
    exists_isUnitDiscSelfMap_one_lt_bohrMajorant_add_mul_discSubdiskArea_of_gt hlam
  refine ⟨f, isDiskSchur_iff_isBoundedByOneOnDisc.mpr hf.isBoundedByOneOnDisc, ?_⟩
  rw [bohrMajorant_eq_bohrMajorantSum, bohrMajorantSum_def, discSubdiskArea_def,
    ← subdiskAreaIntegral_def] at hgt
  linarith [show lam * (subdiskAreaIntegral f (1 / 3) / Real.pi) =
    lam / Real.pi * subdiskAreaIntegral f (1 / 3) by ring]

/-- **Jacobian of a canonical harmonic mapping $f = h + \overline{g}$** (`Biswas.tex:110`):
$J_f(z) = |h'(z)|^2 - |g'(z)|^2$. -/
theorem harmonic_canonical_jacobian {h g : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hg : DifferentiableAt ℂ g z) :
    complexJacobian (fun w ↦ h w + conj (g w)) z = ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2 :=
  complexJacobian_add_conj hh hg

/-- **Lewy's theorem** (`Biswas.tex:109-111`): a harmonic function $f$ on an open domain $\Omega$
is locally univalent in $\Omega$ if and only if its Jacobian $J_f(z)$ is nonzero in $\Omega$. -/
theorem lewy_locally_univalent_iff_jacobian_ne_zero {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f Ω) :
    IsLocallyUnivalentOn f Ω ↔ ∀ z ∈ Ω, complexJacobian f z ≠ 0 :=
  isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hf

/-- **Sense-preserving harmonic mapping criterion** (`Biswas.tex:110-111`): a harmonic mapping
$f = h + \overline{g}$ is sense-preserving on $\Omega$ if and only if $J_f(z) > 0$ on $\Omega$,
equivalently $|g'(z)| < |h'(z)|$ on $\Omega$. -/
theorem sense_preserving_add_conj_iff {h g : ℂ → ℂ} {Ω : Set ℂ}
    (hh : ∀ z ∈ Ω, DifferentiableAt ℂ h z) (hg : ∀ z ∈ Ω, DifferentiableAt ℂ g z) :
    IsSensePreservingOn (fun z ↦ h z + conj (g z)) Ω ↔
      ∀ z ∈ Ω, ‖deriv g z‖ < ‖deriv h z‖ :=
  isSensePreservingOn_add_conj_iff hh hg

/-- **Characterization of sense-preserving $K$-quasiconformal harmonic mappings
$f = h + \overline{g}$** (`Biswas.tex:112`): for analytic $h, g$ on $\mathbb{D}$,
$f = h + \overline{g}$ is a sense-preserving $K$-quasiconformal harmonic mapping on $\mathbb{D}$
if and only if $K \ge 1$, $|g'(z)| < |h'(z)|$, and $|g'(z)| \le k |h'(z)|$ on $\mathbb{D}$, where
$k = (K-1)/(K+1) = \mathrm{beltramiEccentricity}(K)$. -/
theorem k_quasiconformal_harmonic_add_conj_iff {K : ℝ} {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    IsKQuasiconformalHarmonicOn K (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ↔
      1 ≤ K ∧ (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ < ‖deriv h z‖) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ beltramiEccentricity K * ‖deriv h z‖) :=
  isKQuasiconformalHarmonicOn_add_conj_iff hh hg

/-! ### 3. Section 2: Key Lemmas (Lemmas 2.1–2.5) -/

/-- **Lemma 2.1 (Pick's invariant form of the Schwarz lemma)** (`\label{lem1}`,
`Biswas.tex:137-138`): if $f$ is analytic in $\mathbb{D}$ with $|f(z)| \le 1$, then
$|f(z)| \le \frac{|f(0)| + |z|}{1 + |f(0)| |z|}$ for all $z \in \mathbb{D}$. -/
theorem lemma2_1_schwarz_pick {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) :=
  hf.norm_le_add_div_one_add_mul hz

/-- **Lemma 2.2, Part 1 (Dai–Pan higher-derivative Schwarz–Pick bound)** (`\label{lem2}`,
`Biswas.tex:139-140`): for an analytic function $f$ in $\mathbb{D}$ with $|f(z)| \le 1$,
$\frac{|f^{(n)}(z)|}{n!} \le \frac{1 - |f(z)|^2}{(1 - |z|)^{n-1}(1 - |z|^2)}$ for $n \ge 1$ and
$|z| < 1$. -/
theorem lemma2_2_iteratedDeriv_bound {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖iteratedDeriv n f z‖ / (n.factorial : ℝ) ≤
      (1 - ‖f z‖ ^ 2) / ((1 - ‖z‖) ^ (n - 1) * (1 - ‖z‖ ^ 2)) :=
  hf.norm_iteratedDeriv_div_factorial_le hn hz

/-- **Lemma 2.2, Part 2 (Taylor coefficient bound)** (`\label{lem2}`, `Biswas.tex:139-140`): for
an analytic function $f(z) = \sum_{n=0}^\infty a_n z^n$ in $\mathbb{D}$ with $|f(z)| \le 1$,
$|a_n| \le 1 - |a_0|^2$ for all $n \ge 1$. -/
theorem lemma2_2_taylorCoeff_bound {f : ℂ → ℂ} (hf : IsDiskSchur f) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ 1 - ‖taylorCoeffZero f 0‖ ^ 2 :=
  hf.norm_taylorCoeffZero_le hn

/-- **Lemma 2.3 (Kayumov–Ponnusamy–Shakirov $L^2$ coefficient domination)** (`\label{lem3}`,
`Biswas.tex:141-143`): let $h(z) = \sum_{n=0}^\infty a_n z^n$ and
$g(z) = \sum_{n=0}^\infty b_n z^n$ be analytic functions in $\mathbb{D}$ such that
$|g'(z)| \le k |h'(z)|$ in $\mathbb{D}$ for $k \in [0, 1)$ and $|h(z)| \le 1$ in $\mathbb{D}$.
Then $\sum_{n=1}^\infty |b_n|^2 r^n \le k^2 \sum_{n=1}^\infty |a_n|^2 r^n$ for $0 \le r < 1$. -/
theorem lemma2_3_l2_coeff_domination {h g : ℂ → ℂ} (hh : IsDiskSchur h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {k : ℝ}
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ ^ 2 * r ^ (n + 1)) ≤
      k ^ 2 * ∑' n : ℕ, ‖taylorCoeffZero h (n + 1)‖ ^ 2 * r ^ (n + 1) :=
  tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le hh.differentiableOn hg hdom hr0 hr1

/-- **Cauchy–Schwarz $L^1$ consequence of Lemma 2.3** (eqs. (3.4)–(3.5), `\label{f1}`–`\label{f2}`,
`Biswas.tex:265-267`): under the hypotheses of Lemma 2.3 with $k \ge 0$,
$\sum_{n=1}^\infty |b_n| r^n \le k (1 - |a_0|^2) \frac{r}{1 - r}$ for $0 \le r < 1$. -/
theorem lemma2_3_l1_coeff_bound {h g : ℂ → ℂ} (hh : IsDiskSchur h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {k : ℝ} (hk : 0 ≤ k)
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖deriv h z‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero g (n + 1)‖ * r ^ (n + 1)) ≤
      k * (1 - ‖h 0‖ ^ 2) * (r / (1 - r)) :=
  tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le hh.differentiableOn
    (isDiskSchur_iff_isBoundedByOneOnDisc.mp hh).mapsTo hg hk hdom hr0 hr1

/-- **Lemma 2.4 (Liu–Ponnusamy–Wang derivative Bohr inequality)** (`\label{lem30}`,
`Biswas.tex:145-147`): let $h(z) = \sum_{n=0}^\infty a_n z^n$ and
$g(z) = \sum_{n=0}^\infty b_n z^n$ be analytic functions in $\mathbb{D}$ such that
$|g'(z)| \le k |z h'(z)|$ in $\mathbb{D}$ for $k \in [0, 1)$. Then
$\sum_{n=1}^\infty n |b_n| r^{n-1} \le k \sum_{n=1}^\infty n |a_n| r^n$ for $0 \le r \le 1/3$. -/
theorem lemma2_4_deriv_bohr_domination {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {k : ℝ} (hk : 0 ≤ k)
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖z * deriv h z‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero g (n + 1)‖ * r ^ n) ≤
      k * ∑' n : ℕ, (n + 1 : ℝ) * ‖taylorCoeffZero h (n + 1)‖ * r ^ (n + 1) :=
  tsum_nat_mul_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_mul_norm hh hg hk hdom hr0 hr

/-- **Integrated tail consequence of Lemma 2.4** (eqs. (3.1)–(3.2), `\label{p2}`–`\label{p6}`,
`Biswas.tex:166-168`): if $h \in \mathcal{B}$, $g$ is analytic in $\mathbb{D}$, $k \ge 0$, and
$|g'(z)| \le k |z h'(z)|$ in $\mathbb{D}$, then for $0 \le r \le 1/3$,
$\sum_{n=2}^\infty |b_n| r^n \le k (1 - |a_0|^2) \left(\frac{r}{1 - r} + \log(1 - r)\right)$. -/
theorem lemma2_4_integrated_tail_bound {h g : ℂ → ℂ} (hh : IsDiskSchur h)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {k : ℝ} (hk : 0 ≤ k)
    (hdom : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ≤ k * ‖z * deriv h z‖)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' n : ℕ, ‖taylorCoeffZero g (n + 2)‖ * r ^ (n + 2)) ≤
      k * (1 - ‖h 0‖ ^ 2) * (r / (1 - r) + Real.log (1 - r)) :=
  tsum_norm_taylorCoeffZero_succ_succ_mul_pow_le_of_norm_deriv_le_mul_norm
    hh.differentiableOn (isDiskSchur_iff_isBoundedByOneOnDisc.mp hh).mapsTo hg hk hdom hr0 hr

/-- **Lemma 2.5 (Liu–Liu–Ponnusamy refined Bohr tail inequality)** (`\label{lem5}`,
`Biswas.tex:148-151`): for any analytic function $f$ in $\mathbb{D}$ with $|f(z)| \le 1$ in
$\mathbb{D}$, any $N \ge 1$, and $r \in [0, 1)$, setting $t = \lfloor (N-1)/2 \rfloor$,
$\sum_{n=N}^\infty |a_n| r^n + \mathrm{sgn}(t) \sum_{n=1}^t |a_n|^2 \frac{r^N}{1 - r} +
\left(\frac{1}{1 + |a_0|} + \frac{r}{1 - r}\right) \sum_{n=t+1}^\infty |a_n|^2 r^{2n} \le
\frac{(1 - |a_0|^2) r^N}{1 - r}$. -/
theorem lemma2_5_refined_bohr_tail {f : ℂ → ℂ} (hf : IsDiskSchur f) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N)) +
      Real.sign (((N - 1) / 2 : ℕ) : ℝ) *
        (∑ n ∈ Finset.Icc 1 ((N - 1) / 2), ‖taylorCoeffZero f n‖ ^ 2 * (r ^ N / (1 - r))) +
      (1 / (1 + ‖taylorCoeffZero f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + ((N - 1) / 2 + 1))‖ ^ 2 *
          r ^ (2 * (n + ((N - 1) / 2 + 1)))) ≤
      (1 - ‖taylorCoeffZero f 0‖ ^ 2) * r ^ N / (1 - r) :=
  hf.refined_bohr_tail_sign_le hN hr

/-- **Specialization of Lemma 2.5 at $N = 1$** (eq. (3.11), `Biswas.tex:421`): for
any $f \in \mathcal{B}$ and $r \in [0, 1)$,
$\sum_{n=1}^\infty |a_n| r^n + \left(\frac{1}{1 + |a_0|} + \frac{r}{1 - r}\right)
\sum_{n=1}^\infty |a_n|^2 r^{2n} \le \frac{(1 - |a_0|^2) r}{1 - r}$. -/
theorem lemma2_5_refined_bohr_tail_one {f : ℂ → ℂ} (hf : IsDiskSchur f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ * r ^ (n + 1)) +
      (1 / (1 + ‖f 0‖) + r / (1 - r)) *
        (∑' n : ℕ, ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤
      (1 - ‖f 0‖ ^ 2) * r / (1 - r) :=
  refined_bohr_tail_one_le hf.differentiableOn
    (isDiskSchur_iff_isBoundedByOneOnDisc.mp hf).mapsTo hr0 hr1

end Papers.arxiv_2510_00684
