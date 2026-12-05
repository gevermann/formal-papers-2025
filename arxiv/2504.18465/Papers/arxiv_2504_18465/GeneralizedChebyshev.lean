module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration", arXiv:2504.18465, https://arxiv.org/abs/2504.18465v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SteinerDeltoid

/-!
# Section 3: Generalized Chebyshev Polynomials (`arXiv:2504.18465v1`)

This module formalizes Section 3 (*Generalized Chebyshev Polynomials*) of Nurgül Gökgöz,
*Generalized Chebyshev Acceleration* (`arXiv:2504.18465v1`, `chebyacc.tex:224–273`), built on
the canonical carriers `Complex.a2Cosine`, `Complex.chebyshevA2Bivar`,
`Complex.chebyshevA2MvPoly`, `Complex.chebyshevA2`, and `Complex.steinerDeltoid` from
`PaperLib.NumericalAnalysis.Approximation.SteinerDeltoid`:

* Equation `(3.1)` (`\label{gencos}`, `chebyacc.tex:228–230`): the generalized cosine
  $\Phi(\theta) = (\varphi_1(\theta), \varphi_2(\theta))$ (`a2GeneralizedCosine`,
  `a2GeneralizedCosine_def`, `a2GeneralizedCosine_fst`, `a2GeneralizedCosine_snd`) associated
  with the root system $A_2$, where $\varphi_1(\theta) = \frac{1}{3}(e^{2\pi i\theta_1} +
  e^{-2\pi i\theta_2} + e^{2\pi i(\theta_2 - \theta_1)})$ and $\varphi_2(\theta) =
  \overline{\varphi_1(\theta)}$ (`a2CosineSecond`, `a2CosineSecond_def`,
  `a2CosineSecond_ofReal`).
* Bivariate polynomial mappings $\mathcal{A}_m = (f_m, g_m)$ (`chebyshevA2SecondBivar`,
  `chebyshevA2SecondBivar_def`, `a2ChebyshevMap`, `a2ChebyshevMap_def`) satisfying the functional
  identities $\mathcal{A}_m(\Phi(\theta)) = \Phi(m\theta)$
  (`a2ChebyshevMap_a2GeneralizedCosine_ofReal`, `chebyshevA2_a2Cosine_ofReal`), variable-switching
  relation $f_m(x, \bar{x}) = g_m(\bar{x}, x)$ (`chebyshevA2Bivar_eq_second_swap`), and explicit
  low-degree formulas $f_0(x) = 1$, $f_1(x) = x$, $f_2(x) = 3x^2 - 2\bar{x}$, and
  $f_3(x) = 9x^3 - 9x\bar{x} + 1$ (`chebyshevA2_initial_values`, `chebyacc.tex:231–241`), together
  with the counterexample `printed_chebyshevA2_three_counterexample` to the printed display
  $9x^2 + 9x\bar{x} + 1$ at $x = 1$ (see Formalization Notes in README.md).
* Equation `(3.2)` (`\label{recursion}`, `chebyacc.tex:243–245`): the three-term recurrence
  relation $f_m(x) = 3x f_{m-1}(x) - 3\bar{x} f_{m-2}(x) + f_{m-3}(x)$ for $m \ge 3$
  (`chebyshevA2_recurrence`).
* Equation `(3.3)` (`\label{deltoid}`, `chebyacc.tex:246–263`): the Steiner hypocycloid (deltoid)
  region $\Delta = \{\varphi_1(\theta) \mid \theta \in \mathbb{R}^2\}$, its equivalent real
  quartic characterization $\Delta = \{x + iy \mid 3(x^2 + y^2 + 1)^2 + 8(-x^3 + 3xy^2) \le 4\}$
  (`quartic_sub_four_eq_neg_steinerDiscriminant`, `mem_steinerDeltoid_iff_quartic_le_four`,
  `steinerDeltoid_eq_setOf_quartic_le_four`), its three corners at the cube roots of unity
  (`steinerDeltoid_corners`), surjective self-map property $f_m(\Delta) = \Delta$ for $m > 0$
  (`chebyshevA2_image_steinerDeltoid`), and forward invariance $f_m(\tau) \in \Delta$ for
  $\tau \in \Delta$ (`chebyshevA2_mem_steinerDeltoid`).
* Equation `(3.4)` (`\label{keyrecursion}`, `chebyacc.tex:264–273`): exterior non-vanishing and
  decay of $1 / f_m(1/\lambda_1)$ for $0 < |\lambda_1| < 1$
  (`inv_notMem_steinerDeltoid_of_norm_lt_one`, `chebyshevA2_inv_ne_zero_of_norm_lt_one`,
  `tendsto_norm_inv_chebyshevA2_inv_zero`), the scaled generalized Chebyshev sequence
  $p_m(\lambda) = f_m(\lambda/\lambda_1) / f_m(1/\lambda_1)$ (`genChebyshevScalar`,
  `genChebyshevScalar_def`, `genChebyshevScalar_zero`, `genChebyshevScalar_one_step`,
  `genChebyshevScalar_one`, `chebyshevA2_inv_mul_genChebyshevScalar`), the key recursion
  (`genChebyshevScalar_key_recursion`), recursion coefficients (`genChebyshevCoeff1`,
  `genChebyshevCoeff1_def`, `genChebyshevCoeff2`, `genChebyshevCoeff2_def`, `genChebyshevCoeff3`,
  `genChebyshevCoeff3_def`, `genChebyshevScalar_div_recursion`, `genChebyshevCoeff_sum_eq_one`),
  and convergence $p_m(\lambda) \to 0$ on $\lambda/\lambda_1 \in \Delta$
  (`norm_genChebyshevScalar_le_inv_norm`,
  `tendsto_genChebyshevScalar_zero_of_div_mem_steinerDeltoid`).
-/

public section

namespace Papers.arxiv_2504_18465

open Complex Filter Topology

/-! ### Generalized cosine $\Phi(\theta) = (\varphi_1(\theta), \varphi_2(\theta))$ and bivariate
$A_2$ Chebyshev mappings $\mathcal{A}_m = (f_m, g_m)$ (Eqs. `(3.1)`–`(3.2)`) -/

/-- Second component $\varphi_2(\theta) := \overline{\varphi_1(\theta)}$ of the generalized cosine
associated with the root system $A_2$ (Equation `(3.1)`,
`chebyacc.tex:228–230`). -/
noncomputable def a2CosineSecond (θ : ℂ × ℂ) : ℂ :=
  star (a2Cosine θ)

/-- Definitional expansion of `a2CosineSecond`. -/
@[simp]
theorem a2CosineSecond_def (θ : ℂ × ℂ) :
    a2CosineSecond θ = star (a2Cosine θ) := by
  rfl

/-- On $\mathbb{R}^2$, $\varphi_2(\theta_1, \theta_2) = \varphi_1(-\theta_1, -\theta_2)$. -/
theorem a2CosineSecond_ofReal (θ₁ θ₂ : ℝ) :
    a2CosineSecond (θ₁, θ₂) = a2Cosine (-(θ₁ : ℂ), -(θ₂ : ℂ)) := by
  rw [a2CosineSecond_def, a2Cosine_neg_real]

/-- The generalized cosine $\Phi(\theta) = (\varphi_1(\theta), \varphi_2(\theta))$ associated with
the root system $A_2$ (`chebyacc.tex:228–231`, Equation `(3.1)`). -/
noncomputable def a2GeneralizedCosine (θ : ℂ × ℂ) : ℂ × ℂ :=
  (a2Cosine θ, a2CosineSecond θ)

/-- Definitional expansion of `a2GeneralizedCosine`. -/
theorem a2GeneralizedCosine_def (θ : ℂ × ℂ) :
    a2GeneralizedCosine θ = (a2Cosine θ, star (a2Cosine θ)) := by
  rfl

/-- First component of `a2GeneralizedCosine`. -/
@[simp]
theorem a2GeneralizedCosine_fst (θ : ℂ × ℂ) :
    (a2GeneralizedCosine θ).1 = a2Cosine θ := by
  rfl

/-- Second component of `a2GeneralizedCosine`. -/
@[simp]
theorem a2GeneralizedCosine_snd (θ : ℂ × ℂ) :
    (a2GeneralizedCosine θ).2 = star (a2Cosine θ) := by
  rfl

/-- Second component $g_m(x, y) := f_m(y, x)$ of the bivariate $A_2$ Chebyshev polynomial mapping
$\mathcal{A}_m = (f_m, g_m)$ (`chebyacc.tex:235`). -/
def chebyshevA2SecondBivar (m : ℕ) (x y : ℂ) : ℂ :=
  chebyshevA2Bivar m y x

/-- Definitional expansion of `chebyshevA2SecondBivar`. -/
@[simp]
theorem chebyshevA2SecondBivar_def (m : ℕ) (x y : ℂ) :
    chebyshevA2SecondBivar m x y = chebyshevA2Bivar m y x := by
  rfl

/-- Variable-switching relation $f_m(x, \bar{x}) = g_m(\bar{x}, x)$ (`chebyacc.tex:235`). -/
theorem chebyshevA2Bivar_eq_second_swap (m : ℕ) (x : ℂ) :
    chebyshevA2Bivar m x (star x) = chebyshevA2SecondBivar m (star x) x := by
  rfl

/-- The bivariate $A_2$ Chebyshev polynomial mapping $\mathcal{A}_m = (f_m, g_m)$ on
$\mathbb{C} \times \mathbb{C}$ (`chebyacc.tex:231–235`). -/
def a2ChebyshevMap (m : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (chebyshevA2Bivar m p.1 p.2, chebyshevA2SecondBivar m p.1 p.2)

/-- Definitional expansion of `a2ChebyshevMap`. -/
theorem a2ChebyshevMap_def (m : ℕ) (p : ℂ × ℂ) :
    a2ChebyshevMap m p = (chebyshevA2Bivar m p.1 p.2, chebyshevA2Bivar m p.2 p.1) := by
  rfl

/-- Functional equation $\mathcal{A}_m(\Phi(\theta)) = \Phi(m\theta)$ for $\theta = (\theta_1,
\theta_2) \in \mathbb{R}^2$ (`chebyacc.tex:232–235`). -/
theorem a2ChebyshevMap_a2GeneralizedCosine_ofReal (m : ℕ) (θ₁ θ₂ : ℝ) :
    a2ChebyshevMap m (a2GeneralizedCosine (θ₁, θ₂)) =
      a2GeneralizedCosine (↑(m * θ₁), ↑(m * θ₂)) := by
  rw [a2ChebyshevMap_def, a2GeneralizedCosine_def, a2GeneralizedCosine_def]
  ext
  · dsimp only
    rw [← chebyshevA2_def]
    exact chebyshevA2_a2Cosine_real m θ₁ θ₂
  · dsimp only
    have h1 := chebyshevA2_a2Cosine_real m θ₁ θ₂
    rw [← h1, chebyshevA2_def, star_chebyshevA2Bivar, star_star]

/-- First-component functional identity $f_m(\Phi(\theta)) = \varphi_1(m\theta)$ for
$\theta = (\theta_1, \theta_2) \in \mathbb{R}^2$ (`chebyacc.tex:235`). -/
theorem chebyshevA2_a2Cosine_ofReal (m : ℕ) (θ₁ θ₂ : ℝ) :
    chebyshevA2 m (a2Cosine (θ₁, θ₂)) = a2Cosine (↑(m * θ₁), ↑(m * θ₂)) :=
  chebyshevA2_a2Cosine_real m θ₁ θ₂

/-- Explicit formulas for the first four generalized Chebyshev polynomials $f_0, f_1, f_2, f_3$
(`chebyacc.tex:236–241`, with $f_3(x) = 9x^3 - 9x\bar{x} + 1$ repaired from the printed
$9x^2 + 9x\bar{x} + 1$; see `printed_chebyshevA2_three_counterexample` and Formalization Notes in
README.md). -/
theorem chebyshevA2_initial_values (x : ℂ) :
    chebyshevA2 0 x = 1 ∧
    chebyshevA2 1 x = x ∧
    chebyshevA2 2 x = 3 * x ^ 2 - 2 * star x ∧
    chebyshevA2 3 x = 9 * x ^ 3 - 9 * x * star x + 1 :=
  ⟨chebyshevA2_zero x, chebyshevA2_one_left x, chebyshevA2_two x, chebyshevA2_three x⟩

/-- Counterexample to the printed degree-$3$ expression $9x^2 + 9x\bar{x} + 1$ in
`chebyacc.tex:240`: at $x = 1 = \varphi_1(0, 0)$, the printed formula evaluates to $19$, whereas
both the functional equation $f_3(\Phi(0, 0)) = \varphi_1(0, 0) = 1$ and the three-term
recurrence `(3.2)` give $f_3(1) = 1$ (see Formalization Notes in README.md). -/
theorem printed_chebyshevA2_three_counterexample :
    ∃ θ : ℝ × ℝ,
      let x : ℂ := a2Cosine (θ.1, θ.2)
      x = 1 ∧
      chebyshevA2 3 x = 1 ∧
      3 * x * chebyshevA2 2 x - 3 * star x * chebyshevA2 1 x + chebyshevA2 0 x = 1 ∧
      (9 * x ^ 2 + 9 * x * star x + 1 : ℂ) = 19 ∧
      (9 * x ^ 2 + 9 * x * star x + 1 : ℂ) ≠ chebyshevA2 3 x := by
  refine ⟨(0, 0), ?_⟩
  have hx : a2Cosine ((0 : ℝ), (0 : ℝ)) = 1 := by
    change a2Cosine (0 : ℂ × ℂ) = 1
    exact a2Cosine_zero
  dsimp only
  rw [hx, chebyshevA2_three, chebyshevA2_two, chebyshevA2_one_left, chebyshevA2_zero, star_one]
  norm_num

/-- Equation `(3.2)` (`\label{recursion}`, `chebyacc.tex:243–245`): three-term recurrence relation
$f_m(x) = 3x f_{m-1}(x) - 3\bar{x} f_{m-2}(x) + f_{m-3}(x)$ for all $m \ge 3$. -/
theorem chebyshevA2_recurrence {m : ℕ} (hm : 3 ≤ m) (x : ℂ) :
    chebyshevA2 m x =
      3 * x * chebyshevA2 (m - 1) x - 3 * star x * chebyshevA2 (m - 2) x +
        chebyshevA2 (m - 3) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 3 + k - 1 = k + 2 := by omega
  have h2 : 3 + k - 2 = k + 1 := by omega
  have h3 : 3 + k - 3 = k := by omega
  have h0 : 3 + k = k + 3 := by omega
  rw [h1, h2, h3, h0, chebyshevA2_add_three]

/-! ### The Steiner deltoid region $\Delta$ and its quartic characterization
(Eq. `(3.3)`, `chebyacc.tex:246–263`) -/

/-- Algebraic identity relating the real quartic expression
$3(x^2 + y^2 + 1)^2 + 8(-x^3 + 3xy^2) - 4$ of `chebyacc.tex:251` to
`Complex.steinerDiscriminant`. -/
theorem quartic_sub_four_eq_neg_steinerDiscriminant (z : ℂ) :
    3 * (z.re ^ 2 + z.im ^ 2 + 1) ^ 2 + 8 * (-z.re ^ 3 + 3 * z.re * z.im ^ 2) - 4 =
      -steinerDiscriminant z := by
  rw [steinerDiscriminant_def]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have hnorm4 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    calc
      ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
      _ = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [hnorm]
  have hre3 : (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := by
    have hz3 : z ^ 3 = z * (z * z) := by ring
    rw [hz3]
    simp only [mul_re, mul_im]
    ring
  rw [hnorm, hnorm4, hre3]
  ring

/-- Alternative algebraic characterization of the Steiner deltoid region $\Delta$
(`chebyacc.tex:251`): for $z = x + iy \in \mathbb{C}$,
$z \in \Delta \iff 3(x^2 + y^2 + 1)^2 + 8(-x^3 + 3xy^2) \le 4$. -/
theorem mem_steinerDeltoid_iff_quartic_le_four {z : ℂ} :
    z ∈ steinerDeltoid ↔
      3 * (z.re ^ 2 + z.im ^ 2 + 1) ^ 2 + 8 * (-z.re ^ 3 + 3 * z.re * z.im ^ 2) ≤ 4 := by
  rw [mem_steinerDeltoid_iff_steinerDiscriminant_nonneg]
  have hid := quartic_sub_four_eq_neg_steinerDiscriminant z
  constructor <;> intro h <;> linarith

/-- Set-equality form of the algebraic characterization of $\Delta$ (`chebyacc.tex:251`). -/
theorem steinerDeltoid_eq_setOf_quartic_le_four :
    steinerDeltoid =
      {z : ℂ | 3 * (z.re ^ 2 + z.im ^ 2 + 1) ^ 2 + 8 * (-z.re ^ 3 + 3 * z.re * z.im ^ 2) ≤ 4} := by
  ext z
  exact mem_steinerDeltoid_iff_quartic_le_four

/-- Three corners of the Steiner hypocycloid (`chebyacc.tex:250`): the points of $\Delta$ on the
unit circle $\|z\| = 1$ are precisely the third roots of unity $z^3 = 1$. -/
theorem steinerDeltoid_corners (z : ℂ) :
    z ∈ steinerDeltoid ∧ ‖z‖ = 1 ↔ z ^ 3 = 1 :=
  mem_steinerDeltoid_and_norm_eq_one_iff

/-- Surjective self-map property on $\Delta$ (`chebyacc.tex:246`): for every $m > 0$, $f_m$ maps
the Steiner deltoid $\Delta$ onto itself ($f_m(\Delta) = \Delta$). -/
theorem chebyshevA2_image_steinerDeltoid {m : ℕ} (hm : 0 < m) :
    chebyshevA2 m '' steinerDeltoid = steinerDeltoid :=
  image_chebyshevA2_steinerDeltoid hm

/-- Forward invariance of $\Delta$ under the generalized Chebyshev sequence
$f_1(\tau), f_2(\tau), f_3(\tau), \dots$ (`chebyacc.tex:261–263`): if $\tau \in \Delta$, then
$f_m(\tau) \in \Delta$ for every $m \in \mathbb{N}$. -/
theorem chebyshevA2_mem_steinerDeltoid {τ : ℂ} (hτ : τ ∈ steinerDeltoid) (m : ℕ) :
    chebyshevA2 m τ ∈ steinerDeltoid := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [chebyshevA2_zero]
    exact one_mem_steinerDeltoid
  · exact (chebyshevA2_mem_steinerDeltoid_iff hm).mpr hτ

/-! ### Scaled generalized Chebyshev functions $p_m(\lambda) = f_m(\lambda/\lambda_1) /
f_m(1/\lambda_1)$ and the key recursion (Eq. `(3.4)`, `chebyacc.tex:264–273`) -/

/-- If $0 < \|\lambda_1\| < 1$, then $1/\lambda_1$ lies strictly outside the unit disc and hence
outside the Steiner deltoid $\Delta$ (`chebyacc.tex:264, 278`). -/
theorem inv_notMem_steinerDeltoid_of_norm_lt_one {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) :
    1 / μ₁ ∉ steinerDeltoid := by
  intro hmem
  have hle := norm_le_one_of_mem_steinerDeltoid hmem
  rw [one_div, norm_inv] at hle
  have hgt : 1 < ‖μ₁‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
  linarith

/-- Non-vanishing of the denominator $f_m(1/\lambda_1)$ for all $m \in \mathbb{N}$ whenever
$0 < \|\lambda_1\| < 1$ (`chebyacc.tex:264, 278, 292`). -/
theorem chebyshevA2_inv_ne_zero_of_norm_lt_one {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    (m : ℕ) :
    chebyshevA2 m (1 / μ₁) ≠ 0 :=
  chebyshevA2_ne_zero_of_notMem_steinerDeltoid (inv_notMem_steinerDeltoid_of_norm_lt_one hpos hlt) m

/-- Rapid decay of $|1 / f_m(1/\lambda_1)|$ to $0$ as $m \to \infty$ whenever
$0 < \|\lambda_1\| < 1$ (`chebyacc.tex:292`). -/
theorem tendsto_norm_inv_chebyshevA2_inv_zero {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) :
    Tendsto (fun m : ℕ ↦ ‖1 / chebyshevA2 m (1 / μ₁)‖) atTop (nhds 0) := by
  have hnot : 1 / μ₁ ∉ steinerDeltoid := inv_notMem_steinerDeltoid_of_norm_lt_one hpos hlt
  have htop := tendsto_norm_chebyshevA2_atTop_of_notMem_steinerDeltoid hnot
  have hcomp : Tendsto (fun m : ℕ ↦ (‖chebyshevA2 m (1 / μ₁)‖)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp htop
  refine hcomp.congr fun m ↦ ?_
  rw [norm_div, norm_one]
  exact (one_div _).symm

/-- The normalized generalized Chebyshev function
$p_m(\lambda) = \frac{f_m(\lambda/\lambda_1)}{f_m(1/\lambda_1)}$ associated with a dominant
eigenvalue $\lambda_1$ (`chebyacc.tex:264`). -/
noncomputable def genChebyshevScalar (μ₁ : ℂ) (m : ℕ) (μ : ℂ) : ℂ :=
  chebyshevA2 m (μ / μ₁) / chebyshevA2 m (1 / μ₁)

/-- Definitional expansion of `genChebyshevScalar`. -/
theorem genChebyshevScalar_def (μ₁ : ℂ) (m : ℕ) (μ : ℂ) :
    genChebyshevScalar μ₁ m μ = chebyshevA2 m (μ / μ₁) / chebyshevA2 m (1 / μ₁) := by
  rfl

/-- At $m = 0$, $p_0(\lambda) = 1$. -/
@[simp]
theorem genChebyshevScalar_zero (μ₁ μ : ℂ) :
    genChebyshevScalar μ₁ 0 μ = 1 := by
  simp [genChebyshevScalar_def]

/-- At $m = 1$, for $\lambda_1 \ne 0$, $p_1(\lambda) = \lambda$. -/
@[simp]
theorem genChebyshevScalar_one_step {μ₁ : ℂ} (hμ₁ : μ₁ ≠ 0) (μ : ℂ) :
    genChebyshevScalar μ₁ 1 μ = μ := by
  rw [genChebyshevScalar_def, chebyshevA2_one_left, chebyshevA2_one_left,
    div_div_div_cancel_right₀ hμ₁, div_one]

/-- Normalization $p_m(1) = 1$ satisfying the basic semi-iterative consistency condition `(1.6)`
whenever $0 < \|\lambda_1\| < 1$ (`chebyacc.tex:265`). -/
@[simp]
theorem genChebyshevScalar_one {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) (m : ℕ) :
    genChebyshevScalar μ₁ m 1 = 1 :=
  div_self (chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt m)

/-- Product identity $f_m(1/\lambda_1) p_m(\lambda) = f_m(\lambda/\lambda_1)$ whenever
$0 < \|\lambda_1\| < 1$. -/
theorem chebyshevA2_inv_mul_genChebyshevScalar {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    (m : ℕ) (μ : ℂ) :
    chebyshevA2 m (1 / μ₁) * genChebyshevScalar μ₁ m μ = chebyshevA2 m (μ / μ₁) :=
  mul_div_cancel₀ _ (chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt m)

/-- Equation `(3.4)` (`\label{keyrecursion}`, `chebyacc.tex:266–271`): the key three-term
recursion for $p_m(\lambda)$ with $m \ge 3$ and $0 < \|\lambda_1\| < 1$:
$$f_m(1/\lambda_1)p_m(\lambda) = 3\frac{\lambda}{\lambda_1}f_{m-1}(1/\lambda_1)p_{m-1}(\lambda) -
3\frac{\bar{\lambda}}{\bar{\lambda}_1}f_{m-2}(1/\lambda_1)p_{m-2}(\lambda) +
f_{m-3}(1/\lambda_1)p_{m-3}(\lambda).$$ -/
theorem genChebyshevScalar_key_recursion {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    {m : ℕ} (hm : 3 ≤ m) (μ : ℂ) :
    chebyshevA2 m (1 / μ₁) * genChebyshevScalar μ₁ m μ =
      3 * (μ / μ₁) * chebyshevA2 (m - 1) (1 / μ₁) * genChebyshevScalar μ₁ (m - 1) μ -
      3 * (star μ / star μ₁) * chebyshevA2 (m - 2) (1 / μ₁) * genChebyshevScalar μ₁ (m - 2) μ +
      chebyshevA2 (m - 3) (1 / μ₁) * genChebyshevScalar μ₁ (m - 3) μ := by
  rw [chebyshevA2_inv_mul_genChebyshevScalar hpos hlt m μ,
    mul_assoc (3 * (μ / μ₁)), chebyshevA2_inv_mul_genChebyshevScalar hpos hlt (m - 1) μ,
    mul_assoc (3 * (star μ / star μ₁)),
    chebyshevA2_inv_mul_genChebyshevScalar hpos hlt (m - 2) μ,
    chebyshevA2_inv_mul_genChebyshevScalar hpos hlt (m - 3) μ, ← star_div₀]
  exact chebyshevA2_recurrence hm (μ / μ₁)

/-- First recursion coefficient $\frac{3 f_{m-1}(1/\lambda_1)}{\lambda_1 f_m(1/\lambda_1)}$ in
Section 4 (`chebyacc.tex:284, 297`). -/
noncomputable def genChebyshevCoeff1 (μ₁ : ℂ) (m : ℕ) : ℂ :=
  3 * chebyshevA2 (m - 1) (1 / μ₁) / (μ₁ * chebyshevA2 m (1 / μ₁))

/-- Definitional expansion of `genChebyshevCoeff1`. -/
theorem genChebyshevCoeff1_def (μ₁ : ℂ) (m : ℕ) :
    genChebyshevCoeff1 μ₁ m =
      3 * chebyshevA2 (m - 1) (1 / μ₁) / (μ₁ * chebyshevA2 m (1 / μ₁)) := by
  rfl

/-- Second recursion coefficient $\frac{3 f_{m-2}(1/\lambda_1)}{\bar{\lambda}_1 f_m(1/\lambda_1)}$
in Section 4 (`chebyacc.tex:285, 298`). -/
noncomputable def genChebyshevCoeff2 (μ₁ : ℂ) (m : ℕ) : ℂ :=
  3 * chebyshevA2 (m - 2) (1 / μ₁) / (star μ₁ * chebyshevA2 m (1 / μ₁))

/-- Definitional expansion of `genChebyshevCoeff2`. -/
theorem genChebyshevCoeff2_def (μ₁ : ℂ) (m : ℕ) :
    genChebyshevCoeff2 μ₁ m =
      3 * chebyshevA2 (m - 2) (1 / μ₁) / (star μ₁ * chebyshevA2 m (1 / μ₁)) := by
  rfl

/-- Third recursion coefficient $\frac{f_{m-3}(1/\lambda_1)}{f_m(1/\lambda_1)}$ in Section 4
(`chebyacc.tex:286, 299`). -/
noncomputable def genChebyshevCoeff3 (μ₁ : ℂ) (m : ℕ) : ℂ :=
  chebyshevA2 (m - 3) (1 / μ₁) / chebyshevA2 m (1 / μ₁)

/-- Definitional expansion of `genChebyshevCoeff3`. -/
theorem genChebyshevCoeff3_def (μ₁ : ℂ) (m : ℕ) :
    genChebyshevCoeff3 μ₁ m =
      chebyshevA2 (m - 3) (1 / μ₁) / chebyshevA2 m (1 / μ₁) := by
  rfl

/-- For $m \ge 3$ and $0 < \|\lambda_1\| < 1$, the divided form of Equation `(3.4)` holds:
$p_m(\lambda) = c_1(m)\lambda p_{m-1}(\lambda) - c_2(m)\bar{\lambda} p_{m-2}(\lambda) +
c_3(m) p_{m-3}(\lambda)$. -/
theorem genChebyshevScalar_div_recursion {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    {m : ℕ} (hm : 3 ≤ m) (μ : ℂ) :
    genChebyshevScalar μ₁ m μ =
      genChebyshevCoeff1 μ₁ m * μ * genChebyshevScalar μ₁ (m - 1) μ -
      genChebyshevCoeff2 μ₁ m * star μ * genChebyshevScalar μ₁ (m - 2) μ +
      genChebyshevCoeff3 μ₁ m * genChebyshevScalar μ₁ (m - 3) μ := by
  have hfm : chebyshevA2 m (1 / μ₁) ≠ 0 := chebyshevA2_inv_ne_zero_of_norm_lt_one hpos hlt m
  have hkey := genChebyshevScalar_key_recursion hpos hlt hm μ
  rw [genChebyshevCoeff1_def, genChebyshevCoeff2_def, genChebyshevCoeff3_def]
  apply mul_left_cancel₀ hfm
  rw [hkey]
  have h1 : chebyshevA2 m (1 / μ₁) *
      (3 * chebyshevA2 (m - 1) (1 / μ₁) / (μ₁ * chebyshevA2 m (1 / μ₁)) * μ *
        genChebyshevScalar μ₁ (m - 1) μ) =
      3 * (μ / μ₁) * chebyshevA2 (m - 1) (1 / μ₁) * genChebyshevScalar μ₁ (m - 1) μ := by
    calc
      chebyshevA2 m (1 / μ₁) *
          (3 * chebyshevA2 (m - 1) (1 / μ₁) / (μ₁ * chebyshevA2 m (1 / μ₁)) * μ *
            genChebyshevScalar μ₁ (m - 1) μ)
        = (chebyshevA2 m (1 / μ₁) *
            (3 * chebyshevA2 (m - 1) (1 / μ₁) / (μ₁ * chebyshevA2 m (1 / μ₁)))) *
            μ * genChebyshevScalar μ₁ (m - 1) μ := by ring
      _ = (3 * chebyshevA2 (m - 1) (1 / μ₁) / μ₁) * μ * genChebyshevScalar μ₁ (m - 1) μ := by
        rw [← div_div, mul_div_cancel₀ _ hfm]
      _ = 3 * (μ / μ₁) * chebyshevA2 (m - 1) (1 / μ₁) * genChebyshevScalar μ₁ (m - 1) μ := by
        ring
  have h2 : chebyshevA2 m (1 / μ₁) *
      (3 * chebyshevA2 (m - 2) (1 / μ₁) / (star μ₁ * chebyshevA2 m (1 / μ₁)) * star μ *
        genChebyshevScalar μ₁ (m - 2) μ) =
      3 * (star μ / star μ₁) * chebyshevA2 (m - 2) (1 / μ₁) * genChebyshevScalar μ₁ (m - 2) μ := by
    calc
      chebyshevA2 m (1 / μ₁) *
          (3 * chebyshevA2 (m - 2) (1 / μ₁) / (star μ₁ * chebyshevA2 m (1 / μ₁)) * star μ *
            genChebyshevScalar μ₁ (m - 2) μ)
        = (chebyshevA2 m (1 / μ₁) *
            (3 * chebyshevA2 (m - 2) (1 / μ₁) / (star μ₁ * chebyshevA2 m (1 / μ₁)))) *
            star μ * genChebyshevScalar μ₁ (m - 2) μ := by ring
      _ = (3 * chebyshevA2 (m - 2) (1 / μ₁) / star μ₁) * star μ *
            genChebyshevScalar μ₁ (m - 2) μ := by
        rw [← div_div, mul_div_cancel₀ _ hfm]
      _ = 3 * (star μ / star μ₁) * chebyshevA2 (m - 2) (1 / μ₁) *
            genChebyshevScalar μ₁ (m - 2) μ := by ring
  have h3 : chebyshevA2 m (1 / μ₁) *
      (chebyshevA2 (m - 3) (1 / μ₁) / chebyshevA2 m (1 / μ₁) *
        genChebyshevScalar μ₁ (m - 3) μ) =
      chebyshevA2 (m - 3) (1 / μ₁) * genChebyshevScalar μ₁ (m - 3) μ := by
    rw [← mul_assoc, mul_div_cancel₀ _ hfm]
  linear_combination -h1 + h2 - h3

/-- The coefficients of the generalized Chebyshev recurrence satisfy
$c_1(m) - c_2(m) + c_3(m) = 1$ for $m \ge 3$ and $0 < \|\lambda_1\| < 1$. -/
theorem genChebyshevCoeff_sum_eq_one {μ₁ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1)
    {m : ℕ} (hm : 3 ≤ m) :
    genChebyshevCoeff1 μ₁ m - genChebyshevCoeff2 μ₁ m + genChebyshevCoeff3 μ₁ m = 1 := by
  have hrec := genChebyshevScalar_div_recursion hpos hlt hm 1
  simp only [genChebyshevScalar_one hpos hlt, star_one, mul_one] at hrec
  exact hrec.symm

/-- Whenever $\lambda / \lambda_1 \in \Delta$, $|p_m(\lambda)| \le 1 / |f_m(1/\lambda_1)|$ for all
$m \in \mathbb{N}$ (`chebyacc.tex:262–264, 292`). -/
theorem norm_genChebyshevScalar_le_inv_norm {μ₁ μ : ℂ}
    (hmem : μ / μ₁ ∈ steinerDeltoid) (m : ℕ) :
    ‖genChebyshevScalar μ₁ m μ‖ ≤ ‖1 / chebyshevA2 m (1 / μ₁)‖ := by
  rw [genChebyshevScalar_def, norm_div, norm_div, norm_one]
  have hle : ‖chebyshevA2 m (μ / μ₁)‖ ≤ 1 :=
    norm_le_one_of_mem_steinerDeltoid (chebyshevA2_mem_steinerDeltoid hmem m)
  exact div_le_div_of_nonneg_right hle (norm_nonneg _)

/-- Whenever $0 < \|\lambda_1\| < 1$ and $\lambda / \lambda_1 \in \Delta$,
$p_m(\lambda) \to 0$ as $m \to \infty$ (`chebyacc.tex:278, 292`). -/
theorem tendsto_genChebyshevScalar_zero_of_div_mem_steinerDeltoid
    {μ₁ μ : ℂ} (hpos : 0 < ‖μ₁‖) (hlt : ‖μ₁‖ < 1) (hmem : μ / μ₁ ∈ steinerDeltoid) :
    Tendsto (fun m : ℕ ↦ genChebyshevScalar μ₁ m μ) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_genChebyshevScalar_le_inv_norm hmem m)
    (tendsto_norm_inv_chebyshevA2_inv_zero hpos hlt)

end Papers.arxiv_2504_18465
