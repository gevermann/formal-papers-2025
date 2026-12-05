module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Svetlik, "A Strengthening of the
   Harnack Inequality", arXiv:2501.09880 (v1), https://arxiv.org/abs/2501.09880. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09880.BeardonCarne
public import Papers.arxiv_2501_09880.ExtremalExamples
public import Papers.arxiv_2501_09880.HalfPlaneMethod

/-!
# A Strengthening of the Harnack Inequality on the Unit Disc

This module proves the main theorem and comparison corollaries of Marek Svetlik,
"A Strengthening of the Harnack Inequality", `arXiv:2501.09880v1`, under standard Lean axioms.

For every positive harmonic function $u : \mathbb{U} \to (0, +\infty)$ on the open unit disc
$\mathbb{U} = \{z \in \mathbb{C} : |z| < 1\}$ and every $z \in \mathbb{U}$, combining the
half-plane method (`associatedHolomorphic`), the Beardon–Carne strengthening of the Schwarz–Pick
inequality (`beardon_carne_right`), and the right-half-plane hyperbolic disc enclosure yields
$$
  \left(\frac{1 + |z|^2}{1 - |z|^2} +
    \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}\right)^{-1}
  \le \frac{u(z)}{u(0)}
  \le \frac{1 + |z|^2}{1 - |z|^2} +
    \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}.
$$
Since $|\nabla u(0)| \le 2 u(0)$ (`norm_gradient_zero_le_two_mul`), this two-sided estimate
implies the classical Harnack inequality $(1 - |z|)/(1 + |z|) \le u(z)/u(0) \le (1 + |z|)/(1 - |z|)$
and is strictly sharper at every $z \in \mathbb{U} \setminus \{0\}$ whenever $u$ is not the real
part of a conformal isomorphism from $\mathbb{U}$ onto $\mathbb{K}$. Moreover, for every gradient
ratio parameter $c = |\nabla u(0)| / (2 u(0)) \in [0, 1]$, the extremal positive harmonic functions
`extremalUpper c` and `extremalLower c` attain the upper and lower bounds along $[0, 1)$.

## Main declarations

* `Papers.arxiv_2501_09880.norm_hyperbolicDeriv_associatedHolomorphic_zero`,
  `Papers.arxiv_2501_09880.hyperbolicDist_associatedHolomorphic_zero_le_log`,
  `Papers.arxiv_2501_09880.associatedHolomorphic_mem_hyperbolicClosedDisc`,
  `Papers.arxiv_2501_09880.mem_Icc_mul_zero_of_harmonicOnNhd`: intermediate proof steps for the
  associated holomorphic lift $f : \mathbb{U} \to \mathbb{K}$, including
  $|f^h(0)| = |\nabla u(0)| / (2 u(0))$, equation `\label{Proof:fla2}`, hyperbolic closed-disc
  membership, and equation `\label{Proof:fla3}`.
* `Papers.arxiv_2501_09880.strengthened_harnack_inequality`,
  `Papers.arxiv_2501_09880.strengthened_harnack_lower`,
  `Papers.arxiv_2501_09880.strengthened_harnack_upper`: the strengthened Harnack inequality
  `\label{HarnackIneqTheoremSvIneq}`.
* `Papers.arxiv_2501_09880.strengthened_harnack_upper_le_classical`,
  `Papers.arxiv_2501_09880.classical_le_strengthened_harnack_lower`,
  `Papers.arxiv_2501_09880.harnack_inequality`,
  `Papers.arxiv_2501_09880.strengthened_harnack_upper_lt_classical_iff`: comparison inequalities
  `\label{glava3:HarnackIneqSvRemarkI1}` and `\label{glava3:HarnackIneqSvRemarkI2}`, deduction of
  the classical Harnack inequality `\label{HarnackIneqTheoremIneq}`, and characterization of strict
  improvement.
* `Papers.arxiv_2501_09880.isGreatest_strengthened_harnack_upper_of_mem_Ico`,
  `Papers.arxiv_2501_09880.isLeast_strengthened_harnack_lower_of_mem_Ico`,
  `Papers.arxiv_2501_09880.exists_nonconstant_strict_strengthened_harnack`: sharpness of both
  bounds via `extremalUpper` and `extremalLower` for every $c \in [0, 1]$ and concrete strict
  improvement over classical Harnack on a non-constant non-conformal-isomorphism witness.

## Source correspondence

* `main.tex` lines 65–69, equation `\label{HarnackIneqTheoremIneq}`: `harnack_inequality`.
* `main.tex` lines 73–79, `\label{MainTheorem}` and equation `\label{HarnackIneqTheoremSvIneq}`:
  `strengthened_harnack_inequality`, `strengthened_harnack_lower`, `strengthened_harnack_upper`.
* `main.tex` lines 81–89, equations `\label{glava3:HarnackIneqSvRemarkI1}` and
  `\label{glava3:HarnackIneqSvRemarkI2}`: `strengthened_harnack_upper_le_classical`,
  `classical_le_strengthened_harnack_lower`, `strengthened_harnack_upper_lt_classical_iff`.
* `main.tex` lines 291–314, equations `\label{Proof:fla2}` and `\label{Proof:fla3}`:
  `norm_hyperbolicDeriv_associatedHolomorphic_zero`,
  `hyperbolicDist_associatedHolomorphic_zero_le_log`,
  `associatedHolomorphic_mem_hyperbolicClosedDisc`, `mem_Icc_mul_zero_of_harmonicOnNhd`.

## Formalization Notes

None in this module (see `Papers.arxiv_2501_09880.BeardonCarne` and
`README.md#formalization-notes` for the
subscript note on `\label{BeardonCarne:Inequality}`).
-/

public section

namespace Papers.arxiv_2501_09880

/-! ### Associated Holomorphic Lift Estimates in the Proof of the Main Result -/

/-- For a positive harmonic function `u` on the open unit disc, the normalized origin gradient
parameter `‖gradient u 0‖ / (2 * u 0)` lies in `[0, 1]`. -/
theorem norm_gradient_zero_div_two_mul_mem_Icc {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) :
    ‖gradient u 0‖ / (2 * u 0) ∈ Set.Icc (0 : ℝ) 1 := by
  have hu0 : 0 < u 0 := hpos 0 (by simp)
  refine ⟨div_nonneg (norm_nonneg _) (by positivity), ?_⟩
  rw [div_le_one (by positivity)]
  exact norm_gradient_zero_le_two_mul hu hpos

/-- For a positive harmonic function `u` on the open unit disc, the hyperbolic derivative of
`associatedHolomorphic u` from `Metric.ball 0 1` into `rightHalfPlane` at `0` has norm
`‖gradient u 0‖ / (2 * u 0)`. -/
theorem norm_hyperbolicDeriv_associatedHolomorphic_zero {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) :
    ‖hyperbolicDeriv (Metric.ball (0 : ℂ) 1) rightHalfPlane (associatedHolomorphic u) 0‖ =
      ‖gradient u 0‖ / (2 * u 0) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hu0 : 0 < u 0 := hpos 0 h0
  have hf0_mem : associatedHolomorphic u 0 ∈ rightHalfPlane :=
    mapsTo_associatedHolomorphic_rightHalfPlane hpos h0
  rw [norm_hyperbolicDeriv isSimplyConnectedHyperbolicDomain_ball_zero_one h0,
    hyperbolicDensity_rightHalfPlane hf0_mem, associatedHolomorphic_zero, Complex.ofReal_re,
    norm_deriv_associatedHolomorphic_eq_norm_gradient hu h0,
    hyperbolicDensity_ball_zero_one h0]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one]
  have hu0_ne : u 0 ≠ 0 := hu0.ne'
  field_simp

/-- Beardon–Carne distance bound at the origin for the associated holomorphic lift
(`main.tex` equation `\label{Proof:fla2}`): for every positive harmonic function `u` on the open
unit disc and every `z ∈ Metric.ball 0 1`,
$$
  d_{\mathbb{K}}(f(z), f(0)) \le
    \log\left(\cosh d_{\mathbb{U}}(z, 0) +
      \frac{|\nabla u(0)|}{2 u(0)} \sinh d_{\mathbb{U}}(z, 0)\right).
$$ -/
theorem hyperbolicDist_associatedHolomorphic_zero_le_log {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hyperbolicDist rightHalfPlane (associatedHolomorphic u z) (associatedHolomorphic u 0) ≤
      Real.log (Real.cosh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0) +
        (‖gradient u 0‖ / (2 * u 0)) *
          Real.sinh (hyperbolicDist (Metric.ball (0 : ℂ) 1) z 0)) := by
  have hbc := beardon_carne_right
    isSimplyConnectedHyperbolicDomain_ball_zero_one
    isSimplyConnectedHyperbolicDomain_rightHalfPlane
    (differentiableOn_associatedHolomorphic hu)
    (mapsTo_associatedHolomorphic_rightHalfPlane hpos)
    hz (by simp : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1)
  rwa [norm_hyperbolicDeriv_associatedHolomorphic_zero hu hpos] at hbc

/-- Right-half-plane hyperbolic closed-disc enclosure for `associatedHolomorphic u z`: setting
`c = ‖gradient u 0‖ / (2 * u 0)` and `R = ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖)`, `associatedHolomorphic
u z` belongs to `hyperbolicClosedDisc rightHalfPlane (u 0 : ℂ) (2 * Real.artanh R)`. -/
theorem associatedHolomorphic_mem_hyperbolicClosedDisc {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let c : ℝ := ‖gradient u 0‖ / (2 * u 0)
    associatedHolomorphic u z ∈
      hyperbolicClosedDisc rightHalfPlane (u 0 : ℂ)
        (2 * Real.artanh (‖(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)‖)) := by
  intro c
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := norm_gradient_zero_div_two_mul_mem_Icc hu hpos
  obtain ⟨hmem, heq, -⟩ := norm_mul_discAut_ofReal_mem_Ico hc hz
  have hnorm : ‖(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)‖ =
      ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) := by
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hmem.1]
  rw [mem_hyperbolicClosedDisc_iff]
  refine ⟨mapsTo_associatedHolomorphic_rightHalfPlane hpos hz, ?_⟩
  rw [← associatedHolomorphic_zero (u := u), hnorm,
    ← log_cosh_add_mul_sinh_hyperbolicDist_ball_eq_two_artanh hc hz]
  exact hyperbolicDist_associatedHolomorphic_zero_le_log hu hpos hz

/-- Interval enclosure for `u z` in terms of `|z| φ_c(|z|)` (`main.tex` equation
`\label{Proof:fla3}`): for every positive harmonic function `u` on the open unit disc and every
`z ∈ Metric.ball 0 1`, with `c = ‖gradient u 0‖ / (2 * u 0)` and
`r = ‖(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)‖`,
$$
  u(z) \in \left[\frac{1 - r}{1 + r} u(0), \frac{1 + r}{1 - r} u(0)\right].
$$ -/
theorem mem_Icc_mul_zero_of_harmonicOnNhd {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let c : ℝ := ‖gradient u 0‖ / (2 * u 0)
    let r : ℝ := ‖(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)‖
    u z ∈ Set.Icc ((1 - r) / (1 + r) * u 0) ((1 + r) / (1 - r) * u 0) := by
  intro c r
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := norm_gradient_zero_div_two_mul_mem_Icc hu hpos
  have hu0 : 0 < u 0 := hpos 0 (by simp)
  obtain ⟨hmem, heq, -⟩ := norm_mul_discAut_ofReal_mem_Ico hc hz
  have hr_eq : r = ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) := by
    dsimp only [r]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hmem.1]
  have hr_ico : r ∈ Set.Ico (0 : ℝ) 1 := hr_eq ▸ hmem
  have hdisc := associatedHolomorphic_mem_hyperbolicClosedDisc hu hpos hz
  have hre := re_mem_Icc_of_mem_hyperbolicClosedDisc_rightHalfPlane_of_mem_Ico hu0 hr_ico hdisc
  rwa [associatedHolomorphic_re hz] at hre

/-! ### The Strengthened Harnack Inequality and Comparison with Classical Harnack -/

/-- Strictly positive lower bound `≥ 1` for the strengthened Harnack upper factor
`(1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2))` on the open unit
disc whenever `u 0 > 0`. -/
theorem one_le_strengthened_harnack_factor {u : ℂ → ℝ} {z : ℂ}
    (hu0 : 0 < u 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 ≤ (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
      ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : 1 ≤ (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    rw [one_le_div hden]
    nlinarith [sq_nonneg ‖z‖]
  have h2 : 0 ≤ ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) :=
    mul_nonneg (div_nonneg (norm_nonneg _) hu0.le) (div_nonneg (norm_nonneg z) hden.le)
  linarith

/-- **Strengthened Harnack Inequality** (`\label{MainTheorem}`, equation
`\label{HarnackIneqTheoremSvIneq}`): for every harmonic function $u : \mathbb{U} \to (0, +\infty)$
on the open unit disc and every $z \in \mathbb{U}$,
$$
  \left(\frac{1 + |z|^2}{1 - |z|^2} +
    \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}\right)^{-1}
  \le \frac{u(z)}{u(0)}
  \le \frac{1 + |z|^2}{1 - |z|^2} +
    \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}.
$$ -/
theorem strengthened_harnack_inequality {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)))⁻¹ ≤ u z / u 0 ∧
      u z / u 0 ≤
        (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
          ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) := by
  let c : ℝ := ‖gradient u 0‖ / (2 * u 0)
  let r : ℝ := ‖(‖z‖ : ℂ) * discAut (c : ℂ) (‖z‖ : ℂ)‖
  have hc : c ∈ Set.Icc (0 : ℝ) 1 := norm_gradient_zero_div_two_mul_mem_Icc hu hpos
  have hu0 : 0 < u 0 := hpos 0 (by simp)
  obtain ⟨hmem, heq, -⟩ := norm_mul_discAut_ofReal_mem_Ico hc hz
  have hr_eq : r = ‖z‖ * (‖z‖ + c) / (1 + c * ‖z‖) := by
    dsimp only [r]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hmem.1]
  have hden_c : 1 + c * ‖z‖ ≠ 0 := by nlinarith [hc.1, norm_nonneg z]
  have hu0_ne : u 0 ≠ 0 := hu0.ne'
  have h1z_ne : 1 - ‖z‖ ^ 2 ≠ 0 := by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hupper_eq : (1 + r) / (1 - r) =
      (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) := by
    rw [hr_eq, one_add_div_one_sub_norm_mul_discAut hden_c]
    dsimp only [c]
    field_simp
  have hlower_eq : (1 - r) / (1 + r) =
      ((1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)))⁻¹ := by
    rw [← hupper_eq, inv_div]
  obtain ⟨hlo, hhi⟩ := mem_Icc_mul_zero_of_harmonicOnNhd hu hpos hz
  change (1 - r) / (1 + r) * u 0 ≤ u z at hlo
  change u z ≤ (1 + r) / (1 - r) * u 0 at hhi
  rw [hlower_eq] at hlo
  rw [hupper_eq] at hhi
  exact ⟨(le_div_iff₀ hu0).mpr hlo, (div_le_iff₀ hu0).mpr hhi⟩

/-- Lower bound projection of `strengthened_harnack_inequality`. -/
theorem strengthened_harnack_lower {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)))⁻¹ ≤ u z / u 0 :=
  (strengthened_harnack_inequality hu hpos hz).1

/-- Upper bound projection of `strengthened_harnack_inequality`. -/
theorem strengthened_harnack_upper {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    u z / u 0 ≤
      (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) :=
  (strengthened_harnack_inequality hu hpos hz).2

/-- Upper comparison inequality (`main.tex` equation `\label{glava3:HarnackIneqSvRemarkI1}`):
for every positive harmonic function `u` on `Metric.ball 0 1` and every `z ∈ Metric.ball 0 1`,
$$
  \frac{1 + |z|^2}{1 - |z|^2} + \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}
  \le \frac{1 + |z|}{1 - |z|}.
$$ -/
theorem strengthened_harnack_upper_le_classical {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) ≤
      (1 + ‖z‖) / (1 - ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hu0 : 0 < u 0 := hpos 0 (by simp)
  have hgrad : ‖gradient u 0‖ / u 0 ≤ 2 := by
    rw [div_le_iff₀ hu0]
    linarith [norm_gradient_zero_le_two_mul hu hpos]
  have hden_sq : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_add : 1 + ‖z‖ ≠ 0 := by linarith [norm_nonneg z]
  have hterm : ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) ≤
      2 * (‖z‖ / (1 - ‖z‖ ^ 2)) :=
    mul_le_mul_of_nonneg_right hgrad (div_nonneg (norm_nonneg z) hden_sq.le)
  have hid : (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (‖z‖ / (1 - ‖z‖ ^ 2)) =
      (1 + ‖z‖) / (1 - ‖z‖) := by
    have hsum : (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (‖z‖ / (1 - ‖z‖ ^ 2)) =
        ((1 + ‖z‖) * (1 + ‖z‖)) / ((1 - ‖z‖) * (1 + ‖z‖)) := by
      rw [← mul_div_assoc, ← add_div]
      congr 1 <;> ring
    rw [hsum, mul_div_mul_right _ _ h1z_add]
  linarith

/-- Lower comparison inequality (`main.tex` equation `\label{glava3:HarnackIneqSvRemarkI2}`):
for every positive harmonic function `u` on `Metric.ball 0 1` and every `z ∈ Metric.ball 0 1`,
$$
  \frac{1 - |z|}{1 + |z|} \le
    \left(\frac{1 + |z|^2}{1 - |z|^2} +
      \frac{|\nabla u(0)|}{u(0)} \frac{|z|}{1 - |z|^2}\right)^{-1}.
$$ -/
theorem classical_le_strengthened_harnack_lower {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤
      ((1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)))⁻¹ := by
  have hu0 : 0 < u 0 := hpos 0 (by simp)
  have hpos_fac : 0 < (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
      ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) :=
    lt_of_lt_of_le one_pos (one_le_strengthened_harnack_factor hu0 hz)
  have hinv_eq : (1 - ‖z‖) / (1 + ‖z‖) = ((1 + ‖z‖) / (1 - ‖z‖))⁻¹ := (inv_div _ _).symm
  rw [hinv_eq]
  exact inv_anti₀ hpos_fac (strengthened_harnack_upper_le_classical hu hpos hz)

/-- Classical Harnack inequality (`main.tex` equation `\label{HarnackIneqTheoremIneq}`) deduced as a
corollary of the strengthened Harnack inequality (`strengthened_harnack_inequality`) and the
comparison bounds (`strengthened_harnack_upper_le_classical`,
`classical_le_strengthened_harnack_lower`). -/
theorem harnack_inequality {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ u z / u 0 ∧ u z / u 0 ≤ (1 + ‖z‖) / (1 - ‖z‖) :=
  ⟨(classical_le_strengthened_harnack_lower hu hpos hz).trans
      (strengthened_harnack_lower hu hpos hz),
    (strengthened_harnack_upper hu hpos hz).trans
      (strengthened_harnack_upper_le_classical hu hpos hz)⟩

/-- Exact characterization of when the strengthened Harnack upper bound is strictly smaller than the
classical Harnack upper bound: for a positive harmonic function `u` on `Metric.ball 0 1` and
`z ∈ Metric.ball 0 1`, strict inequality holds if and only if `z ≠ 0` and `u` is not the real part
of a conformal isomorphism from `Metric.ball 0 1` onto `rightHalfPlane`. -/
theorem strengthened_harnack_upper_lt_classical_iff {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1))
    (hpos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < u w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) <
      (1 + ‖z‖) / (1 - ‖z‖) ↔
      z ≠ 0 ∧ ¬ ∃ f : ℂ → ℂ, IsConformalIso f (Metric.ball (0 : ℂ) 1) rightHalfPlane ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, u w = (f w).re := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hu0 : 0 < u 0 := hpos 0 (by simp)
  have hden_sq : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_add : 1 + ‖z‖ ≠ 0 := by linarith [norm_nonneg z]
  have hid : (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (‖z‖ / (1 - ‖z‖ ^ 2)) =
      (1 + ‖z‖) / (1 - ‖z‖) := by
    have hsum : (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) + 2 * (‖z‖ / (1 - ‖z‖ ^ 2)) =
        ((1 + ‖z‖) * (1 + ‖z‖)) / ((1 - ‖z‖) * (1 + ‖z‖)) := by
      rw [← mul_div_assoc, ← add_div]
      congr 1 <;> ring
    rw [hsum, mul_div_mul_right _ _ h1z_add]
  rw [← hid, add_lt_add_iff_left]
  have hgrad_le : ‖gradient u 0‖ / u 0 ≤ 2 := by
    rw [div_le_iff₀ hu0]
    linarith [norm_gradient_zero_le_two_mul hu hpos]
  constructor
  · intro hlt
    have hzne : z ≠ 0 := by
      rintro rfl
      simp at hlt
    refine ⟨hzne, ?_⟩
    rintro ⟨f, hf, huf⟩
    have heq0 := norm_gradient_eq_two_mul_div_of_re_isConformalIso hf huf
      (by simp : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      div_one] at heq0
    have hdiv2 : ‖gradient u 0‖ / u 0 = 2 := by
      rw [heq0, mul_div_cancel_right₀ 2 hu0.ne']
    rw [hdiv2] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hzne, hnotiso⟩
    have hz_pos : 0 < ‖z‖ / (1 - ‖z‖ ^ 2) := div_pos (norm_pos_iff.mpr hzne) hden_sq
    have hgrad_ne : ‖gradient u 0‖ / u 0 ≠ 2 := by
      intro heq2
      apply hnotiso
      have heq0 : ‖gradient u 0‖ = 2 * u 0 / (1 - ‖(0 : ℂ)‖ ^ 2) := by
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
          div_one]
        exact (div_eq_iff hu0.ne').mp heq2
      exact exists_isConformalIso_re_eq_of_norm_gradient_eq hu hpos (by simp) heq0
    exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hgrad_le hgrad_ne) hz_pos

/-! ### Sharpness and Intended-Domain Non-Vacuity Benchmarks -/

/-- Sharpness of the strengthened Harnack upper bound across all normalized gradient parameters
$c \in [0, 1]$ and radial points $x \in [0, 1)$: among all positive harmonic functions $u$ on
$\mathbb{U}$ with $|\nabla u(0)| / u(0) = 2c$, the maximum of $u(x) / u(0)$ is
$(1 + x^2) / (1 - x^2) + 2c x / (1 - x^2)$, attained by `extremalUpper c`. -/
theorem isGreatest_strengthened_harnack_upper_of_mem_Ico {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest
      {q : ℝ | ∃ u : ℂ → ℝ,
        InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) ∧
        ‖gradient u 0‖ / u 0 = 2 * c ∧
        q = u (x : ℂ) / u 0}
      ((1 + x ^ 2) / (1 - x ^ 2) + 2 * c * (x / (1 - x ^ 2))) := by
  constructor
  · refine ⟨extremalUpper c, harmonicOnNhd_extremalUpper hc,
      fun _ hz ↦ extremalUpper_pos hc hz, ?_, ?_⟩
    · rw [norm_gradient_extremalUpper_zero hc, extremalUpper_zero, div_one]
    · rw [extremalUpper_div_zero_eq hc hx, norm_gradient_extremalUpper_zero hc,
        extremalUpper_zero, div_one]
  · rintro _ ⟨u, hu, hpos, hgrad, rfl⟩
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact hx.2
    have hnorm : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    have hup := strengthened_harnack_upper hu hpos hx_ball
    rwa [hnorm, hgrad] at hup

/-- Sharpness of the strengthened Harnack lower bound across all normalized gradient parameters
$c \in [0, 1]$ and radial points $x \in [0, 1)$: among all positive harmonic functions $u$ on
$\mathbb{U}$ with $|\nabla u(0)| / u(0) = 2c$, the minimum of $u(x) / u(0)$ is
$((1 + x^2) / (1 - x^2) + 2c x / (1 - x^2))^{-1}$, attained by `extremalLower c`. -/
theorem isLeast_strengthened_harnack_lower_of_mem_Ico {c x : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsLeast
      {q : ℝ | ∃ u : ℂ → ℝ,
        InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < u z) ∧
        ‖gradient u 0‖ / u 0 = 2 * c ∧
        q = u (x : ℂ) / u 0}
      (((1 + x ^ 2) / (1 - x ^ 2) + 2 * c * (x / (1 - x ^ 2)))⁻¹) := by
  constructor
  · refine ⟨extremalLower c, harmonicOnNhd_extremalLower hc,
      fun _ hz ↦ extremalLower_pos hc hz, ?_, ?_⟩
    · rw [norm_gradient_extremalLower_zero hc, extremalLower_zero, div_one]
    · rw [extremalLower_div_zero_eq hc hx, norm_gradient_extremalLower_zero hc,
        extremalLower_zero, div_one]
  · rintro _ ⟨u, hu, hpos, hgrad, rfl⟩
    have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact hx.2
    have hnorm : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    have hlo := strengthened_harnack_lower hu hpos hx_ball
    rwa [hnorm, hgrad] at hlo

/-- Non-vacuity and strict improvement witness on a non-constant, non-conformal-isomorphism
positive harmonic function: for $u = \mathrm{extremalUpper}(1/2)$ and $z = 1/2$, $u$ is harmonic and
strictly positive on $\mathbb{U}$ with $0 < |\nabla u(0)| < 2 u(0)$, attains the strengthened upper
bound $u(1/2) / u(0) = 7/3$, and strictly improves upon the classical Harnack upper bound $3$. -/
theorem exists_nonconstant_strict_strengthened_harnack :
    ∃ (u : ℂ → ℝ) (z : ℂ),
      InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < u w) ∧
      0 < ‖gradient u 0‖ ∧ ‖gradient u 0‖ < 2 * u 0 ∧
      z ∈ Metric.ball (0 : ℂ) 1 ∧ z ≠ 0 ∧
      u z / u 0 =
        (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
          ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) ∧
      (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
          ‖gradient u 0‖ / u 0 * (‖z‖ / (1 - ‖z‖ ^ 2)) <
        (1 + ‖z‖) / (1 - ‖z‖) := by
  have hc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hx : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hz : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨extremalUpper (1 / 2), ((1 / 2 : ℝ) : ℂ),
    harmonicOnNhd_extremalUpper hc, fun _ hw ↦ extremalUpper_pos hc hw, ?_, ?_,
    hz, by norm_num, extremalUpper_div_zero_eq_norm hc hx, ?_⟩
  · rw [norm_gradient_extremalUpper_zero hc]; norm_num
  · rw [norm_gradient_extremalUpper_zero hc, extremalUpper_zero]; norm_num
  · rw [norm_gradient_extremalUpper_zero hc, extremalUpper_zero,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num

end Papers.arxiv_2501_09880
