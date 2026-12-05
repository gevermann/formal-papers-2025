module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, Clayton McDonald, "Complex
   analytic proofs of two probabilistic theorems", arXiv:2511.03872,
   https://arxiv.org/abs/2511.03872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DomainHardy.Hansen
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Papers.arxiv_2511_03872.PhragmenLindelof

/-!
# Spiral-Like, Star-Like, Convex, and Angular-Wedge Phragmén–Lindelöf Applications

This module formalizes the remaining Section 2 results of Greg Markowsky and Clayton McDonald,
*Complex analytic proofs of two probabilistic theorems* (`arXiv:2511.03872v1`, `main.tex`
lines 267–298) under standard Lean axioms.

We record and repair the monotonicity direction of $\mathcal{A}_{r, W}$ (`main.tex` line 273) with
genuine convex/star-like counterexamples on both $\{z \in \mathbb{C} : \mathrm{Re}\, z > -1\}$ and
$\mathbb{D}$, formalize Theorem 2 (`\label{lamoreau}`, Hansen's Hardy-space characterization for
spiral-like domains), deduce Corollary 2, Corollary 3 and
its convex-domain specialization, and Corollary 4 on symmetric angular wedges
$N_\alpha$, prove sharpness at $p = \pi / \alpha$ via $f_\alpha(z) = \exp(z^{\pi / \alpha})$ for
all $0 < \alpha \le 2\pi$, and give a joint non-vacuity witness on $N_{\pi/2}$.

## Source correspondence

- Arc-measure monotonicity (`main.tex` line 273): `maxAngularArcMeasure_antitone_of_isSpirallike`,
  `tendsto_maxAngularArcMeasure_asymptoticArcMeasure_of_isSpirallike`,
  `not_monotoneOn_maxAngularArcMeasure_halfPlane`,
  `not_monotoneOn_maxAngularArcMeasure_unitBall`.
- Theorem 2 (`\label{lamoreau}`, `main.tex` lines 275–277):
  `inDomainHardySpace_of_isSpirallike_iff`, `inDomainHardySpace_of_isSpirallike_iff_lt_div`,
  `inDomainHardySpace_of_isSpirallike_of_mem_iff`.
- Corollary 2 (`\label{page1}`, `main.tex` lines 281–283): `phragmenLindelof_of_isSpirallike`,
  `phragmenLindelof_of_isSpirallike_lt_div`, `phragmenLindelof_of_isSpirallike_of_mem`.
- Corollary 3 & convex domains (`main.tex` lines 287–291):
  `phragmenLindelof_of_isStarlike`, `phragmenLindelof_of_isStarlike_lt_div`,
  `phragmenLindelof_of_isStarlike_of_mem`, `phragmenLindelof_of_convex`,
  `phragmenLindelof_of_convex_lt_div`.
- Corollary 4 (`\label{edgewedge}`, `main.tex` lines 291–295): `openAngleSector_eq_polar`,
  `phragmenLindelof_openAngleSector`.
- Sharpness (`main.tex` line 297) & non-vacuity: `wedgeSharpnessFun`, `wedgeSharpnessFun_def`,
  `differentiableOn_wedgeSharpnessFun`, `norm_wedgeSharpnessFun_le`,
  `tendsto_norm_wedgeSharpnessFun_frontier`, `limsup_wedgeSharpnessFun_le_one`,
  `unbounded_wedgeSharpnessFun`, `wedgeSharpnessFun_sharp`,
  `not_inDomainHardySpace_openAngleSector_critical`, `phragmenLindelof_nonvacuous_witness`.

## Formalization Notes

- On `main.tex` line 273 (`arXiv:2511.03872v1`), $\mathcal{A}_{r, W}$ is stated as "nondecreasing"
  in $r$ for spiral-like domains; under the inward-spiral definition (`main.tex` line 267), it is
  antitone (nonincreasing) on $(0, \infty)$, as shown by
  `maxAngularArcMeasure_antitone_of_isSpirallike` and the counterexamples
  `not_monotoneOn_maxAngularArcMeasure_halfPlane` and
  `not_monotoneOn_maxAngularArcMeasure_unitBall`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2511_03872

/-! ### Arc-Measure Monotonicity Erratum and Repaired Antitonicity (`main.tex` line 273) -/

/-- **Repaired monotonicity (`main.tex` line 273)**: for a spiral-like set `W` of order
`|σ| < π / 2` around `0`, `r ↦ Complex.maxAngularArcMeasure r W` is antitone on `(0, ∞)`. -/
theorem maxAngularArcMeasure_antitone_of_isSpirallike {W : Set ℂ} {σ : ℝ}
    (hσ : |σ| < Real.pi / 2) (hW : Complex.IsSpirallike W 0 σ) :
    AntitoneOn (fun r ↦ Complex.maxAngularArcMeasure r W) (Set.Ioi (0 : ℝ)) :=
  fun _ hr₁ _ _ hr₁₂ ↦ Complex.maxAngularArcMeasure_antitone hσ hW hr₁ hr₁₂

/-- **Existence of the asymptotic arc measure (`main.tex` line 273)**: for a spiral-like set `W`
of order `|σ| < π / 2` around `0`, `Complex.maxAngularArcMeasure r W → Complex.asymptoticArcMeasure
W` as `r → ∞`. -/
theorem tendsto_maxAngularArcMeasure_asymptoticArcMeasure_of_isSpirallike {W : Set ℂ} {σ : ℝ}
    (hσ : |σ| < Real.pi / 2) (hW : Complex.IsSpirallike W 0 σ) :
    Filter.Tendsto (fun r ↦ Complex.maxAngularArcMeasure r W) Filter.atTop
      (𝓝 (Complex.asymptoticArcMeasure W)) :=
  Complex.tendsto_maxAngularArcMeasure_asymptoticArcMeasure hσ hW

private lemma not_isBounded_of_posReal_mem {W : Set ℂ}
    (hmem : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ W) : ¬ Bornology.IsBounded W := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  have hx : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
  have hle : ‖((max R 0 + 1 : ℝ) : ℂ)‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hR (hmem _ hx)
  rw [Complex.norm_real, Real.norm_of_nonneg hx.le] at hle
  linarith [le_max_left R 0]

/-- **Unbounded counterexample to the "nondecreasing" claim (`main.tex` line 273)**: the open
convex half-plane $W = \{z \in \mathbb{C} : \mathrm{Re}\, z > -1\}$ is unbounded, open, simply
connected, proper, convex, and star-like (spiral-like of order $0$) containing $0$, yet
$\mathcal{A}_{2, W} = 4\pi / 3 < 2\pi = \mathcal{A}_{1, W}$. -/
theorem not_monotoneOn_maxAngularArcMeasure_halfPlane :
    IsOpen {z : ℂ | -1 < z.re} ∧ IsSimplyConnected {z : ℂ | -1 < z.re} ∧
      ({z : ℂ | -1 < z.re} : Set ℂ) ≠ Set.univ ∧ ¬ Bornology.IsBounded {z : ℂ | -1 < z.re} ∧
      Convex ℝ {z : ℂ | -1 < z.re} ∧ (0 : ℂ) ∈ {z : ℂ | -1 < z.re} ∧
      Complex.IsStarlike {z : ℂ | -1 < z.re} 0 ∧ Complex.IsSpirallike {z : ℂ | -1 < z.re} 0 0 ∧
      Complex.maxAngularArcMeasure 2 {z : ℂ | -1 < z.re} <
        Complex.maxAngularArcMeasure 1 {z : ℂ | -1 < z.re} ∧
      ¬ MonotoneOn (fun r ↦ Complex.maxAngularArcMeasure r {z : ℂ | -1 < z.re})
        (Set.Ioi (0 : ℝ)) := by
  have hconv : Convex ℝ {z : ℂ | -1 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have h0 : (0 : ℂ) ∈ {z : ℂ | -1 < z.re} := by simp
  have hstar : Complex.IsStarlike {z : ℂ | -1 < z.re} 0 := Complex.isStarlike_of_convex hconv h0
  have hspi : Complex.IsSpirallike {z : ℂ | -1 < z.re} 0 0 := (Complex.isStarlike_def _ _).mp hstar
  have hne : ({z : ℂ | -1 < z.re} : Set ℂ) ≠ Set.univ := fun h ↦ by
    have hm : (-2 : ℂ) ∈ {z : ℂ | -1 < z.re} := h.symm ▸ mem_univ (-2 : ℂ)
    simp only [mem_ofPred_eq, Complex.neg_re, Complex.re_ofNat] at hm
    norm_num at hm
  have hunbdd : ¬ Bornology.IsBounded {z : ℂ | -1 < z.re} :=
    not_isBounded_of_posReal_mem fun x hx ↦ by
      simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith
  have hlt : Complex.maxAngularArcMeasure 2 {z : ℂ | -1 < z.re} <
      Complex.maxAngularArcMeasure 1 {z : ℂ | -1 < z.re} := by
    rw [Complex.maxAngularArcMeasure_re_gt_neg_one_two,
      Complex.maxAngularArcMeasure_re_gt_neg_one_one]
    linarith [Real.pi_pos]
  refine ⟨isOpen_lt continuous_const Complex.continuous_re,
    Complex.isSimplyConnected_of_isSpirallike_of_mem h0 (by simp [Real.pi_pos]) hspi,
    hne, hunbdd, hconv, h0, hstar, hspi, hlt, fun hmono ↦ not_lt_of_ge
      (hmono (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
        (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (by norm_num)) hlt⟩

/-- **Bounded counterexample to the "nondecreasing" claim (`main.tex` line 273)**: for every
`|σ| < π / 2`, the open unit disc `Metric.ball (0 : ℂ) 1` is open, simply connected, proper,
convex, star-like, and spiral-like of order `σ` containing `0`, yet
$\mathcal{A}_{1, \mathbb{D}} = 0 < 2\pi = \mathcal{A}_{1/2, \mathbb{D}}$. -/
theorem not_monotoneOn_maxAngularArcMeasure_unitBall {σ : ℝ} (hσ : |σ| < Real.pi / 2) :
    IsOpen (Metric.ball (0 : ℂ) 1) ∧ IsSimplyConnected (Metric.ball (0 : ℂ) 1) ∧
      Metric.ball (0 : ℂ) 1 ≠ Set.univ ∧ Convex ℝ (Metric.ball (0 : ℂ) 1) ∧
      (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ Complex.IsStarlike (Metric.ball (0 : ℂ) 1) 0 ∧
      Complex.IsSpirallike (Metric.ball (0 : ℂ) 1) 0 σ ∧
      Complex.maxAngularArcMeasure 1 (Metric.ball (0 : ℂ) 1) <
        Complex.maxAngularArcMeasure (1 / 2) (Metric.ball (0 : ℂ) 1) ∧
      ¬ MonotoneOn (fun r ↦ Complex.maxAngularArcMeasure r (Metric.ball (0 : ℂ) 1))
        (Set.Ioi (0 : ℝ)) := by
  have hconv : Convex ℝ (Metric.ball (0 : ℂ) 1) := convex_ball (0 : ℂ) 1
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hspi : Complex.IsSpirallike (Metric.ball (0 : ℂ) 1) 0 σ :=
    Complex.isSpirallike_ball_zero 1 hσ
  have hne : Metric.ball (0 : ℂ) 1 ≠ Set.univ := fun h ↦ by
    have hm : (2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := h.symm ▸ mem_univ (2 : ℂ)
    rw [mem_ball_zero_iff] at hm
    norm_num at hm
  have hlt : Complex.maxAngularArcMeasure 1 (Metric.ball (0 : ℂ) 1) <
      Complex.maxAngularArcMeasure (1 / 2) (Metric.ball (0 : ℂ) 1) := by
    rw [Complex.maxAngularArcMeasure_ball_zero_of_pos (by norm_num),
      Complex.maxAngularArcMeasure_ball_zero_of_pos (by norm_num)]
    norm_num
    exact Real.pi_pos
  refine ⟨isOpen_ball, Complex.isSimplyConnected_of_isSpirallike_of_mem h0 hσ hspi, hne, hconv,
    h0, Complex.isStarlike_of_convex hconv h0, hspi, hlt, fun hmono ↦ not_lt_of_ge
      (hmono (show (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
        (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (by norm_num)) hlt⟩

/-! ### Theorem 2: Hansen's Hardy-Space Characterization -/

/-- **Theorem 2** (`\label{lamoreau}`, `main.tex` lines 275–277, product form): for an open, simply
connected, proper spiral-like domain `W ⊂ ℂ` of order `|σ| < π / 2` with center `0` and `p > 0`,
`Complex.InDomainHardySpace p W` holds iff
`p * Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi` (valid also when
`Complex.asymptoticArcMeasure W = 0`). -/
theorem inDomainHardySpace_of_isSpirallike_iff {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : Complex.IsSpirallike W 0 σ) (hp : 0 < p) :
    Complex.InDomainHardySpace p W ↔
      p * Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi :=
  Complex.inDomainHardySpace_isSpirallike_iff hW_open hW_sc hW_ne_univ hσ hW_spi hp

/-- **Theorem 2** (`\label{lamoreau}`, `main.tex` lines 275–277, quotient form): when
`0 < Complex.asymptoticArcMeasure W`, `Complex.InDomainHardySpace p W` (`p > 0`) holds iff
`p < Real.pi / (Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2)`. -/
theorem inDomainHardySpace_of_isSpirallike_iff_lt_div {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : Complex.IsSpirallike W 0 σ)
    (hA : 0 < Complex.asymptoticArcMeasure W) (hp : 0 < p) :
    Complex.InDomainHardySpace p W ↔
      p < Real.pi / (Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2) :=
  Complex.inDomainHardySpace_isSpirallike_iff_lt_div hW_open hW_sc hW_ne_univ hσ hW_spi hA hp

/-- **Theorem 2** (`\label{lamoreau}`, `main.tex` lines 275–277, origin-containing form): when
`0 ∈ W`, simple connectivity follows automatically from spiral-likeness of order `|σ| < π / 2`. -/
theorem inDomainHardySpace_of_isSpirallike_of_mem_iff {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (h0 : (0 : ℂ) ∈ W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : Complex.IsSpirallike W 0 σ) (hp : 0 < p) :
    Complex.InDomainHardySpace p W ↔
      p * Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi :=
  Complex.inDomainHardySpace_isSpirallike_of_mem_iff hW_open h0 hW_ne_univ hσ hW_spi hp

/-! ### Corollary 2: Phragmén–Lindelöf for Spiral-Like Domains -/

/-- **Corollary 2** (`\label{page1}`, `main.tex` lines 281–283, product form): Phragmén–Lindelöf
principle on an open, simply connected, proper spiral-like domain `W ⊂ ℂ` of order `|σ| < π / 2`
with center `0`, for any real exponent `p` with
`p * Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi`. -/
theorem phragmenLindelof_of_isSpirallike {W : Set ℂ} {σ p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : Complex.IsSpirallike W 0 σ)
    (hp : p * Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi)
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K := by
  rcases lt_or_ge 0 p with hp0 | hp0
  · exact phragmenLindelof_of_inDomainHardySpace hW_open hW_sc hW_ne_univ
      ((inDomainHardySpace_of_isSpirallike_iff hW_open hW_sc hW_ne_univ hσ hW_spi hp0).mpr hp)
      hf hbdry hgrowth
  · exact phragmenLindelof_simplyConnected hW_open hW_sc hW_ne_univ (by linarith) hf hbdry hgrowth

/-- **Corollary 2** (`\label{page1}`, `main.tex` lines 281–283, quotient form): when
`0 < Complex.asymptoticArcMeasure W`, Corollary 2 holds under
`p < Real.pi / (Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2)`. -/
theorem phragmenLindelof_of_isSpirallike_lt_div {W : Set ℂ} {σ p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : Complex.IsSpirallike W 0 σ)
    (hA : 0 < Complex.asymptoticArcMeasure W)
    (hp : p < Real.pi / (Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2))
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K := by
  have hden : 0 < Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2 :=
    mul_pos hA (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp hσ)))
  exact phragmenLindelof_of_isSpirallike hW_open hW_sc hW_ne_univ hσ hW_spi
    (by rw [mul_assoc]; exact (lt_div_iff₀ hden).mp hp) hf hbdry hgrowth

/-- **Corollary 2** (`\label{page1}`, `main.tex` lines 281–283, origin-containing form): when
`0 ∈ W`, simple connectivity follows automatically from spiral-likeness. -/
theorem phragmenLindelof_of_isSpirallike_of_mem {W : Set ℂ} {σ p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (h0 : (0 : ℂ) ∈ W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : Complex.IsSpirallike W 0 σ)
    (hp : p * Complex.asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi)
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K :=
  phragmenLindelof_of_isSpirallike hW_open
    (Complex.isSimplyConnected_of_isSpirallike_of_mem h0 hσ hW_spi) hW_ne_univ hσ hW_spi hp hf
    hbdry hgrowth

/-! ### Corollary 3: Star-Like and Convex Domains -/

/-- **Corollary 3** (`\label{kristen}`, `main.tex` lines 287–289, product form): `σ = 0`
specialization of Corollary 2 to star-like domains with center `0`. -/
theorem phragmenLindelof_of_isStarlike {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hW_star : Complex.IsStarlike W 0)
    (hp : p * Complex.asymptoticArcMeasure W < Real.pi)
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K :=
  phragmenLindelof_of_isSpirallike (σ := 0) hW_open hW_sc hW_ne_univ
    (by simp [Real.pi_pos]) ((Complex.isStarlike_def W 0).mp hW_star)
    (by simpa [Real.cos_zero] using hp) hf hbdry hgrowth

/-- **Corollary 3** (`\label{kristen}`, `main.tex` lines 287–289, quotient form): when
`0 < Complex.asymptoticArcMeasure W`, the star-like Phragmén–Lindelöf bound holds under
`p < Real.pi / Complex.asymptoticArcMeasure W`. -/
theorem phragmenLindelof_of_isStarlike_lt_div {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hW_star : Complex.IsStarlike W 0) (hA : 0 < Complex.asymptoticArcMeasure W)
    (hp : p < Real.pi / Complex.asymptoticArcMeasure W)
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K :=
  phragmenLindelof_of_isStarlike hW_open hW_sc hW_ne_univ hW_star ((lt_div_iff₀ hA).mp hp) hf hbdry
    hgrowth

/-- **Corollary 3** (`\label{kristen}`, `main.tex` lines 287–289, origin-containing form): an open,
proper star-like domain `W ⊂ ℂ` containing `0` is automatically simply connected. -/
theorem phragmenLindelof_of_isStarlike_of_mem {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (h0 : (0 : ℂ) ∈ W) (hW_ne_univ : W ≠ Set.univ)
    (hW_star : Complex.IsStarlike W 0)
    (hp : p * Complex.asymptoticArcMeasure W < Real.pi)
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K :=
  phragmenLindelof_of_isSpirallike_of_mem (σ := 0) hW_open h0 hW_ne_univ
    (by simp [Real.pi_pos]) ((Complex.isStarlike_def W 0).mp hW_star)
    (by simpa [Real.cos_zero] using hp) hf hbdry hgrowth

/-- **Convex domain specialization (`main.tex` line 291, product form)**: every open, proper convex
domain `W ⊂ ℂ` containing `0` is star-like around `0` and satisfies Corollary 3. -/
theorem phragmenLindelof_of_convex {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (h0 : (0 : ℂ) ∈ W) (hW_ne_univ : W ≠ Set.univ)
    (hp : p * Complex.asymptoticArcMeasure W < Real.pi)
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K :=
  phragmenLindelof_of_isStarlike_of_mem hW_open h0 hW_ne_univ
    (Complex.isStarlike_of_convex hW_conv h0) hp hf hbdry hgrowth

/-- **Convex domain specialization (`main.tex` line 291, quotient form)**: quotient form for open,
proper convex domains `W ⊂ ℂ` containing `0` with `0 < Complex.asymptoticArcMeasure W`. -/
theorem phragmenLindelof_of_convex_lt_div {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (h0 : (0 : ℂ) ∈ W) (hW_ne_univ : W ≠ Set.univ)
    (hA : 0 < Complex.asymptoticArcMeasure W)
    (hp : p < Real.pi / Complex.asymptoticArcMeasure W)
    (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K :=
  phragmenLindelof_of_convex hW_open hW_conv h0 hW_ne_univ ((lt_div_iff₀ hA).mp hp) hf hbdry hgrowth

/-! ### Corollary 4: Symmetric Angular Wedges -/

/-- Polar description of $N_\alpha = \{r e^{i\theta} : r \in (0, \infty),\,
\theta \in (-\alpha / 2, \alpha / 2)\}$ (`main.tex` lines 247, 291) for $\alpha \le 2\pi$. -/
theorem openAngleSector_eq_polar {α : ℝ} (hα : α ≤ 2 * Real.pi) :
    Complex.openAngleSector (-(α / 2)) (α / 2) =
      {z : ℂ | ∃ r > (0 : ℝ), ∃ θ ∈ Set.Ioo (-(α / 2)) (α / 2),
        z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by
  ext z
  simp only [Complex.mem_openAngleSector_iff, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨hz0, hlo, hhi⟩
    exact ⟨‖z‖, norm_pos_iff.mpr hz0, z.arg, ⟨hlo, hhi⟩, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  · rintro ⟨r, hr, θ, ⟨hlo, hhi⟩, rfl⟩
    have hIoc : θ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _), ?_⟩
    rw [Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hr hIoc]
    exact ⟨hlo, hhi⟩

/-- **Corollary 4** (`\label{edgewedge}`, `main.tex` lines 293–295): Phragmén–Lindelöf principle on
the symmetric angular wedge $N_\alpha = \mathrm{Complex.openAngleSector}\,(-\alpha / 2)\,(\alpha /
2)$ for $0 < \alpha \le 2\pi$ and $p < \pi / \alpha$, deduced from Corollary 3 via
`Complex.isStarlike_openAngleSector` and `Complex.asymptoticArcMeasure_openAngleSector`. -/
theorem phragmenLindelof_openAngleSector {α p K : ℝ} {f : ℂ → ℂ}
    (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi) (hp : p < Real.pi / α)
    (hf : DifferentiableOn ℂ f (Complex.openAngleSector (-(α / 2)) (α / 2)))
    (hbdry : ∀ ζ ∈ frontier (Complex.openAngleSector (-(α / 2)) (α / 2)),
      Filter.limsup (fun z ↦ (‖f z‖ : EReal))
        (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ Complex.openAngleSector (-(α / 2)) (α / 2),
      ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ Complex.openAngleSector (-(α / 2)) (α / 2), ‖f z‖ ≤ K := by
  have hA : Complex.asymptoticArcMeasure (Complex.openAngleSector (-(α / 2)) (α / 2)) = α :=
    Complex.asymptoticArcMeasure_openAngleSector hα0 hα
  exact phragmenLindelof_of_isStarlike_lt_div
    (Complex.isOpen_openAngleSector (by linarith))
    (Complex.isSimplyConnected_openAngleSector (by linarith) (by linarith) (by linarith))
    (Complex.openAngleSector_ne_univ _ _)
    (Complex.isStarlike_openAngleSector _ _)
    (hA.symm ▸ hα0) (hA.symm ▸ hp) hf hbdry hgrowth

/-! ### Sharpness Example on $N_\alpha$ (`main.tex` line 297) -/

/-- The classical Phragmén–Lindelöf sharpness function $f_\alpha(z) = \exp(z^{\pi / \alpha})$ on
the symmetric angular wedge $N_\alpha$ (`main.tex` line 297). -/
noncomputable def wedgeSharpnessFun (α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ ((Real.pi / α : ℝ) : ℂ))

/-- Definitional expansion of `wedgeSharpnessFun`. -/
theorem wedgeSharpnessFun_def (α : ℝ) (z : ℂ) :
    wedgeSharpnessFun α z = Complex.exp (z ^ ((Real.pi / α : ℝ) : ℂ)) := by
  rfl

private lemma norm_wedgeSharpnessFun_eq {α : ℝ} (hα0 : 0 < α) {z : ℂ} :
    ‖wedgeSharpnessFun α z‖ =
      Real.exp (‖z‖ ^ (Real.pi / α) * Real.cos ((Real.pi / α) * |z.arg|)) := by
  have hγ : 0 ≤ Real.pi / α := div_nonneg Real.pi_pos.le hα0.le
  rw [wedgeSharpnessFun_def, Complex.norm_exp, Complex.cpow_ofReal_re]
  congr 2
  rw [mul_comm z.arg (Real.pi / α), ← Real.cos_abs ((Real.pi / α) * z.arg), abs_mul,
    abs_of_nonneg hγ]

/-- **Analyticity of the sharpness function**: for $0 < \alpha \le 2\pi$, `wedgeSharpnessFun α` is
holomorphic on $N_\alpha$. -/
theorem differentiableOn_wedgeSharpnessFun {α : ℝ} (hα : α ≤ 2 * Real.pi) :
    DifferentiableOn ℂ (wedgeSharpnessFun α) (Complex.openAngleSector (-(α / 2)) (α / 2)) := by
  rw [show wedgeSharpnessFun α = fun w : ℂ ↦ Complex.exp (w ^ ((Real.pi / α : ℝ) : ℂ)) from
    funext (wedgeSharpnessFun_def α)]
  intro z hz
  have hsp : z ∈ Complex.slitPlane := Complex.openAngleSector_subset_slitPlane (by linarith) hz
  exact (DifferentiableAt.cpow_const differentiableAt_id
    (Complex.mem_slitPlane_iff.mp hsp)).cexp.differentiableWithinAt

/-- **Critical growth bound of the sharpness function**: for $0 < \alpha$,
`‖wedgeSharpnessFun α z‖ ≤ Real.exp (‖z‖ ^ (Real.pi / α))` for every `z : ℂ` (in particular on
$N_\alpha$). -/
theorem norm_wedgeSharpnessFun_le {α : ℝ} (hα0 : 0 < α) (z : ℂ) :
    ‖wedgeSharpnessFun α z‖ ≤ Real.exp (‖z‖ ^ (Real.pi / α)) := by
  rw [norm_wedgeSharpnessFun_eq hα0]
  refine Real.exp_le_exp.mpr ?_
  calc ‖z‖ ^ (Real.pi / α) * Real.cos ((Real.pi / α) * |z.arg|)
      ≤ ‖z‖ ^ (Real.pi / α) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.rpow_nonneg (norm_nonneg z) _)
    _ = ‖z‖ ^ (Real.pi / α) := mul_one _

private lemma abs_arg_eq_arccos_re_div_norm {z : ℂ} (hz : z ≠ 0) :
    |z.arg| = Real.arccos (z.re / ‖z‖) := by
  have hcos : Real.cos |z.arg| = z.re / ‖z‖ := by
    rw [Real.cos_abs, Complex.cos_arg hz]
  rw [← hcos, Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]

private lemma tendsto_abs_arg_of_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) :
    Filter.Tendsto (fun z : ℂ ↦ |z.arg|) (𝓝 ζ) (𝓝 |ζ.arg|) := by
  have hcont : ContinuousAt (fun z : ℂ ↦ Real.arccos (z.re / ‖z‖)) ζ :=
    Real.continuous_arccos.continuousAt.comp
      (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hζ))
  have hlim : Filter.Tendsto (fun z : ℂ ↦ Real.arccos (z.re / ‖z‖)) (𝓝 ζ) (𝓝 |ζ.arg|) := by
    simpa [abs_arg_eq_arccos_re_div_norm hζ] using hcont.tendsto
  refine hlim.congr' ?_
  filter_upwards [isOpen_ne.mem_nhds hζ] with z hz
  exact (abs_arg_eq_arccos_re_div_norm hz).symm

/-- **Boundary modulus limit of the sharpness function**: for every $0 < \alpha \le 2\pi$ and every
$\zeta \in \partial N_\alpha$ (including $\zeta = 0$ and the negative real ray when
$\alpha = 2\pi$), `‖wedgeSharpnessFun α z‖ → 1` along `𝓝[N_α] ζ`. -/
theorem tendsto_norm_wedgeSharpnessFun_frontier {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ frontier (Complex.openAngleSector (-(α / 2)) (α / 2))) :
    Filter.Tendsto (fun z ↦ ‖wedgeSharpnessFun α z‖)
      (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) (𝓝 1) := by
  have hγ_pos : 0 < Real.pi / α := div_pos Real.pi_pos hα0
  have hopen : IsOpen (Complex.openAngleSector (-(α / 2)) (α / 2)) :=
    Complex.isOpen_openAngleSector (by linarith)
  have hneBot : (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hζ.1
  have hnot_mem : ζ ∉ Complex.openAngleSector (-(α / 2)) (α / 2) := by
    rw [frontier, hopen.interior_eq] at hζ
    exact hζ.2
  have hre_zero : Filter.Tendsto
      (fun z : ℂ ↦ ‖z‖ ^ (Real.pi / α) * Real.cos ((Real.pi / α) * |z.arg|))
      (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) (𝓝 0) := by
    by_cases hζ0 : ζ = 0
    · subst hζ0
      have hpow0 : Filter.Tendsto (fun z : ℂ ↦ ‖z‖ ^ (Real.pi / α))
          (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] (0 : ℂ)) (𝓝 0) := by
        have h1 : Filter.Tendsto (fun z : ℂ ↦ ‖z‖ ^ (Real.pi / α)) (𝓝 (0 : ℂ))
            (𝓝 ((‖(0 : ℂ)‖) ^ (Real.pi / α))) :=
          (continuous_norm.continuousAt.rpow_const (Or.inr hγ_pos.le)).tendsto
        rw [norm_zero, Real.zero_rpow hγ_pos.ne'] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hpow0
      filter_upwards [self_mem_nhdsWithin] with z _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
      calc ‖z‖ ^ (Real.pi / α) * |Real.cos ((Real.pi / α) * |z.arg|)|
          ≤ ‖z‖ ^ (Real.pi / α) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
              (Real.rpow_nonneg (norm_nonneg z) _)
        _ = ‖z‖ ^ (Real.pi / α) := mul_one _
    · have harg_lim : Filter.Tendsto (fun z : ℂ ↦ |z.arg|)
          (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) (𝓝 |ζ.arg|) :=
        (tendsto_abs_arg_of_ne_zero hζ0).mono_left nhdsWithin_le_nhds
      have harg_le : |ζ.arg| ≤ α / 2 := le_of_tendsto harg_lim <| by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (abs_lt.mpr (Complex.mem_openAngleSector_iff.mp hz).2).le
      have harg_eq : |ζ.arg| = α / 2 := by
        refine le_antisymm harg_le ?_
        by_contra hlt; push Not at hlt
        exact hnot_mem (Complex.mem_openAngleSector_iff.mpr ⟨hζ0, abs_lt.mp hlt⟩)
      have hpow_lim : Filter.Tendsto (fun z : ℂ ↦ ‖z‖ ^ (Real.pi / α))
          (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) (𝓝 (‖ζ‖ ^ (Real.pi / α))) :=
        ((continuous_norm.continuousAt.rpow_const (Or.inr hγ_pos.le)).tendsto).mono_left
          nhdsWithin_le_nhds
      have hmul : Filter.Tendsto (fun z : ℂ ↦ (Real.pi / α) * |z.arg|)
          (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) (𝓝 (Real.pi / 2)) := by
        have hval : (Real.pi / α) * |ζ.arg| = Real.pi / 2 := by
          rw [harg_eq]; field_simp [hα0.ne']
        simpa [hval] using harg_lim.const_mul (Real.pi / α)
      have hcos_lim : Filter.Tendsto (fun z : ℂ ↦ Real.cos ((Real.pi / α) * |z.arg|))
          (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) (𝓝 0) := by
        simpa [Function.comp_def, Real.cos_pi_div_two] using
          Real.continuous_cos.continuousAt.tendsto.comp hmul
      simpa using hpow_lim.mul hcos_lim
  have hexp_lim : Filter.Tendsto
      (fun z : ℂ ↦ Real.exp (‖z‖ ^ (Real.pi / α) * Real.cos ((Real.pi / α) * |z.arg|)))
      (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hre_zero
  exact hexp_lim.congr (fun z ↦ (norm_wedgeSharpnessFun_eq hα0).symm)

/-- **Boundary limsup bound of the sharpness function**: for every $0 < \alpha \le 2\pi$ and
$\zeta \in \partial N_\alpha$, $\limsup_{z \to \zeta,\, z \in N_\alpha} \|f_\alpha(z)\| \le 1$. -/
theorem limsup_wedgeSharpnessFun_le_one {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi) :
    ∀ ζ ∈ frontier (Complex.openAngleSector (-(α / 2)) (α / 2)),
      Filter.limsup (fun z ↦ (‖wedgeSharpnessFun α z‖ : EReal))
        (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) ≤ ((1 : ℝ) : EReal) := by
  intro ζ hζ
  rw [limsup_norm_le_iff]
  intro ε hε
  have hlim := tendsto_norm_wedgeSharpnessFun_frontier hα0 hα hζ
  filter_upwards [hlim.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))] with z hz
  exact le_of_lt hz

/-- **Unboundedness of the sharpness function**: for $0 < \alpha$, `wedgeSharpnessFun α` is
unbounded on $N_\alpha$. -/
theorem unbounded_wedgeSharpnessFun {α : ℝ} (hα0 : 0 < α) :
    ∀ M : ℝ, ∃ z ∈ Complex.openAngleSector (-(α / 2)) (α / 2), M < ‖wedgeSharpnessFun α z‖ := by
  intro M
  let t : ℝ := max M 0 + 1
  have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_right M 0]
  have hMt : M < t := by dsimp [t]; linarith [le_max_left M 0]
  let r : ℝ := t ^ (α / Real.pi)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
  refine ⟨(r : ℂ), ?_, ?_⟩
  · rw [Complex.mem_openAngleSector_iff, Complex.arg_ofReal_of_nonneg hr_pos.le]
    exact ⟨Complex.ofReal_ne_zero.mpr hr_pos.ne', by linarith, by linarith⟩
  · rw [norm_wedgeSharpnessFun_eq hα0, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.arg_ofReal_of_nonneg hr_pos.le, abs_zero, mul_zero, Real.cos_zero, mul_one]
    have hpow : r ^ (Real.pi / α) = t := by
      dsimp [r]
      rw [← Real.rpow_mul ht_pos.le,
        show α / Real.pi * (Real.pi / α) = 1 by field_simp [hα0.ne', Real.pi_ne_zero],
        Real.rpow_one]
    rw [hpow]
    linarith [Real.add_one_le_exp t]

/-- **Bundled sharpness theorem (`main.tex` line 297)**: for $0 < \alpha \le 2\pi$,
`wedgeSharpnessFun α` is holomorphic on $N_\alpha$, satisfies the critical growth bound with
$C = 1$, $p = \pi / \alpha$ and boundary limsup $\le 1$ on $\partial N_\alpha$, yet is unbounded
on $N_\alpha$. -/
theorem wedgeSharpnessFun_sharp {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi) :
    DifferentiableOn ℂ (wedgeSharpnessFun α) (Complex.openAngleSector (-(α / 2)) (α / 2)) ∧
      (∀ z ∈ Complex.openAngleSector (-(α / 2)) (α / 2),
        ‖wedgeSharpnessFun α z‖ ≤ 1 * Real.exp (1 * ‖z‖ ^ (Real.pi / α))) ∧
      (∀ ζ ∈ frontier (Complex.openAngleSector (-(α / 2)) (α / 2)),
        Filter.limsup (fun z ↦ (‖wedgeSharpnessFun α z‖ : EReal))
          (𝓝[Complex.openAngleSector (-(α / 2)) (α / 2)] ζ) ≤ ((1 : ℝ) : EReal)) ∧
      (∀ M : ℝ, ∃ z ∈ Complex.openAngleSector (-(α / 2)) (α / 2),
        M < ‖wedgeSharpnessFun α z‖) :=
  ⟨differentiableOn_wedgeSharpnessFun hα,
    fun z _ ↦ by simpa using norm_wedgeSharpnessFun_le hα0 z,
    limsup_wedgeSharpnessFun_le_one hα0 hα,
    unbounded_wedgeSharpnessFun hα0⟩

/-- **Critical Hardy-space failure on $N_\alpha$**: for $0 < \alpha \le 2\pi$,
`Complex.openAngleSector (-(α / 2)) (α / 2)` does not belong to
`Complex.InDomainHardySpace (Real.pi / α)`. -/
theorem not_inDomainHardySpace_openAngleSector_critical {α : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi) :
    ¬ Complex.InDomainHardySpace (Real.pi / α) (Complex.openAngleSector (-(α / 2)) (α / 2)) := by
  rw [Complex.inDomainHardySpace_openAngleSector_iff hα0 hα (div_pos Real.pi_pos hα0)]
  exact lt_irrefl _

/-! ### Joint Non-Vacuity Witness -/

private lemma abs_sin_eq_sin_abs_of_le_pi {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |Real.sin θ| = Real.sin |θ| := by
  rcases le_or_gt 0 θ with h0 | h0
  · have hle : θ ≤ Real.pi := by rwa [abs_of_nonneg h0] at hθ
    rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hle)]
  · have hpos : 0 ≤ -θ := by linarith
    have hle : -θ ≤ Real.pi := by rwa [abs_of_neg h0] at hθ
    rw [abs_of_neg h0, ← abs_neg (Real.sin θ), ← Real.sin_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos hle)]

private lemma openAngleSector_quarter_pi_eq :
    Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4) = {z : ℂ | |z.im| < z.re} := by
  ext z
  simp only [Complex.mem_openAngleSector_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hz0, hlo, hhi⟩
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have habs_lt : |z.arg| < Real.pi / 4 := abs_lt.mpr ⟨hlo, hhi⟩
    have hsin_lt_cos : Real.sin |z.arg| < Real.cos |z.arg| := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.strictMonoOn_sin
        ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [abs_nonneg z.arg]⟩ (by linarith)
    have him : |z.im| = ‖z‖ * Real.sin |z.arg| := by
      have hs := Complex.sin_arg z
      rw [eq_div_iff hnorm_pos.ne'] at hs
      rw [show z.im = ‖z‖ * Real.sin z.arg by linarith, abs_mul, abs_of_pos hnorm_pos,
        abs_sin_eq_sin_abs_of_le_pi (Complex.abs_arg_le_pi z)]
    have hre : z.re = ‖z‖ * Real.cos |z.arg| := by
      have hc := Complex.cos_arg hz0
      rw [eq_div_iff hnorm_pos.ne'] at hc
      rw [Real.cos_abs]; linarith
    rw [him, hre]
    exact mul_lt_mul_of_pos_left hsin_lt_cos hnorm_pos
  · intro hlt
    have hre_pos : 0 < z.re := lt_of_le_of_lt (abs_nonneg z.im) hlt
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hre_pos
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hcos_eq : Real.cos |z.arg| = z.re / ‖z‖ := by rw [Real.cos_abs, Complex.cos_arg hz0]
    have hsin_eq : Real.sin |z.arg| = |z.im| / ‖z‖ := by
      rw [← abs_sin_eq_sin_abs_of_le_pi (Complex.abs_arg_le_pi z), Complex.sin_arg, abs_div,
        abs_of_pos hnorm_pos]
    have hcos_pos : 0 < Real.cos |z.arg| := by rw [hcos_eq]; exact div_pos hre_pos hnorm_pos
    have habs_lt_half : |z.arg| < Real.pi / 2 := by
      by_contra hge; push Not at hge
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [Complex.abs_arg_le_pi z])
      linarith
    have hsin_lt : Real.sin |z.arg| < Real.sin (Real.pi / 2 - |z.arg|) := by
      rw [Real.sin_pi_div_two_sub, hsin_eq, hcos_eq]
      exact div_lt_div_of_pos_right hlt hnorm_pos
    have habs_lt : |z.arg| < Real.pi / 4 := by
      by_contra hge; push Not at hge
      have hle : Real.sin (Real.pi / 2 - |z.arg|) ≤ Real.sin |z.arg| :=
        Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [abs_nonneg z.arg]⟩
          ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], habs_lt_half.le⟩ (by linarith)
      linarith
    exact ⟨hz0, abs_lt.mp habs_lt⟩

/-- **Joint non-vacuity witness**: on the unbounded, open, simply connected, proper, convex, and
star-like angular sector $N_{\pi/2} = \{z \in \mathbb{C} : |\mathrm{Im}\, z| < \mathrm{Re}\, z\}$
with `p = 1 / 4` and `K = 1`, the non-constant holomorphic function `f z = (z + 1)⁻¹` jointly
satisfies all hypotheses of Theorem 1 and Corollaries 1–4. -/
theorem phragmenLindelof_nonvacuous_witness :
    IsOpen (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) ∧
      IsSimplyConnected (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) ∧
      Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4) ≠ Set.univ ∧
      ¬ Bornology.IsBounded (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) ∧
      Convex ℝ (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) ∧
      Complex.IsStarlike (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) 0 ∧
      Complex.IsSpirallike (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) 0 0 ∧
      Complex.asymptoticArcMeasure (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) =
        Real.pi / 2 ∧
      Complex.InDomainHardySpace (1 / 4) (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) ∧
      (1 / 4 : ℝ) < 1 / 2 ∧ (1 / 4 : ℝ) < Real.pi / (Real.pi / 2) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ (z + 1)⁻¹)
        (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)) ∧
      (∃ z₁ ∈ Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4),
        ∃ z₂ ∈ Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4),
          (z₁ + 1)⁻¹ ≠ (z₂ + 1)⁻¹) ∧
      (∀ ζ ∈ frontier (Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)),
        Filter.limsup (fun z : ℂ ↦ (‖(z + 1)⁻¹‖ : EReal))
          (𝓝[Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)] ζ) ≤ ((1 : ℝ) : EReal)) ∧
      (∃ C > 0, ∀ z ∈ Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4),
        ‖(z + 1)⁻¹‖ ≤ C * Real.exp (C * ‖z‖ ^ (1 / 4 : ℝ))) ∧
      (∀ z ∈ Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4), ‖(z + 1)⁻¹‖ ≤ 1) := by
  let W : Set ℂ := Complex.openAngleSector (-(Real.pi / 4)) (Real.pi / 4)
  have hW_eq : W = {z : ℂ | |z.im| < z.re} := openAngleSector_quarter_pi_eq
  have hW_sector : W = Complex.openAngleSector (-((Real.pi / 2) / 2)) ((Real.pi / 2) / 2) := by
    dsimp [W]; ring_nf
  have hconv : Convex ℝ W := by
    rw [hW_eq]
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
    calc |a * x.im + b * y.im|
        ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
      _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * x.re + b * y.re := by rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have hunbdd : ¬ Bornology.IsBounded W :=
    not_isBounded_of_posReal_mem fun x hx ↦ by
      rw [hW_eq]
      simp only [mem_ofPred_eq, Complex.ofReal_im, abs_zero, Complex.ofReal_re]
      exact hx
  have hstar : Complex.IsStarlike W 0 := Complex.isStarlike_openAngleSector _ _
  have hA : Complex.asymptoticArcMeasure W = Real.pi / 2 := by
    rw [hW_sector]
    exact Complex.asymptoticArcMeasure_openAngleSector (by positivity) (by linarith [Real.pi_pos])
  have hdiv_lt : (1 / 4 : ℝ) < Real.pi / (Real.pi / 2) := by
    have : Real.pi / (Real.pi / 2) = 2 := by field_simp [Real.pi_ne_zero]
    linarith
  have hHp : Complex.InDomainHardySpace (1 / 4) W := by
    rw [hW_sector, Complex.inDomainHardySpace_openAngleSector_iff (by positivity)
      (by linarith [Real.pi_pos]) (by norm_num)]
    exact hdiv_lt
  have hre_pos : ∀ z ∈ W, 0 < z.re := fun z hz ↦ by
    rw [hW_eq] at hz; exact lt_of_le_of_lt (abs_nonneg z.im) hz
  have hadd_ne : ∀ z ∈ W, z + 1 ≠ 0 := fun z hz heq ↦ by
    have hre : (z + 1).re = 0 := by rw [heq, Complex.zero_re]
    simp only [Complex.add_re, Complex.one_re] at hre
    linarith [hre_pos z hz]
  have hle_one : ∀ z ∈ W, ‖(z + 1)⁻¹‖ ≤ 1 := fun z hz ↦ by
    rw [norm_inv]
    have h1 : (1 : ℝ) ≤ (z + 1).re := by
      simp only [Complex.add_re, Complex.one_re]; linarith [hre_pos z hz]
    exact inv_le_one_of_one_le₀ (h1.trans (Complex.re_le_norm (z + 1)))
  have hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z : ℂ ↦ (‖(z + 1)⁻¹‖ : EReal)) (𝓝[W] ζ) ≤ ((1 : ℝ) : EReal) := by
    intro ζ _
    rw [limsup_norm_le_iff]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin] with z hz
    linarith [hle_one z hz]
  refine ⟨Complex.isOpen_openAngleSector (by linarith [Real.pi_pos]),
    Complex.isSimplyConnected_openAngleSector (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Complex.openAngleSector_ne_univ _ _, hunbdd, hconv, hstar,
    (Complex.isStarlike_def W 0).mp hstar, hA, hHp, by norm_num, hdiv_lt,
    (differentiableOn_id.add (differentiableOn_const (1 : ℂ))).inv hadd_ne,
    ⟨1, by rw [openAngleSector_quarter_pi_eq]; simp,
      2, by rw [openAngleSector_quarter_pi_eq]; simp, by norm_num⟩,
    hbdry, ⟨1, zero_lt_one, fun z hz ↦ by
      have hexp : 1 ≤ Real.exp (1 * ‖z‖ ^ (1 / 4 : ℝ)) := Real.one_le_exp (by positivity)
      linarith [hle_one z hz]⟩,
    hle_one⟩

end Papers.arxiv_2511_03872
