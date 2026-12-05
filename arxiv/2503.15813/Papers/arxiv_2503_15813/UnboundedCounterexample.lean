module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import Papers.arxiv_2503_15813.NeumannSpectrum

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Unbounded Lipschitz Counterexample for Gaussian Neumann Eigenvalues

This module constructs an explicit two-dimensional unbounded Lipschitz domain
$$\Omega = \{(x, y) \in \mathbb{R}^2 : |y| < w(x)\}$$
under standard Lean axioms, showing that on unbounded connected origin-symmetric Lipschitz domains
with $0 < \gamma_2(\Omega) < 1$, the Gaussian Sobolev embedding
$H^1(\Omega, d\gamma_2) \hookrightarrow L^2(\Omega, d\gamma_2)$ need not be compact and every
Courant–Fischer variational Neumann eigenvalue $\mu_k(\Omega)$ can vanish.

Specifically, the profile $w : \mathbb{R} \to \mathbb{R}$ is an even, $1$-Lipschitz function
satisfying $0 < w(x) \le \tfrac{1}{2}$ everywhere, alternating along $10$-periodic cells
$[10n, 10(n + 1)]$ between exponentially thin necks of half-height
$w(x) \le \tfrac{1}{4} e^{-32n}$ on $[10n, 10n + 1] \cup [10n + 4, 10n + 5]$ and unit-length rooms
of half-height $w(x) = \tfrac{1}{2}$ on $[10n + 2, 10n + 3]$. Piecewise-linear cutoff functions
supported on disjoint cells $[10n, 10n + 5]$ have Rayleigh quotients bounded by $2 e^{5 - 2n}$,
forcing $\mu_k(\Omega) = 0$ for every $k \in \mathbb{N}$ and ruling out compactness of
`GaussianH1.valueL 2 beadedStripDomain`.

## Main declarations

* `Papers.arxiv_2503_15813.beadedStripWidth`: explicit even $1$-Lipschitz width profile
  $w : \mathbb{R} \to (0, \tfrac{1}{2}]$.
* `Papers.arxiv_2503_15813.beadedStripDomain`: the planar open beaded strip
  $\{(x, y) \in \mathbb{R}^2 : |y| < w(x)\}$.
* `Papers.arxiv_2503_15813.beadedStripDomain_nonempty`,
  `Papers.arxiv_2503_15813.beadedStripDomain_isPreconnected`,
  `Papers.arxiv_2503_15813.beadedStripDomain_symm`,
  `Papers.arxiv_2503_15813.beadedStripDomain_isLipschitzDomain`,
  `Papers.arxiv_2503_15813.beadedStripDomain_gaussianMeasure_lt_one`: geometric and Gaussian
  measure properties of `beadedStripDomain`.
* `Papers.arxiv_2503_15813.beadedStripDomain_neumannEigenvalue_eq_zero`,
  `Papers.arxiv_2503_15813.beadedStripDomain_not_isCompactOperator`,
  `Papers.arxiv_2503_15813.exists_unbounded_lipschitz_counterexample`: vanishing of all
  variational Neumann eigenvalues and non-compactness of the Gaussian Sobolev embedding.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 1 (standing spectral
  discreteness discussion on lines 206–210 and Theorem 1 for unbounded centrally symmetric
  Lipschitz domains).

## Formalization Notes

* `main.tex` lines 206–210 states that the Gaussian Neumann problem has discrete eigenvalues
  $0 = \mu_0(\Omega) < \mu_1(\Omega) \le \cdots \to +\infty$ on any connected Lipschitz domain
  $\Omega \subset \mathbb{R}^m$, and Theorem 1 allows $\Omega$ to be unbounded provided it is
  centrally symmetric. On `beadedStripDomain` ($m = 2$), all standing and symmetry hypotheses hold,
  yet `GaussianH1.valueL 2 beadedStripDomain` is not compact and
  `neumannEigenvalue 2 beadedStripDomain k = 0` for all $k \in \mathbb{N}$ (in particular
  $\mu_1(\Omega) = 0$). Both statements hold once boundedness (or compact resolvent) is assumed;
  see `exists_neumannEigenbasis_of_isBounded` and `MainTheorem.lean`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. The Even $1$-Lipschitz Beaded-Strip Profile -/

section WidthProfile

private lemma lipschitzWith_max {α : Type*} [PseudoMetricSpace α] {K : ℝ≥0} {f g : α → ℝ}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) :
    LipschitzWith K (fun x ↦ max (f x) (g x)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [Real.dist_eq]
    exact (abs_max_sub_max_le_max (f x) (g x) (f y) (g y)).trans
      (max_le (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
        (by simpa [Real.dist_eq] using hg.dist_le_mul x y))

private lemma lipschitzWith_min {α : Type*} [PseudoMetricSpace α] {K : ℝ≥0} {f g : α → ℝ}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) :
    LipschitzWith K (fun x ↦ min (f x) (g x)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [Real.dist_eq]
    exact (abs_min_sub_min_le_max (f x) (g x) (f y) (g y)).trans
      (max_le (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
        (by simpa [Real.dist_eq] using hg.dist_le_mul x y))

private def roomBump (t : ℝ) : ℝ :=
  max 0 (min (1 / 2) (min (t - 1) (4 - t)))

private lemma roomBump_le_half (t : ℝ) : roomBump t ≤ 1 / 2 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma roomBump_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : roomBump t = 0 := by
  dsimp [roomBump]
  have h1 : min (t - 1) (4 - t) ≤ 0 := (min_le_left _ _).trans (by linarith)
  have h2 : min (1 / 2) (min (t - 1) (4 - t)) ≤ 0 := (min_le_right _ _).trans h1
  exact max_eq_left h2

private lemma roomBump_eq_zero_of_four_le {t : ℝ} (ht : 4 ≤ t) : roomBump t = 0 := by
  dsimp [roomBump]
  have h1 : min (t - 1) (4 - t) ≤ 0 := (min_le_right _ _).trans (by linarith)
  have h2 : min (1 / 2) (min (t - 1) (4 - t)) ≤ 0 := (min_le_right _ _).trans h1
  exact max_eq_left h2

private lemma roomBump_eq_half {t : ℝ} (ht1 : 2 ≤ t) (ht2 : t ≤ 3) : roomBump t = 1 / 2 := by
  dsimp [roomBump]
  have h1 : 1 / 2 ≤ min (t - 1) (4 - t) := le_min (by linarith) (by linarith)
  rw [min_eq_left h1]
  norm_num

private lemma lipschitzWith_one_roomBump : LipschitzWith 1 roomBump := by
  have h0 : LipschitzWith 1 (fun _ : ℝ ↦ (0 : ℝ)) := (LipschitzWith.const 0).weaken zero_le
  have hhalf : LipschitzWith 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) :=
    (LipschitzWith.const (1 / 2)).weaken zero_le
  have hleft : LipschitzWith 1 (fun t : ℝ ↦ t - 1) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]
  have hright : LipschitzWith 1 (fun t : ℝ ↦ 4 - t) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show 4 - x - (4 - y) = y - x by ring, abs_sub_comm]
  exact lipschitzWith_max h0 (lipschitzWith_min hhalf (lipschitzWith_min hleft hright))

private def periodicRoomsPos (u : ℝ) : ℝ :=
  roomBump (Int.fract (u / 10) * 10)

private lemma periodicRoomsPos_eq_on_block (k : ℤ) {u : ℝ}
    (hu1 : 10 * (k : ℝ) ≤ u) (hu2 : u ≤ 10 * ((k : ℝ) + 1)) :
    periodicRoomsPos u = roomBump (u - 10 * (k : ℝ)) := by
  rcases lt_or_eq_of_le hu2 with hlt | rfl
  · have hfr : Int.fract (u / 10) = (u - 10 * (k : ℝ)) / 10 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
    dsimp [periodicRoomsPos]
    rw [hfr]
    congr 1
    ring
  · have hdiv : 10 * ((k : ℝ) + 1) / 10 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    dsimp [periodicRoomsPos]
    rw [hdiv, Int.fract_intCast, zero_mul, roomBump_eq_zero_of_le_one (by norm_num)]
    exact (roomBump_eq_zero_of_four_le (by linarith)).symm

private lemma periodicRoomsPos_mul_ten (k : ℤ) : periodicRoomsPos (10 * (k : ℝ)) = 0 := by
  rw [periodicRoomsPos_eq_on_block k le_rfl (by linarith), sub_self]
  exact roomBump_eq_zero_of_le_one (by norm_num)

private lemma lipschitzWith_one_periodicRoomsPos : LipschitzWith 1 periodicRoomsPos := by
  suffices hle : ∀ x y : ℝ, x ≤ y → |periodicRoomsPos x - periodicRoomsPos y| ≤ y - x by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hle x y hxy
    · rw [abs_sub_comm (periodicRoomsPos x), abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle y x hyx
  intro x y hxy
  let k : ℤ := ⌊x / 10⌋
  let m : ℤ := ⌊y / 10⌋
  have hkx1 : 10 * (k : ℝ) ≤ x := by linarith [Int.floor_le (x / 10)]
  have hkx2 : x ≤ 10 * ((k : ℝ) + 1) := by linarith [(Int.lt_floor_add_one (x / 10)).le]
  have hmy1 : 10 * (m : ℝ) ≤ y := by linarith [Int.floor_le (y / 10)]
  have hmy2 : y ≤ 10 * ((m : ℝ) + 1) := by linarith [(Int.lt_floor_add_one (y / 10)).le]
  have hkm : k ≤ m := Int.floor_mono (by linarith)
  rcases eq_or_lt_of_le hkm with h_eq | h_lt
  · rw [periodicRoomsPos_eq_on_block k hkx1 hkx2,
      periodicRoomsPos_eq_on_block k (h_eq ▸ hmy1) (h_eq ▸ hmy2)]
    have hlip := lipschitzWith_one_roomBump.dist_le_mul (x - 10 * (k : ℝ)) (y - 10 * (k : ℝ))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    refine hlip.trans ?_
    rw [show x - 10 * (k : ℝ) - (y - 10 * (k : ℝ)) = x - y by ring, abs_sub_comm,
      abs_of_nonneg (by linarith)]
  · have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h_lt
    have hx_bound : |periodicRoomsPos x| ≤ 10 * ((k : ℝ) + 1) - x := by
      have hz : periodicRoomsPos (10 * ((k : ℝ) + 1)) = 0 := by
        simpa [Int.cast_add, Int.cast_one] using periodicRoomsPos_mul_ten (k + 1)
      rw [← sub_zero (periodicRoomsPos x), ← hz,
        periodicRoomsPos_eq_on_block k hkx1 hkx2,
        periodicRoomsPos_eq_on_block k (by linarith) le_rfl]
      have hlip := lipschitzWith_one_roomBump.dist_le_mul (x - 10 * (k : ℝ))
        (10 * ((k : ℝ) + 1) - 10 * (k : ℝ))
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      refine hlip.trans ?_
      rw [show x - 10 * (k : ℝ) - (10 * ((k : ℝ) + 1) - 10 * (k : ℝ)) =
          x - 10 * ((k : ℝ) + 1) by ring, abs_sub_comm, abs_of_nonneg (by linarith)]
    have hy_bound : |periodicRoomsPos y| ≤ y - 10 * (m : ℝ) := by
      have hz : periodicRoomsPos (10 * (m : ℝ)) = 0 := periodicRoomsPos_mul_ten m
      rw [← sub_zero (periodicRoomsPos y), ← hz,
        periodicRoomsPos_eq_on_block m hmy1 hmy2,
        periodicRoomsPos_eq_on_block m le_rfl (by linarith)]
      have hlip := lipschitzWith_one_roomBump.dist_le_mul (y - 10 * (m : ℝ))
        (10 * (m : ℝ) - 10 * (m : ℝ))
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      refine hlip.trans ?_
      rw [sub_self, sub_zero, abs_of_nonneg (by linarith)]
    exact (abs_sub _ _).trans ((add_le_add hx_bound hy_bound).trans (by linarith))

private def baseEnvelope (x : ℝ) : ℝ :=
  (1 / 4) * Real.exp (-(32 / 10) * |x|)

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  suffices hord : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ v - u by
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hord a b ha hab
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hord b a hb hba
  intro u v hu huv
  have hle : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hprod : Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (u - v)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    have hexp_arg : -u + (u - v) = -v := by ring
    rw [hexp_arg]
  have h1 : 1 - Real.exp (u - v) ≤ v - u := by linarith [Real.add_one_le_exp (u - v)]
  have h2 : 0 ≤ 1 - Real.exp (u - v) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [hprod]
  exact (mul_le_mul_of_nonneg_right h3 h2).trans (by linarith)

private lemma lipschitzWith_one_baseEnvelope : LipschitzWith 1 baseEnvelope := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, baseEnvelope]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hexp := abs_exp_neg_sub_le (a := (32 / 10) * |x|) (b := (32 / 10) * |y|)
    (by positivity) (by positivity)
  have h1 : abs ((32 / 10) * |x| - (32 / 10) * |y|) ≤ (32 / 10) * |x - y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32 / 10)]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by norm_num)
  calc
    1 / 4 * |Real.exp (-(32 / 10) * |x|) - Real.exp (-(32 / 10) * |y|)|
      = 1 / 4 * |Real.exp (-((32 / 10) * |x|)) - Real.exp (-((32 / 10) * |y|))| := by ring_nf
    _ ≤ 1 / 4 * abs ((32 / 10) * |x| - (32 / 10) * |y|) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 1 / 4 * ((32 / 10) * |x - y|) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ |x - y| := by linarith [abs_nonneg (x - y)]

/-- Explicit even $1$-Lipschitz width profile $w : \mathbb{R} \to (0, \tfrac{1}{2}]$ alternating
between exponentially thin necks and unit-length rooms of half-height $\tfrac{1}{2}$. -/
@[expose] def beadedStripWidth (x : ℝ) : ℝ :=
  max ((1 / 4) * Real.exp (-(32 / 10) * |x|))
    (max 0 (min (1 / 2) (min (Int.fract (|x| / 10) * 10 - 1) (4 - Int.fract (|x| / 10) * 10))))

/-- Definitional unfolding of `beadedStripWidth`. -/
theorem beadedStripWidth_def (x : ℝ) :
    beadedStripWidth x =
      max ((1 / 4) * Real.exp (-(32 / 10) * |x|))
        (max 0 (min (1 / 2)
          (min (Int.fract (|x| / 10) * 10 - 1) (4 - Int.fract (|x| / 10) * 10)))) := rfl

private lemma beadedStripWidth_eq_aux (x : ℝ) :
    beadedStripWidth x = max (baseEnvelope x) (periodicRoomsPos |x|) := rfl

/-- `beadedStripWidth` is an even function. -/
@[simp]
theorem beadedStripWidth_even (x : ℝ) : beadedStripWidth (-x) = beadedStripWidth x := by
  simp [beadedStripWidth_def]

/-- `beadedStripWidth` is strictly positive everywhere. -/
theorem beadedStripWidth_pos (x : ℝ) : 0 < beadedStripWidth x := by
  rw [beadedStripWidth_eq_aux]
  exact lt_of_lt_of_le (by dsimp [baseEnvelope]; positivity) (le_max_left _ _)

/-- `beadedStripWidth` is bounded above by `1 / 2` everywhere. -/
theorem beadedStripWidth_le_half (x : ℝ) : beadedStripWidth x ≤ 1 / 2 := by
  rw [beadedStripWidth_eq_aux]
  refine max_le ?_ (roomBump_le_half _)
  dsimp [baseEnvelope]
  have hexp : Real.exp (-(32 / 10) * |x|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
  linarith

/-- `beadedStripWidth` is globally `1`-Lipschitz. -/
theorem beadedStripWidth_lipschitzWith_one : LipschitzWith 1 beadedStripWidth := by
  have habs : LipschitzWith 1 (fun x : ℝ ↦ |x|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  have hper : LipschitzWith (1 * 1) (periodicRoomsPos ∘ fun x : ℝ ↦ |x|) :=
    lipschitzWith_one_periodicRoomsPos.comp habs
  rw [mul_one] at hper
  exact lipschitzWith_max lipschitzWith_one_baseEnvelope hper

private lemma beadedStripWidth_le_on_left_neck (n : ℕ) {x : ℝ}
    (hx1 : 10 * (n : ℝ) ≤ x) (hx2 : x ≤ 10 * (n : ℝ) + 1) :
    beadedStripWidth x ≤ (1 / 4) * Real.exp (-32 * (n : ℝ)) := by
  rw [beadedStripWidth_eq_aux]
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_nonneg hx0,
    periodicRoomsPos_eq_on_block (n : ℤ) (by simpa using hx1) (by push_cast; linarith),
    roomBump_eq_zero_of_le_one (by push_cast; linarith)]
  refine max_le ?_ (by positivity)
  dsimp [baseEnvelope]
  rw [abs_of_nonneg hx0]
  have hexp : Real.exp (-(32 / 10) * x) ≤ Real.exp (-32 * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma beadedStripWidth_le_on_right_neck (n : ℕ) {x : ℝ}
    (hx1 : 10 * (n : ℝ) + 4 ≤ x) (hx2 : x ≤ 10 * (n : ℝ) + 5) :
    beadedStripWidth x ≤ (1 / 4) * Real.exp (-32 * (n : ℝ)) := by
  rw [beadedStripWidth_eq_aux]
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_nonneg hx0,
    periodicRoomsPos_eq_on_block (n : ℤ) (by push_cast; linarith) (by push_cast; linarith),
    roomBump_eq_zero_of_four_le (by push_cast; linarith)]
  refine max_le ?_ (by positivity)
  dsimp [baseEnvelope]
  rw [abs_of_nonneg hx0]
  have hexp : Real.exp (-(32 / 10) * x) ≤ Real.exp (-32 * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma beadedStripWidth_eq_half_on_room (n : ℕ) {x : ℝ}
    (hx1 : 10 * (n : ℝ) + 2 ≤ x) (hx2 : x ≤ 10 * (n : ℝ) + 3) :
    beadedStripWidth x = 1 / 2 := by
  refine le_antisymm (beadedStripWidth_le_half x) ?_
  rw [beadedStripWidth_eq_aux]
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_nonneg hx0,
    periodicRoomsPos_eq_on_block (n : ℤ) (by push_cast; linarith) (by push_cast; linarith),
    roomBump_eq_half (by push_cast; linarith) (by push_cast; linarith)]
  exact le_max_right _ _

end WidthProfile

/-! ### 2. The Planar Beaded-Strip Domain and Geometric Properties -/

section DomainGeometry

/-- The unbounded two-dimensional beaded-strip domain
$\Omega = \{(x, y) \in \mathbb{R}^2 : |y| < w(x)\}$. -/
@[expose] def beadedStripDomain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p : EuclideanSpace ℝ (Fin 2) | |p 1| < beadedStripWidth (p 0)}
  is_open' := isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
    (beadedStripWidth_lipschitzWith_one.continuous.comp (PiLp.continuous_apply 2 _ 0))

/-- Membership characterization for `beadedStripDomain`. -/
@[simp]
theorem mem_beadedStripDomain_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ beadedStripDomain ↔ |p 1| < beadedStripWidth (p 0) :=
  Iff.rfl

private def mkPt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma mkPt2_zero (x y : ℝ) : mkPt2 x y 0 = x := rfl

@[simp]
private lemma mkPt2_one (x y : ℝ) : mkPt2 x y 1 = y := rfl

/-- `beadedStripDomain` is nonempty (it contains the origin). -/
theorem beadedStripDomain_nonempty :
    (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, by simp [beadedStripWidth_pos 0]⟩

/-- `beadedStripDomain` is symmetric with respect to the origin. -/
theorem beadedStripDomain_symm : ∀ x ∈ beadedStripDomain, -x ∈ beadedStripDomain := by
  intro x hx
  change |(-x) 1| < beadedStripWidth ((-x) 0)
  simpa using hx

/-- `beadedStripDomain` is unbounded in $\mathbb{R}^2$. -/
theorem beadedStripDomain_not_isBounded :
    ¬ Bornology.IsBounded (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let x : ℝ := max R 0 + 1
  have hmem : mkPt2 x 0 ∈ (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    change |mkPt2 x 0 1| < beadedStripWidth (mkPt2 x 0 0)
    simp [beadedStripWidth_pos]
  have hle : |x| ≤ ‖mkPt2 x 0‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mkPt2 x 0) 0
  have hbound := hle.trans (hR _ hmem)
  have hx_pos : 0 < x := by positivity
  rw [abs_of_pos hx_pos] at hbound
  linarith [le_max_left R 0]

/-- `beadedStripDomain` is preconnected (hence connected). -/
theorem beadedStripDomain_isPreconnected :
    IsPreconnected (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 = 0}
  let V : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ {p | p 0 = x ∧ |p 1| < beadedStripWidth x}
  have hH_conv : Convex ℝ H := by
    intro p hp q hq a b _ _ _
    change p 1 = 0 at hp
    change q 1 = 0 at hq
    change (a • p + b • q) 1 = 0
    simp [hp, hq]
  have hV_conv : ∀ x : ℝ, Convex ℝ (V x) := by
    intro x p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp.1, hq.1]
      rw [← add_mul, hab, one_mul]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        |a * p 1 + b * q 1| ≤ |a * p 1| + |b * q 1| := abs_add_le _ _
        _ = a * |p 1| + b * |q 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * beadedStripWidth x + b * beadedStripWidth x := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1
            simpa using hq.2
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
              (mul_le_mul_of_nonneg_left hq.2.le hb)
        _ = beadedStripWidth x := by rw [← add_mul, hab, one_mul]
  have hS_conn : ∀ x : ℝ, IsPreconnected (H ∪ V x) := fun x ↦
    IsPreconnected.union (mkPt2 x 0) (by simp [H])
      ⟨rfl, by simp [beadedStripWidth_pos x]⟩ hH_conv.isPreconnected (hV_conv x).isPreconnected
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ x : ℝ, (H ∪ V x) :=
    mem_iInter.mpr fun _ ↦ Or.inl (by simp [H])
  have hunion_eq : (⋃ x : ℝ, (H ∪ V x)) =
      (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨x, hp | ⟨rfl, hp⟩⟩
      · change p 1 = 0 at hp
        change |p 1| < beadedStripWidth (p 0)
        simp [hp, beadedStripWidth_pos]
      · exact hp
    · intro hp
      exact ⟨p 0, Or.inr ⟨rfl, hp⟩⟩
  rw [← hunion_eq]
  exact isPreconnected_iUnion ⟨0, hzero_mem⟩ hS_conn

/-- `beadedStripDomain` has positive Gaussian measure. -/
theorem beadedStripDomain_gaussianMeasure_pos :
    0 < gaussianMeasure 2 (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  beadedStripDomain.isOpen.measure_pos (gaussianMeasure 2) beadedStripDomain_nonempty

/-- `beadedStripDomain` has Gaussian measure strictly less than `1`. -/
theorem beadedStripDomain_gaussianMeasure_lt_one :
    gaussianMeasure 2 (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) < 1 := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | 1 / 2 < p 1}
  have hU_open : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hU_ne : U.Nonempty := ⟨mkPt2 0 1, by change (1 / 2 : ℝ) < 1; norm_num⟩
  have hU_pos : 0 < gaussianMeasure 2 U := hU_open.measure_pos (gaussianMeasure 2) hU_ne
  have hdisj : Disjoint (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) U := by
    rw [Set.disjoint_left]
    intro p hpΩ hpU
    change 1 / 2 < p 1 at hpU
    have h1 : |p 1| < 1 / 2 :=
      lt_of_lt_of_le hpΩ (beadedStripWidth_le_half (p 0))
    linarith [le_abs_self (p 1)]
  have hadd : gaussianMeasure 2 (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) +
      gaussianMeasure 2 U ≤ 1 := by
    rw [← measure_union hdisj hU_open.measurableSet, ← measure_univ (μ := gaussianMeasure 2)]
    exact measure_mono (subset_univ _)
  exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top _ _) hU_pos.ne') hadd

private def flipNormalEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) where
  toFun z := WithLp.toLp 2 (-z.fst, z.snd)
  invFun z := WithLp.toLp 2 (-z.fst, z.snd)
  left_inv z := by apply WithLp.ofLp_injective 2; ext <;> simp
  right_inv z := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_add' z w := by apply WithLp.ofLp_injective 2; ext <;> simp [add_comm]
  map_smul' c z := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' z := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg z),
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

private def swapPlaneEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))) where
  toFun p := WithLp.toLp 2 (p 1, WithLp.toLp 2 fun _ : Fin (2 - 1) ↦ p 0)
  invFun z := WithLp.toLp 2 ![z.snd 0, z.fst]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv z := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    ext i
    fin_cases i
    rfl
  map_add' _ _ := by apply WithLp.ofLp_injective 2; ext <;> rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; ext <;> rfl
  norm_map' p := by
    dsimp only
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg p),
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    exact congrArg Real.sqrt (by dsimp; ring)

private lemma exists_lipschitzChart_lower_boundary
    (w1 : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ)
    (hw1_pos : ∀ y, 0 < w1 y)
    (hw1_lip : LipschitzWith 1 w1)
    {z₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))}
    (hz₀ : z₀.fst = -w1 z₀.snd) :
    ∃ (e : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))))
      (γ : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ) (r : ℝ),
      0 < r ∧ {z | |z.fst| < w1 z.snd}.IsLipschitzChart e γ 1 r r ∧ e z₀ = 0 := by
  let e := AffineIsometryEquiv.constVAdd ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1)))) (-z₀)
  let γ : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ := fun y ↦ -w1 (z₀.snd + y) - z₀.fst
  let r : ℝ := w1 z₀.snd / 2
  have hr : 0 < r := half_pos (hw1_pos z₀.snd)
  have hγ_lip : LipschitzWith 1 γ :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, γ]
      rw [show -w1 (z₀.snd + y₁) - z₀.fst - (-w1 (z₀.snd + y₂) - z₀.fst) =
          w1 (z₀.snd + y₂) - w1 (z₀.snd + y₁) by ring, abs_sub_comm]
      simpa [Real.dist_eq, dist_add_left] using hw1_lip.dist_le_mul (z₀.snd + y₁) (z₀.snd + y₂)
  refine ⟨e, γ, r, hr, Set.isLipschitzChart_of_forall_mem_iff hr hr hγ_lip fun w hw ↦ ?_,
    by simp [e]⟩
  rw [mem_normalCylinder] at hw
  have hsymm : e.symm w = z₀ + w := e.injective (by simp [e, vadd_eq_add])
  rw [hsymm]
  change |z₀.fst + w.fst| < w1 (z₀.snd + w.snd) ↔ -w1 (z₀.snd + w.snd) - z₀.fst < w.fst
  rw [abs_lt]
  refine ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, ?_⟩⟩
  have hw_lt : z₀.fst + w.fst < 0 := by
    have : w.fst < w1 z₀.snd / 2 := hw.2.1
    linarith [hz₀, hw1_pos z₀.snd]
  exact hw_lt.trans (hw1_pos (z₀.snd + w.snd))

/-- `beadedStripDomain` is a genuine Lipschitz domain in $\mathbb{R}^2$. -/
theorem beadedStripDomain_isLipschitzDomain :
    (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (2 - 1))) := by
  let E1 := EuclideanSpace ℝ (Fin (2 - 1))
  let eSwap : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E1) :=
    swapPlaneEquiv.toAffineIsometryEquiv
  rw [← Set.isLipschitzDomain_image_iff eSwap]
  let w1 : E1 → ℝ := fun y ↦ beadedStripWidth (y 0)
  have hw1_pos : ∀ y : E1, 0 < w1 y := fun y ↦ beadedStripWidth_pos (y 0)
  have hw1_lip : LipschitzWith 1 w1 :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, w1]
      have h1 := beadedStripWidth_lipschitzWith_one.dist_le_mul (y₁ 0) (y₂ 0)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      have h2 := PiLp.norm_apply_le (y₁ - y₂) 0
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
      rw [Real.norm_eq_abs]
      exact h1.trans h2
  let S : Set (WithLp 2 (ℝ × E1)) := {z | |z.fst| < w1 z.snd}
  have hS_eq : eSwap '' (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) = S := by
    ext z
    exact ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun hz ↦ ⟨eSwap.symm z, hz, eSwap.apply_symm_apply z⟩⟩
  rw [hS_eq, Set.isLipschitzDomain_iff_exists_mem_normalCylinder]
  have hS_open : IsOpen S :=
    isOpen_lt (continuous_abs.comp (WithLp.prod_continuous_ofLp 2 ℝ E1).fst)
      (hw1_lip.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E1).snd)
  have hS_cl : closure S ⊆ {z : WithLp 2 (ℝ × E1) | |z.fst| ≤ w1 z.snd} :=
    closure_minimal (fun z (hz : |z.fst| < w1 z.snd) ↦ hz.le)
      (isClosed_le (continuous_abs.comp (WithLp.prod_continuous_ofLp 2 ℝ E1).fst)
        (hw1_lip.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ E1).snd))
  intro z₀ hz₀
  rw [frontier, hS_open.interior_eq] at hz₀
  have habs_eq : |z₀.fst| = w1 z₀.snd := le_antisymm (hS_cl hz₀.1) (not_lt.mp hz₀.2)
  rcases eq_or_eq_neg_of_abs_eq habs_eq with htop | hbot
  · let g := (flipNormalEquiv E1).toAffineIsometryEquiv
    have hgS : g '' S = S := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨g z, by simpa [g, flipNormalEquiv, S] using hz,
        by apply WithLp.ofLp_injective 2; ext <;> simp [g, flipNormalEquiv]⟩⟩
      rintro ⟨w, hw, rfl⟩
      simpa [g, flipNormalEquiv, S] using hw
    have hgz₀ : (g z₀).fst = -w1 (g z₀).snd := by change -z₀.fst = -w1 z₀.snd; linarith
    obtain ⟨e₀, γ₀, r, hr, hc, he0⟩ :=
      exists_lipschitzChart_lower_boundary w1 hw1_pos hw1_lip hgz₀
    have hc' : S.IsLipschitzChart (g.symm.trans e₀) γ₀ 1 r r := hgS ▸ hc.image g
    have hgg : g.symm z₀ = g z₀ := by apply WithLp.ofLp_injective 2; ext <;> rfl
    have he0' : (g.symm.trans e₀) z₀ = 0 := by simp [hgg, he0]
    exact ⟨g.symm.trans e₀, γ₀, 1, r, r, hc', he0' ▸ zero_mem_normalCylinder hr hr⟩
  · obtain ⟨e₀, γ₀, r, hr, hc, he0⟩ :=
      exists_lipschitzChart_lower_boundary w1 hw1_pos hw1_lip hbot
    exact ⟨e₀, γ₀, 1, r, r, hc, he0 ▸ zero_mem_normalCylinder hr hr⟩

end DomainGeometry

/-! ### 3. Disjoint Beaded-Cell Cutoff Functions and Vanishing Neumann Spectrum -/

section SpectralFailure

private def neckCutoff1D (t : ℝ) : ℝ :=
  max 0 (min 1 (min t (5 - t)))

private lemma neckCutoff1D_nonneg (t : ℝ) : 0 ≤ neckCutoff1D t := le_max_left _ _

private lemma neckCutoff1D_le_one (t : ℝ) : neckCutoff1D t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma neckCutoff1D_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : neckCutoff1D t = 0 := by
  dsimp [neckCutoff1D]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans ht))

private lemma neckCutoff1D_eq_zero_of_five_le {t : ℝ} (ht : 5 ≤ t) : neckCutoff1D t = 0 := by
  dsimp [neckCutoff1D]
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

private lemma neckCutoff1D_eq_one {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 4) : neckCutoff1D t = 1 := by
  dsimp [neckCutoff1D]
  rw [min_eq_left (le_min ht1 (by linarith))]
  norm_num

private lemma lipschitzWith_one_neckCutoff1D : LipschitzWith 1 neckCutoff1D := by
  have h0 : LipschitzWith 1 (fun _ : ℝ ↦ (0 : ℝ)) := (LipschitzWith.const 0).weaken zero_le
  have h1 : LipschitzWith 1 (fun _ : ℝ ↦ (1 : ℝ)) := (LipschitzWith.const 1).weaken zero_le
  have hleft : LipschitzWith 1 (fun t : ℝ ↦ t) := LipschitzWith.id
  have hright : LipschitzWith 1 (fun t : ℝ ↦ 5 - t) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show 5 - x - (5 - y) = y - x by ring, abs_sub_comm]
  exact lipschitzWith_max h0 (lipschitzWith_min h1 (lipschitzWith_min hleft hright))

private def cellTrialRaw (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  neckCutoff1D (p 0 - 10 * (n : ℝ))

private lemma lipschitzWith_one_cellTrialRaw (n : ℕ) : LipschitzWith 1 (cellTrialRaw n) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, cellTrialRaw]
    have h1 := lipschitzWith_one_neckCutoff1D.dist_le_mul (p 0 - 10 * (n : ℝ))
      (q 0 - 10 * (n : ℝ))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq,
      show p 0 - 10 * (n : ℝ) - (q 0 - 10 * (n : ℝ)) = p 0 - q 0 by ring] at h1
    have h2 := PiLp.norm_apply_le (p - q) 0
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
    rw [Real.norm_eq_abs]
    exact h1.trans h2

private lemma cellTrialRaw_eq_zero_of_notMem_Icc (n : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 0 ∉ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)) :
    cellTrialRaw n p = 0 := by
  rw [mem_Icc, not_and_or] at hp
  rcases hp with hlt | hgt
  · exact neckCutoff1D_eq_zero_of_nonpos (by linarith)
  · exact neckCutoff1D_eq_zero_of_five_le (by linarith)

private lemma fderiv_cellTrialRaw_eq_zero_of_not_neck (n : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp1 : p 0 ∉ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 1))
    (hp2 : p 0 ∉ Icc (10 * (n : ℝ) + 4) (10 * (n : ℝ) + 5)) :
    fderiv ℝ (cellTrialRaw n) p = 0 := by
  have htrich : p 0 < 10 * (n : ℝ) ∨ (10 * (n : ℝ) + 1 < p 0 ∧ p 0 < 10 * (n : ℝ) + 4) ∨
      10 * (n : ℝ) + 5 < p 0 := by
    rw [mem_Icc, not_and_or] at hp1 hp2
    rcases hp1 with h1 | h1
    · exact Or.inl (lt_of_not_ge h1)
    · rcases hp2 with h2 | h2
      · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge h2))
  rcases htrich with hlt | ⟨hmid1, hmid2⟩ | hgt
  · have hev : cellTrialRaw n =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds hlt]
        with q hq
      exact neckCutoff1D_eq_zero_of_nonpos (by change q 0 < 10 * (n : ℝ) at hq; linarith)
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have hev : cellTrialRaw n =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) |
          10 * (n : ℝ) + 1 < q 0 ∧ q 0 < 10 * (n : ℝ) + 4} :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hmid1, hmid2⟩] with q hq
      exact neckCutoff1D_eq_one (by linarith [hq.1]) (by linarith [hq.2])
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have hev : cellTrialRaw n =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hgt]
        with q hq
      exact neckCutoff1D_eq_zero_of_five_le (by change 10 * (n : ℝ) + 5 < q 0 at hq; linarith)
    rw [hev.fderiv_eq, fderiv_const_apply]

private lemma memLp_cellTrialRaw (n : ℕ) :
    MemLp (cellTrialRaw n) 2
      ((gaussianMeasure 2).restrict (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine MemLp.of_bound (lipschitzWith_one_cellTrialRaw n).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp [cellTrialRaw]
  rw [abs_of_nonneg (neckCutoff1D_nonneg _)]
  exact neckCutoff1D_le_one _

private lemma memLp_fderiv_cellTrialRaw (n : ℕ) :
    MemLp (fderiv ℝ (cellTrialRaw n)) 2
      ((gaussianMeasure 2).restrict (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  MemLp.of_bound (measurable_fderiv ℝ (cellTrialRaw n)).aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ by
      simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_cellTrialRaw n))

private noncomputable def cellTrialH1 (n : ℕ) : GaussianH1 2 beadedStripDomain :=
  Classical.choose (GaussianH1.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_cellTrialRaw n) (memLp_fderiv_cellTrialRaw n)
    (((lipschitzWith_one_cellTrialRaw n).locallyLipschitz.locallyLipschitzOn
      (s := (beadedStripDomain : Set _))).hasWeakFDerivOn_fderiv))

private lemma value_cellTrialH1_ae (n : ℕ) :
    GaussianH1.value (cellTrialH1 n) =ᵐ[
      (gaussianMeasure 2).restrict (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      cellTrialRaw n :=
  (Classical.choose_spec (GaussianH1.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_cellTrialRaw n) (memLp_fderiv_cellTrialRaw n)
    (((lipschitzWith_one_cellTrialRaw n).locallyLipschitz.locallyLipschitzOn
      (s := (beadedStripDomain : Set _))).hasWeakFDerivOn_fderiv))).1

private lemma gradient_cellTrialH1_ae (n : ℕ) :
    GaussianH1.gradient (cellTrialH1 n) =ᵐ[
      (gaussianMeasure 2).restrict (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (fderiv ℝ (cellTrialRaw n) p) :=
  (Classical.choose_spec (GaussianH1.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_cellTrialRaw n) (memLp_fderiv_cellTrialRaw n)
    (((lipschitzWith_one_cellTrialRaw n).locallyLipschitz.locallyLipschitzOn
      (s := (beadedStripDomain : Set _))).hasWeakFDerivOn_fderiv))).2

private def planarRect (I J : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ I ∧ p 1 ∈ J}

private lemma measurableSet_planarRect {I J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    MeasurableSet (planarRect I J) :=
  (hI.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
    (hJ.preimage (PiLp.continuous_apply 2 _ 1).measurable)

private lemma volume_planarRect_Icc {a b c d : ℝ} (hab : a ≤ b) :
    volume (planarRect (Icc a b) (Icc c d)) = ENNReal.ofReal ((b - a) * (d - c)) := by
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hΦ_mp : MeasurePreserving Φ (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : planarRect (Icc a b) (Icc c d) = Φ ⁻¹' (Icc a b ×ˢ Icc c d) := by
    ext p
    simp [planarRect, Φ, MeasurableEquiv.finTwoArrow]
    tauto
  rw [hpre, hΦ_mp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma gaussianMeasure_toReal_le_of_density_le {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hvol : volume S ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ p ∈ S, gaussianDensityReal 2 p ≤ C) :
    (gaussianMeasure 2 S).toReal ≤ C * (volume S).toReal := by
  have hle : gaussianMeasure 2 S ≤ ENNReal.ofReal C * volume S := by
    rw [gaussianMeasure_eq_withDensity, withDensity_apply _ hS, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun p hp ↦ ENNReal.ofReal_le_ofReal (hbound p hp)
  calc
    (gaussianMeasure 2 S).toReal ≤ (ENNReal.ofReal C * volume S).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) hle
    _ = C * (volume S).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

private lemma gaussianMeasure_toReal_ge_of_density_ge {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ p ∈ S, c ≤ gaussianDensityReal 2 p) :
    c * (volume S).toReal ≤ (gaussianMeasure 2 S).toReal := by
  have hge : ENNReal.ofReal c * volume S ≤ gaussianMeasure 2 S := by
    rw [gaussianMeasure_eq_withDensity, withDensity_apply _ hS, ← setLIntegral_const]
    exact setLIntegral_mono (measurable_gaussianDensityReal 2).ennreal_ofReal
      fun p hp ↦ ENNReal.ofReal_le_ofReal (hbound p hp)
  calc
    c * (volume S).toReal = (ENNReal.ofReal c * volume S).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
    _ ≤ (gaussianMeasure 2 S).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hge

private lemma norm_sq_plane (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_value_cellTrialH1_pos_and_rayleigh (n : ℕ) :
    0 < ‖GaussianH1.value (cellTrialH1 n)‖ ^ 2 ∧
      ‖GaussianH1.gradient (cellTrialH1 n)‖ ^ 2 ≤
        (2 * Real.exp (5 - 2 * (n : ℝ))) * ‖GaussianH1.value (cellTrialH1 n)‖ ^ 2 := by
  let μ := (gaussianMeasure 2).restrict (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2)))
  let c₂ : ℝ := (2 * Real.pi) ^ (-(2 : ℝ) / 2)
  have hc₂ : 0 < c₂ := by positivity
  let δ : ℝ := (1 / 4) * Real.exp (-32 * (n : ℝ))
  have hδ : 0 < δ := by positivity
  let Mbox : Set (EuclideanSpace ℝ (Fin 2)) :=
    planarRect (Icc (10 * (n : ℝ) + 2) (10 * (n : ℝ) + 3)) (Icc (-1 / 4) (1 / 4))
  have hM_meas : MeasurableSet Mbox := measurableSet_planarRect measurableSet_Icc measurableSet_Icc
  have hM_sub : Mbox ⊆ (beadedStripDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p ⟨hp0, hp1⟩
    change |p 1| < beadedStripWidth (p 0)
    rw [beadedStripWidth_eq_half_on_room n hp0.1 hp0.2, abs_lt]
    exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
  have hM_vol : volume Mbox = ENNReal.ofReal (1 / 2) := by
    rw [volume_planarRect_Icc (by linarith)]
    norm_num
  let d_lo : ℝ := c₂ * Real.exp (-((10 * (n : ℝ) + 3) ^ 2 + 1) / 2)
  have hd_lo_pos : 0 < d_lo := by positivity
  have hM_gauss : d_lo * (1 / 2) ≤ (gaussianMeasure 2 Mbox).toReal := by
    have h1 := gaussianMeasure_toReal_ge_of_density_ge hM_meas hd_lo_pos.le fun p ⟨hp0, hp1⟩ ↦ by
      rw [gaussianDensityReal_def]
      have hsq : ‖p‖ ^ 2 ≤ (10 * (n : ℝ) + 3) ^ 2 + 1 := by
        rw [norm_sq_plane]
        have hx0 : 0 ≤ 10 * (n : ℝ) + 2 := by positivity
        nlinarith [hp0.1, hp0.2, hp1.1, hp1.2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc₂.le
    rwa [hM_vol, ENNReal.toReal_ofReal (by norm_num)] at h1
  have hval_lower : d_lo * (1 / 2) ≤ ‖GaussianH1.value (cellTrialH1 n)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : (fun p ↦ ‖GaussianH1.value (cellTrialH1 n) p‖ ^ 2) =ᵐ[μ]
        fun p ↦ (cellTrialRaw n p) ^ 2 := by
      filter_upwards [value_cellTrialH1_ae n] with p hp
      rw [hp, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hcongr]
    have hint : Integrable (fun p ↦ (cellTrialRaw n p) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm (memLp_cellTrialRaw n).aestronglyMeasurable).1
          (memLp_cellTrialRaw n)
    have hind_le : ∀ p, Mbox.indicator (fun _ ↦ (1 : ℝ)) p ≤ (cellTrialRaw n p) ^ 2 := fun p ↦ by
      by_cases hp : p ∈ Mbox
      · rw [indicator_of_mem hp]
        dsimp [cellTrialRaw]
        rw [neckCutoff1D_eq_one (by linarith [hp.1.1]) (by linarith [hp.1.2]), one_pow]
      · rw [indicator_of_notMem hp]
        exact sq_nonneg _
    have hmeas_M : (gaussianMeasure 2 Mbox).toReal =
        ∫ p, Mbox.indicator (fun _ ↦ (1 : ℝ)) p ∂μ := by
      rw [integral_indicator hM_meas, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.restrict_apply hM_meas, inter_eq_left.mpr hM_sub]
    exact hM_gauss.trans (hmeas_M.trans_le
      (integral_mono ((integrable_const (1 : ℝ)).indicator hM_meas) hint hind_le))
  let Lbox : Set (EuclideanSpace ℝ (Fin 2)) :=
    planarRect (Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 1)) (Icc (-δ) δ)
  let Rbox : Set (EuclideanSpace ℝ (Fin 2)) :=
    planarRect (Icc (10 * (n : ℝ) + 4) (10 * (n : ℝ) + 5)) (Icc (-δ) δ)
  have hL_meas : MeasurableSet Lbox := measurableSet_planarRect measurableSet_Icc measurableSet_Icc
  have hR_meas : MeasurableSet Rbox := measurableSet_planarRect measurableSet_Icc measurableSet_Icc
  have hL_vol : volume Lbox = ENNReal.ofReal (2 * δ) := by
    rw [volume_planarRect_Icc (by linarith)]; ring_nf
  have hR_vol : volume Rbox = ENNReal.ofReal (2 * δ) := by
    rw [volume_planarRect_Icc (by linarith)]; ring_nf
  let d_hi : ℝ := c₂ * Real.exp (-(10 * (n : ℝ)) ^ 2 / 2)
  have hd_hi_pos : 0 < d_hi := by positivity
  have hneck_dens : ∀ {a b : ℝ}, 10 * (n : ℝ) ≤ a →
      ∀ p ∈ planarRect (Icc a b) (Icc (-δ) δ), gaussianDensityReal 2 p ≤ d_hi := by
    intro a b ha p ⟨hp0, _⟩
    rw [gaussianDensityReal_def]
    have hsq : (10 * (n : ℝ)) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [norm_sq_plane]
      have h0 : 0 ≤ 10 * (n : ℝ) := by positivity
      nlinarith [ha, hp0.1, sq_nonneg (p 1)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc₂.le
  have hL_gauss : (gaussianMeasure 2 Lbox).toReal ≤ d_hi * (2 * δ) := by
    have h1 := gaussianMeasure_toReal_le_of_density_le hL_meas
      (by rw [hL_vol]; exact ENNReal.ofReal_ne_top) hd_hi_pos.le (hneck_dens le_rfl)
    rwa [hL_vol, ENNReal.toReal_ofReal (by positivity)] at h1
  have hR_gauss : (gaussianMeasure 2 Rbox).toReal ≤ d_hi * (2 * δ) := by
    have h1 := gaussianMeasure_toReal_le_of_density_le hR_meas
      (by rw [hR_vol]; exact ENNReal.ofReal_ne_top) hd_hi_pos.le (hneck_dens (by linarith))
    rwa [hR_vol, ENNReal.toReal_ofReal (by positivity)] at h1
  have hgrad_upper : ‖GaussianH1.gradient (cellTrialH1 n)‖ ^ 2 ≤ d_hi * (4 * δ) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae_bound : ∀ᵐ p ∂μ,
        ‖GaussianH1.gradient (cellTrialH1 n) p‖ ^ 2 ≤
          (Lbox ∪ Rbox).indicator (fun _ ↦ (1 : ℝ)) p := by
      filter_upwards [gradient_cellTrialH1_ae n,
        ae_restrict_mem beadedStripDomain.isOpen.measurableSet] with p hp hpΩ
      rw [hp, LinearIsometryEquiv.norm_map]
      by_cases hpLR : p ∈ Lbox ∪ Rbox
      · rw [indicator_of_mem hpLR]
        have hnorm : ‖fderiv ℝ (cellTrialRaw n) p‖ ≤ 1 := by
          simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_cellTrialRaw n)
        nlinarith [norm_nonneg (fderiv ℝ (cellTrialRaw n) p)]
      · rw [indicator_of_notMem hpLR]
        have hpL : p 0 ∉ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 1) := fun h0 ↦
          hpLR (Or.inl ⟨h0, abs_le.mp (le_of_lt hpΩ |>.trans
            (beadedStripWidth_le_on_left_neck n h0.1 h0.2))⟩)
        have hpR : p 0 ∉ Icc (10 * (n : ℝ) + 4) (10 * (n : ℝ) + 5) := fun h0 ↦
          hpLR (Or.inr ⟨h0, abs_le.mp (le_of_lt hpΩ |>.trans
            (beadedStripWidth_le_on_right_neck n h0.1 h0.2))⟩)
        rw [fderiv_cellTrialRaw_eq_zero_of_not_neck n hpL hpR, norm_zero, zero_pow two_ne_zero]
    have hint_le : ∫ p, ‖GaussianH1.gradient (cellTrialH1 n) p‖ ^ 2 ∂μ ≤
        (gaussianMeasure 2 (Lbox ∪ Rbox)).toReal := by
      calc
        ∫ p, ‖GaussianH1.gradient (cellTrialH1 n) p‖ ^ 2 ∂μ
          ≤ ∫ p, (Lbox ∪ Rbox).indicator (fun _ ↦ (1 : ℝ)) p ∂μ :=
            integral_mono_ae ((memLp_two_iff_integrable_sq_norm
              (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
              ((integrable_const (1 : ℝ)).indicator (hL_meas.union hR_meas)) hae_bound
        _ = (μ (Lbox ∪ Rbox)).toReal := by
          rw [integral_indicator (hL_meas.union hR_meas), setIntegral_const, smul_eq_mul,
            mul_one, Measure.real_def]
        _ ≤ (gaussianMeasure 2 (Lbox ∪ Rbox)).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
    have hunion_le : (gaussianMeasure 2 (Lbox ∪ Rbox)).toReal ≤
        (gaussianMeasure 2 Lbox).toReal + (gaussianMeasure 2 Rbox).toReal := by
      calc
        (gaussianMeasure 2 (Lbox ∪ Rbox)).toReal
          ≤ (gaussianMeasure 2 Lbox + gaussianMeasure 2 Rbox).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
              (measure_union_le Lbox Rbox)
        _ = (gaussianMeasure 2 Lbox).toReal + (gaussianMeasure 2 Rbox).toReal :=
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    linarith
  refine ⟨lt_of_lt_of_le (by positivity) hval_lower, ?_⟩
  have hratio : d_hi * (4 * δ) = (2 * Real.exp (5 - 2 * (n : ℝ))) * (d_lo * (1 / 2)) := by
    dsimp [d_hi, d_lo, δ]
    have hexp_eq : Real.exp (-(10 * (n : ℝ)) ^ 2 / 2) * Real.exp (-32 * (n : ℝ)) =
        Real.exp (5 - 2 * (n : ℝ)) * Real.exp (-((10 * (n : ℝ) + 3) ^ 2 + 1) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      c₂ * Real.exp (-(10 * (n : ℝ)) ^ 2 / 2) * (4 * (1 / 4 * Real.exp (-32 * (n : ℝ))))
        = c₂ * (Real.exp (-(10 * (n : ℝ)) ^ 2 / 2) * Real.exp (-32 * (n : ℝ))) := by ring
      _ = c₂ * (Real.exp (5 - 2 * (n : ℝ)) *
          Real.exp (-((10 * (n : ℝ) + 3) ^ 2 + 1) / 2)) := by rw [hexp_eq]
      _ = 2 * Real.exp (5 - 2 * (n : ℝ)) *
          (c₂ * Real.exp (-((10 * (n : ℝ) + 3) ^ 2 + 1) / 2) * (1 / 2)) := by ring
  exact hgrad_upper.trans (hratio.trans_le
    (mul_le_mul_of_nonneg_left hval_lower (by positivity)))

private lemma disjoint_cell_Icc {n m : ℕ} (hne : n ≠ m) :
    Disjoint (Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5))
      (Icc (10 * (m : ℝ)) (10 * (m : ℝ) + 5)) := by
  rw [Set.disjoint_left]
  intro x hxn hxm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnm : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxn.2, hxm.1]
  · have hmn : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hxm.2, hxn.1]

private lemma cellTrialH1_ortho_value {n m : ℕ} (hne : n ≠ m) :
    ⟪GaussianH1.value (cellTrialH1 n), GaussianH1.value (cellTrialH1 m)⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hae : (fun p ↦ ⟪GaussianH1.value (cellTrialH1 n) p,
      GaussianH1.value (cellTrialH1 m) p⟫_ℝ) =ᵐ[
      (gaussianMeasure 2).restrict (beadedStripDomain : Set _)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [value_cellTrialH1_ae n, value_cellTrialH1_ae m] with p hpn hpm
    rw [hpn, hpm, RCLike.inner_apply, conj_trivial]
    by_cases hp : p 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)
    · rw [cellTrialRaw_eq_zero_of_notMem_Icc m
        ((disjoint_cell_Icc hne).notMem_of_mem_left hp), zero_mul]
    · rw [cellTrialRaw_eq_zero_of_notMem_Icc n hp, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

private lemma cellTrialH1_ortho_gradient {n m : ℕ} (hne : n ≠ m) :
    ⟪GaussianH1.gradient (cellTrialH1 n), GaussianH1.gradient (cellTrialH1 m)⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have hae : (fun p ↦ ⟪GaussianH1.gradient (cellTrialH1 n) p,
      GaussianH1.gradient (cellTrialH1 m) p⟫_ℝ) =ᵐ[
      (gaussianMeasure 2).restrict (beadedStripDomain : Set _)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [gradient_cellTrialH1_ae n, gradient_cellTrialH1_ae m] with p hpn hpm
    rw [hpn, hpm]
    by_cases hp : p 0 ∈ Icc (10 * (n : ℝ)) (10 * (n : ℝ) + 5)
    · have hnot := (disjoint_cell_Icc hne).notMem_of_mem_left hp
      rw [fderiv_cellTrialRaw_eq_zero_of_not_neck m
        (fun h ↦ hnot ⟨h.1, by linarith [h.2]⟩)
        (fun h ↦ hnot ⟨by linarith [h.1], h.2⟩), map_zero, inner_zero_right]
    · rw [fderiv_cellTrialRaw_eq_zero_of_not_neck n
        (fun h ↦ hp ⟨h.1, by linarith [h.2]⟩)
        (fun h ↦ hp ⟨by linarith [h.1], h.2⟩), map_zero, inner_zero_left]
  rw [integral_congr_ae hae, integral_zero]

private lemma norm_sum_sq_of_ortho {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ι → H) (c : ι → ℝ) (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) :
    ‖∑ i : ι, c i • v i‖ ^ 2 = ∑ i : ι, (c i) ^ 2 * ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro j _ hji
    rw [real_inner_smul_left, real_inner_smul_right, horth i j hji.symm, mul_zero, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every variational Gaussian Neumann eigenvalue of `beadedStripDomain` vanishes:
$\mu_k(\Omega) = 0$ for all $k \in \mathbb{N}$. -/
theorem beadedStripDomain_neumannEigenvalue_eq_zero (k : ℕ) :
    neumannEigenvalue 2 beadedStripDomain k = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (neumannEigenvalue_nonneg 2 beadedStripDomain k)
  rw [zero_add]
  obtain ⟨N, hN⟩ := exists_nat_gt ((5 - Real.log (ε / 2)) / 2)
  have hrate : ∀ j : Fin (k + 1),
      2 * Real.exp (5 - 2 * ((N + j.1 : ℕ) : ℝ)) ≤ ε := by
    intro j
    have hNj : 5 - 2 * ((N + j.1 : ℕ) : ℝ) ≤ Real.log (ε / 2) := by
      have hcast : (N : ℝ) ≤ ((N + j.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N j.1
      linarith
    calc
      2 * Real.exp (5 - 2 * ((N + j.1 : ℕ) : ℝ))
        ≤ 2 * Real.exp (Real.log (ε / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNj) (by norm_num)
      _ = ε := by rw [Real.exp_log (half_pos hε)]; ring
  let v : Fin (k + 1) → GaussianH1 2 beadedStripDomain := fun j ↦ cellTrialH1 (N + j.1)
  have hv_orth_val : ∀ i j : Fin (k + 1), i ≠ j →
      ⟪GaussianH1.value (v i), GaussianH1.value (v j)⟫_ℝ = 0 := fun i j hij ↦
    cellTrialH1_ortho_value (by omega)
  have hv_orth_grad : ∀ i j : Fin (k + 1), i ≠ j →
      ⟪GaussianH1.gradient (v i), GaussianH1.gradient (v j)⟫_ℝ = 0 := fun i j hij ↦
    cellTrialH1_ortho_gradient (by omega)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval0 : ∑ j : Fin (k + 1), c j • GaussianH1.value (v j) = 0 := by
      simpa only [← GaussianH1.valueL_apply, map_sum, map_smul, map_zero] using
        congrArg (GaussianH1.valueL 2 beadedStripDomain) hc
    have hinner : ⟪∑ j : Fin (k + 1), c j • GaussianH1.value (v j),
        GaussianH1.value (v i)⟫_ℝ = 0 := by rw [hval0, inner_zero_left]
    rw [sum_inner, Finset.sum_eq_single i] at hinner
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at hinner
      exact hinner.resolve_right (norm_value_cellTrialH1_pos_and_rayleigh (N + i.1)).1.ne'
    · intro j _ hji
      rw [real_inner_smul_left, hv_orth_val j i hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let W : Submodule ℝ (GaussianH1 2 beadedStripDomain) := Submodule.span ℝ (Set.range v)
  have : Module.Finite ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hdim : Module.finrank ℝ W = k + 1 := by simpa [W] using finrank_span_eq_card hli
  refine neumannEigenvalue_le_of_finrank (W := W) hdim fun u hu _ ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hu
  have hval_sum : GaussianH1.value (∑ i : Fin (k + 1), c i • v i) =
      ∑ i : Fin (k + 1), c i • GaussianH1.value (v i) := by
    simp only [← GaussianH1.valueL_apply, map_sum, map_smul]
  have hgrad_sum : GaussianH1.gradient (∑ i : Fin (k + 1), c i • v i) =
      ∑ i : Fin (k + 1), c i • GaussianH1.gradient (v i) := by
    simp only [← GaussianH1.gradientL_apply, map_sum, map_smul]
  rw [hgrad_sum, hval_sum,
    norm_sum_sq_of_ortho (fun i ↦ GaussianH1.gradient (v i)) c hv_orth_grad,
    norm_sum_sq_of_ortho (fun i ↦ GaussianH1.value (v i)) c hv_orth_val,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj_le : ‖GaussianH1.gradient (v j)‖ ^ 2 ≤ ε * ‖GaussianH1.value (v j)‖ ^ 2 :=
    (norm_value_cellTrialH1_pos_and_rayleigh (N + j.1)).2.trans
      (mul_le_mul_of_nonneg_right (hrate j) (sq_nonneg _))
  calc
    (c j) ^ 2 * ‖GaussianH1.gradient (v j)‖ ^ 2
      ≤ (c j) ^ 2 * (ε * ‖GaussianH1.value (v j)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hj_le (sq_nonneg _)
    _ = ε * ((c j) ^ 2 * ‖GaussianH1.value (v j)‖ ^ 2) := by ring

/-- The Gaussian Sobolev value embedding `GaussianH1.valueL 2 beadedStripDomain` fails to be
compact on `beadedStripDomain`. -/
theorem beadedStripDomain_not_isCompactOperator :
    ¬ IsCompactOperator (GaussianH1.valueL 2 beadedStripDomain) := by
  intro hK
  have hpos := neumannEigenvalue_one_pos_of_isCompactOperator (by decide : 1 ≤ 2)
    beadedStripDomain_nonempty beadedStripDomain_isPreconnected hK
  rw [beadedStripDomain_neumannEigenvalue_eq_zero 1] at hpos
  exact lt_irrefl 0 hpos

/-- Existence of an unbounded, nonempty, connected, origin-symmetric Lipschitz domain
$\Omega \subset \mathbb{R}^2$ with $0 < \gamma_2(\Omega) < 1$ on which the Gaussian Sobolev
embedding `GaussianH1.valueL 2 Ω` is not compact and every variational Neumann eigenvalue
`neumannEigenvalue 2 Ω k` vanishes. -/
theorem exists_unbounded_lipschitz_counterexample :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin 2)),
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ x ∈ Ω, -x ∈ Ω) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain
        (EuclideanSpace ℝ (Fin (2 - 1))) ∧
      ¬ Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < gaussianMeasure 2 (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      gaussianMeasure 2 (Ω : Set (EuclideanSpace ℝ (Fin 2))) < 1 ∧
      ¬ IsCompactOperator (GaussianH1.valueL 2 Ω) ∧
      ∀ k : ℕ, neumannEigenvalue 2 Ω k = 0 :=
  ⟨beadedStripDomain,
    beadedStripDomain_nonempty,
    beadedStripDomain_isPreconnected,
    beadedStripDomain_symm,
    beadedStripDomain_isLipschitzDomain,
    beadedStripDomain_not_isBounded,
    beadedStripDomain_gaussianMeasure_pos,
    beadedStripDomain_gaussianMeasure_lt_one,
    beadedStripDomain_not_isCompactOperator,
    beadedStripDomain_neumannEigenvalue_eq_zero⟩

end SpectralFailure

end Papers.arxiv_2503_15813

end
