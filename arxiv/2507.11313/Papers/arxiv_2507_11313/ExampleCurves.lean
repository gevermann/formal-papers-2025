module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "Tree inference with varifold distances", arXiv:2507.11313 (v1),
   https://arxiv.org/abs/2507.11313. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11313.ShortestPathDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Planar Circular-Arc Curves and Concrete 2D Branching Tree Embedding

This module constructs the unit-speed circular arcs $\gamma_{+}(s) = (\sin s,\, 1 - \cos s)$ and
$\gamma_{-}(s) = (\sin s,\, \cos s - 1)$ in $\mathbb{R}^2$, proves their exact chord-length and
tangent-distance formulas, and assembles the concrete 4-vertex curved embedded rooted tree
`exampleEmbeddedTree : EmbeddedRootedTree (Fin 4) 2` on `exampleTree` (rooted at `0`, with
sequential path `0 < 1 < 2` and tangential branching fork `0 < 1`, `0 < 3`).

## Main declarations

* `Papers.arxiv_2507_11313.upperArcFun`, `Papers.arxiv_2507_11313.lowerArcFun`: Unit-speed
  upper and lower circular arc parameterizations in $\mathbb{R}^2$.
* `Papers.arxiv_2507_11313.upperArcCurve`, `Papers.arxiv_2507_11313.lowerArcCurve`: Smooth
  regular oriented curve segments on subintervals $[a, b] \subseteq [0, 1]$.
* `Papers.arxiv_2507_11313.exampleRootCurve`, `Papers.arxiv_2507_11313.exampleNodePos`,
  `Papers.arxiv_2507_11313.exampleEmbeddedTree`: Concrete 2D curved embedding of `exampleTree`.

## Source correspondence

* Section 2 (`GSI25-136.tex`, lines 73–137): concrete witness of an
  embedded rooted tree with both sequential and $C^1$-tangentially branching edges.
-/

open Set Filter MeasureTheory intervalIntegral SimpleGraph
open scoped Topology

public section

namespace Papers.arxiv_2507_11313

/-! ### 1. Planar Vector Calculus and Trigonometric Helpers -/

private theorem vec2_eq_smul_add (x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) = x • !₂[1, 0] + y • !₂[0, 1] := by
  ext i; fin_cases i <;> simp

private theorem vec2_sub_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) - !₂[x₂, y₂] = !₂[x₁ - x₂, y₁ - y₂] := by
  ext i; fin_cases i <;> simp

private theorem norm_sq_vec2 (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private theorem norm_vec2 (x y : ℝ) :
    ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]

private theorem contDiff_vec2 {f g : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) := by
  have h : (fun s ↦ (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f s • !₂[1, 0] + g s • !₂[0, 1] := by
    ext s : 1; exact vec2_eq_smul_add (f s) (g s)
  rw [h]; exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

private theorem hasDerivAt_vec2 {f g : ℝ → ℝ} {f' g' s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] s := by
  have h : (fun t ↦ (!₂[f t, g t] : EuclideanSpace ℝ (Fin 2))) =
      fun t ↦ f t • !₂[1, 0] + g t • !₂[0, 1] := by
    ext t : 1; exact vec2_eq_smul_add (f t) (g t)
  rw [h, vec2_eq_smul_add f' g']; exact (hf.smul_const _).add (hg.smul_const _)

private theorem strictMonoOn_sin_Icc_zero_one :
    StrictMonoOn Real.sin (Set.Icc (0 : ℝ) 1) :=
  Real.strictMonoOn_sin.mono fun _ hs ↦
    ⟨by linarith [Real.pi_pos, hs.1], by linarith [Real.two_le_pi, hs.2]⟩

private theorem injOn_sin_Icc_zero_one : Set.InjOn Real.sin (Set.Icc (0 : ℝ) 1) :=
  strictMonoOn_sin_Icc_zero_one.injOn

private theorem injOn_cos_Icc_zero_one : Set.InjOn Real.cos (Set.Icc (0 : ℝ) 1) :=
  Real.strictAntiOn_cos.injOn.mono (Set.Icc_subset_Icc_right (by linarith [Real.two_le_pi]))

theorem abs_sub_mem_Icc_zero_one {s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |s - u| ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith [hs.2, hu.1], by linarith [hu.2, hs.1]⟩⟩

private theorem sin_half_nonneg_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Real.sin (θ / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.two_le_pi])

theorem two_mul_sin_half_mono {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0 : ℝ) 1) (hle : θ₁ ≤ θ₂) :
    2 * Real.sin (θ₁ / 2) ≤ 2 * Real.sin (θ₂ / 2) := by
  have h₁ : θ₁ / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  have h₂ : θ₂ / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  exact mul_le_mul_of_nonneg_left
    (strictMonoOn_sin_Icc_zero_one.monotoneOn h₁ h₂ (by linarith)) zero_le_two

private theorem one_sub_cos_eq_two_mul_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [h1, Real.cos_two_mul, Real.cos_sq']; ring

private theorem sin_abs_half_sq (θ : ℝ) :
    Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
  rcases le_total 0 θ with hθ | hθ
  · rw [abs_of_nonneg hθ]
  · rw [abs_of_nonpos hθ, neg_div, Real.sin_neg, neg_sq]

/-- For all $s \in [0, 1/2]$, $s^{3/2} \le 2 \sin(s / 2)$. This bound witnesses Assumption 3 with
exponent $a = 3 / 2 \in (0, 2)$ on unit-speed circular arcs. -/
theorem rpow_three_div_two_le_two_mul_sin_half {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    s ^ ((3 : ℝ) / 2) ≤ 2 * Real.sin (s / 2) := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 / 2 := hs.2
  have h_rpow_sq : (s ^ ((3 : ℝ) / 2)) ^ 2 = s ^ 3 := by
    rw [← Real.rpow_natCast (s ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hs0]; norm_num
  have h_sq_le : (s ^ ((3 : ℝ) / 2)) ^ 2 ≤ ((3 / 4 : ℝ) * s) ^ 2 := by
    rw [h_rpow_sq]; nlinarith [sq_nonneg s]
  have h_rpow_le : s ^ ((3 : ℝ) / 2) ≤ (3 / 4 : ℝ) * s :=
    (abs_le_of_sq_le_sq' h_sq_le (by positivity)).2
  have h_sin_cube : s / 2 - (s / 2) ^ 3 / 6 ≤ Real.sin (s / 2) :=
    Real.sin_ge_sub_cube (by positivity)
  have h_lin_le : (3 / 4 : ℝ) * s ≤ 2 * (s / 2 - (s / 2) ^ 3 / 6) := by nlinarith [sq_nonneg s]
  linarith

/-! ### 2. Unit-Speed Upper and Lower Circular Arcs in $\mathbb{R}^2$ -/

/-- The unit-speed upper circular arc $\gamma_{+}(s) = (\sin s,\, 1 - \cos s) \in \mathbb{R}^2$. -/
noncomputable def upperArcFun (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin s, 1 - Real.cos s]

/-- The unit-speed lower circular arc $\gamma_{-}(s) = (\sin s,\, \cos s - 1) \in \mathbb{R}^2$. -/
noncomputable def lowerArcFun (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin s, Real.cos s - 1]

@[simp]
theorem upperArcFun_zero : upperArcFun 0 = 0 := by ext i; fin_cases i <;> simp [upperArcFun]

@[simp]
theorem lowerArcFun_zero : lowerArcFun 0 = 0 := by ext i; fin_cases i <;> simp [lowerArcFun]

theorem contDiff_upperArcFun : ContDiff ℝ (⊤ : ℕ∞) upperArcFun :=
  contDiff_vec2 Real.contDiff_sin (contDiff_const.sub Real.contDiff_cos)

theorem contDiff_lowerArcFun : ContDiff ℝ (⊤ : ℕ∞) lowerArcFun :=
  contDiff_vec2 Real.contDiff_sin (Real.contDiff_cos.sub contDiff_const)

theorem hasDerivAt_upperArcFun (s : ℝ) :
    HasDerivAt upperArcFun !₂[Real.cos s, Real.sin s] s :=
  hasDerivAt_vec2 (Real.hasDerivAt_sin s) (by simpa using (Real.hasDerivAt_cos s).const_sub 1)

theorem deriv_upperArcFun (s : ℝ) : deriv upperArcFun s = !₂[Real.cos s, Real.sin s] :=
  (hasDerivAt_upperArcFun s).deriv

theorem hasDerivAt_lowerArcFun (s : ℝ) :
    HasDerivAt lowerArcFun !₂[Real.cos s, -Real.sin s] s :=
  hasDerivAt_vec2 (Real.hasDerivAt_sin s) (by simpa using (Real.hasDerivAt_cos s).sub_const 1)

theorem deriv_lowerArcFun (s : ℝ) : deriv lowerArcFun s = !₂[Real.cos s, -Real.sin s] :=
  (hasDerivAt_lowerArcFun s).deriv

@[simp]
theorem deriv_upperArcFun_zero : deriv upperArcFun 0 = !₂[1, 0] := by
  rw [deriv_upperArcFun, Real.cos_zero, Real.sin_zero]

@[simp]
theorem deriv_lowerArcFun_zero : deriv lowerArcFun 0 = !₂[1, 0] := by
  rw [deriv_lowerArcFun, Real.cos_zero, Real.sin_zero, neg_zero]

@[simp]
theorem norm_deriv_upperArcFun (s : ℝ) : ‖deriv upperArcFun s‖ = 1 := by
  rw [deriv_upperArcFun, norm_vec2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

@[simp]
theorem norm_deriv_lowerArcFun (s : ℝ) : ‖deriv lowerArcFun s‖ = 1 := by
  rw [deriv_lowerArcFun, norm_vec2, neg_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem deriv_upperArcFun_ne_zero (s : ℝ) : deriv upperArcFun s ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_deriv_upperArcFun]; exact one_ne_zero)

theorem deriv_lowerArcFun_ne_zero (s : ℝ) : deriv lowerArcFun s ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_deriv_lowerArcFun]; exact one_ne_zero)

theorem injOn_upperArcFun : Set.InjOn upperArcFun (Set.Icc (0 : ℝ) 1) := fun _ hs _ hu hsu ↦
  injOn_sin_Icc_zero_one hs hu (congr_fun (congr_arg WithLp.ofLp hsu) 0)

theorem injOn_lowerArcFun : Set.InjOn lowerArcFun (Set.Icc (0 : ℝ) 1) := fun _ hs _ hu hsu ↦
  injOn_sin_Icc_zero_one hs hu (congr_fun (congr_arg WithLp.ofLp hsu) 0)

/-- On $[0, 1]$, the upper and lower circular arcs meet only at the origin $s = u = 0$. -/
theorem upperArcFun_eq_lowerArcFun_iff {s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    upperArcFun s = lowerArcFun u ↔ s = 0 ∧ u = 0 := by
  constructor
  · intro h
    have hsu : s = u := injOn_sin_Icc_zero_one hs hu (congr_fun (congr_arg WithLp.ofLp h) 0)
    subst hsu
    have h1 : 1 - Real.cos s = Real.cos s - 1 := congr_fun (congr_arg WithLp.ofLp h) 1
    have hcos : Real.cos s = Real.cos 0 := by rw [Real.cos_zero]; linarith
    have hs0 : s = 0 := injOn_cos_Icc_zero_one hs ⟨le_rfl, zero_le_one⟩ hcos
    exact ⟨hs0, hs0⟩
  · rintro ⟨rfl, rfl⟩; rw [upperArcFun_zero, lowerArcFun_zero]

/-! ### 3. Exact Chord-Length and Tangent-Distance Identities -/

theorem norm_upperArcFun_sub_sq (s u : ℝ) :
    ‖upperArcFun s - upperArcFun u‖ ^ 2 = (2 * Real.sin ((s - u) / 2)) ^ 2 := by
  rw [upperArcFun, upperArcFun, vec2_sub_vec2, norm_sq_vec2]
  linarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq u, Real.cos_sub s u,
    one_sub_cos_eq_two_mul_sin_half_sq (s - u)]

theorem norm_upperArcFun_sub {s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖upperArcFun s - upperArcFun u‖ = 2 * Real.sin (|s - u| / 2) := by
  have h_nonneg : 0 ≤ 2 * Real.sin (|s - u| / 2) :=
    mul_nonneg zero_le_two (sin_half_nonneg_of_mem_Icc (abs_sub_mem_Icc_zero_one hs hu))
  have h_sq : ‖upperArcFun s - upperArcFun u‖ ^ 2 = (2 * Real.sin (|s - u| / 2)) ^ 2 := by
    rw [norm_upperArcFun_sub_sq, mul_pow, mul_pow, sin_abs_half_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), h_sq, Real.sqrt_sq h_nonneg]

theorem norm_deriv_upperArcFun_sub_deriv_upperArcFun_sq (s u : ℝ) :
    ‖deriv upperArcFun s - deriv upperArcFun u‖ ^ 2 = (2 * Real.sin ((s - u) / 2)) ^ 2 := by
  rw [deriv_upperArcFun, deriv_upperArcFun, vec2_sub_vec2, norm_sq_vec2]
  linarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq u, Real.cos_sub s u,
    one_sub_cos_eq_two_mul_sin_half_sq (s - u)]

theorem norm_deriv_upperArcFun_sub_deriv_upperArcFun {s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖deriv upperArcFun s - deriv upperArcFun u‖ = 2 * Real.sin (|s - u| / 2) := by
  have h_nonneg : 0 ≤ 2 * Real.sin (|s - u| / 2) :=
    mul_nonneg zero_le_two (sin_half_nonneg_of_mem_Icc (abs_sub_mem_Icc_zero_one hs hu))
  have h_sq : ‖deriv upperArcFun s - deriv upperArcFun u‖ ^ 2 =
      (2 * Real.sin (|s - u| / 2)) ^ 2 := by
    rw [norm_deriv_upperArcFun_sub_deriv_upperArcFun_sq, mul_pow, mul_pow, sin_abs_half_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), h_sq, Real.sqrt_sq h_nonneg]

theorem norm_deriv_lowerArcFun_sub_deriv_lowerArcFun_sq (s u : ℝ) :
    ‖deriv lowerArcFun s - deriv lowerArcFun u‖ ^ 2 = (2 * Real.sin ((s - u) / 2)) ^ 2 := by
  rw [deriv_lowerArcFun, deriv_lowerArcFun, vec2_sub_vec2, norm_sq_vec2]
  linarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq u, Real.cos_sub s u,
    one_sub_cos_eq_two_mul_sin_half_sq (s - u)]

theorem norm_deriv_lowerArcFun_sub_deriv_lowerArcFun {s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖deriv lowerArcFun s - deriv lowerArcFun u‖ = 2 * Real.sin (|s - u| / 2) := by
  have h_nonneg : 0 ≤ 2 * Real.sin (|s - u| / 2) :=
    mul_nonneg zero_le_two (sin_half_nonneg_of_mem_Icc (abs_sub_mem_Icc_zero_one hs hu))
  have h_sq : ‖deriv lowerArcFun s - deriv lowerArcFun u‖ ^ 2 =
      (2 * Real.sin (|s - u| / 2)) ^ 2 := by
    rw [norm_deriv_lowerArcFun_sub_deriv_lowerArcFun_sq, mul_pow, mul_pow, sin_abs_half_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), h_sq, Real.sqrt_sq h_nonneg]

theorem norm_deriv_upperArcFun_sub_deriv_lowerArcFun_sq (s u : ℝ) :
    ‖deriv upperArcFun s - deriv lowerArcFun u‖ ^ 2 = (2 * Real.sin ((s + u) / 2)) ^ 2 := by
  rw [deriv_upperArcFun, deriv_lowerArcFun, vec2_sub_vec2, sub_neg_eq_add, norm_sq_vec2]
  linarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq u, Real.cos_add s u,
    one_sub_cos_eq_two_mul_sin_half_sq (s + u)]

theorem norm_deriv_upperArcFun_sub_deriv_lowerArcFun {s u : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ‖deriv upperArcFun s - deriv lowerArcFun u‖ = 2 * Real.sin ((s + u) / 2) := by
  have h_sum_mem : s + u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hu.1], by linarith [hs.2, hu.2]⟩
  have h_nonneg : 0 ≤ 2 * Real.sin ((s + u) / 2) :=
    mul_nonneg zero_le_two (sin_half_nonneg_of_mem_Icc h_sum_mem)
  rw [← Real.sqrt_sq (norm_nonneg _), norm_deriv_upperArcFun_sub_deriv_lowerArcFun_sq,
    Real.sqrt_sq h_nonneg]

/-! ### 4. Smooth Regular Curve Segments on the Upper and Lower Arcs -/

/-- Smooth regular curve segment along the upper circular arc on $[a, b] \subseteq [0, 1]$. -/
noncomputable def upperArcCurve (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    SmoothRegularCurve 2 where
  a := a
  b := b
  hab := hab
  toFun := upperArcFun
  contDiff := contDiff_upperArcFun
  regular := fun s _ ↦ deriv_upperArcFun_ne_zero s
  injOn := injOn_upperArcFun.mono (Set.Icc_subset_Icc ha hb)

/-- Smooth regular curve segment along the lower circular arc on $[a, b] \subseteq [0, 1]$. -/
noncomputable def lowerArcCurve (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    SmoothRegularCurve 2 where
  a := a
  b := b
  hab := hab
  toFun := lowerArcFun
  contDiff := contDiff_lowerArcFun
  regular := fun s _ ↦ deriv_lowerArcFun_ne_zero s
  injOn := injOn_lowerArcFun.mono (Set.Icc_subset_Icc ha hb)

@[simp]
theorem upperArcCurve_a (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (upperArcCurve a b ha hab hb).a = a := by rfl

@[simp]
theorem upperArcCurve_b (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (upperArcCurve a b ha hab hb).b = b := by rfl

@[simp]
theorem upperArcCurve_toFun (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (upperArcCurve a b ha hab hb).toFun = upperArcFun := by rfl

@[simp]
theorem lowerArcCurve_a (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (lowerArcCurve a b ha hab hb).a = a := by rfl

@[simp]
theorem lowerArcCurve_b (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (lowerArcCurve a b ha hab hb).b = b := by rfl

@[simp]
theorem lowerArcCurve_toFun (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (lowerArcCurve a b ha hab hb).toFun = lowerArcFun := by rfl

/-! ### 5. The Concrete 4-Vertex Embedded Rooted Tree in $\mathbb{R}^2$ -/

/-- Root-to-node curves $[x_0, x_i]$ for the 4 vertices of `exampleTree`:
* $i = 0$: $\gamma_{+}|_{[0, 0]}$
* $i = 1$: $\gamma_{+}|_{[0, 1/2]}$
* $i = 2$: $\gamma_{+}|_{[0, 1]}$
* $i = 3$: $\gamma_{-}|_{[0, 1/2]}$ -/
noncomputable def exampleRootCurve : Fin 4 → SmoothRegularCurve 2
  | 0 => upperArcCurve 0 0 le_rfl le_rfl zero_le_one
  | 1 => upperArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  | 2 => upperArcCurve 0 1 le_rfl zero_le_one le_rfl
  | 3 => lowerArcCurve 0 (1 / 2) le_rfl (by norm_num) (by norm_num)

/-- Euclidean positions $x_i \in \mathbb{R}^2$ of the 4 vertices of `exampleTree`. -/
noncomputable def exampleNodePos (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (exampleRootCurve i).endPt

@[simp]
theorem exampleRootCurve_a (i : Fin 4) : (exampleRootCurve i).a = 0 := by
  fin_cases i <;> rfl

@[simp]
theorem exampleRootCurve_zero_b : (exampleRootCurve 0).b = 0 := by rfl

@[simp]
theorem exampleRootCurve_one_b : (exampleRootCurve 1).b = 1 / 2 := by rfl

@[simp]
theorem exampleRootCurve_two_b : (exampleRootCurve 2).b = 1 := by rfl

@[simp]
theorem exampleRootCurve_three_b : (exampleRootCurve 3).b = 1 / 2 := by rfl

@[simp]
theorem exampleRootCurve_zero_toFun : (exampleRootCurve 0).toFun = upperArcFun := by rfl

@[simp]
theorem exampleRootCurve_one_toFun : (exampleRootCurve 1).toFun = upperArcFun := by rfl

@[simp]
theorem exampleRootCurve_two_toFun : (exampleRootCurve 2).toFun = upperArcFun := by rfl

@[simp]
theorem exampleRootCurve_three_toFun : (exampleRootCurve 3).toFun = lowerArcFun := by rfl

@[simp]
theorem exampleNodePos_zero : exampleNodePos 0 = 0 := by
  rw [exampleNodePos, SmoothRegularCurve.endPt_def]; exact upperArcFun_zero

theorem exampleNodePos_one : exampleNodePos 1 = upperArcFun (1 / 2) := by
  rw [exampleNodePos, SmoothRegularCurve.endPt_def]; rfl

theorem exampleNodePos_two : exampleNodePos 2 = upperArcFun 1 := by
  rw [exampleNodePos, SmoothRegularCurve.endPt_def]; rfl

theorem exampleNodePos_three : exampleNodePos 3 = lowerArcFun (1 / 2) := by
  rw [exampleNodePos, SmoothRegularCurve.endPt_def]; rfl

theorem exampleRootCurve_startPt (i : Fin 4) :
    (exampleRootCurve i).startPt = exampleNodePos 0 := by
  rw [exampleNodePos_zero]
  fin_cases i <;> simp [exampleRootCurve, SmoothRegularCurve.startPt_def]

theorem exampleNodePos_injective : Function.Injective exampleNodePos := by
  have hb0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb2 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h01 : exampleNodePos 0 ≠ exampleNodePos 1 := by
    rw [exampleNodePos_zero, ← upperArcFun_zero, exampleNodePos_one]
    exact fun h ↦ (by norm_num : (0 : ℝ) ≠ 1 / 2) (injOn_upperArcFun hb0 hb1 h)
  have h02 : exampleNodePos 0 ≠ exampleNodePos 2 := by
    rw [exampleNodePos_zero, ← upperArcFun_zero, exampleNodePos_two]
    exact fun h ↦ (by norm_num : (0 : ℝ) ≠ 1) (injOn_upperArcFun hb0 hb2 h)
  have h12 : exampleNodePos 1 ≠ exampleNodePos 2 := by
    rw [exampleNodePos_one, exampleNodePos_two]
    exact fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 1) (injOn_upperArcFun hb1 hb2 h)
  have h03 : exampleNodePos 0 ≠ exampleNodePos 3 := by
    rw [exampleNodePos_zero, ← upperArcFun_zero, exampleNodePos_three]
    exact fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((upperArcFun_eq_lowerArcFun_iff hb0 hb1).mp h).2
  have h13 : exampleNodePos 1 ≠ exampleNodePos 3 := by
    rw [exampleNodePos_one, exampleNodePos_three]
    exact fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((upperArcFun_eq_lowerArcFun_iff hb1 hb1).mp h).2
  have h23 : exampleNodePos 2 ≠ exampleNodePos 3 := by
    rw [exampleNodePos_two, exampleNodePos_three]
    exact fun h ↦ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((upperArcFun_eq_lowerArcFun_iff hb2 hb1).mp h).2
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 hij).elim
    | exact (h01 hij.symm).elim
    | exact (h02 hij).elim
    | exact (h02 hij.symm).elim
    | exact (h12 hij).elim
    | exact (h12 hij.symm).elim
    | exact (h03 hij).elim
    | exact (h03 hij.symm).elim
    | exact (h13 hij).elim
    | exact (h13 hij.symm).elim
    | exact (h23 hij).elim
    | exact (h23 hij.symm).elim

private theorem trace_inter_zero_one_one_two :
    (upperArcFun '' Set.Icc (0 : ℝ) (1 / 2)) ∩ (upperArcFun '' Set.Icc (1 / 2 : ℝ) 1) =
      exampleNodePos '' ({(0 : Fin 4), 1} ∩ {1, 2}) := by
  have hset : ({(0 : Fin 4), 1} ∩ {1, 2} : Set (Fin 4)) = {1} := by ext x; fin_cases x <;> decide
  rw [hset, Set.image_singleton, exampleNodePos_one]
  ext x; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨u, hu, hu_eq⟩⟩
    have hsu : u = s :=
      injOn_upperArcFun ⟨by linarith [hu.1], hu.2⟩ ⟨hs.1, by linarith [hs.2]⟩ hu_eq
    have hs_eq : s = 1 / 2 := by linarith [hs.2, hu.1, hsu]
    rw [hs_eq]
  · rintro rfl
    exact ⟨⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩, ⟨1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩⟩

private theorem trace_inter_zero_one_zero_three :
    (upperArcFun '' Set.Icc (0 : ℝ) (1 / 2)) ∩ (lowerArcFun '' Set.Icc (0 : ℝ) (1 / 2)) =
      exampleNodePos '' ({(0 : Fin 4), 1} ∩ {0, 3}) := by
  have hset : ({(0 : Fin 4), 1} ∩ {0, 3} : Set (Fin 4)) = {0} := by ext x; fin_cases x <;> decide
  rw [hset, Set.image_singleton, exampleNodePos_zero]
  ext x; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨u, hu, hu_eq⟩⟩
    have h0 := (upperArcFun_eq_lowerArcFun_iff
      ⟨hs.1, by linarith [hs.2]⟩ ⟨hu.1, by linarith [hu.2]⟩).mp hu_eq.symm
    rw [h0.1, upperArcFun_zero]
  · rintro rfl
    exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, upperArcFun_zero⟩,
      ⟨0, ⟨le_rfl, by norm_num⟩, lowerArcFun_zero⟩⟩

private theorem trace_inter_one_two_zero_three :
    (upperArcFun '' Set.Icc (1 / 2 : ℝ) 1) ∩ (lowerArcFun '' Set.Icc (0 : ℝ) (1 / 2)) =
      exampleNodePos '' ({(1 : Fin 4), 2} ∩ {0, 3}) := by
  have hset : ({(1 : Fin 4), 2} ∩ {0, 3} : Set (Fin 4)) = ∅ := by ext x; fin_cases x <;> decide
  rw [hset, Set.image_empty]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨s, hs, rfl⟩, ⟨u, hu, hxu⟩⟩
  have h0 := (upperArcFun_eq_lowerArcFun_iff
    ⟨by linarith [hs.1], hs.2⟩ ⟨hu.1, by linarith [hu.2]⟩).mp hxu.symm
  linarith [hs.1, h0.1]

/-- Concrete 2D curved embedding of the 4-vertex branching tree `exampleTree` using unit-speed
circular arcs in $\mathbb{R}^2$. -/
noncomputable def exampleEmbeddedTree : EmbeddedRootedTree (Fin 4) 2 where
  T := exampleTree
  isTree := exampleTree_isTree
  r := 0
  nodePos := exampleNodePos
  nodePos_injective := exampleNodePos_injective
  rootCurve := exampleRootCurve
  rootCurve_a := exampleRootCurve_a
  rootCurve_root_b := exampleRootCurve_zero_b
  rootCurve_startPt := exampleRootCurve_startPt
  rootCurve_endPt := fun _ ↦ rfl
  rootCurve_b_lt_of_isParent := by
    intro i j hij
    rcases (isParent_exampleTree_iff i j).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [exampleRootCurve_zero_b, exampleRootCurve_one_b, exampleRootCurve_two_b,
        exampleRootCurve_three_b] <;> norm_num
  rootCurve_toFun_eq_of_isParent := by
    intro i j hij s hs
    rcases (isParent_exampleTree_iff i j).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rfl
    · have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simp
  rootCurve_deriv_eq_of_isParent := by
    intro i j hij s hs
    rcases (isParent_exampleTree_iff i j).mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rfl
    · have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simp
  edgeTrace_inter_eq := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne
    rcases (isParent_exampleTree_iff a₁ b₁).mp h₁ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (isParent_exampleTree_iff a₂ b₂).mp h₂ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne rfl).elim
    · exact trace_inter_zero_one_one_two
    · exact trace_inter_zero_one_zero_three
    · rw [Set.inter_comm, Set.inter_comm {(1 : Fin 4), 2}]; exact trace_inter_zero_one_one_two
    · exact (hne rfl).elim
    · exact trace_inter_one_two_zero_three
    · rw [Set.inter_comm, Set.inter_comm {(0 : Fin 4), 3}]; exact trace_inter_zero_one_zero_three
    · rw [Set.inter_comm, Set.inter_comm {(0 : Fin 4), 3}]; exact trace_inter_one_two_zero_three
    · exact (hne rfl).elim

@[simp]
theorem exampleEmbeddedTree_T : exampleEmbeddedTree.T = exampleTree := by rfl

@[simp]
theorem exampleEmbeddedTree_r : exampleEmbeddedTree.r = 0 := by rfl

@[simp]
theorem exampleEmbeddedTree_nodePos : exampleEmbeddedTree.nodePos = exampleNodePos := by rfl

@[simp]
theorem exampleEmbeddedTree_rootCurve : exampleEmbeddedTree.rootCurve = exampleRootCurve := by rfl

theorem isParent_exampleEmbeddedTree_zero_one :
    IsParent exampleEmbeddedTree.isTree exampleEmbeddedTree.r 0 1 :=
  isParent_exampleTree_zero_one

theorem isParent_exampleEmbeddedTree_one_two :
    IsParent exampleEmbeddedTree.isTree exampleEmbeddedTree.r 1 2 :=
  isParent_exampleTree_one_two

theorem isParent_exampleEmbeddedTree_zero_three :
    IsParent exampleEmbeddedTree.isTree exampleEmbeddedTree.r 0 3 :=
  isParent_exampleTree_zero_three

theorem isParent_exampleEmbeddedTree_iff (i j : Fin 4) :
    IsParent exampleEmbeddedTree.isTree exampleEmbeddedTree.r i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3) :=
  isParent_exampleTree_iff i j

theorem isSequentialTriple_exampleEmbeddedTree_zero_one_two :
    IsSequentialTriple exampleEmbeddedTree.isTree exampleEmbeddedTree.r 0 1 2 :=
  isSequentialTriple_exampleTree_zero_one_two

theorem isBranchingTriple_exampleEmbeddedTree_zero_one_three :
    IsBranchingTriple exampleEmbeddedTree.isTree exampleEmbeddedTree.r 0 1 3 :=
  isBranchingTriple_exampleTree_zero_one_three

end Papers.arxiv_2507_11313
