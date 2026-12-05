module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Nadimpalli, Caleb Pascale, "On the
   Maximal Gaussian Perimeter of Convex Sets, Revisited", arXiv:2508.20079v1,
   https://arxiv.org/abs/2508.20079v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20079.GaussianTails
public import Papers.arxiv_2508_20079.SphericalCap

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Asymptotic Lower Bound Recovering Nazarov's Constant

This module formalizes the asymptotic analysis of the expected total influence of the random
polytope $\mathrm{Naz}(r_n, s_n)$ from Subsection 3.2 of Nadimpalli and Pascale
(`arXiv:2508.20079`), proving that for $r_n = n^{1/4}$ and
$s_n = \lfloor c_1 / \inf_{x \in A_n} F_n(x) \rfloor$ with $c_1 = \sqrt{2\pi} e^{-1/4}$, the
expected influence integral satisfies
$$
  \mathbb{E}_{x \sim N(0, I_n)}\!\left[s_n F_n(r_n, x) \tau_n \Pr_{v \sim S^{n-1}}[\langle x, v
    \rangle \le r_n]^{s_n - 1}\right] \ge (e^{-5/4} - \varepsilon)\sqrt{n}
$$
for every $\varepsilon > 0$ and all sufficiently large $n$, under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2508_20079

/-! ### 1. Elementary Analytic Inequalities -/

/-- Logarithmic Taylor lower bound: for `0 ≤ a ≤ 1 / 2`,
`-a - a ^ 2 / 2 - a ^ 3 ≤ Real.log (1 - a)`. -/
theorem log_one_sub_ge {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    -a - a ^ 2 / 2 - a ^ 3 ≤ Real.log (1 - a) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp
  let f : ℝ → ℝ := fun x ↦ Real.log (1 - x) + x + x ^ 2 / 2 + x ^ 3
  let f' : ℝ → ℝ := fun x ↦ x ^ 2 * (2 - 3 * x) / (1 - x)
  have hderiv : ∀ x ∈ Icc (0 : ℝ) a, HasDerivAt f (f' x) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const (2 : ℝ)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    exact (((hd_log.fun_add (hasDerivAt_id x)).fun_add h2).fun_add h3).congr_deriv
      (by dsimp [f']; field_simp [h1x.ne']; ring)
  have hmono : MonotoneOn f (Icc (0 : ℝ) a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hmem : x ∈ Icc (0 : ℝ) a := interior_subset hx
    rw [(hderiv x hmem).deriv]
    have h1x : 0 < 1 - x := by linarith [hmem.2]
    exact div_nonneg (by nlinarith [sq_nonneg x, hmem.2]) h1x.le
  have h0a := hmono ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  dsimp [f] at h0a; simp at h0a; linarith

/-- Exponential-quadratic lower bound on `1 - a`: for `0 ≤ a`,
`Real.exp (-a) * (1 - a ^ 2 * Real.exp a) ≤ 1 - a`. -/
theorem one_sub_ge_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) * (1 - a ^ 2 * Real.exp a) ≤ 1 - a := by
  have hrew : Real.exp (-a) * (1 - a ^ 2 * Real.exp a) = Real.exp (-a) - a ^ 2 := by
    calc Real.exp (-a) * (1 - a ^ 2 * Real.exp a)
        = Real.exp (-a) - a ^ 2 * (Real.exp (-a) * Real.exp a) := by ring
      _ = Real.exp (-a) - a ^ 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  let g' : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x)
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have ha1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have ha2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    convert (ha1.add ha2).sub h2 using 1; dsimp [g']; ring
  have hmono : Monotone g :=
    monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt) fun x ↦ by
      rw [(hderiv x).deriv]; dsimp [g']; linarith [Real.add_one_le_exp (-x)]
  have h0a := hmono ha
  dsimp [g] at h0a; simp at h0a; rw [hrew]; nlinarith [sq_nonneg a]

/-- Bernoulli's inequality for `0 ≤ b ≤ 1`: `1 - s * b ≤ (1 - b) ^ s`. -/
private lemma bernoulli_one_sub (s : ℕ) {b : ℝ} (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    1 - (s : ℝ) * b ≤ (1 - b) ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    push_cast; rw [pow_succ]
    calc 1 - ((k : ℝ) + 1) * b
        ≤ (1 - (k : ℝ) * b) * (1 - b) := by
          have hkb : 0 ≤ (k : ℝ) * b ^ 2 := by positivity
          linarith [show (1 - (k : ℝ) * b) * (1 - b) =
            1 - ((k : ℝ) + 1) * b + (k : ℝ) * b ^ 2 by ring]
      _ ≤ (1 - b) ^ k * (1 - b) := mul_le_mul_of_nonneg_right ih (by linarith)

/-- Power-exponential lower bound: for `s : ℕ` and `0 ≤ a ≤ 1`,
`Real.exp (-(s : ℝ) * a) * (1 - (s : ℝ) * a ^ 2 * Real.exp a) ≤ (1 - a) ^ s`. -/
theorem one_sub_pow_ge_exp_neg_mul (s : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (-(s : ℝ) * a) * (1 - (s : ℝ) * a ^ 2 * Real.exp a) ≤ (1 - a) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  set b : ℝ := a ^ 2 * Real.exp a
  have hb0 : 0 ≤ b := by positivity
  rcases lt_or_ge 1 b with hb1 | hb1
  · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hsb : 1 < (s : ℝ) * b := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)).trans
      (pow_nonneg (by linarith) s)
  · have hpow : (Real.exp (-a) * (1 - b)) ^ s ≤ (1 - a) ^ s :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by linarith)) (one_sub_ge_exp_neg_mul ha0) s
    have hexp_pow : (Real.exp (-a)) ^ s = Real.exp (-(s : ℝ) * a) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc Real.exp (-(s : ℝ) * a) * (1 - (s : ℝ) * a ^ 2 * Real.exp a)
        = Real.exp (-(s : ℝ) * a) * (1 - (s : ℝ) * b) := by simp only [b]; ring
      _ ≤ Real.exp (-(s : ℝ) * a) * (1 - b) ^ s :=
          mul_le_mul_of_nonneg_left (bernoulli_one_sub s hb0 hb1) (Real.exp_pos _).le
      _ = (Real.exp (-a) * (1 - b)) ^ s := by rw [mul_pow, hexp_pow]
      _ ≤ (1 - a) ^ s := hpow

/-! ### 2. Nazarov Shell, Helper Functions, and Parameter Choices -/

/-- Radius parameter `r_n = n ^ (1 / 4)` for the Nazarov polytope construction. -/
def nazarovRadius (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)

/-- Definitional unfolding lemma for `nazarovRadius`. -/
theorem nazarovRadius_def : nazarovRadius = fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  delta nazarovRadius; rfl

/-- Evaluation formula for `nazarovRadius`. -/
@[simp] theorem nazarovRadius_apply (n : ℕ) : nazarovRadius n = (n : ℝ) ^ ((1 : ℝ) / 4) := by
  delta nazarovRadius; rfl

/-- Positivity of `nazarovRadius n` for `n ≥ 1`. -/
theorem nazarovRadius_pos {n : ℕ} (hn : 1 ≤ n) : 0 < nazarovRadius n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

/-- Nonnegativity of `nazarovRadius n`. -/
theorem nazarovRadius_nonneg (n : ℕ) : 0 ≤ nazarovRadius n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Square identity `r_n ^ 2 = √n`. -/
theorem nazarovRadius_sq (n : ℕ) : nazarovRadius n ^ 2 = Real.sqrt n := by
  rw [nazarovRadius_apply, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    Real.sqrt_eq_rpow]
  norm_num

/-- Fourth-power identity `r_n ^ 4 = n`. -/
theorem nazarovRadius_pow_four (n : ℕ) : nazarovRadius n ^ 4 = (n : ℝ) := by
  calc nazarovRadius n ^ 4 = (nazarovRadius n ^ 2) ^ 2 := by ring
    _ = (Real.sqrt n) ^ 2 := by rw [nazarovRadius_sq]
    _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)

/-- Sixth-power identity `r_n ^ 6 = n * √n`. -/
theorem nazarovRadius_pow_six (n : ℕ) : nazarovRadius n ^ 6 = (n : ℝ) * Real.sqrt n := by
  calc nazarovRadius n ^ 6 = nazarovRadius n ^ 4 * nazarovRadius n ^ 2 := by ring
    _ = (n : ℝ) * Real.sqrt n := by rw [nazarovRadius_pow_four, nazarovRadius_sq]

/-- For `n ≥ 17`, `2 * r_n < √n`. -/
private lemma two_mul_nazarovRadius_lt_sqrt {n : ℕ} (hn : 17 ≤ n) :
    2 * nazarovRadius n < Real.sqrt n := by
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt4 : (4 : ℝ) < Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq_lt : (2 * nazarovRadius n) ^ 2 < (Real.sqrt n) ^ 2 := by
    calc (2 * nazarovRadius n) ^ 2 = 4 * Real.sqrt n := by rw [mul_pow, nazarovRadius_sq]; norm_num
      _ < Real.sqrt n ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg n) hsq_lt

/-- Thin spherical shell `A_n = {x ∈ ℝⁿ | √n - r_n ≤ ‖x‖ ≤ √n + r_n}`. -/
def nazarovShell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Real.sqrt n - nazarovRadius n ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + nazarovRadius n}

/-- Definitional unfolding lemma for `nazarovShell`. -/
theorem nazarovShell_def (n : ℕ) :
    nazarovShell n =
      {x | Real.sqrt n - nazarovRadius n ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + nazarovRadius n} := by
  delta nazarovShell; rfl

/-- Membership characterization for `nazarovShell`. -/
@[simp] theorem mem_nazarovShell_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ nazarovShell n ↔
      Real.sqrt n - nazarovRadius n ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + nazarovRadius n := by
  delta nazarovShell; rfl

/-- The shell `nazarovShell n` is closed. -/
theorem isClosed_nazarovShell (n : ℕ) : IsClosed (nazarovShell n) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

/-- The shell `nazarovShell n` is measurable. -/
theorem measurableSet_nazarovShell (n : ℕ) : MeasurableSet (nazarovShell n) :=
  (isClosed_nazarovShell n).measurableSet

/-- For `n ≥ 1`, `nazarovShell n` is nonempty. -/
theorem nazarovShell_nonempty {n : ℕ} (hn : 1 ≤ n) : (nazarovShell n).Nonempty := by
  refine ⟨Real.sqrt n • EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
  have hnorm : ‖Real.sqrt n • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = Real.sqrt n := by
    simp [norm_smul, abs_of_nonneg (Real.sqrt_nonneg n)]
  rw [mem_nazarovShell_iff, hnorm]
  have hr := nazarovRadius_nonneg n
  exact ⟨by linarith, by linarith⟩

private lemma gaussianVol_annulus_ge (n : ℕ) {w : ℝ} (hw : 0 < w) :
    1 - 2 * Real.exp (-w ^ 2 / 8) ≤
      gaussianVol n {x | Real.sqrt n - w ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + w} := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) |
      Real.sqrt n - w ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + w} :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  have hcompl : {x : EuclideanSpace ℝ (Fin n) |
      Real.sqrt n - w ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + w}ᶜ ⊆ {x | w ≤ |‖x‖ - Real.sqrt n|} := by
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le, le_abs, neg_sub] at hx ⊢
    rcases hx with h1 | h2 <;> [right; left] <;> linarith
  have hvol_compl := (gaussianVol_mono hcompl).trans (gaussianVol_norm_sub_sqrt_ge_le n hw)
  rw [gaussianVol_compl hm] at hvol_compl
  have hvol_compl' :
      1 - gaussianVol n {x | Real.sqrt n - w ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + w} ≤
        2 * Real.exp (-w ^ 2 / 8) := by convert hvol_compl using 3; ring
  linarith

/-- Gaussian volume lower bound on `nazarovShell n`:
`1 - 2 * exp(-√n / 8) ≤ gaussianVol n (nazarovShell n)`. -/
theorem gaussianVol_nazarovShell_ge {n : ℕ} (hn : 1 ≤ n) :
    1 - 2 * Real.exp (-Real.sqrt n / 8) ≤ gaussianVol n (nazarovShell n) := by
  rw [nazarovShell_def]
  convert gaussianVol_annulus_ge n (nazarovRadius_pos hn) using 3
  rw [nazarovRadius_sq]

/-- Radial density factor `F_n(r, x) = (r / ‖x‖) * max (1 - r^2 / ‖x‖^2) 0 ^ ((n - 3) / 2)`. -/
def nazarovF (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (r / ‖x‖) * max (1 - r ^ 2 / ‖x‖ ^ 2) 0 ^ (((n : ℝ) - 3) / 2)

/-- Definitional unfolding lemma for `nazarovF`. -/
theorem nazarovF_def :
    nazarovF = fun (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      (r / ‖x‖) * max (1 - r ^ 2 / ‖x‖ ^ 2) 0 ^ (((n : ℝ) - 3) / 2) := by
  delta nazarovF; rfl

/-- Evaluation formula for `nazarovF`. -/
@[simp] theorem nazarovF_apply (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nazarovF n r x = (r / ‖x‖) * max (1 - r ^ 2 / ‖x‖ ^ 2) 0 ^ (((n : ℝ) - 3) / 2) := by
  delta nazarovF; rfl

/-- Nonnegativity of `nazarovF` for `0 ≤ r`. -/
theorem nazarovF_nonneg {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nazarovF n r x :=
  mul_nonneg (div_nonneg hr (norm_nonneg x)) (Real.rpow_nonneg (le_max_right _ _) _)

/-- Global upper bound `nazarovF n r x ≤ 1` for `n ≥ 4` and `0 ≤ r`. -/
theorem nazarovF_le_one {n : ℕ} (hn : 4 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) : nazarovF n r x ≤ 1 := by
  rw [nazarovF_apply]
  have hp : 0 < ((n : ℝ) - 3) / 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases le_or_gt ‖x‖ r with hle | hgt
  · by_cases hx0 : ‖x‖ = 0
    · simp [hx0]
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hsq : 1 ≤ r ^ 2 / ‖x‖ ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hx_pos)]; exact pow_le_pow_left₀ hx_pos.le hle 2
    rw [max_eq_right (by linarith), Real.zero_rpow hp.ne', mul_zero]; exact zero_le_one
  · have hx_pos : 0 < ‖x‖ := hr.trans_lt hgt
    have hbase0 : 0 ≤ max (1 - r ^ 2 / ‖x‖ ^ 2) 0 := le_max_right _ _
    have hbase1 : max (1 - r ^ 2 / ‖x‖ ^ 2) 0 ≤ 1 :=
      max_le (by linarith [(by positivity : 0 ≤ r ^ 2 / ‖x‖ ^ 2)]) zero_le_one
    exact ((mul_le_mul ((div_le_one hx_pos).mpr hgt.le)
      (Real.rpow_le_one hbase0 hbase1 hp.le) (Real.rpow_nonneg hbase0 _) zero_le_one).trans_eq
      (mul_one 1))

/-- Tail comparison function
`G_n(r, x) = (τ_n * ‖x‖ / (r * (n - 3))) * exp(-(r^2 * (n - 3)) / (2 * ‖x‖^2))`. -/
def nazarovG (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (sphereCapNormConst n * ‖x‖ / (r * ((n : ℝ) - 3))) *
    Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2))

/-- Definitional unfolding lemma for `nazarovG`. -/
theorem nazarovG_def :
    nazarovG = fun (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      (sphereCapNormConst n * ‖x‖ / (r * ((n : ℝ) - 3))) *
        Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) := by
  delta nazarovG; rfl

/-- Evaluation formula for `nazarovG`. -/
@[simp] theorem nazarovG_apply (n : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nazarovG n r x =
      (sphereCapNormConst n * ‖x‖ / (r * ((n : ℝ) - 3))) *
        Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) := by
  delta nazarovG; rfl

private lemma nazarovG_pos_of_mem_shell {n : ℕ} (hn : 17 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nazarovShell n) :
    0 < nazarovG n (nazarovRadius n) x := by
  rw [mem_nazarovShell_iff] at hx
  have hr : 0 < nazarovRadius n := nazarovRadius_pos (by omega)
  have h2r : 2 * nazarovRadius n < Real.sqrt n := two_mul_nazarovRadius_lt_sqrt hn
  have hx_pos : 0 < ‖x‖ := by linarith [hx.1]
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [nazarovG_apply]
  exact mul_pos (div_pos (mul_pos (sphereCapNormConst_pos (by omega)) hx_pos)
    (mul_pos hr (by linarith))) (Real.exp_pos _)

/-- Optimal halfspace-calibration constant `c_1 = √(2π) * exp(-1 / 4)`. -/
def nazarovOptConst : ℝ := Real.sqrt (2 * Real.pi) * Real.exp (-(1 : ℝ) / 4)

/-- Definitional unfolding lemma for `nazarovOptConst`. -/
theorem nazarovOptConst_def :
    nazarovOptConst = Real.sqrt (2 * Real.pi) * Real.exp (-(1 : ℝ) / 4) := by
  delta nazarovOptConst; rfl

/-- Positivity of `nazarovOptConst`. -/
theorem nazarovOptConst_pos : 0 < nazarovOptConst := by
  rw [nazarovOptConst_def]; positivity

/-- Shell infimum `inf_{x ∈ A_n} F_n(r_n, x)`. -/
def nazarovFInf (n : ℕ) : ℝ := sInf (nazarovF n (nazarovRadius n) '' nazarovShell n)

/-- Definitional unfolding lemma for `nazarovFInf`. -/
theorem nazarovFInf_def :
    nazarovFInf = fun n : ℕ ↦ sInf (nazarovF n (nazarovRadius n) '' nazarovShell n) := by
  delta nazarovFInf; rfl

/-- Evaluation formula for `nazarovFInf`. -/
@[simp] theorem nazarovFInf_apply (n : ℕ) :
    nazarovFInf n = sInf (nazarovF n (nazarovRadius n) '' nazarovShell n) := by
  delta nazarovFInf; rfl

/-- For any `x ∈ nazarovShell n`, `nazarovFInf n ≤ nazarovF n (nazarovRadius n) x`. -/
theorem nazarovFInf_le_of_mem_shell {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nazarovShell n) : nazarovFInf n ≤ nazarovF n (nazarovRadius n) x := by
  rw [nazarovFInf_apply]
  exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact nazarovF_nonneg (nazarovRadius_nonneg n) y⟩
    ⟨x, hx, rfl⟩

/-- Strict positivity of `nazarovFInf n` for `n ≥ 17`. -/
theorem nazarovFInf_pos {n : ℕ} (hn : 17 ≤ n) : 0 < nazarovFInf n := by
  set r : ℝ := nazarovRadius n
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := nazarovRadius_pos (by omega)
  have h2r : 2 * r < Real.sqrt n := two_mul_nazarovRadius_lt_sqrt hn
  have ha_pos : 0 < Real.sqrt n - r := by linarith
  have hb_pos : 0 < Real.sqrt n + r := by positivity
  have hbase_pos : 0 < 1 - r ^ 2 / (Real.sqrt n - r) ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos ha_pos)]
    exact sq_lt_sq.mpr (by rw [abs_of_pos hr, abs_of_pos ha_pos]; linarith)
  have hlow_pos :
      0 < (r / (Real.sqrt n + r)) *
        (1 - r ^ 2 / (Real.sqrt n - r) ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    mul_pos (div_pos hr hb_pos) (Real.rpow_pos_of_pos hbase_pos _)
  refine hlow_pos.trans_le ?_
  rw [nazarovFInf_apply]
  refine le_csInf ((nazarovShell_nonempty (by omega)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_nazarovShell_iff] at hx
  have hx_pos : 0 < ‖x‖ := ha_pos.trans_le hx.1
  rw [nazarovF_apply]
  have h1 : r / (Real.sqrt n + r) ≤ r / ‖x‖ :=
    div_le_div_of_nonneg_left hr.le hx_pos hx.2
  have h2 : 1 - r ^ 2 / (Real.sqrt n - r) ^ 2 ≤ max (1 - r ^ 2 / ‖x‖ ^ 2) 0 := by
    have hdiv : r ^ 2 / ‖x‖ ^ 2 ≤ r ^ 2 / (Real.sqrt n - r) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos ha_pos)
        (pow_le_pow_left₀ ha_pos.le hx.1 2)
    exact (by linarith : 1 - r ^ 2 / (Real.sqrt n - r) ^ 2 ≤ 1 - r ^ 2 / ‖x‖ ^ 2).trans
      (le_max_left _ _)
  exact mul_le_mul h1 (Real.rpow_le_rpow hbase_pos.le h2 (by linarith))
    (Real.rpow_nonneg hbase_pos.le _) (div_nonneg hr.le hx_pos.le)

private lemma tendsto_nat_rpow_neg_quarter :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_nat_rpow_neg_half :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_one_sub_three_div_nat :
    Tendsto (fun n : ℕ ↦ 1 - 3 / (n : ℝ)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub
    ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)

private lemma tendsto_one_sub_three_div_rpow_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 - 3 / (n : ℝ)) / (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ k)
      atTop (𝓝 1) := by
  have hden : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ k) atTop (𝓝 ((1 - 0) ^ k)) :=
    (tendsto_const_nhds.sub tendsto_nat_rpow_neg_quarter).pow k
  convert tendsto_one_sub_three_div_nat.div hden (by norm_num) using 1; norm_num

private lemma sqrt_add_nazarovRadius_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n + nazarovRadius n = Real.sqrt n * (1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [nazarovRadius_apply, Real.sqrt_eq_rpow, mul_add, mul_one, ← Real.rpow_add hn_pos]
  congr 2; norm_num

private lemma sqrt_sub_nazarovRadius_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n - nazarovRadius n = Real.sqrt n * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [nazarovRadius_apply, Real.sqrt_eq_rpow, mul_sub, mul_one, ← Real.rpow_add hn_pos]
  congr 2; norm_num

/-- `nazarovFInf n → 0` as `n → ∞`. -/
theorem tendsto_nazarovFInf_zero : Tendsto nazarovFInf atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_nat_rpow_neg_quarter
  filter_upwards [eventually_ge_atTop 17] with n hn
  rw [Real.norm_of_nonneg (nazarovFInf_pos hn).le]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x0 : EuclideanSpace ℝ (Fin n) := Real.sqrt n • EuclideanSpace.single ⟨0, hn1⟩ 1
  have hx0_norm : ‖x0‖ = Real.sqrt n := by simp [x0, norm_smul, abs_of_nonneg (Real.sqrt_nonneg n)]
  have hx0_mem : x0 ∈ nazarovShell n := by
    rw [mem_nazarovShell_iff, hx0_norm]
    have hr := nazarovRadius_nonneg n
    exact ⟨by linarith, by linarith⟩
  refine (nazarovFInf_le_of_mem_shell hx0_mem).trans ?_
  rw [nazarovF_apply, hx0_norm, Real.sq_sqrt hn_pos.le]
  have hr_pos := nazarovRadius_pos hn1
  have hdiv0 : 0 ≤ nazarovRadius n ^ 2 / (n : ℝ) := by positivity
  have hrpow : max (1 - nazarovRadius n ^ 2 / (n : ℝ)) 0 ^ (((n : ℝ) - 3) / 2) ≤ 1 :=
    Real.rpow_le_one (le_max_right _ _) (max_le (by linarith) zero_le_one) (by linarith)
  have hdiv_eq : nazarovRadius n / Real.sqrt n = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [nazarovRadius_apply, Real.sqrt_eq_rpow, div_eq_mul_inv,
      ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  exact ((mul_le_mul_of_nonneg_left hrpow (div_nonneg hr_pos.le (Real.sqrt_nonneg n))).trans_eq
    (mul_one _)).trans_eq hdiv_eq

private lemma tendsto_nat_floor_div_atTop {f : ℕ → ℝ} (hf0 : Tendsto f atTop (𝓝 0))
    (hf_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < f n) :
    Tendsto (fun n : ℕ ↦ Nat.floor (nazarovOptConst / f n)) atTop atTop := by
  refine tendsto_nat_floor_atTop.comp
    (Tendsto.const_mul_atTop nazarovOptConst_pos (Tendsto.inv_tendsto_nhdsGT_zero ?_))
  rw [tendsto_nhdsWithin_iff]
  exact ⟨hf0, hf_pos.mono fun _ h ↦ mem_Ioi.mpr h⟩

private lemma tendsto_nat_floor_div_mul {f : ℕ → ℝ} (hf0 : Tendsto f atTop (𝓝 0))
    (hf_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < f n) :
    Tendsto (fun n : ℕ ↦ (Nat.floor (nazarovOptConst / f n) : ℝ) * f n)
      atTop (𝓝 nazarovOptConst) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦ nazarovOptConst - f n) (h := fun _ ↦ nazarovOptConst)
    (by simpa using tendsto_const_nhds.sub hf0) tendsto_const_nhds ?_ ?_
  · filter_upwards [hf_pos] with n hfp
    have hmul := mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (nazarovOptConst / f n)) hfp
    have heq : (nazarovOptConst / f n - 1) * f n = nazarovOptConst - f n := by field_simp [hfp.ne']
    linarith
  · filter_upwards [hf_pos] with n hfp
    exact (le_div_iff₀ hfp).mp (Nat.floor_le (div_nonneg nazarovOptConst_pos.le hfp.le))

/-- Number of halfspaces `s_n = ⌊c_1 / inf_{x ∈ A_n} F_n(x)⌋`. -/
def nazarovNumHalfspaces (n : ℕ) : ℕ := Nat.floor (nazarovOptConst / nazarovFInf n)

/-- Definitional unfolding lemma for `nazarovNumHalfspaces`. -/
theorem nazarovNumHalfspaces_def :
    nazarovNumHalfspaces = fun n : ℕ ↦ Nat.floor (nazarovOptConst / nazarovFInf n) := by
  delta nazarovNumHalfspaces; rfl

/-- Evaluation formula for `nazarovNumHalfspaces`. -/
@[simp] theorem nazarovNumHalfspaces_apply (n : ℕ) :
    nazarovNumHalfspaces n = Nat.floor (nazarovOptConst / nazarovFInf n) := by
  delta nazarovNumHalfspaces; rfl

/-- `nazarovNumHalfspaces n → ∞` as `n → ∞`. -/
theorem tendsto_nazarovNumHalfspaces_atTop : Tendsto nazarovNumHalfspaces atTop atTop := by
  simpa [nazarovNumHalfspaces_def] using tendsto_nat_floor_div_atTop tendsto_nazarovFInf_zero
    ((eventually_ge_atTop 17).mono fun _ hn ↦ nazarovFInf_pos hn)

/-- Eventually `1 ≤ nazarovNumHalfspaces n`. -/
theorem eventually_nazarovNumHalfspaces_pos :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ nazarovNumHalfspaces n :=
  tendsto_nazarovNumHalfspaces_atTop.eventually_ge_atTop 1

/-- `s_n * inf_{x ∈ A_n} F_n(x) ≤ c_1` whenever `17 ≤ n`. -/
theorem nazarovNumHalfspaces_mul_nazarovFInf_le {n : ℕ} (hn : 17 ≤ n) :
    (nazarovNumHalfspaces n : ℝ) * nazarovFInf n ≤ nazarovOptConst := by
  have hinf_pos : 0 < nazarovFInf n := nazarovFInf_pos hn
  exact (le_div_iff₀ hinf_pos).mp
    (Nat.floor_le (div_nonneg nazarovOptConst_pos.le hinf_pos.le))

/-- `s_n * inf_{x ∈ A_n} F_n(x) → c_1` as `n → ∞`. -/
theorem tendsto_nazarovNumHalfspaces_mul_nazarovFInf :
    Tendsto (fun n ↦ (nazarovNumHalfspaces n : ℝ) * nazarovFInf n) atTop (𝓝 nazarovOptConst) := by
  simpa [nazarovNumHalfspaces_def] using tendsto_nat_floor_div_mul tendsto_nazarovFInf_zero
    ((eventually_ge_atTop 17).mono fun _ hn ↦ nazarovFInf_pos hn)

/-- Integrand `s * F_n(r, x) * τ_n * Pr_{v ~ S^{n-1}}[⟪x, v⟫ ≤ r] ^ (s - 1)` in the expected
total influence representation. -/
def nazarovInfluenceIntegrand (n s : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (s : ℝ) * nazarovF n r x * sphereCapNormConst n *
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}) ^ (s - 1)

/-- Definitional unfolding lemma for `nazarovInfluenceIntegrand`. -/
theorem nazarovInfluenceIntegrand_def :
    nazarovInfluenceIntegrand = fun (n s : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
      (s : ℝ) * nazarovF n r x * sphereCapNormConst n *
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}) ^ (s - 1) := by
  delta nazarovInfluenceIntegrand; rfl

/-- Evaluation formula for `nazarovInfluenceIntegrand`. -/
@[simp] theorem nazarovInfluenceIntegrand_apply (n s : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nazarovInfluenceIntegrand n s r x =
      (s : ℝ) * nazarovF n r x * sphereCapNormConst n *
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}) ^ (s - 1) := by
  delta nazarovInfluenceIntegrand; rfl

/-- Expected influence integral `E_{x ~ N(0, I_n)}[nazarovInfluenceIntegrand n s r x]`. -/
def nazarovExpectedInfluenceRHS (n s : ℕ) (r : ℝ) : ℝ :=
  ∫ x, nazarovInfluenceIntegrand n s r x
    ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding lemma for `nazarovExpectedInfluenceRHS`. -/
theorem nazarovExpectedInfluenceRHS_def :
    nazarovExpectedInfluenceRHS = fun (n s : ℕ) (r : ℝ) ↦
      ∫ x, nazarovInfluenceIntegrand n s r x
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  delta nazarovExpectedInfluenceRHS; rfl

/-- Evaluation formula for `nazarovExpectedInfluenceRHS`. -/
@[simp] theorem nazarovExpectedInfluenceRHS_apply (n s : ℕ) (r : ℝ) :
    nazarovExpectedInfluenceRHS n s r =
      ∫ x, nazarovInfluenceIntegrand n s r x
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  delta nazarovExpectedInfluenceRHS; rfl

/-- Nonnegativity of `nazarovInfluenceIntegrand` for `n ≥ 2` and `0 ≤ r`. -/
theorem nazarovInfluenceIntegrand_nonneg {n : ℕ} (hn : 2 ≤ n) (s : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ nazarovInfluenceIntegrand n s r x := by
  rw [nazarovInfluenceIntegrand_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (nazarovF_nonneg hr x))
    (sphereCapNormConst_pos hn).le) (pow_nonneg measureReal_nonneg _)

/-- Uniform upper bound `nazarovInfluenceIntegrand n s r x ≤ s * τ_n` for `n ≥ 4` and `0 ≤ r`. -/
theorem nazarovInfluenceIntegrand_le {n : ℕ} (hn : 4 ≤ n) (s : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) :
    nazarovInfluenceIntegrand n s r x ≤ (s : ℝ) * sphereCapNormConst n := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [nazarovInfluenceIntegrand_apply]
  have htau : 0 ≤ sphereCapNormConst n := (sphereCapNormConst_pos (by omega)).le
  have hpow1 : ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}) ^ (s - 1) ≤ 1 :=
    pow_le_one₀ measureReal_nonneg measureReal_le_one
  calc (s : ℝ) * nazarovF n r x * sphereCapNormConst n * _
      ≤ ((s : ℝ) * 1 * sphereCapNormConst n) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nazarovF_le_one hn hr x) (Nat.cast_nonneg s)) htau)
          hpow1 (pow_nonneg measureReal_nonneg _) (by positivity)
    _ = (s : ℝ) * sphereCapNormConst n := by ring

/-- Measurability of `nazarovInfluenceIntegrand n s r` for `n ≥ 3` and `0 ≤ r`. -/
theorem measurable_nazarovInfluenceIntegrand {n : ℕ} (hn : 3 ≤ n) (s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Measurable (nazarovInfluenceIntegrand n s r) := by
  rw [nazarovInfluenceIntegrand_def]
  have hp_nonneg : 0 ≤ ((n : ℝ) - 3) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hg_cont : Continuous (fun z : ℝ ↦ (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) :=
    (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hp_nonneg
  have hprim_cont :
      Continuous (fun u : ℝ ↦ ∫ z in (-1 : ℝ)..u, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (-1) u)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).continuousAt
  have hcap_eq :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        if x = 0 then 1
        else sphereCapNormConst n *
          ∫ z in (-1 : ℝ)..min (r / ‖x‖) 1, (1 - z ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    ext x
    split_ifs with hx0
    · subst hx0; exact uniformSphereMeasure_inner_le_zero (by omega) hr
    · exact uniformSphereMeasure_inner_le_eq (by omega) hx0 hr
  have hcap_meas :
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}) := by
    rw [hcap_eq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.mul
        (hprim_cont.measurable.comp ((measurable_const.div measurable_norm).min measurable_const)))
  exact ((measurable_const.mul (by rw [nazarovF_def]; fun_prop)).mul measurable_const).mul
    (hcap_meas.pow_const (s - 1))

/-- Integrability of `nazarovInfluenceIntegrand n s r` against `stdGaussian` for `n ≥ 4`,
`0 ≤ r`. -/
theorem integrable_nazarovInfluenceIntegrand {n : ℕ} (hn : 4 ≤ n) (s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (nazarovInfluenceIntegrand n s r)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  Integrable.of_bound
    (measurable_nazarovInfluenceIntegrand (by omega) s hr).aestronglyMeasurable
    ((s : ℝ) * sphereCapNormConst n)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (nazarovInfluenceIntegrand_nonneg (by omega) s hr x)]
      exact nazarovInfluenceIntegrand_le hn s hr x)

/-- Nonnegativity of `nazarovExpectedInfluenceRHS` for `n ≥ 2` and `0 ≤ r`. -/
theorem nazarovExpectedInfluenceRHS_nonneg {n : ℕ} (hn : 2 ≤ n) (s : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ nazarovExpectedInfluenceRHS n s r := by
  rw [nazarovExpectedInfluenceRHS_apply]
  exact integral_nonneg fun x ↦ nazarovInfluenceIntegrand_nonneg hn s hr x

/-! ### 3. Asymptotic Shell Ratios and Main Lower Bound -/

/-- Uniform lower bound on `nazarovF n r_n x / nazarovG n r_n x` across `x ∈ nazarovShell n`:
for every `η > 0`, eventually `(nazarovOptConst - η) * nazarovG n r_n x ≤ nazarovF n r_n x` for
all `x ∈ nazarovShell n`. -/
theorem eventually_nazarovF_div_nazarovG_ge {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ nazarovShell n,
      (nazarovOptConst - η) * nazarovG n (nazarovRadius n) x ≤
        nazarovF n (nazarovRadius n) x := by
  have hlim_pref :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) - 3) / (Real.sqrt n + nazarovRadius n) ^ 2) atTop (𝓝 1) := by
    have hrew : ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) - 3) / (Real.sqrt n + nazarovRadius n) ^ 2 =
          (1 - 3 / (n : ℝ)) / (1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [sqrt_add_nazarovRadius_eq hn, mul_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    have hden : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
      (tendsto_const_nhds.add tendsto_nat_rpow_neg_quarter).pow 2
    convert tendsto_one_sub_three_div_nat.div hden (by norm_num) using 1; norm_num
  have hlim_q1 :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - nazarovRadius n) ^ 4) atTop (𝓝 1) := by
    have hrew : ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - nazarovRadius n) ^ 4 =
          (1 - 3 / (n : ℝ)) / (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 := by
      filter_upwards [eventually_ge_atTop 17] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsq4 : Real.sqrt n ^ 4 = (n : ℝ) ^ 2 := by
        calc Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 := by ring
          _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      rw [sqrt_sub_nazarovRadius_eq (by omega), mul_pow, hsq4]; field_simp [hn_pos.ne']
    exact Tendsto.congr' (EventuallyEq.symm hrew) (tendsto_one_sub_three_div_rpow_pow 4)
  have hlim_q2 :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - nazarovRadius n) ^ 6)
        atTop (𝓝 0) := by
    have hrew : ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - nazarovRadius n) ^ 6 =
          ((1 - 3 / (n : ℝ)) / (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 17] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsq6 : Real.sqrt n ^ 6 = (n : ℝ) ^ 3 := by
        calc Real.sqrt n ^ 6 = (Real.sqrt n ^ 2) ^ 3 := by ring
          _ = (n : ℝ) ^ 3 := by rw [Real.sq_sqrt hn_pos.le]
      have hsr : Real.sqrt n * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
      rw [sqrt_sub_nazarovRadius_eq (by omega), mul_pow, hsq6]
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc ((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) /
            ((n : ℝ) ^ 3 * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6)
          = (((n : ℝ) - 3) * (n : ℝ) / ((n : ℝ) ^ 3 * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6)) *
              (Real.sqrt n * (Real.sqrt n * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
              rw [hsr]; ring
        _ = ((1 - 3 / (n : ℝ)) / (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
              calc (((n : ℝ) - 3) * (n : ℝ) / ((n : ℝ) ^ 3 * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6)) *
                    (Real.sqrt n * (Real.sqrt n * (n : ℝ) ^ (-(1 / 2 : ℝ))))
                  = (((n : ℝ) - 3) * (n : ℝ) * (Real.sqrt n * Real.sqrt n) /
                      ((n : ℝ) ^ 3 * (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6)) *
                      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
                _ = ((1 - 3 / (n : ℝ)) / (1 - (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6) *
                      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hsq]; field_simp [hn_pos.ne']
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    convert (tendsto_one_sub_three_div_rpow_pow 6).mul tendsto_nat_rpow_neg_half using 1; norm_num
  have hlim_prod :
      Tendsto (fun n : ℕ ↦
        Real.sqrt (2 * Real.pi) *
          (((n : ℝ) - 3) / (Real.sqrt n + nazarovRadius n) ^ 2) *
          Real.exp (-(((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - nazarovRadius n) ^ 4) / 4 -
            (((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - nazarovRadius n) ^ 6) / 2))
        atTop (𝓝 nazarovOptConst) := by
    have hexp_lim :
        Tendsto (fun n : ℕ ↦
          Real.exp (-(((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - nazarovRadius n) ^ 4) / 4 -
            (((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - nazarovRadius n) ^ 6) / 2))
          atTop (𝓝 (Real.exp (-(1 : ℝ) / 4))) := by
      convert Real.continuous_exp.continuousAt.tendsto.comp
        ((hlim_q1.neg.div_const 4).sub (hlim_q2.div_const 2)) using 2
      · rfl
      · congr 1; norm_num
    rw [nazarovOptConst_def]
    convert (hlim_pref.const_mul (Real.sqrt (2 * Real.pi))).mul hexp_lim using 2; ring
  filter_upwards [eventually_ge_atTop 64,
    hlim_prod.eventually (Ioi_mem_nhds (by linarith : nazarovOptConst - η < nazarovOptConst))] with
    n hn hprod_gt x hx
  have hG_pos := nazarovG_pos_of_mem_shell (by omega) hx
  rw [mem_nazarovShell_iff] at hx
  set r : ℝ := nazarovRadius n
  have hn_real : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : 0 < (n : ℝ) - 3 := by linarith
  have hr : 0 < r := nazarovRadius_pos (by omega)
  have h2r : 2 * r < Real.sqrt n := two_mul_nazarovRadius_lt_sqrt (by omega)
  have ha_pos : 0 < Real.sqrt n - r := by linarith
  have hx_pos : 0 < ‖x‖ := hr.trans (by linarith [hx.1])
  have htau_pos : 0 < sphereCapNormConst n := sphereCapNormConst_pos (by omega)
  set a : ℝ := r ^ 2 / ‖x‖ ^ 2
  have ha0 : 0 ≤ a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; exact Real.sqrt_le_sqrt (by linarith)
    have hnum_le : r ^ 2 ≤ ‖x‖ ^ 2 / 2 := by rw [nazarovRadius_sq]; nlinarith [hx.1]
    rw [div_le_div_iff₀ (sq_pos_of_pos hx_pos) (by norm_num)]; linarith
  have h1a_pos : 0 < 1 - a := by linarith
  have hrpow_ge :
      Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2) -
        (((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - r) ^ 4) / 4 -
        (((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - r) ^ 6) / 2) ≤
      (1 - a) ^ (((n : ℝ) - 3) / 2) := by
    rw [Real.rpow_def_of_pos h1a_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (log_one_sub_ge ha0 ha_half)
      (by linarith : 0 ≤ ((n : ℝ) - 3) / 2)
    have ha2 : a ^ 2 = (n : ℝ) / ‖x‖ ^ 4 := by
      simp only [a, div_pow, ← pow_mul]; norm_num; rw [nazarovRadius_pow_four]
    have ha3 : a ^ 3 = ((n : ℝ) * Real.sqrt n) / ‖x‖ ^ 6 := by
      simp only [a, div_pow, ← pow_mul]; norm_num; rw [nazarovRadius_pow_six]
    have ha2_le : ((n : ℝ) - 3) * a ^ 2 / 4 ≤
        ((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - r) ^ 4 / 4 := by
      rw [ha2, ← mul_div_assoc]; gcongr; exact hx.1
    have ha3_le : ((n : ℝ) - 3) * a ^ 3 / 2 ≤
        ((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - r) ^ 6 / 2 := by
      rw [ha3, ← mul_div_assoc]; gcongr; exact hx.1
    have hexp_eq :
        (((n : ℝ) - 3) / 2) * (-a - a ^ 2 / 2 - a ^ 3) =
          -(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2) -
            ((n : ℝ) - 3) * a ^ 2 / 4 - ((n : ℝ) - 3) * a ^ 3 / 2 := by simp only [a]; ring
    linarith
  have hpref_ge :
      Real.sqrt (2 * Real.pi) * (((n : ℝ) - 3) / (Real.sqrt n + r) ^ 2) ≤
        r ^ 2 * ((n : ℝ) - 3) / (sphereCapNormConst n * ‖x‖ ^ 2) := by
    have htau_inv : Real.sqrt (2 * Real.pi) / Real.sqrt n ≤ (sphereCapNormConst n)⁻¹ := by
      have h1 : sphereCapNormConst n ≤ Real.sqrt n / Real.sqrt (2 * Real.pi) := by
        simpa [Real.sqrt_div (Nat.cast_nonneg n)] using sphereCapNormConst_le (by omega)
      have h2 := inv_anti₀ htau_pos h1; rwa [inv_div] at h2
    have hdiv_x : ((n : ℝ) - 3) / (Real.sqrt n + r) ^ 2 ≤ ((n : ℝ) - 3) / ‖x‖ ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hx_pos)
        (pow_le_pow_left₀ hx_pos.le hx.2 2)
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    calc Real.sqrt (2 * Real.pi) * (((n : ℝ) - 3) / (Real.sqrt n + r) ^ 2)
        = (Real.sqrt (2 * Real.pi) / Real.sqrt n) * Real.sqrt n *
            (((n : ℝ) - 3) / (Real.sqrt n + r) ^ 2) := by field_simp [hsn]
      _ ≤ (sphereCapNormConst n)⁻¹ * r ^ 2 * (((n : ℝ) - 3) / ‖x‖ ^ 2) := by
          rw [nazarovRadius_sq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right htau_inv (Real.sqrt_nonneg n))
            hdiv_x (div_nonneg (by linarith) (by positivity))
            (mul_nonneg (inv_nonneg.mpr htau_pos.le) (Real.sqrt_nonneg n))
      _ = r ^ 2 * ((n : ℝ) - 3) / (sphereCapNormConst n * ‖x‖ ^ 2) := by
          field_simp [htau_pos.ne', hx_pos.ne']
  have hexp_mul :
      Real.exp (-(((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - r) ^ 4) / 4 -
        (((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - r) ^ 6) / 2) ≤
      (1 - a) ^ (((n : ℝ) - 3) / 2) *
        Real.exp ((r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) := by
    have hsplit :
        Real.exp (-(((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - r) ^ 4) / 4 -
          (((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - r) ^ 6) / 2) =
        Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2) -
          (((n : ℝ) - 3) * (n : ℝ) / (Real.sqrt n - r) ^ 4) / 4 -
          (((n : ℝ) - 3) * ((n : ℝ) * Real.sqrt n) / (Real.sqrt n - r) ^ 6) / 2) *
        Real.exp ((r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hrpow_ge (Real.exp_pos _).le
  have hF_eq :
      nazarovF n r x =
        (r ^ 2 * ((n : ℝ) - 3) / (sphereCapNormConst n * ‖x‖ ^ 2)) *
          ((1 - a) ^ (((n : ℝ) - 3) / 2) *
            Real.exp ((r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2))) * nazarovG n r x := by
    rw [nazarovF_apply, nazarovG_apply, max_eq_left h1a_pos.le]
    have hexp_cancel :
        Real.exp ((r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) *
          Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (r / ‖x‖) * (1 - a) ^ (((n : ℝ) - 3) / 2)
        = (r / ‖x‖) * (1 - a) ^ (((n : ℝ) - 3) / 2) *
            (Real.exp ((r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2)) *
              Real.exp (-(r ^ 2 * ((n : ℝ) - 3)) / (2 * ‖x‖ ^ 2))) := by rw [hexp_cancel, mul_one]
      _ = _ := by field_simp [htau_pos.ne', hx_pos.ne', hr.ne', hn3.ne']
  rw [hF_eq]
  exact mul_le_mul_of_nonneg_right
    (hprod_gt.le.trans (mul_le_mul hpref_ge hexp_mul (Real.exp_pos _).le (by positivity)))
    hG_pos.le

/-- Asymptotic infimum comparison: for every `η > 0`, eventually
`(nazarovOptConst - η) * sInf (nazarovG n r_n '' nazarovShell n) ≤ nazarovFInf n`. -/
theorem eventually_nazarovFInf_ge_mul_sInf_nazarovG {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (nazarovOptConst - η) * sInf (nazarovG n (nazarovRadius n) '' nazarovShell n) ≤
        nazarovFInf n := by
  have hc1_pos := nazarovOptConst_pos
  by_cases hη_ge : nazarovOptConst ≤ η
  · filter_upwards [eventually_ge_atTop 17] with n hn
    have hsInf_nonneg : 0 ≤ sInf (nazarovG n (nazarovRadius n) '' nazarovShell n) :=
      Real.sInf_nonneg (by rintro _ ⟨y, hy, rfl⟩; exact (nazarovG_pos_of_mem_shell hn hy).le)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsInf_nonneg).trans (nazarovFInf_pos hn).le
  push Not at hη_ge
  filter_upwards [eventually_ge_atTop 17, eventually_nazarovF_div_nazarovG_ge hη] with n hn hFG
  rw [nazarovFInf_apply]
  refine le_csInf ((nazarovShell_nonempty (by omega)).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  refine (mul_le_mul_of_nonneg_left ?_ (by linarith)).trans (hFG x hx)
  exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (nazarovG_pos_of_mem_shell hn hy).le⟩
    ⟨x, hx, rfl⟩

/-! ### 4. Wide-Shell Oscillation Counterexample to `(eq:mass)` and Constant-Width Repair -/

private lemma nazarovF_image_bddBelow {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (S : Set (EuclideanSpace ℝ (Fin n))) : BddBelow (nazarovF n r '' S) :=
  ⟨0, by rintro _ ⟨y, _, rfl⟩; exact nazarovF_nonneg hr y⟩

private lemma nazarovG_image_bddBelow {n : ℕ} (hn : 17 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ⊆ nazarovShell n) :
    BddBelow (nazarovG n (nazarovRadius n) '' S) :=
  ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact (nazarovG_pos_of_mem_shell hn (hS hy)).le⟩

private lemma nazarovG_ratio_eq {n : ℕ} (hn : 17 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nazarovShell n) (hy : y ∈ nazarovShell n) :
    nazarovG n (nazarovRadius n) x =
      (‖x‖ / ‖y‖) *
        Real.exp ((nazarovRadius n ^ 2 * ((n : ℝ) - 3) / 2) * (1 / ‖y‖ ^ 2 - 1 / ‖x‖ ^ 2)) *
        nazarovG n (nazarovRadius n) y := by
  rw [mem_nazarovShell_iff] at hx hy
  set r : ℝ := nazarovRadius n
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := nazarovRadius_pos (by omega)
  have h2r : 2 * r < Real.sqrt n := two_mul_nazarovRadius_lt_sqrt hn
  have hx_pos : 0 < ‖x‖ := by linarith [hx.1]
  have hy_pos : 0 < ‖y‖ := by linarith [hy.1]
  rw [nazarovG_apply, nazarovG_apply, ← mul_assoc, mul_right_comm (‖x‖ / ‖y‖), mul_assoc,
    ← Real.exp_add]
  congr 1
  · field_simp [hy_pos.ne', hr.ne', (by linarith : (n : ℝ) - 3 ≠ 0)]
  · congr 1; field_simp [hx_pos.ne', hy_pos.ne']; ring

private lemma tendsto_sqrt_sub_two_div_two_pi_mul_nat :
    Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ))))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  have harg : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ)))
      atTop (𝓝 (1 / (2 * Real.pi))) := by
    have hnum : Tendsto (fun n : ℕ ↦ 1 - 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine Tendsto.congr' (EventuallyEq.symm ?_) (by simpa using hnum.div_const (2 * Real.pi))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    field_simp [hn_pos.ne']
  convert Real.continuous_sqrt.continuousAt.tendsto.comp harg using 2
  · rfl
  · rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma nazarovShell_boundary_spec {n : ℕ} (hn : 17 ≤ n) :
    let x_out : EuclideanSpace ℝ (Fin n) :=
      (Real.sqrt n + nazarovRadius n) • EuclideanSpace.single ⟨0, by omega⟩ 1
    let x_in : EuclideanSpace ℝ (Fin n) :=
      (Real.sqrt n - nazarovRadius n) • EuclideanSpace.single ⟨0, by omega⟩ 1
    ‖x_out‖ = Real.sqrt n + nazarovRadius n ∧ ‖x_in‖ = Real.sqrt n - nazarovRadius n ∧
      x_out ∈ nazarovShell n ∧ x_in ∈ nazarovShell n := by
  dsimp only
  have hr_nonneg := nazarovRadius_nonneg n
  have h2r := two_mul_nazarovRadius_lt_sqrt hn
  have h1 : 0 ≤ Real.sqrt n + nazarovRadius n := by linarith [Real.sqrt_nonneg n]
  have h2 : 0 ≤ Real.sqrt n - nazarovRadius n := by linarith
  have hout :
      ‖(Real.sqrt n + nazarovRadius n) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ =
        Real.sqrt n + nazarovRadius n := by
    simp [-nazarovRadius_apply, norm_smul, abs_of_nonneg h1]
  have hin :
      ‖(Real.sqrt n - nazarovRadius n) • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ =
        Real.sqrt n - nazarovRadius n := by
    simp [-nazarovRadius_apply, norm_smul, abs_of_nonneg h2]
  refine ⟨hout, hin, ?_, ?_⟩
  · rw [mem_nazarovShell_iff, hout]; exact ⟨by linarith, le_rfl⟩
  · rw [mem_nazarovShell_iff, hin]; exact ⟨le_rfl, by linarith⟩

/-- Exact ratio of `nazarovG` at the outer and inner boundaries of `nazarovShell n` diverges to
`+∞` (growing like `exp(2 n^{1/4})`), refuting `G(x) / inf_{y ∈ A} G(y) = 1 + o(1)` on the
`n^{1/4}`-wide shell `A = nazarovShell n`. -/
theorem tendsto_nazarovG_shell_ratio_atTop :
    Tendsto
      (fun n : ℕ ↦
        if hn : 1 ≤ n then
          nazarovG n (nazarovRadius n)
            ((Real.sqrt n + nazarovRadius n) • EuclideanSpace.single ⟨0, hn⟩ 1) /
          nazarovG n (nazarovRadius n)
            ((Real.sqrt n - nazarovRadius n) • EuclideanSpace.single ⟨0, hn⟩ 1)
        else 0)
      atTop atTop := by
  have hexp_arg_atTop :
      Tendsto (fun n : ℕ ↦
        2 * ((n : ℝ) - 3) * ((n : ℝ) * nazarovRadius n) / ((n : ℝ) - Real.sqrt n) ^ 2)
        atTop atTop := by
    have hlow : ∀ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ ((1 : ℝ) / 4) ≤
          2 * ((n : ℝ) - 3) * ((n : ℝ) * nazarovRadius n) / ((n : ℝ) - Real.sqrt n) ^ 2 := by
      filter_upwards [eventually_ge_atTop 17] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnum_nonneg : 0 ≤ 2 * ((n : ℝ) - 3) * ((n : ℝ) * nazarovRadius n) :=
        mul_nonneg (mul_nonneg zero_le_two (by linarith))
          (mul_nonneg hn_pos.le (nazarovRadius_nonneg n))
      have hns_pos : 0 < (n : ℝ) - Real.sqrt n := by
        have hsqrt_lt : Real.sqrt n < (n : ℝ) := by
          conv_rhs => rw [← Real.sqrt_sq hn_pos.le]
          exact Real.sqrt_lt_sqrt hn_pos.le (by nlinarith)
        linarith
      have h1 : 2 * ((n : ℝ) - 3) * ((n : ℝ) * nazarovRadius n) / (n : ℝ) ^ 2 ≤
          2 * ((n : ℝ) - 3) * ((n : ℝ) * nazarovRadius n) / ((n : ℝ) - Real.sqrt n) ^ 2 :=
        div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hns_pos)
          (pow_le_pow_left₀ hns_pos.le (by linarith [Real.sqrt_nonneg n]) 2)
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 4) ≤
          2 * ((n : ℝ) - 3) * ((n : ℝ) * nazarovRadius n) / (n : ℝ) ^ 2 := by
        rw [nazarovRadius_apply, le_div_iff₀ (sq_pos_of_pos hn_pos)]
        have hp : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hn_pos.le _
        have hqp : 0 ≤ (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := mul_nonneg hn_pos.le hp
        calc (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ 2
            = (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
          _ ≤ 2 * ((n : ℝ) - 3) * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_right (by linarith) hqp
      exact h2.trans h1
    exact tendsto_atTop_mono' atTop hlow
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
        tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hexp_arg_atTop)
  filter_upwards [eventually_ge_atTop 17] with n hn
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, dite_true]
  obtain ⟨hx_out_norm, hx_in_norm, hx_out_mem, hx_in_mem⟩ := nazarovShell_boundary_spec hn
  set r : ℝ := nazarovRadius n
  have hr : 0 < r := nazarovRadius_pos hn1
  have h2r : 2 * r < Real.sqrt n := two_mul_nazarovRadius_lt_sqrt hn
  have ha_pos : 0 < Real.sqrt n - r := by linarith
  have hb_pos : 0 < Real.sqrt n + r := by positivity
  have hGin_pos := nazarovG_pos_of_mem_shell hn hx_in_mem
  rw [nazarovG_ratio_eq hn hx_out_mem hx_in_mem, mul_div_cancel_right₀ _ hGin_pos.ne',
    hx_out_norm, hx_in_norm]
  have hprod_sr : (Real.sqrt n - r) * (Real.sqrt n + r) = (n : ℝ) - Real.sqrt n := by
    linear_combination Real.sq_sqrt (Nat.cast_nonneg n) - nazarovRadius_sq n
  have hexp_eq :
      (r ^ 2 * ((n : ℝ) - 3) / 2) * (1 / (Real.sqrt n - r) ^ 2 - 1 / (Real.sqrt n + r) ^ 2) =
        2 * ((n : ℝ) - 3) * ((n : ℝ) * r) / ((n : ℝ) - Real.sqrt n) ^ 2 := by
    rw [div_sub_div _ _ (pow_ne_zero 2 ha_pos.ne') (pow_ne_zero 2 hb_pos.ne'),
      ← mul_pow, hprod_sr, nazarovRadius_sq]
    calc (Real.sqrt n * ((n : ℝ) - 3) / 2) *
          ((1 * (Real.sqrt n + r) ^ 2 - (Real.sqrt n - r) ^ 2 * 1) / ((n : ℝ) - Real.sqrt n) ^ 2)
        = 2 * ((n : ℝ) - 3) * (Real.sqrt n ^ 2 * r) / ((n : ℝ) - Real.sqrt n) ^ 2 := by ring
      _ = 2 * ((n : ℝ) - 3) * ((n : ℝ) * r) / ((n : ℝ) - Real.sqrt n) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hexp_eq]
  exact le_mul_of_one_le_left (Real.exp_pos _).le ((one_le_div ha_pos).mpr (by linarith))

/-- Refutation of uniform ratio control on `nazarovShell n`: for every `C > 0`, it is false
that eventually `nazarovG n r_n x ≤ C * sInf (nazarovG n r_n '' nazarovShell n)` for all
`x ∈ nazarovShell n`. -/
theorem not_eventually_nazarovG_le_mul_sInf_nazarovG {C : ℝ} (hC : 0 < C) :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ nazarovShell n,
      nazarovG n (nazarovRadius n) x ≤
        C * sInf (nazarovG n (nazarovRadius n) '' nazarovShell n) := by
  intro hall
  obtain ⟨n, ⟨⟨hbound, hgt⟩, hn⟩⟩ :=
    ((hall.and (tendsto_nazarovG_shell_ratio_atTop.eventually_gt_atTop C)).and
      (eventually_ge_atTop 17)).exists
  have hn1 : 1 ≤ n := by omega
  simp only [hn1, dite_true] at hgt
  obtain ⟨_, _, hx_out_mem, hx_in_mem⟩ := nazarovShell_boundary_spec hn
  have hGin_pos := nazarovG_pos_of_mem_shell hn hx_in_mem
  have hsInf_le : sInf (nazarovG n (nazarovRadius n) '' nazarovShell n) ≤
      nazarovG n (nazarovRadius n)
        ((Real.sqrt n - nazarovRadius n) • EuclideanSpace.single ⟨0, hn1⟩ 1) :=
    csInf_le (nazarovG_image_bddBelow hn Subset.rfl) ⟨_, hx_in_mem, rfl⟩
  have h1 := (hbound _ hx_out_mem).trans (mul_le_mul_of_nonneg_left hsInf_le hC.le)
  rw [lt_div_iff₀ hGin_pos] at hgt; linarith

/-- Constant-width spherical shell `A_n(δ) = {x ∈ ℝⁿ | √n - δ ≤ ‖x‖ ≤ √n + δ}` (`δ > 0`)
for uniform radial control of the spherical cap tail. -/
def nazarovThinShell (n : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Real.sqrt n - δ ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + δ}

/-- Definitional unfolding lemma for `nazarovThinShell`. -/
theorem nazarovThinShell_def (n : ℕ) (δ : ℝ) :
    nazarovThinShell n δ = {x | Real.sqrt n - δ ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + δ} := by
  delta nazarovThinShell; rfl

/-- Membership characterization for `nazarovThinShell`. -/
@[simp] theorem mem_nazarovThinShell_iff (n : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ nazarovThinShell n δ ↔ Real.sqrt n - δ ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt n + δ := by
  delta nazarovThinShell; rfl

/-- Measurability of `nazarovThinShell n δ`. -/
theorem measurableSet_nazarovThinShell (n : ℕ) (δ : ℝ) : MeasurableSet (nazarovThinShell n δ) :=
  ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

/-- Gaussian volume lower bound on `nazarovThinShell n δ`:
`1 - 2 * exp(-δ ^ 2 / 8) ≤ gaussianVol n (nazarovThinShell n δ)`. -/
theorem gaussianVol_nazarovThinShell_ge (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    1 - 2 * Real.exp (-δ ^ 2 / 8) ≤ gaussianVol n (nazarovThinShell n δ) :=
  gaussianVol_annulus_ge n hδ

private lemma eventually_nazarovThinShell_subset {δ : ℝ} (_hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, nazarovThinShell n δ ⊆ nazarovShell n := by
  have hr_atTop : Tendsto nazarovRadius atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr_atTop.eventually_ge_atTop δ] with n hn x hx
  rw [mem_nazarovThinShell_iff] at hx
  rw [mem_nazarovShell_iff]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Shell infimum `inf_{x ∈ A_n(δ)} F_n(r_n, x)` on the constant-width shell. -/
def nazarovThinFInf (n : ℕ) (δ : ℝ) : ℝ :=
  sInf (nazarovF n (nazarovRadius n) '' nazarovThinShell n δ)

/-- Definitional unfolding lemma for `nazarovThinFInf`. -/
theorem nazarovThinFInf_def (n : ℕ) (δ : ℝ) :
    nazarovThinFInf n δ = sInf (nazarovF n (nazarovRadius n) '' nazarovThinShell n δ) := by
  delta nazarovThinFInf; rfl
/-- Evaluation formula for `nazarovThinFInf`. -/
@[simp] theorem nazarovThinFInf_apply (n : ℕ) (δ : ℝ) :
    nazarovThinFInf n δ = sInf (nazarovF n (nazarovRadius n) '' nazarovThinShell n δ) := by
  delta nazarovThinFInf; rfl

/-- Number of halfspaces `s_n(δ) = ⌊c_1 / inf_{x ∈ A_n(δ)} F_n(x)⌋` calibrated on `A_n(δ)`. -/
def nazarovThinNumHalfspaces (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.floor (nazarovOptConst / nazarovThinFInf n δ)
/-- Definitional unfolding lemma for `nazarovThinNumHalfspaces`. -/
theorem nazarovThinNumHalfspaces_def (n : ℕ) (δ : ℝ) :
    nazarovThinNumHalfspaces n δ = Nat.floor (nazarovOptConst / nazarovThinFInf n δ) := by
  delta nazarovThinNumHalfspaces; rfl
/-- Evaluation formula for `nazarovThinNumHalfspaces`. -/
@[simp] theorem nazarovThinNumHalfspaces_apply (n : ℕ) (δ : ℝ) :
    nazarovThinNumHalfspaces n δ = Nat.floor (nazarovOptConst / nazarovThinFInf n δ) := by
  delta nazarovThinNumHalfspaces; rfl

private lemma eventually_nazarovThinFInf_bounds {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      0 < nazarovThinFInf n δ ∧ nazarovThinFInf n δ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 17, eventually_nazarovThinShell_subset hδ] with n hn hsub
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < nazarovRadius n := nazarovRadius_pos hn1
  let x0 : EuclideanSpace ℝ (Fin n) := Real.sqrt n • EuclideanSpace.single ⟨0, hn1⟩ 1
  have hx0_norm : ‖x0‖ = Real.sqrt n := by simp [x0, norm_smul, abs_of_nonneg (Real.sqrt_nonneg n)]
  have hx0_mem : x0 ∈ nazarovThinShell n δ := by
    rw [mem_nazarovThinShell_iff, hx0_norm]; exact ⟨by linarith, by linarith⟩
  have hpos : 0 < nazarovThinFInf n δ := (nazarovFInf_pos hn).trans_le
    (csInf_le_csInf (nazarovF_image_bddBelow hr.le _) ⟨_, ⟨x0, hx0_mem, rfl⟩⟩ (image_mono hsub))
  have hle_x0 : nazarovThinFInf n δ ≤ nazarovF n (nazarovRadius n) x0 :=
    csInf_le (nazarovF_image_bddBelow hr.le _) ⟨x0, hx0_mem, rfl⟩
  have hFx0_le : nazarovF n (nazarovRadius n) x0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [nazarovF_apply, hx0_norm, Real.sq_sqrt hn_pos.le]
    have hdiv0 : 0 ≤ nazarovRadius n ^ 2 / (n : ℝ) := by positivity
    have hrpow : max (1 - nazarovRadius n ^ 2 / (n : ℝ)) 0 ^ (((n : ℝ) - 3) / 2) ≤ 1 :=
      Real.rpow_le_one (le_max_right _ _) (max_le (by linarith) zero_le_one) (by linarith)
    have hdiv_eq : nazarovRadius n / Real.sqrt n = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [nazarovRadius_apply, Real.sqrt_eq_rpow, div_eq_mul_inv,
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    exact ((mul_le_mul_of_nonneg_left hrpow (div_nonneg hr.le (Real.sqrt_nonneg n))).trans_eq
      (mul_one _)).trans_eq hdiv_eq
  exact ⟨hpos, hle_x0.trans hFx0_le⟩

private lemma tendsto_nazarovThinFInf_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ nazarovThinFInf n δ) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_nat_rpow_neg_quarter
  filter_upwards [eventually_nazarovThinFInf_bounds hδ] with n ⟨hp, hle⟩
  rwa [Real.norm_of_nonneg hp.le]

private lemma tendsto_nazarovThinNumHalfspaces_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ nazarovThinNumHalfspaces n δ) atTop atTop := by
  simpa [nazarovThinNumHalfspaces_def] using
    tendsto_nat_floor_div_atTop (tendsto_nazarovThinFInf_zero hδ)
      ((eventually_nazarovThinFInf_bounds hδ).mono fun _ h ↦ h.1)

private lemma tendsto_nazarovThinNumHalfspaces_mul_nazarovThinFInf {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ (nazarovThinNumHalfspaces n δ : ℝ) * nazarovThinFInf n δ)
      atTop (𝓝 nazarovOptConst) := by
  simpa [nazarovThinNumHalfspaces_def] using
    tendsto_nat_floor_div_mul (tendsto_nazarovThinFInf_zero hδ)
      ((eventually_nazarovThinFInf_bounds hδ).mono fun _ h ↦ h.1)

/-- Uniform ratio bound on constant-width shells `nazarovThinShell n δ`:
for every `δ > 0` and `η > 0`, eventually for all `n` and all `x ∈ nazarovThinShell n δ`,
`nazarovG n r_n x ≤ (Real.exp (2 * δ) + η) * sInf (nazarovG n r_n '' nazarovThinShell n δ)`. -/
theorem eventually_nazarovG_thinShell_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ nazarovThinShell n δ,
      nazarovG n (nazarovRadius n) x ≤
        (Real.exp (2 * δ) + η) * sInf (nazarovG n (nazarovRadius n) '' nazarovThinShell n δ) := by
  have hlim_ratio :
      Tendsto (fun n : ℕ ↦ (Real.sqrt n + δ) / (Real.sqrt n - δ)) atTop (𝓝 1) := by
    have hrew : ∀ᶠ n : ℕ in Filter.atTop,
        (Real.sqrt n + δ) / (Real.sqrt n - δ) =
          (1 + δ * (n : ℝ) ^ (-(1 / 2 : ℝ))) / (1 - δ * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsr : Real.sqrt n * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; norm_num
      calc (Real.sqrt n + δ) / (Real.sqrt n - δ)
          = (Real.sqrt n * (1 + δ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) /
              (Real.sqrt n * (1 - δ * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
            congr 1
            · linear_combination -δ * hsr
            · linear_combination δ * hsr
        _ = (1 + δ * (n : ℝ) ^ (-(1 / 2 : ℝ))) / (1 - δ * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_div_mul_left _ _ (Real.sqrt_pos.mpr hn_pos).ne'
    refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
    convert (tendsto_const_nhds.add (tendsto_nat_rpow_neg_half.const_mul δ)).div
      (tendsto_const_nhds.sub (tendsto_nat_rpow_neg_half.const_mul δ))
      (by norm_num : (1 : ℝ) - δ * 0 ≠ 0) using 1
    congr 1; norm_num
  have hlim_exp :
      Tendsto (fun n : ℕ ↦
        Real.exp (2 * δ * (n : ℝ) * ((n : ℝ) - 3) / ((n : ℝ) - δ ^ 2) ^ 2))
        atTop (𝓝 (Real.exp (2 * δ))) := by
    have harg :
        Tendsto (fun n : ℕ ↦ 2 * δ * (n : ℝ) * ((n : ℝ) - 3) / ((n : ℝ) - δ ^ 2) ^ 2)
          atTop (𝓝 (2 * δ)) := by
      have hrew : ∀ᶠ n : ℕ in Filter.atTop,
          2 * δ * (n : ℝ) * ((n : ℝ) - 3) / ((n : ℝ) - δ ^ 2) ^ 2 =
            2 * δ * (1 - 3 / (n : ℝ)) / (1 - δ ^ 2 / (n : ℝ)) ^ 2 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        field_simp [hn_pos.ne']
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have hδ2 : Tendsto (fun n : ℕ ↦ (1 - δ ^ 2 / (n : ℝ)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow 2
      convert (tendsto_one_sub_three_div_nat.const_mul (2 * δ)).div hδ2 (by norm_num) using 1
      congr 1; ring
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  have hprod :
      Tendsto (fun n : ℕ ↦
        ((Real.sqrt n + δ) / (Real.sqrt n - δ)) *
          Real.exp (2 * δ * (n : ℝ) * ((n : ℝ) - 3) / ((n : ℝ) - δ ^ 2) ^ 2))
        atTop (𝓝 (Real.exp (2 * δ))) := by
    convert hlim_ratio.mul hlim_exp using 1; norm_num
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 17, eventually_nazarovThinShell_subset hδ,
    hsqrt_atTop.eventually_gt_atTop (δ + 1),
    hprod.eventually (Iio_mem_nhds (by linarith : Real.exp (2 * δ) < Real.exp (2 * δ) + η))] with
    n hn hsub hsqrt_gt hprod_lt x hx
  have hconst_pos : 0 < Real.exp (2 * δ) + η := by positivity
  rw [mul_comm (Real.exp (2 * δ) + η), ← div_le_iff₀ hconst_pos]
  refine le_csInf ⟨nazarovG n (nazarovRadius n) x, ⟨x, hx, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [div_le_iff₀ hconst_pos]
  have hGy_pos := nazarovG_pos_of_mem_shell hn (hsub hy)
  have hratio := nazarovG_ratio_eq hn (hsub hx) (hsub hy)
  rw [mem_nazarovThinShell_iff] at hx hy
  set r : ℝ := nazarovRadius n
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_pos : 0 < Real.sqrt n - δ := by linarith
  have hb_pos : 0 < Real.sqrt n + δ := by positivity
  have hx_pos : 0 < ‖x‖ := ha_pos.trans_le hx.1
  rw [hratio, mul_comm (nazarovG n r y)]
  refine mul_le_mul_of_nonneg_right ?_ hGy_pos.le
  have hnorm_ratio : ‖x‖ / ‖y‖ ≤ (Real.sqrt n + δ) / (Real.sqrt n - δ) :=
    div_le_div₀ hb_pos.le hx.2 ha_pos hy.1
  have hdiff_le :
      (r ^ 2 * ((n : ℝ) - 3) / 2) * (1 / ‖y‖ ^ 2 - 1 / ‖x‖ ^ 2) ≤
        2 * δ * (n : ℝ) * ((n : ℝ) - 3) / ((n : ℝ) - δ ^ 2) ^ 2 := by
    have h1y : 1 / ‖y‖ ^ 2 ≤ 1 / (Real.sqrt n - δ) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos ha_pos) (pow_le_pow_left₀ ha_pos.le hy.1 2)
    have h1x : 1 / (Real.sqrt n + δ) ^ 2 ≤ 1 / ‖x‖ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hx_pos) (pow_le_pow_left₀ hx_pos.le hx.2 2)
    have hprod_sr : (Real.sqrt n - δ) * (Real.sqrt n + δ) = (n : ℝ) - δ ^ 2 := by
      calc (Real.sqrt n - δ) * (Real.sqrt n + δ) = Real.sqrt n ^ 2 - δ ^ 2 := by ring
        _ = (n : ℝ) - δ ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hpref_nonneg : 0 ≤ r ^ 2 * ((n : ℝ) - 3) / 2 :=
      div_nonneg (mul_nonneg (sq_nonneg r) (by linarith)) zero_le_two
    calc (r ^ 2 * ((n : ℝ) - 3) / 2) * (1 / ‖y‖ ^ 2 - 1 / ‖x‖ ^ 2)
        ≤ (r ^ 2 * ((n : ℝ) - 3) / 2) *
            (1 / (Real.sqrt n - δ) ^ 2 - 1 / (Real.sqrt n + δ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hpref_nonneg
      _ = (Real.sqrt n * ((n : ℝ) - 3) / 2) *
            ((1 * (Real.sqrt n + δ) ^ 2 - (Real.sqrt n - δ) ^ 2 * 1) / ((n : ℝ) - δ ^ 2) ^ 2) := by
          rw [div_sub_div _ _ (pow_ne_zero 2 ha_pos.ne') (pow_ne_zero 2 hb_pos.ne'),
            ← mul_pow, hprod_sr, nazarovRadius_sq]
      _ = 2 * δ * (Real.sqrt n ^ 2) * ((n : ℝ) - 3) / ((n : ℝ) - δ ^ 2) ^ 2 := by ring
      _ = 2 * δ * (n : ℝ) * ((n : ℝ) - 3) / ((n : ℝ) - δ ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (mul_le_mul hnorm_ratio (Real.exp_le_exp.mpr hdiff_le) (Real.exp_pos _).le
    (div_nonneg hb_pos.le ha_pos.le)).trans hprod_lt.le

/-- Exponential-Bernoulli lower bound on the constant-width shell `nazarovThinShell n δ`. -/
private lemma eventually_one_sub_nazarovG_pow_thinShell_ge {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x ∈ nazarovThinShell n δ,
      nazarovG n (nazarovRadius n) x ≤ 1 ∧
        Real.exp (-Real.exp (2 * δ)) - γ ≤
          (1 - nazarovG n (nazarovRadius n) x) ^ nazarovThinNumHalfspaces n δ := by
  have hc1_pos := nazarovOptConst_pos
  set phi : ℝ → ℝ := fun η ↦
    (Real.exp (2 * δ) + η) * nazarovOptConst / (nazarovOptConst - η)
  have hphi_cont : ContinuousAt phi 0 := by
    refine ContinuousAt.div ?_ ?_ (by linarith) <;> fun_prop
  have hexp_cont : ContinuousAt (fun η ↦ Real.exp (-phi η)) 0 :=
    Real.continuous_exp.continuousAt.comp hphi_cont.neg
  obtain ⟨η1, hη1_pos, hη1_ball⟩ := Metric.continuousAt_iff.mp hphi_cont 1 zero_lt_one
  obtain ⟨η2, hη2_pos, hη2_ball⟩ := Metric.continuousAt_iff.mp hexp_cont (γ / 2) (by linarith)
  set η : ℝ := min (min (η1 / 2) (η2 / 2)) (nazarovOptConst / 2)
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hc1_sub : 0 < nazarovOptConst - η := by
    have : η ≤ nazarovOptConst / 2 := min_le_right _ _; linarith
  have hphi_le : phi η ≤ Real.exp (2 * δ) + 1 := by
    have hd : dist η 0 < η1 := by
      have : η ≤ η1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      simpa [Real.dist_eq, abs_of_pos hη] using (by linarith : η < η1)
    have h1 := (abs_lt.mp (by simpa [phi, Real.dist_eq, hc1_pos.ne'] using hη1_ball hd)).2
    linarith
  have hexp_close : Real.exp (-Real.exp (2 * δ)) - γ / 2 ≤ Real.exp (-phi η) := by
    have hd : dist η 0 < η2 := by
      have : η ≤ η2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      simpa [Real.dist_eq, abs_of_pos hη] using (by linarith : η < η2)
    have h1 := (abs_lt.mp (by simpa [phi, Real.dist_eq, hc1_pos.ne'] using hη2_ball hd)).1
    linarith
  set M : ℝ := Real.exp (2 * δ) + 1
  have hM_pos : 0 < M := by positivity
  have hsmall_lim :
      Tendsto (fun n : ℕ ↦ M ^ 2 * Real.exp M / (nazarovThinNumHalfspaces n δ : ℝ))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_nazarovThinNumHalfspaces_atTop hδ))
  filter_upwards [eventually_ge_atTop 17, eventually_nazarovThinShell_subset hδ,
    eventually_nazarovThinFInf_bounds hδ,
    (tendsto_nazarovThinNumHalfspaces_atTop hδ).eventually_ge_atTop 2,
    eventually_nazarovF_div_nazarovG_ge hη,
    eventually_nazarovG_thinShell_le hδ hη,
    hsmall_lim.eventually (Iio_mem_nhds (lt_min (by linarith : 0 < γ / 2) zero_lt_one))] with
    n hn hsub ⟨hinf_pos, _⟩ hs_ge2 hFG hmass hsmall x hx
  have hG_pos := nazarovG_pos_of_mem_shell hn (hsub hx)
  set r : ℝ := nazarovRadius n
  set s : ℕ := nazarovThinNumHalfspaces n δ
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_mul_inf : (s : ℝ) * nazarovThinFInf n δ ≤ nazarovOptConst :=
    (le_div_iff₀ hinf_pos).mp (Nat.floor_le (div_nonneg hc1_pos.le hinf_pos.le))
  have hmaine_thin :
      (nazarovOptConst - η) * sInf (nazarovG n r '' nazarovThinShell n δ) ≤
        nazarovThinFInf n δ := by
    rw [nazarovThinFInf_apply]
    refine le_csInf ⟨nazarovF n r x, ⟨x, hx, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (mul_le_mul_of_nonneg_left
      (csInf_le (nazarovG_image_bddBelow hn hsub) ⟨y, hy, rfl⟩) hc1_sub.le).trans
      (hFG y (hsub hy))
  have hsG_le_phi : (s : ℝ) * nazarovG n r x ≤ phi η := by
    have hG_le : nazarovG n r x ≤
        ((Real.exp (2 * δ) + η) / (nazarovOptConst - η)) * nazarovThinFInf n δ := by
      calc nazarovG n r x
          ≤ (Real.exp (2 * δ) + η) * sInf (nazarovG n r '' nazarovThinShell n δ) := hmass x hx
        _ ≤ (Real.exp (2 * δ) + η) * (nazarovThinFInf n δ / (nazarovOptConst - η)) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀' hc1_sub).mpr hmaine_thin) (by positivity)
        _ = ((Real.exp (2 * δ) + η) / (nazarovOptConst - η)) * nazarovThinFInf n δ := by ring
    calc (s : ℝ) * nazarovG n r x
        ≤ ((Real.exp (2 * δ) + η) / (nazarovOptConst - η)) * ((s : ℝ) * nazarovThinFInf n δ) := by
          nlinarith [mul_nonneg (by positivity : 0 ≤ (Real.exp (2 * δ) + η) / (nazarovOptConst - η))
            (Nat.cast_nonneg s)]
      _ ≤ ((Real.exp (2 * δ) + η) / (nazarovOptConst - η)) * nazarovOptConst :=
          mul_le_mul_of_nonneg_left hs_mul_inf (by positivity)
      _ = phi η := by dsimp [phi]; ring
  have hsG_leM : (s : ℝ) * nazarovG n r x ≤ M := hsG_le_phi.trans hphi_le
  have hG_le_div : nazarovG n r x ≤ M / (s : ℝ) := (le_div_iff₀ hs_pos).mpr (by linarith [hsG_leM])
  have hG_le1 : nazarovG n r x ≤ 1 := by
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [Real.exp_pos (2 * δ)]
    have hM2 : M ≤ M ^ 2 * Real.exp M := by
      have : (1 : ℝ) ≤ Real.exp M := Real.one_le_exp hM_pos.le; nlinarith
    exact hG_le_div.trans ((div_le_div_of_nonneg_right hM2 hs_pos.le).trans
      (lt_min_iff.mp hsmall).2.le)
  refine ⟨hG_le1, ?_⟩
  have hGM : nazarovG n r x ≤ M := hG_le1.trans (by dsimp [M]; linarith [Real.exp_pos (2 * δ)])
  have hquad_bound : (s : ℝ) * nazarovG n r x ^ 2 * Real.exp (nazarovG n r x) ≤
      M ^ 2 * Real.exp M / (s : ℝ) := by
    calc (s : ℝ) * nazarovG n r x ^ 2 * Real.exp (nazarovG n r x)
        = ((s : ℝ) * nazarovG n r x) * nazarovG n r x * Real.exp (nazarovG n r x) := by ring
      _ ≤ M * (M / (s : ℝ)) * Real.exp M :=
          mul_le_mul (mul_le_mul hsG_leM hG_le_div hG_pos.le hM_pos.le)
            (Real.exp_le_exp.mpr hGM) (Real.exp_pos _).le (by positivity)
      _ = M ^ 2 * Real.exp M / (s : ℝ) := by ring
  have hquad_small : (s : ℝ) * nazarovG n r x ^ 2 * Real.exp (nazarovG n r x) ≤ γ / 2 :=
    hquad_bound.trans (lt_min_iff.mp hsmall).1.le
  have h1_sub_quad_nonneg :
      0 ≤ 1 - (s : ℝ) * nazarovG n r x ^ 2 * Real.exp (nazarovG n r x) := by
    have := hquad_bound.trans (lt_min_iff.mp hsmall).2.le; linarith
  have hexp_le1 : Real.exp (-phi η) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp [phi]; positivity))
  calc Real.exp (-Real.exp (2 * δ)) - γ
      ≤ Real.exp (-phi η) - γ / 2 := by linarith
    _ ≤ Real.exp (-phi η) *
          (1 - (s : ℝ) * nazarovG n r x ^ 2 * Real.exp (nazarovG n r x)) := by
        nlinarith [Real.exp_pos (-phi η)]
    _ ≤ Real.exp (-(s : ℝ) * nazarovG n r x) *
          (1 - (s : ℝ) * nazarovG n r x ^ 2 * Real.exp (nazarovG n r x)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) h1_sub_quad_nonneg
    _ ≤ (1 - nazarovG n r x) ^ s := one_sub_pow_ge_exp_neg_mul s hG_pos.le hG_le1

/-- Sharp asymptotic lower bound on constant-width shells `nazarovThinShell n δ`: for every
`δ > 0` and `ε > 0`, eventually for all `n : ℕ`,
`((1 - 2 * Real.exp (-δ ^ 2 / 8)) * Real.exp (-(1 : ℝ) / 4 - Real.exp (2 * δ)) - ε) * Real.sqrt n ≤
  nazarovExpectedInfluenceRHS n (nazarovThinNumHalfspaces n δ) (nazarovRadius n)`. -/
theorem eventually_nazarovExpectedInfluenceRHS_thinShell_ge {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((1 - 2 * Real.exp (-δ ^ 2 / 8)) * Real.exp (-(1 : ℝ) / 4 - Real.exp (2 * δ)) - ε) *
        Real.sqrt (n : ℝ) ≤
          nazarovExpectedInfluenceRHS n (nazarovThinNumHalfspaces n δ) (nazarovRadius n) := by
  set c_target : ℝ :=
    (1 - 2 * Real.exp (-δ ^ 2 / 8)) * Real.exp (-(1 : ℝ) / 4 - Real.exp (2 * δ))
  by_cases hε_ge : c_target ≤ ε
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg n)).trans
      (nazarovExpectedInfluenceRHS_nonneg hn _ (nazarovRadius_nonneg n))
  push Not at hε_ge
  have hc1_pos := nazarovOptConst_pos
  set v0 : ℝ := 1 - 2 * Real.exp (-δ ^ 2 / 8)
  have hv0_pos : 0 < v0 := by
    by_contra hle; push Not at hle
    have : c_target ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le; linarith
  set B : ℝ := v0 * (1 / Real.sqrt (2 * Real.pi)) * nazarovOptConst
  have hB_pos : 0 < B := by positivity
  set γ : ℝ := min (Real.exp (-Real.exp (2 * δ)) / 2) (ε / (2 * B))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  set q4 : ℝ := Real.exp (-Real.exp (2 * δ)) - γ
  have hq4_pos : 0 < q4 := by
    have : γ ≤ Real.exp (-Real.exp (2 * δ)) / 2 := min_le_left _ _
    linarith [Real.exp_pos (-Real.exp (2 * δ))]
  have hB_val : B * Real.exp (-Real.exp (2 * δ)) = c_target := by
    dsimp [B, c_target]; rw [nazarovOptConst_def]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc v0 * (1 / Real.sqrt (2 * Real.pi)) *
          (Real.sqrt (2 * Real.pi) * Real.exp (-(1 : ℝ) / 4)) * Real.exp (-Real.exp (2 * δ))
        = v0 * (Real.exp (-(1 : ℝ) / 4) * Real.exp (-Real.exp (2 * δ))) := by field_simp [hpi]
      _ = v0 * Real.exp (-(1 : ℝ) / 4 - Real.exp (2 * δ)) := by rw [← Real.exp_add]; congr 1
  have hBq4_gt : c_target - ε < B * q4 := by
    have hγB : B * γ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
    have : B * q4 = c_target - B * γ := by dsimp [q4]; linarith [hB_val]
    linarith
  have hprod_lim :
      Tendsto
        (fun n : ℕ ↦
          v0 * Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ))) *
            ((nazarovThinNumHalfspaces n δ : ℝ) * nazarovThinFInf n δ) * q4)
        atTop (𝓝 (B * q4)) := by
    simpa [B] using ((tendsto_sqrt_sub_two_div_two_pi_mul_nat.const_mul v0).mul
      (tendsto_nazarovThinNumHalfspaces_mul_nazarovThinFInf hδ)).mul_const q4
  filter_upwards [eventually_ge_atTop 17, eventually_nazarovThinShell_subset hδ,
    eventually_nazarovThinFInf_bounds hδ,
    (tendsto_nazarovThinNumHalfspaces_atTop hδ).eventually_ge_atTop 1,
    hprod_lim.eventually (Ioi_mem_nhds hBq4_gt),
    eventually_one_sub_nazarovG_pow_thinShell_ge hδ hγ_pos] with
    n hn hsub ⟨hinf_pos, _⟩ hs_pos hprod_gt hpow_ge
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  set r : ℝ := nazarovRadius n
  set s : ℕ := nazarovThinNumHalfspaces n δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_real : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 0 < r := nazarovRadius_pos (by omega)
  have h2r : 2 * r < Real.sqrt n := two_mul_nazarovRadius_lt_sqrt hn
  have htau_pos : 0 < sphereCapNormConst n := sphereCapNormConst_pos (by omega)
  have hvol_ge : v0 ≤ (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
      (nazarovThinShell n δ) := by
    rw [← gaussianVol_apply]; exact gaussianVol_nazarovThinShell_ge n hδ
  have htau_ge : Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ))) * Real.sqrt n ≤
      sphereCapNormConst n := by
    have hg := sqrt_sub_two_div_two_pi_le_sphereCapNormConst (by omega : 3 ≤ n)
    have hrew : Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi)) =
        Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ))) * Real.sqrt n := by
      rw [← Real.sqrt_mul (div_nonneg (by linarith) (by positivity))]
      congr 1; field_simp [hn_pos.ne']
    rwa [hrew] at hg
  let c_shell : ℝ := sphereCapNormConst n * ((s : ℝ) * nazarovThinFInf n δ) * q4
  have hc_shell_nonneg : 0 ≤ c_shell :=
    mul_nonneg (mul_nonneg htau_pos.le (mul_nonneg (Nat.cast_nonneg s) hinf_pos.le)) hq4_pos.le
  have hptwise : ∀ x ∈ nazarovThinShell n δ, c_shell ≤ nazarovInfluenceIntegrand n s r x := by
    intro x hx
    rw [nazarovInfluenceIntegrand_apply]
    have hx_shell := (mem_nazarovShell_iff n x).mp (hsub hx)
    have hr_le_x : r ≤ ‖x‖ := by linarith [hx_shell.1]
    set cap : ℝ := (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).real
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        inner ℝ x (v : EuclideanSpace ℝ (Fin n)) ≤ r}
    have hcap_ge : 1 - nazarovG n r x ≤ cap := by
      simpa [cap, nazarovG_apply, mul_div_assoc] using
        uniformSphereMeasure_inner_le_ge (by omega : 4 ≤ n) hr hr_le_x
    obtain ⟨hG_le1_raw, hpow_raw⟩ := hpow_ge x hx
    have hG_le1 : nazarovG n r x ≤ 1 := by simpa only [r] using hG_le1_raw
    have hpow_ge_x : q4 ≤ (1 - nazarovG n r x) ^ s := by simpa only [r, s] using hpow_raw
    have hG_pos := nazarovG_pos_of_mem_shell hn (hsub hx)
    have h1G_nonneg : 0 ≤ 1 - nazarovG n r x := by linarith
    have h1G_le1 : 1 - nazarovG n r x ≤ 1 := by linarith
    have hpow_s_sub : q4 ≤ (1 - nazarovG n r x) ^ (s - 1) := by
      refine hpow_ge_x.trans ?_
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
      nlinarith [pow_nonneg h1G_nonneg (s - 1)]
    have hcap_pow_ge : q4 ≤ cap ^ (s - 1) :=
      hpow_s_sub.trans (pow_le_pow_left₀ h1G_nonneg hcap_ge (s - 1))
    have hF_inf_le : nazarovThinFInf n δ ≤ nazarovF n r x := by
      rw [nazarovThinFInf_apply]; exact csInf_le (nazarovF_image_bddBelow hr.le _) ⟨x, hx, rfl⟩
    calc c_shell = ((s : ℝ) * nazarovThinFInf n δ * sphereCapNormConst n) * q4 := by
          dsimp [c_shell]; ring
      _ ≤ ((s : ℝ) * nazarovF n r x * sphereCapNormConst n) * cap ^ (s - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hF_inf_le (Nat.cast_nonneg s)) htau_pos.le)
            hcap_pow_ge hq4_pos.le
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) (nazarovF_nonneg hr.le x)) htau_pos.le)
  have hint := integrable_nazarovInfluenceIntegrand (by omega : 4 ≤ n) s hr.le
  have hset_le :
      c_shell * (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        (nazarovThinShell n δ) ≤ nazarovExpectedInfluenceRHS n s r := by
    rw [nazarovExpectedInfluenceRHS_apply]
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint.integrableOn (measurableSet_nazarovThinShell n δ) hptwise
    have h2 := setIntegral_le_integral (s := nazarovThinShell n δ) hint
      (Filter.Eventually.of_forall fun x ↦
        nazarovInfluenceIntegrand_nonneg (by omega : 2 ≤ n) s hr.le x)
    have hconst : ∫ _ in nazarovThinShell n δ, c_shell
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) =
      c_shell * (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
        (nazarovThinShell n δ) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    linarith
  have hc_shell_ge :
      Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ))) * Real.sqrt n *
        ((s : ℝ) * nazarovThinFInf n δ) * q4 ≤ c_shell :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htau_ge (mul_nonneg (Nat.cast_nonneg s) hinf_pos.le)) hq4_pos.le
  calc (c_target - ε) * Real.sqrt n
      ≤ (v0 * Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ))) *
          ((s : ℝ) * nazarovThinFInf n δ) * q4) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hprod_gt.le (Real.sqrt_nonneg n)
    _ = (Real.sqrt (((n : ℝ) - 2) / (2 * Real.pi * (n : ℝ))) * Real.sqrt n *
          ((s : ℝ) * nazarovThinFInf n δ) * q4) * v0 := by ring
    _ ≤ c_shell * (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).real
          (nazarovThinShell n δ) := mul_le_mul hc_shell_ge hvol_ge hv0_pos.le hc_shell_nonneg
    _ ≤ nazarovExpectedInfluenceRHS n s r := hset_le

/-- Concrete `Ω(√n)` expected influence lower bound (taking `δ = 3`): there exists `c > 0` such
that eventually `c * Real.sqrt n ≤ nazarovExpectedInfluenceRHS n (nazarovThinNumHalfspaces n 3)
(nazarovRadius n)`. -/
theorem eventually_nazarovExpectedInfluenceRHS_pos_const_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * Real.sqrt (n : ℝ) ≤
        nazarovExpectedInfluenceRHS n (nazarovThinNumHalfspaces n 3) (nazarovRadius n) := by
  set c0 : ℝ :=
    (1 - 2 * Real.exp (-(3 : ℝ) ^ 2 / 8)) * Real.exp (-(1 : ℝ) / 4 - Real.exp (2 * (3 : ℝ)))
  have hc0_pos : 0 < c0 := by
    have h2 : Real.exp (-1 : ℝ) < 1 / 2 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have h1 : Real.exp (-(3 : ℝ) ^ 2 / 8) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    exact mul_pos (by linarith) (Real.exp_pos _)
  refine ⟨c0 / 2, by linarith, ?_⟩
  filter_upwards [eventually_nazarovExpectedInfluenceRHS_thinShell_ge (by norm_num : (0 : ℝ) < 3)
    (by linarith : 0 < c0 / 2)] with n hn
  convert hn using 2; dsimp [c0]; ring

end Papers.arxiv_2508_20079
