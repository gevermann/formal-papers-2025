module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl (Peter Šemrl), "Approximate
   isometries of Hilbert spaces", arXiv:2501.17672v1, https://arxiv.org/abs/2501.17672v1, DOI:
   https://doi.org/10.1090/proc/17383. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HyersUlam
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Infinite-Dimensional Non-Surjective Parabolic-Shift Witness on $\ell^2(\mathbb{N}, \mathbb{R})$

Intended-domain non-vacuity and infinite-dimensional witness for Peter Šemrl, *Approximate
isometries of Hilbert spaces* (`arXiv:2501.17672v1`), under standard Lean axioms. All declarations
reside inside `namespace Papers.arxiv_2501_17672`.

On the infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦
ℝ) 2`), this module constructs the unilateral right-shift linear isometry $S$ (`lpRightShift`) and
its parabolic perturbation
$$f_\varepsilon(x) = S(x) + \sqrt{2\varepsilon \max(x_0, 0)}\, e_0$$
(`lpParabolicShift`), proving that $f_\varepsilon$ is an origin-preserving non-surjective
$\varepsilon$-rough isometric embedding whose Hyers–Ulam dyadic limit linear isometry is $S$, whose
tangential projection onto $\mathrm{Im}\, S$ equals $S(x)$ identically, and whose normal component
along $t e_0$ ($t \ge 0$) has exact norm $\sqrt{2\varepsilon t} \to +\infty$ as $t \to +\infty$.

## Main declarations

* `Papers.arxiv_2501_17672.lpRightShift`
* `Papers.arxiv_2501_17672.lpParabolicShift`
* `Papers.arxiv_2501_17672.isRoughIsometricEmbedding_lpParabolicShift`
* `Papers.arxiv_2501_17672.not_surjective_lpParabolicShift`
* `Papers.arxiv_2501_17672.hyersUlamLimitLinearIsometry_lpParabolicShift`
* `Papers.arxiv_2501_17672.infiniteDimensional_and_joint_witness_lpParabolicShift`

## Source correspondence

Cites `main.tex` (`arXiv:2501.17672v1`):
* Joint infinite-dimensional non-surjective witness for Theorem 1.3, Equations (3)–(4), and
  Theorem 1.2 (Section 1):
  `Papers.arxiv_2501_17672.lpRightShift`, `Papers.arxiv_2501_17672.lpParabolicShift`,
  `Papers.arxiv_2501_17672.infiniteDimensional_and_joint_witness_lpParabolicShift`.
-/

public section

namespace Papers.arxiv_2501_17672

open Filter Function InnerProductSpace Set Topology
open scoped ENNReal InnerProductSpace LinearIsometry

private lemma tendsto_inv_pow_two_lp :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop

/-- The unilateral right-shift linear isometry on $\ell^2(\mathbb{N}, \mathbb{R})$, sending
$(x_0, x_1, x_2, \dots)$ to $(0, x_0, x_1, \dots)$. -/
noncomputable def lpRightShift : lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x :=
    ⟨fun i ↦ match i with | 0 => 0 | n + 1 => x n, by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hx := lp.hasSum_norm hp x
      have hsupp : ∀ i : ℕ, i ∉ Set.range Nat.succ →
          ‖(match i with | 0 => (0 : ℝ) | n + 1 => x n)‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
        rintro (_ | n) hi
        · simp
        · exact (hi ⟨n, rfl⟩).elim
      exact memℓp_gen ((Nat.succ_injective.hasSum_iff hsupp).mp hx).summable⟩
  map_add' x y := lp.ext <| funext fun i ↦ by
    cases i
    · exact (zero_add 0).symm
    · rfl
  map_smul' c x := lp.ext <| funext fun i ↦ by
    cases i <;> simp [lp.coeFn_smul, Pi.smul_apply]
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hx := lp.hasSum_norm hp x
    have hsupp : ∀ i : ℕ, i ∉ Set.range Nat.succ →
        ‖(match i with | 0 => (0 : ℝ) | n + 1 => x n)‖ ^ (2 : ℝ≥0∞).toReal = 0 := by
      rintro (_ | n) hi
      · simp
      · exact (hi ⟨n, rfl⟩).elim
    have hsum := (Nat.succ_injective.hasSum_iff hsupp).mp hx
    let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
      ⟨fun i ↦ match i with | 0 => 0 | n + 1 => x n, memℓp_gen hsum.summable⟩
    have hpow : ‖y‖ ^ (2 : ℝ≥0∞).toReal = ‖x‖ ^ (2 : ℝ≥0∞).toReal :=
      (lp.hasSum_norm hp y).unique hsum
    exact Real.rpow_left_injOn hp.ne' (norm_nonneg y) (norm_nonneg x) hpow

/-- Definitional unfolding of `lpRightShift`. -/
theorem lpRightShift_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (lpRightShift x : ℕ → ℝ) = fun i ↦ match i with | 0 => 0 | n + 1 => x n := by
  rfl

@[simp, grind =]
theorem lpRightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpRightShift x 0 = 0 := by
  rfl

@[simp, grind =]
theorem lpRightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    lpRightShift x (n + 1) = x n := by
  rfl

/-- Non-surjective parabolic-perturbation map on $\ell^2(\mathbb{N}, \mathbb{R})$ defined by
$f_\varepsilon(x) = S(x) + \sqrt{2\varepsilon \max(x_0, 0)}\, e_0$, where $S$ is the unilateral
right shift and $e_0$ is the zero-th standard basis vector. -/
noncomputable def lpParabolicShift (ε : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  lpRightShift x + √(2 * ε * max (x 0) 0) • lp.single 2 0 (1 : ℝ)

/-- Definitional unfolding of `lpParabolicShift`. -/
theorem lpParabolicShift_def (ε : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpParabolicShift ε x =
      lpRightShift x + √(2 * ε * max (x 0) 0) • lp.single 2 0 (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem lpParabolicShift_zero (ε : ℝ) :
    lpParabolicShift ε 0 = 0 := by
  rw [lpParabolicShift_def, map_zero, lp.coeFn_zero, Pi.zero_apply, max_self, mul_zero,
    Real.sqrt_zero, zero_smul, add_zero]

private lemma sq_sqrt_sub_sqrt_le_abs {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√u - √v) ^ 2 ≤ |u - v| := by
  rcases le_total v u with hvu | huv
  · have hsub_nonneg : 0 ≤ √u - √v := sub_nonneg.mpr (Real.sqrt_le_sqrt hvu)
    have hprod : (√u - √v) ^ 2 ≤ (√u - √v) * (√u + √v) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg v]) hsub_nonneg
    have hdiff : (√u - √v) * (√u + √v) = u - v := by
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    linarith
  · have hsub_nonneg : 0 ≤ √v - √u := sub_nonneg.mpr (Real.sqrt_le_sqrt huv)
    have hprod : (√u - √v) ^ 2 ≤ (√v - √u) * (√v + √u) := by
      have hsq : (√u - √v) ^ 2 = (√v - √u) ^ 2 := by ring
      rw [hsq, sq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg u]) hsub_nonneg
    have hdiff : (√v - √u) * (√v + √u) = v - u := by
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith

private lemma abs_max_zero_sub_max_zero_le (s t : ℝ) :
    |max s 0 - max t 0| ≤ |s - t| := by
  rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
  · simp [max_eq_right hs, max_eq_right ht]
  · rw [max_eq_right hs, max_eq_left ht, zero_sub, abs_neg, abs_of_nonneg ht,
      abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hs, max_eq_right ht, sub_zero, abs_of_nonneg hs,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hs, max_eq_left ht]

/-- For every $\varepsilon \ge 0$, `lpParabolicShift ε` is an $\varepsilon$-rough isometric
embedding of $\ell^2(\mathbb{N}, \mathbb{R})$ into itself. -/
theorem isRoughIsometricEmbedding_lpParabolicShift {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.IsRoughIsometricEmbedding ε (lpParabolicShift ε) := by
  rw [Metric.isRoughIsometricEmbedding_iff_norm]
  refine ⟨hε, fun x y ↦ ?_⟩
  set a : ℝ := max (x 0) 0
  set b : ℝ := max (y 0) 0
  set c : ℝ := √(2 * ε * a) - √(2 * ε * b)
  have ha : 0 ≤ a := le_max_right (x 0) 0
  have hb : 0 ≤ b := le_max_right (y 0) 0
  have hdiff :
      lpParabolicShift ε x - lpParabolicShift ε y =
        lpRightShift (x - y) + c • lp.single 2 0 (1 : ℝ) := by
    rw [lpParabolicShift_def, lpParabolicShift_def, map_sub, sub_smul]
    dsimp only [a, b, c]
    abel
  have horth : ⟪lpRightShift (x - y), c • lp.single 2 0 (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, lp.inner_single_right, lpRightShift_apply_zero, inner_zero_left,
      mul_zero]
  have hsingle_norm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  have hpyth :
      ‖lpParabolicShift ε x - lpParabolicShift ε y‖ ^ 2 = ‖x - y‖ ^ 2 + c ^ 2 := by
    rw [hdiff, norm_add_sq_real, horth, mul_zero, add_zero, lpRightShift.norm_map, norm_smul,
      Real.norm_eq_abs, hsingle_norm, mul_one, sq_abs]
  have hab_le : |a - b| ≤ ‖x - y‖ := by
    refine (abs_max_zero_sub_max_zero_le (x 0) (y 0)).trans ?_
    simpa only [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] using
      lp.norm_apply_le_norm (by norm_num) (x - y) 0
  have hc_sq : c ^ 2 ≤ 2 * ε * ‖x - y‖ := by
    calc
      c ^ 2 ≤ |2 * ε * a - 2 * ε * b| :=
        sq_sqrt_sub_sqrt_le_abs (by positivity) (by positivity)
      _ = 2 * ε * |a - b| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * ε * ‖x - y‖ := mul_le_mul_of_nonneg_left hab_le (by positivity)
  have hlo : ‖x - y‖ ≤ ‖lpParabolicShift ε x - lpParabolicShift ε y‖ := by
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (norm_nonneg _) ?_
    linarith [hpyth, sq_nonneg c]
  have hhi : ‖lpParabolicShift ε x - lpParabolicShift ε y‖ ≤ ‖x - y‖ + ε := by
    refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity [norm_nonneg (x - y)]) ?_
    nlinarith [hpyth, hc_sq, sq_nonneg ε]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- For every $\varepsilon \in \mathbb{R}$, `lpParabolicShift ε` is not surjective on
$\ell^2(\mathbb{N}, \mathbb{R})$, since its zero-th coordinate is always nonnegative. -/
theorem not_surjective_lpParabolicShift (ε : ℝ) :
    ¬Surjective (lpParabolicShift ε) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (lp.single 2 0 (-1 : ℝ))
  have h0 : lpParabolicShift ε x 0 = lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (-1 : ℝ) 0 :=
    congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) hx
  rw [lpParabolicShift_def, lp.coeFn_add, Pi.add_apply, lpRightShift_apply_zero, lp.coeFn_smul,
    Pi.smul_apply, lp.single_apply_self, lp.single_apply_self, smul_eq_mul, mul_one, zero_add] at h0
  linarith [Real.sqrt_nonneg (2 * ε * max (x 0) 0)]

/-- For every $\varepsilon \ge 0$, the Hyers–Ulam dyadic limit linear isometry of
`lpParabolicShift ε` equals the unilateral right shift `lpRightShift`. -/
theorem hyersUlamLimitLinearIsometry_lpParabolicShift {ε : ℝ} (hε : 0 ≤ ε) :
    hyersUlamLimitLinearIsometry
        (isRoughIsometricEmbedding_lpParabolicShift hε)
        (lpParabolicShift_zero ε) =
      lpRightShift := by
  symm
  refine eq_hyersUlamLimitLinearIsometry_of_tendsto_dyadic
    (isRoughIsometricEmbedding_lpParabolicShift hε) (lpParabolicShift_zero ε) fun x ↦ ?_
  have hsingle_norm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  have hupper :
      Tendsto (fun n : ℕ ↦ √((2 * ε * |x 0|) * ((2 : ℝ) ^ n)⁻¹)) atTop (𝓝 0) := by
    have hinner : Tendsto (fun n : ℕ ↦ (2 * ε * |x 0|) * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_pow_two_lp.const_mul (2 * ε * |x 0|)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hinner
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ mul_nonneg (inv_nonneg.mpr (by positivity)) (norm_nonneg _)) fun n ↦ ?_
  have hsub :
      lpParabolicShift ε ((2 : ℝ) ^ n • x) - lpRightShift ((2 : ℝ) ^ n • x) =
        √(2 * ε * max (((2 : ℝ) ^ n • x) 0) 0) • lp.single 2 0 (1 : ℝ) := by
    rw [lpParabolicShift_def, add_sub_cancel_left]
  rw [hsub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsingle_norm, mul_one]
  have hmax_le : max (((2 : ℝ) ^ n • x) 0) 0 ≤ (2 : ℝ) ^ n * |x 0| := by
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine max_le ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left (le_abs_self (x 0)) (by positivity)
  have hsqrt_le :
      √(2 * ε * max (((2 : ℝ) ^ n • x) 0) 0) ≤ √(2 * ε * ((2 : ℝ) ^ n * |x 0|)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmax_le (by positivity))
  calc
    ((2 : ℝ) ^ n)⁻¹ * √(2 * ε * max (((2 : ℝ) ^ n • x) 0) 0)
        ≤ ((2 : ℝ) ^ n)⁻¹ * √(2 * ε * ((2 : ℝ) ^ n * |x 0|)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (inv_nonneg.mpr (by positivity))
    _ = √((((2 : ℝ) ^ n)⁻¹) ^ 2) * √(2 * ε * ((2 : ℝ) ^ n * |x 0|)) := by
      rw [Real.sqrt_sq (inv_nonneg.mpr (by positivity))]
    _ = √((((2 : ℝ) ^ n)⁻¹) ^ 2 * (2 * ε * ((2 : ℝ) ^ n * |x 0|))) :=
      (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = √((2 * ε * |x 0|) * ((2 : ℝ) ^ n)⁻¹) := by
      congr 1
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp

private lemma linearIndependent_lp_single :
    LinearIndependent ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have h0 : (∑ j ∈ s, g j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) i = 0 := by
    rw [hsum, lp.coeFn_zero, Pi.zero_apply]
  have hpoint : ∀ j : ℕ,
      (g j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) i = if j = i then g j else 0 := by
    intro j
    rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [lp.coeFn_sum, Finset.sum_apply, hpoint, Finset.sum_ite_eq', hi, ↓reduceIte] at h0
  exact h0

private lemma not_finiteDimensional_of_linearIndependent_nat {E : Type*} [AddCommGroup E]
    [Module ℝ E] {v : ℕ → E} (hv : LinearIndependent ℝ v) : ¬FiniteDimensional ℝ E := by
  intro hfin
  exact Module.Finite.not_linearIndependent_of_infinite v hv

/-- Intended-domain infinite-dimensional non-surjective stability witness on
$\ell^2(\mathbb{N}, \mathbb{R})$: for every $\varepsilon > 0$, $\ell^2(\mathbb{N}, \mathbb{R})$ is
infinite-dimensional and nontrivial, `lpParabolicShift ε` satisfies all hypotheses of the
orthogonal-projection and norm-one left-approximation stability theorems while failing
surjectivity, its tangential projection onto $\mathrm{Im}\, S$ equals $S(x)$ identically, and its
normal component along $t e_0$ ($t \ge 0$) has exact norm $\sqrt{2\varepsilon t}$, diverging to
$+\infty$ as $t \to +\infty$. -/
theorem infiniteDimensional_and_joint_witness_lpParabolicShift {ε : ℝ} (hε : 0 < ε) :
    ¬FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Metric.IsRoughIsometricEmbedding ε (lpParabolicShift ε) ∧
      lpParabolicShift ε 0 = 0 ∧
      ¬Surjective (lpParabolicShift ε) ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
        (LinearMap.range lpRightShift.toLinearMap).starProjection (lpParabolicShift ε x) =
          lpRightShift x) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
            (LinearMap.range lpRightShift.toLinearMap).starProjection)
            (lpParabolicShift ε (t • lp.single 2 0 (1 : ℝ)))‖ = √(2 * ε * t)) ∧
      Tendsto
        (fun t : ℝ ↦
          ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) -
              (LinearMap.range lpRightShift.toLinearMap).starProjection)
              (lpParabolicShift ε (t • lp.single 2 0 (1 : ℝ)))‖)
        atTop atTop := by
  have hinf : ¬FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    not_finiteDimensional_of_linearIndependent_nat linearIndependent_lp_single
  have hnontriv : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h
      rw [lp.coeFn_zero, Pi.zero_apply, lp.single_apply_self] at h0
      exact zero_ne_one h0⟩⟩
  set M := LinearMap.range lpRightShift.toLinearMap
  have hproj : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, M.starProjection (lpParabolicShift ε x) =
      lpRightShift x := fun x ↦ by
    refine M.eq_starProjection_of_mem_of_inner_eq_zero ⟨x, rfl⟩ fun w hw ↦ ?_
    obtain ⟨z, rfl⟩ := hw
    change ⟪lpParabolicShift ε x - lpRightShift x, lpRightShift z⟫_ℝ = 0
    rw [lpParabolicShift_def, add_sub_cancel_left, real_inner_smul_left, lp.inner_single_left,
      lpRightShift_apply_zero, inner_zero_right, mul_zero]
  have hnorm_ray : ∀ t : ℝ, 0 ≤ t →
      ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - M.starProjection)
          (lpParabolicShift ε (t • lp.single 2 0 (1 : ℝ)))‖ = √(2 * ε * t) := fun t ht ↦ by
    rw [sub_apply, ContinuousLinearMap.id_apply, hproj,
      lpParabolicShift_def, add_sub_cancel_left, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_self, smul_eq_mul, mul_one, max_eq_left ht, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), lp.norm_single (by norm_num), norm_one, mul_one]
  have htendsto :
      Tendsto
        (fun t : ℝ ↦
          ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) - M.starProjection)
              (lpParabolicShift ε (t • lp.single 2 0 (1 : ℝ)))‖)
        atTop atTop := by
    have hsqrt_top : Tendsto (fun t : ℝ ↦ √(2 * ε * t)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    refine hsqrt_top.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hnorm_ray t ht).symm
  exact ⟨hinf, hnontriv, isRoughIsometricEmbedding_lpParabolicShift hε.le,
    lpParabolicShift_zero ε, not_surjective_lpParabolicShift ε, hproj, hnorm_ray, htendsto⟩

end Papers.arxiv_2501_17672
