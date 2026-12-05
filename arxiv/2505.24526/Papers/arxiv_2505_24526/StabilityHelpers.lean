module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.Defs

/-!
# Auxiliary Asymptotic and Stability Estimates (Lemmas 4.1, 4.4, 4.5)

This module formalizes the elementary quantitative stability estimates from Section 4 of Tomasz
Kobos, *Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`), proved
under standard Lean axioms, together with the closed-form projective distance formula on unit
spheres.

## Main declarations

- `Papers.arxiv_2505_24526.sum_abs_sub_mul_le`,
  `Papers.arxiv_2505_24526.tendsto_sum_sub_mul_matrix_zero`: finite quantitative estimate and
  asymptotic limit for bilinear perturbations `∑ i, ∑ j, (a i * a j - b i * b j) * g i j`
  (Lemma 4.1).
- `Papers.arxiv_2505_24526.sum_norm_mul_norm_scalarSign_sub_sq_le`,
  `Papers.arxiv_2505_24526.sum_norm_mul_norm_scalarSign_sub_le`: `L²` and `L¹` stability
  estimates for near-equality in the scalar triangle inequality
  (Lemma 4.4).
- `Papers.arxiv_2505_24526.sum_sq_mul_sum_sq_mul_le_two_mul`: quadratic-to-linear weighted
  estimate for bounded arrays `Δ j k ∈ [0, 2]` (Lemma 4.5).
- `Papers.arxiv_2505_24526.ciInf_norm_sub_smul_unit`,
  `Papers.arxiv_2505_24526.ciInf_norm_sub_smul_unit_sq`,
  `Papers.arxiv_2505_24526.exists_norm_eq_one_norm_sub_eq_ciInf`: closed-form formula and
  attainment for the projective distance `⨅ α : {α : 𝕜 // ‖α‖ = 1}, ‖x - α.1 • w‖`.

## Source correspondence

Corresponds to Section 4 of `MaxProjConstRevised.tex`
(`arXiv:2505.24526v2`):
- Lemma 4.1 (`\label{operatornorm}`, lines 647–673): `sum_abs_sub_mul_le`,
  `tendsto_sum_sub_mul_matrix_zero`.
- Lemma 4.4 (`\label{stabtriangle}`, lines 895–931):
  `sum_norm_mul_norm_scalarSign_sub_sq_le`, `sum_norm_mul_norm_scalarSign_sub_le`.
- Lemma 4.5 (`\label{lemasymptotics}`, lines 935–945): `sum_sq_mul_sum_sq_mul_le_two_mul`.

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open Filter
open scoped InnerProductSpace ComplexConjugate Topology

/-! ### 1. Bilinear Perturbation Estimate (Lemma 4.1) -/

section BilinearPerturbation

/-- Finite Cauchy–Schwarz inequality in square-root form on `Fin N`. -/
theorem sum_mul_le_sqrt_mul_sqrt {N : ℕ} (x y : Fin N → ℝ) :
    ∑ i : Fin N, x i * y i ≤ √(∑ i : Fin N, (x i) ^ 2) * √(∑ i : Fin N, (y i) ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) x y)

/-- Quantitative finite perturbation bound for non-negative vectors `a, b : Fin N → ℝ` with
`ℓ₂`-norms at most `C` and an entrywise dominated array `0 ≤ g i j ≤ a i * a j`. -/
theorem sum_abs_sub_mul_le {N : ℕ} {a b : Fin N → ℝ} {g : Fin N → Fin N → ℝ} {C : ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hC : 0 ≤ C)
    (haC : √(∑ i : Fin N, (a i) ^ 2) ≤ C) (hbC : √(∑ i : Fin N, (b i) ^ 2) ≤ C)
    (hg : ∀ i j, 0 ≤ g i j ∧ g i j ≤ a i * a j) :
    ∑ i : Fin N, ∑ j : Fin N, |a i * a j - b i * b j| * g i j ≤
      2 * C ^ 3 * √(∑ i : Fin N, (a i - b i) ^ 2) := by
  have ha_sq : ∑ i : Fin N, (a i) ^ 2 ≤ C ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) haC 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
  have hab_diff : ∑ i : Fin N, a i * |a i - b i| ≤ C * √(∑ i : Fin N, (a i - b i) ^ 2) := by
    have hcs := sum_mul_le_sqrt_mul_sqrt a (fun i ↦ |a i - b i|)
    simp_rw [sq_abs] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right haC (Real.sqrt_nonneg _))
  have hab_dot : ∑ j : Fin N, a j * b j ≤ C ^ 2 :=
    (sum_mul_le_sqrt_mul_sqrt a b).trans
      ((mul_le_mul haC hbC (Real.sqrt_nonneg _) hC).trans_eq (sq C).symm)
  have hpt (i j : Fin N) :
      |a i * a j - b i * b j| * g i j ≤
        (a i) ^ 2 * (a j * |a j - b j|) + (a j * b j) * (a i * |a i - b i|) := by
    have htri : |a i * a j - b i * b j| ≤ a i * |a j - b j| + b j * |a i - b i| := by
      calc |a i * a j - b i * b j|
          = |a i * (a j - b j) + b j * (a i - b i)| := by ring_nf
        _ ≤ |a i * (a j - b j)| + |b j * (a i - b i)| := abs_add_le _ _
        _ = a i * |a j - b j| + b j * |a i - b i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (ha0 i), abs_of_nonneg (hb0 j)]
    have h1 := mul_le_mul htri (hg i j).2 (hg i j).1
      (add_nonneg (mul_nonneg (ha0 i) (abs_nonneg _)) (mul_nonneg (hb0 j) (abs_nonneg _)))
    linarith
  have hsum_le :
      ∑ i : Fin N, ∑ j : Fin N, |a i * a j - b i * b j| * g i j ≤
        (∑ i : Fin N, (a i) ^ 2) * (∑ j : Fin N, a j * |a j - b j|) +
          (∑ j : Fin N, a j * b j) * (∑ i : Fin N, a i * |a i - b i|) := by
    calc ∑ i : Fin N, ∑ j : Fin N, |a i * a j - b i * b j| * g i j
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            ((a i) ^ 2 * (a j * |a j - b j|) + (a j * b j) * (a i * |a i - b i|)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = (∑ i : Fin N, (a i) ^ 2) * (∑ j : Fin N, a j * |a j - b j|) +
            (∑ j : Fin N, a j * b j) * (∑ i : Fin N, a i * |a i - b i|) := by
          simp_rw [Finset.sum_add_distrib]; congr 1
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_comm, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hnn : 0 ≤ ∑ i : Fin N, a i * |a i - b i| :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (ha0 _) (abs_nonneg _)
  have ht1 := mul_le_mul ha_sq hab_diff hnn (sq_nonneg C)
  have ht2 := mul_le_mul hab_dot hab_diff hnn (sq_nonneg C)
  linarith [hsum_le, ht1, ht2]

/-- **Lemma 4.1**: if nonnegative sequences `a m, b m : Fin (N m) → ℝ`
have uniformly bounded `ℓ₂`-norms `≤ C` with `‖a m - b m‖₂ → 0` and `0 ≤ g m i j ≤ a m i * a m j`,
then `∑ i, ∑ j, (a m i * a m j - b m i * b m j) * g m i j → 0`. -/
theorem tendsto_sum_sub_mul_matrix_zero {N : ℕ → ℕ} {a b : ∀ m, Fin (N m) → ℝ} {C : ℝ}
    (hC : 0 < C) (ha0 : ∀ m i, 0 ≤ a m i) (hb0 : ∀ m i, 0 ≤ b m i)
    (haC : ∀ m, √(∑ i : Fin (N m), (a m i) ^ 2) ≤ C)
    (hbC : ∀ m, √(∑ i : Fin (N m), (b m i) ^ 2) ≤ C)
    (hab : Tendsto (fun m ↦ √(∑ i : Fin (N m), (a m i - b m i) ^ 2)) atTop (𝓝 0))
    {g : ∀ m, Fin (N m) → Fin (N m) → ℝ}
    (hg : ∀ m i j, 0 ≤ g m i j ∧ g m i j ≤ a m i * a m j) :
    Tendsto (fun m ↦ ∑ i : Fin (N m), ∑ j : Fin (N m),
      (a m i * a m j - b m i * b m j) * g m i j) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun m ↦ ?_)
    (by simpa using hab.const_mul (2 * C ^ 3))
  rw [Real.norm_eq_abs]
  calc |∑ i : Fin (N m), ∑ j : Fin (N m), (a m i * a m j - b m i * b m j) * g m i j|
      ≤ ∑ i : Fin (N m), ∑ j : Fin (N m), |(a m i * a m j - b m i * b m j) * g m i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i : Fin (N m), ∑ j : Fin (N m), |a m i * a m j - b m i * b m j| * g m i j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hg m i j).1]
    _ ≤ 2 * C ^ 3 * √(∑ i : Fin (N m), (a m i - b m i) ^ 2) :=
        sum_abs_sub_mul_le (ha0 m) (hb0 m) hC.le (haC m) (hbC m) (hg m)

end BilinearPerturbation

/-! ### 2. Scalar Triangle Inequality Stability (Lemma 4.4) -/

section TriangleStability

/-- Intermediate `L²` stability bound for near-equality in the scalar triangle inequality:
under `‖y i‖ ≤ 1` and `∑ i, y i * z i = (r : 𝕜)` with `(∑ i, ‖z i‖) - ε ≤ r`, we have
`∑ i, ‖z i‖ * ‖scalarSign (z i) - y i‖ ^ 2 ≤ 2 * ε`. -/
theorem sum_norm_mul_norm_scalarSign_sub_sq_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {y z : Fin N → 𝕜} (hy : ∀ i, ‖y i‖ ≤ 1) {ε : ℝ}
    (hr : ∃ r : ℝ, 0 ≤ r ∧ (∑ i : Fin N, ‖z i‖) - ε ≤ r ∧ ∑ i : Fin N, y i * z i = (r : 𝕜)) :
    ∑ i : Fin N, ‖z i‖ * ‖scalarSign (z i) - y i‖ ^ 2 ≤ 2 * ε := by
  obtain ⟨r, _, hre_ge, hsum_eq⟩ := hr
  let w : Fin N → 𝕜 := fun i ↦ y i * star (scalarSign (z i))
  have hw_norm (i : Fin N) : ‖w i‖ ≤ 1 := by
    dsimp [w]; rw [norm_mul, RCLike.norm_conj, norm_scalarSign, mul_one]; exact hy i
  have hre_sum : ∑ i : Fin N, ‖z i‖ * RCLike.re (w i) = r := by
    have h1 := congrArg (RCLike.re (K := 𝕜)) hsum_eq
    rw [RCLike.ofReal_re, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : y i * z i = (‖z i‖ : 𝕜) * w i := by
      dsimp [w]; rw [← RCLike.star_def]
      conv_lhs => rw [← norm_mul_star_scalarSign (z i)]
      ring
    rw [hmul, RCLike.re_ofReal_mul]
  have hdiff_le : ∑ i : Fin N, ‖z i‖ * (1 - RCLike.re (w i)) ≤ ε := by
    have hsplit : ∑ i : Fin N, ‖z i‖ * (1 - RCLike.re (w i)) =
        (∑ i : Fin N, ‖z i‖) - ∑ i : Fin N, ‖z i‖ * RCLike.re (w i) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith [hsplit, hre_sum, hre_ge]
  have hsq_le (i : Fin N) : ‖scalarSign (z i) - y i‖ ^ 2 ≤ 2 * (1 - RCLike.re (w i)) := by
    have hnorm_eq : ‖scalarSign (z i) - y i‖ = ‖(1 : 𝕜) - w i‖ := by
      have hunit : star (scalarSign (z i)) * scalarSign (z i) = 1 := by
        rw [RCLike.star_def, RCLike.conj_mul, norm_scalarSign, RCLike.ofReal_one, one_pow]
      have hfac : scalarSign (z i) - y i = (1 - w i) * scalarSign (z i) := by
        dsimp [w]; rw [sub_mul, one_mul, mul_assoc, ← RCLike.star_def, hunit, mul_one]
      rw [hfac, norm_mul, norm_scalarSign, mul_one]
    rw [hnorm_eq]
    have hsq : ((‖(1 : 𝕜) - w i‖ ^ 2 : ℝ) : 𝕜) = (1 - w i) * star (1 - w i) := by
      rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
    have hre := congrArg (RCLike.re (K := 𝕜)) hsq
    rw [RCLike.ofReal_re, star_sub, star_one, mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul,
      RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, map_sub, map_sub, map_sub,
      RCLike.one_re, RCLike.conj_re, RCLike.ofReal_re] at hre
    nlinarith [hw_norm i, norm_nonneg (w i), hre]
  calc ∑ i : Fin N, ‖z i‖ * ‖scalarSign (z i) - y i‖ ^ 2
      ≤ ∑ i : Fin N, ‖z i‖ * (2 * (1 - RCLike.re (w i))) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsq_le i) (norm_nonneg _)
    _ = 2 * ∑ i : Fin N, ‖z i‖ * (1 - RCLike.re (w i)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * ε := by linarith [hdiff_le]

/-- **Lemma 4.4**: stability version of the equality case in the triangle
inequality for scalars: if `‖y i‖ ≤ 1` and `∑ i, y i * z i = (r : 𝕜)` for a nonnegative real
`r ≥ (∑ i, ‖z i‖) - ε` (`0 ≤ ε`), then
`∑ i, ‖z i‖ * ‖scalarSign (z i) - y i‖ ≤ √(2 * ε * ∑ i, ‖z i‖)`. -/
theorem sum_norm_mul_norm_scalarSign_sub_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {y z : Fin N → 𝕜} (hy : ∀ i, ‖y i‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∃ r : ℝ, 0 ≤ r ∧ (∑ i : Fin N, ‖z i‖) - ε ≤ r ∧ ∑ i : Fin N, y i * z i = (r : 𝕜)) :
    ∑ i : Fin N, ‖z i‖ * ‖scalarSign (z i) - y i‖ ≤
      √(2 * ε * ∑ i : Fin N, ‖z i‖) := by
  have hl2 := sum_norm_mul_norm_scalarSign_sub_sq_le hy hr
  have hM0 : 0 ≤ ∑ i : Fin N, ‖z i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ √‖z i‖) (fun i ↦ √‖z i‖ * ‖scalarSign (z i) - y i‖)
  have hlhs : (∑ i : Fin N, √‖z i‖ * (√‖z i‖ * ‖scalarSign (z i) - y i‖)) =
      ∑ i : Fin N, ‖z i‖ * ‖scalarSign (z i) - y i‖ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
  have hr1 : (∑ i : Fin N, √‖z i‖ ^ 2) = ∑ i : Fin N, ‖z i‖ :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (norm_nonneg _)
  have hr2 : (∑ i : Fin N, (√‖z i‖ * ‖scalarSign (z i) - y i‖) ^ 2) =
      ∑ i : Fin N, ‖z i‖ * ‖scalarSign (z i) - y i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  rw [hlhs, hr1, hr2] at hcs
  have hsq : (∑ i : Fin N, ‖z i‖ * ‖scalarSign (z i) - y i‖) ^ 2 ≤
      2 * ε * ∑ i : Fin N, ‖z i‖ :=
    hcs.trans ((mul_le_mul_of_nonneg_left hl2 hM0).trans_eq (by ring))
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Real.sqrt_nonneg _)).mp ?_
  rwa [Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hε) hM0)]

end TriangleStability

/-! ### 3. Quadratic-to-Linear Weighted Estimate (Lemma 4.5) -/

section WeightedAsymptoticEstimate

/-- **Lemma 4.5**: quadratic-to-linear weighted bound for bounded
arrays `Δ j k ∈ [0, 2]` and nonnegative `ℓ₂`-unit weights `t`:
`∑ j, t j ^ 2 * (∑ k, t k ^ 2 * Δ j k) ^ 2 ≤ 2 * ∑ j, ∑ k, t j ^ 2 * t k ^ 2 * Δ j k`. -/
theorem sum_sq_mul_sum_sq_mul_le_two_mul {N : ℕ} {t : Fin N → ℝ}
    (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∑ j : Fin N, (t j) ^ 2 = 1)
    {Δ : Fin N → Fin N → ℝ} (hΔ : ∀ j k, Δ j k ∈ Set.Icc (0 : ℝ) 2) :
    ∑ j : Fin N, (t j) ^ 2 * (∑ k : Fin N, (t k) ^ 2 * Δ j k) ^ 2 ≤
      2 * ∑ j : Fin N, ∑ k : Fin N, (t j) ^ 2 * (t k) ^ 2 * Δ j k := by
  have ht_sq (j : Fin N) : 0 ≤ (t j) ^ 2 := by rw [sq]; exact mul_nonneg (ht0 j) (ht0 j)
  have hrow_nn (j : Fin N) : 0 ≤ ∑ k : Fin N, (t k) ^ 2 * Δ j k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ht_sq k) (hΔ j k).1
  have hrow_le (j : Fin N) : ∑ k : Fin N, (t k) ^ 2 * Δ j k ≤ 2 := by
    calc ∑ k : Fin N, (t k) ^ 2 * Δ j k
        ≤ ∑ k : Fin N, (t k) ^ 2 * 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hΔ j k).2 (ht_sq k)
      _ = 2 := by rw [← Finset.sum_mul, ht1, one_mul]
  calc ∑ j : Fin N, (t j) ^ 2 * (∑ k : Fin N, (t k) ^ 2 * Δ j k) ^ 2
      ≤ ∑ j : Fin N, (t j) ^ 2 * (2 * ∑ k : Fin N, (t k) ^ 2 * Δ j k) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by rw [sq]; exact mul_le_mul_of_nonneg_right (hrow_le j) (hrow_nn j)) (ht_sq j)
    _ = 2 * ∑ j : Fin N, ∑ k : Fin N, (t j) ^ 2 * (t k) ^ 2 * Δ j k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring

end WeightedAsymptoticEstimate

/-! ### 4. Projective Distance Formula -/

section ProjectiveDistance

/-- Squared norm expansion for unit vectors `x, w` and unimodular scalar `α`:
`‖x - α • w‖ ^ 2 = 2 - 2 * RCLike.re (α * ⟪x, w⟫_𝕜)`. -/
theorem norm_sub_smul_sq_of_unit {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {x w : EuclideanSpace 𝕜 (Fin n)} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) {α : 𝕜} (hα : ‖α‖ = 1) :
    ‖x - α • w‖ ^ 2 = 2 - 2 * RCLike.re (α * ⟪x, w⟫_𝕜) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [map_sub, inner_self_eq_norm_sq]
  have h1 : RCLike.re ⟪x, α • w⟫_𝕜 = RCLike.re (α * ⟪x, w⟫_𝕜) := by rw [inner_smul_right]
  have h2 : RCLike.re ⟪α • w, x⟫_𝕜 = RCLike.re (α * ⟪x, w⟫_𝕜) := by
    rw [← inner_conj_symm (α • w) x, RCLike.conj_re, h1]
  have hαw : ‖α • w‖ = 1 := by rw [norm_smul, hα, hw, one_mul]
  rw [hx, hαw, h1, h2]; ring

/-- Closed-form formula for the projective distance between two unit vectors `x, w` in
`EuclideanSpace 𝕜 (Fin n)`:
`⨅ α : {α : 𝕜 // ‖α‖ = 1}, ‖x - α.1 • w‖ = √(2 - 2 * ‖⟪x, w⟫_𝕜‖)`. -/
theorem ciInf_norm_sub_smul_unit {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {x w : EuclideanSpace 𝕜 (Fin n)} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    (⨅ α : {α : 𝕜 // ‖α‖ = 1}, ‖x - α.1 • w‖) = √(2 - 2 * ‖⟪x, w⟫_𝕜‖) := by
  have : Nonempty {α : 𝕜 // ‖α‖ = 1} := ⟨⟨1, norm_one⟩⟩
  have hbdd : BddBelow (Set.range fun α : {α : 𝕜 // ‖α‖ = 1} ↦ ‖x - α.1 • w‖) :=
    ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _⟩
  apply le_antisymm
  · let α₀ : {α : 𝕜 // ‖α‖ = 1} := ⟨scalarSign ⟪x, w⟫_𝕜, norm_scalarSign _⟩
    refine (ciInf_le hbdd α₀).trans_eq ?_
    have hsq : ‖x - α₀.1 • w‖ ^ 2 = 2 - 2 * ‖⟪x, w⟫_𝕜‖ := by
      rw [norm_sub_smul_sq_of_unit hx hw α₀.2]; dsimp [α₀]; rw [scalarSign_mul_self,
        RCLike.ofReal_re]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · refine le_ciInf fun α ↦ ?_
    have hre : RCLike.re (α.1 * ⟪x, w⟫_𝕜) ≤ ‖⟪x, w⟫_𝕜‖ :=
      (RCLike.re_le_norm _).trans_eq (by rw [norm_mul, α.2, one_mul])
    have hsq : 2 - 2 * ‖⟪x, w⟫_𝕜‖ ≤ ‖x - α.1 • w‖ ^ 2 := by
      rw [norm_sub_smul_sq_of_unit hx hw α.2]; linarith
    rw [← Real.sqrt_sq (norm_nonneg (x - α.1 • w))]
    exact Real.sqrt_le_sqrt hsq

/-- Squared projective distance formula for unit vectors `x, w`:
`(⨅ α : {α : 𝕜 // ‖α‖ = 1}, ‖x - α.1 • w‖) ^ 2 = 2 - 2 * ‖⟪x, w⟫_𝕜‖`. -/
theorem ciInf_norm_sub_smul_unit_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {x w : EuclideanSpace 𝕜 (Fin n)} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    (⨅ α : {α : 𝕜 // ‖α‖ = 1}, ‖x - α.1 • w‖) ^ 2 = 2 - 2 * ‖⟪x, w⟫_𝕜‖ := by
  rw [ciInf_norm_sub_smul_unit hx hw]
  have hle : ‖⟪x, w⟫_𝕜‖ ≤ 1 := (norm_inner_le_norm x w).trans_eq (by rw [hx, hw, one_mul])
  exact Real.sq_sqrt (by linarith)

/-- Attainment of the projective distance infimum for unit vectors `x, w`: there exists a
unimodular scalar `α : 𝕜` (`‖α‖ = 1`) attaining
`‖x - α • w‖ = ⨅ β : {β : 𝕜 // ‖β‖ = 1}, ‖x - β.1 • w‖`. -/
theorem exists_norm_eq_one_norm_sub_eq_ciInf {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {x w : EuclideanSpace 𝕜 (Fin n)} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ ‖x - α • w‖ = ⨅ β : {β : 𝕜 // ‖β‖ = 1}, ‖x - β.1 • w‖ := by
  refine ⟨scalarSign ⟪x, w⟫_𝕜, norm_scalarSign _, ?_⟩
  rw [ciInf_norm_sub_smul_unit hx hw]
  have hsq : ‖x - scalarSign ⟪x, w⟫_𝕜 • w‖ ^ 2 = 2 - 2 * ‖⟪x, w⟫_𝕜‖ := by
    rw [norm_sub_smul_sq_of_unit hx hw (norm_scalarSign _), scalarSign_mul_self, RCLike.ofReal_re]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end ProjectiveDistance

end Papers.arxiv_2505_24526
