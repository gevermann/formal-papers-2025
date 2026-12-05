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

public import Papers.arxiv_2501_17672.Stability

/-!
# Optimality of Stability Bounds for Non-Surjective Approximate Isometries

Formalization of Section 2 (*The optimality of the main theorem*) of Peter Šemrl,
*Approximate isometries of Hilbert spaces* (`arXiv:2501.17672v1`), under standard Lean axioms. All
declarations reside inside `namespace Papers.arxiv_2501_17672`.

Given real Hilbert spaces $H, K$ and an $\varepsilon$-isometry $f : H \to K$ with $f(0) = 0$, the
main orthogonal-projection stability theorem furnishes a linear isometry $U : H \to K$ with range
projection $P : K \to K$ onto $\mathrm{Im}\, U$ such that $\|P f(x) - U x\| \le 2\varepsilon$ and
$\|(I - P) f(x)\| \le \sqrt{A \|x\| + B}$ with $A = 6\varepsilon$ and $B = \varepsilon^2$. Section
2 establishes the sharpness of these constants:

1. **Sharpness of $2\varepsilon$ in the tangential bound across all linear isometries**: on
   $H = K = \mathbb{R}$ for the surjective $\varepsilon$-isometry `swapShiftApproxIsometry`, every
   linear isometry $W : \mathbb{R} \to \mathbb{R}$ is bijective with range projection $P = I$ and
   admits a point $t \in \mathbb{R}$ where $\|P f(t) - W t\| \ge 2\varepsilon$.
2. **Negative-ray uniqueness forcing $W t = (t, 0)$ on $\mathbb{R}^2$**: for any map
   $g : \mathbb{R} \to \mathbb{R}^2$ agreeing with $s \mapsto (s, 0)$ for all $s < 0$, every linear
   isometry $W : \mathbb{R} \to \mathbb{R}^2$ satisfies $W t = t W(1)$ with $\|W(1)\| = 1$; if
   $W(1) \neq (\pm 1, 0)$ then some $s < 0$ satisfies $\|P g(s)\| < |s| - 2\varepsilon$ and
   $\|P g(s) - W s\| > 2\varepsilon$, while if $W(1) = (-1, 0)$ then
   $\|P g(s) - W s\| = 2|s| > 2\varepsilon$ for every $s < 0$ with $|s| > \varepsilon$, forcing
   $W =$ `fstEuclideanTwo`.
3. **Parabolic planar $\varepsilon$-isometry and lower bound $A \ge 2\varepsilon$**: the map
   `parabolicApproxIsometry` sending $t \le 0$ to $(t, 0)$ and $t \ge 0$ to
   $(t, \sqrt{2\varepsilon t})$ is an origin-preserving $\varepsilon$-isometry with unique
   $2\varepsilon$-tangential linear isometry `fstEuclideanTwo` and normal component norm
   $\sqrt{2\varepsilon t}$ for $t \ge 0$, forcing $2\varepsilon \le A$.
4. **Point-spike planar $\varepsilon$-isometries and exact optimality $B = \varepsilon^2$**: for
   every $\delta > 0$, `spikeApproxIsometry` sending $\delta \mapsto (\delta, \varepsilon)$ and
   $t \neq \delta \mapsto (t, 0)$ is an origin-preserving $\varepsilon$-isometry with unique
   $2\varepsilon$-tangential linear isometry `fstEuclideanTwo` and normal component norm
   $\varepsilon$ at $t = \delta$, forcing $\varepsilon^2 \le A \delta + B$ for all $\delta > 0$ and
   hence $B = \varepsilon^2$ whenever $B \le \varepsilon^2$, and jointly $A \in [2\varepsilon,
   6\varepsilon]$ and $B = \varepsilon^2$.

## Main declarations

* `Papers.arxiv_2501_17672.exists_norm_starProjection_sub_ge_two_mul_swapShift`
* `Papers.arxiv_2501_17672.fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.starProjection_range_fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.one_sub_starProjection_range_fstEuclideanTwo`
* `Papers.arxiv_2501_17672.linearIsometry_real_apply_eq_smul_one`,
  `Papers.arxiv_2501_17672.exists_neg_norm_starProjection_lt_and_gt_two_mul`,
  `Papers.arxiv_2501_17672.norm_starProjection_sub_eq_two_mul_abs_of_neg_fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.two_mul_lt_norm_starProjection_sub_of_neg_fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.eq_fstEuclideanTwo_of_neg_ray_starProjection_le`
* `Papers.arxiv_2501_17672.parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.isRoughIsometricEmbedding_parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.eq_fstEuclideanTwo_of_parabolicApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.hyersUlamLimitLinearIsometry_parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.norm_one_sub_starProjection_parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.two_mul_le_of_parabolicApproxIsometry_bound`
* `Papers.arxiv_2501_17672.spikeApproxIsometry`,
  `Papers.arxiv_2501_17672.isRoughIsometricEmbedding_spikeApproxIsometry`,
  `Papers.arxiv_2501_17672.eq_fstEuclideanTwo_of_spikeApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.hyersUlamLimitLinearIsometry_spikeApproxIsometry`,
  `Papers.arxiv_2501_17672.norm_one_sub_starProjection_spikeApproxIsometry_self`,
  `Papers.arxiv_2501_17672.sq_le_of_forall_pos_spikeApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.eq_sq_of_forall_pos_spikeApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.IsPlanarNormalBound`,
  `Papers.arxiv_2501_17672.isPlanarNormalBound_six_mul_sq`,
  `Papers.arxiv_2501_17672.mem_Icc_and_eq_sq_of_isPlanarNormalBound`

## Source correspondence

Cites `main.tex` (`arXiv:2501.17672v1`, Section 2):
* Surjective sharpness remark for Equation (3):
  `Papers.arxiv_2501_17672.exists_norm_starProjection_sub_ge_two_mul_swapShift`.
* Planar unit-vector parametrization and negative-ray uniqueness argument:
  `Papers.arxiv_2501_17672.fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.starProjection_range_fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.one_sub_starProjection_range_fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.linearIsometry_real_apply_eq_smul_one`,
  `Papers.arxiv_2501_17672.exists_neg_norm_starProjection_lt_and_gt_two_mul`,
  `Papers.arxiv_2501_17672.norm_starProjection_sub_eq_two_mul_abs_of_neg_fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.two_mul_lt_norm_starProjection_sub_of_neg_fstEuclideanTwo`,
  `Papers.arxiv_2501_17672.eq_fstEuclideanTwo_of_neg_ray_starProjection_le`.
* Parabolic planar $\varepsilon$-isometry and lower bound $A \ge 2\varepsilon$ for Equation (4):
  `Papers.arxiv_2501_17672.parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.isRoughIsometricEmbedding_parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.eq_fstEuclideanTwo_of_parabolicApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.hyersUlamLimitLinearIsometry_parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.norm_one_sub_starProjection_parabolicApproxIsometry`,
  `Papers.arxiv_2501_17672.two_mul_le_of_parabolicApproxIsometry_bound`.
* Point-spike planar $\varepsilon$-isometry family, exact optimality $B = \varepsilon^2$, and
  joint summary $A \in [2\varepsilon, 6\varepsilon]$, $B = \varepsilon^2$ for Equation (4):
  `Papers.arxiv_2501_17672.spikeApproxIsometry`,
  `Papers.arxiv_2501_17672.isRoughIsometricEmbedding_spikeApproxIsometry`,
  `Papers.arxiv_2501_17672.eq_fstEuclideanTwo_of_spikeApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.hyersUlamLimitLinearIsometry_spikeApproxIsometry`,
  `Papers.arxiv_2501_17672.norm_one_sub_starProjection_spikeApproxIsometry_self`,
  `Papers.arxiv_2501_17672.sq_le_of_forall_pos_spikeApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.eq_sq_of_forall_pos_spikeApproxIsometry_bound`,
  `Papers.arxiv_2501_17672.IsPlanarNormalBound`,
  `Papers.arxiv_2501_17672.isPlanarNormalBound_six_mul_sq`,
  `Papers.arxiv_2501_17672.mem_Icc_and_eq_sq_of_isPlanarNormalBound`.
-/

public section

namespace Papers.arxiv_2501_17672

open Function InnerProductSpace
open scoped InnerProductSpace LinearIsometry

/-! ### Private Euclidean-Plane Helpers -/

private lemma vecTwo_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v :=
  PiLp.ext_iff.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private lemma vecTwo_zero_zero : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 :=
  vecTwo_ext rfl rfl

private lemma vecTwo_sub (a₁ b₁ a₂ b₂ : ℝ) :
    (!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - !₂[a₂, b₂] = !₂[a₁ - a₂, b₁ - b₂] :=
  vecTwo_ext rfl rfl

private lemma vecTwo_smul (c a b : ℝ) :
    c • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c * a, c * b] :=
  vecTwo_ext rfl rfl

private lemma norm_sq_vecTwo (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma inner_vecTwo (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪(!₂[a₁, b₁] : EuclideanSpace ℝ (Fin 2)), !₂[a₂, b₂]⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change a₂ * a₁ + b₂ * b₁ = a₁ * a₂ + b₁ * b₂
  ring

private lemma norm_vecTwo_zero_right (a : ℝ) :
    ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  have hsq : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |a| ^ 2 := by
    rw [norm_sq_vecTwo, sq_abs, zero_pow two_ne_zero, add_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg a)).mp hsq

private lemma norm_vecTwo_zero_left (b : ℝ) :
    ‖(!₂[0, b] : EuclideanSpace ℝ (Fin 2))‖ = |b| := by
  have hsq : ‖(!₂[0, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |b| ^ 2 := by
    rw [norm_sq_vecTwo, sq_abs, zero_pow two_ne_zero, zero_add]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg b)).mp hsq

private lemma starProjection_range_linearIsometry_real {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] (W : ℝ →ₗᵢ[ℝ] K) (v : K) :
    (LinearMap.range W.toLinearMap).starProjection v = ⟪v, W 1⟫_ℝ • W 1 := by
  have hW_smul : ∀ t : ℝ, W t = t • W 1 := fun t ↦ by
    simpa only [smul_eq_mul, mul_one] using W.map_smul t (1 : ℝ)
  have hmem : ⟪v, W 1⟫_ℝ • W 1 ∈ LinearMap.range W.toLinearMap :=
    ⟨⟪v, W 1⟫_ℝ, hW_smul ⟪v, W 1⟫_ℝ⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  obtain ⟨t, rfl⟩ := hw
  change ⟪v - ⟪v, W 1⟫_ℝ • W 1, W t⟫_ℝ = 0
  have hnorm : ⟪W 1, W 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, W.norm_map, norm_one, one_pow]
  rw [hW_smul t, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, hnorm]
  ring

private lemma linearIsometry_real_ext {K : Type*} [SeminormedAddCommGroup K] [Module ℝ K]
    {W V : ℝ →ₗᵢ[ℝ] K} (h1 : W 1 = V 1) : W = V := by
  ext t
  calc
    W t = W (t • 1) := by rw [smul_eq_mul, mul_one]
    _ = t • W 1 := W.map_smul t 1
    _ = t • V 1 := by rw [h1]
    _ = V (t • 1) := (V.map_smul t 1).symm
    _ = V t := by rw [smul_eq_mul, mul_one]

/-! ### Surjective Sharpness of `2 * ε` Across All Real Linear Isometries -/

/-- For every $\varepsilon > 0$ and every linear isometry $W : \mathbb{R} \to \mathbb{R}$, $W$ is
bijective, the orthogonal projection onto $\mathrm{Im}\, W$ is the identity on $\mathbb{R}$, and
the surjective origin-preserving $\varepsilon$-rough isometric embedding
`swapShiftApproxIsometry ε` attains tangential error at least $2\varepsilon$ from $W$ at some
point $t \in \mathbb{R}$. -/
theorem exists_norm_starProjection_sub_ge_two_mul_swapShift {ε : ℝ} (hε : 0 < ε)
    (W : ℝ →ₗᵢ[ℝ] ℝ) :
    Bijective W ∧
      (LinearMap.range W.toLinearMap).starProjection = ContinuousLinearMap.id ℝ ℝ ∧
      ∃ t : ℝ, 2 * ε ≤
        ‖(LinearMap.range W.toLinearMap).starProjection (swapShiftApproxIsometry ε t) - W t‖ := by
  have hW_apply : ∀ t : ℝ, W t = t * W 1 := fun t ↦ by
    simpa only [smul_eq_mul, mul_one] using W.map_smul t (1 : ℝ)
  have hW_abs : |W 1| = 1 := by
    simpa only [Real.norm_eq_abs, norm_one] using W.norm_map (1 : ℝ)
  have hW_sq : W 1 ^ 2 = 1 := by rw [← sq_abs, hW_abs, one_pow]
  have hsurj : Surjective W := fun y ↦
    ⟨y * W 1, by rw [hW_apply, mul_assoc, ← sq, hW_sq, mul_one]⟩
  have hbij : Bijective W := ⟨W.injective, hsurj⟩
  have hproj : (LinearMap.range W.toLinearMap).starProjection = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun y ↦ Submodule.starProjection_eq_self_iff.mpr (hsurj y)
  refine ⟨hbij, hproj, ?_⟩
  rcases abs_eq zero_le_one |>.mp hW_abs with h1 | hneg1
  · refine ⟨ε, ?_⟩
    rw [hproj, ContinuousLinearMap.id_apply, swapShiftApproxIsometry_self, hW_apply, h1, mul_one,
      Real.norm_eq_abs, show -ε - ε = -(2 * ε) by ring, abs_neg, abs_of_pos (by positivity)]
  · refine ⟨2 * ε, ?_⟩
    have h20 : 2 * ε ≠ 0 := by positivity
    have h2ε : 2 * ε ≠ ε := by linarith
    rw [hproj, ContinuousLinearMap.id_apply, swapShiftApproxIsometry_of_ne h20 h2ε, hW_apply,
      hneg1, show 2 * ε - ε - 2 * ε * (-1) = 3 * ε by ring, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith

/-! ### First-Coordinate Linear Isometry and Negative-Ray Uniqueness on $\mathbb{R}^2$ -/

/-- First-coordinate linear isometric embedding $t \mapsto (t, 0)$ of $\mathbb{R}$ into the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fstEuclideanTwo : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun t := !₂[t, 0]
  map_add' s t := PiLp.ext_iff.mpr (Fin.forall_fin_two.mpr ⟨rfl, (add_zero 0).symm⟩)
  map_smul' c t := PiLp.ext_iff.mpr (Fin.forall_fin_two.mpr ⟨rfl, (mul_zero c).symm⟩)
  norm_map' t := by
    have hsq : ‖(!₂[t, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change t ^ 2 + (0 : ℝ) ^ 2 = t ^ 2
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg t)).mp hsq

/-- Definitional unfolding of `fstEuclideanTwo`. -/
theorem fstEuclideanTwo_def (t : ℝ) :
    fstEuclideanTwo t = !₂[t, 0] := by
  rfl

@[simp, grind =]
theorem fstEuclideanTwo_apply_zero (t : ℝ) :
    fstEuclideanTwo t 0 = t := by
  rfl

@[simp, grind =]
theorem fstEuclideanTwo_apply_one (t : ℝ) :
    fstEuclideanTwo t 1 = 0 := by
  rfl

/-- Orthogonal projection onto the range of `fstEuclideanTwo` projects $v \in \mathbb{R}^2$ onto
its first coordinate $(v_0, 0)$. -/
theorem starProjection_range_fstEuclideanTwo (v : EuclideanSpace ℝ (Fin 2)) :
    (LinearMap.range fstEuclideanTwo.toLinearMap).starProjection v = !₂[v 0, 0] := by
  rw [starProjection_range_linearIsometry_real, fstEuclideanTwo_def, vecTwo_smul]
  have hinner : ⟪v, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = v 0 := by
    have hv : v = !₂[v 0, v 1] := vecTwo_ext rfl rfl
    conv_lhs => rw [hv]
    rw [inner_vecTwo, mul_one, mul_zero, add_zero]
  rw [hinner, mul_one, mul_zero]

/-- Orthogonal projection onto $(\mathrm{Im}\,\mathrm{fstEuclideanTwo})^\perp$ isolates the second
coordinate $(0, v_1)$ of $v \in \mathbb{R}^2$. -/
theorem one_sub_starProjection_range_fstEuclideanTwo (v : EuclideanSpace ℝ (Fin 2)) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (LinearMap.range fstEuclideanTwo.toLinearMap).starProjection) v = !₂[0, v 1] := by
  rw [sub_apply, ContinuousLinearMap.id_apply, starProjection_range_fstEuclideanTwo]
  exact vecTwo_ext (sub_self (v 0)) (sub_zero (v 1))

/-- Every linear isometry $W : \mathbb{R} \to \mathbb{R}^2$ is determined by its unit image vector
$W(1)$ via $W(t) = t \cdot W(1)$. -/
theorem linearIsometry_real_apply_eq_smul_one (W : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖W 1‖ = 1 ∧ ∀ t : ℝ, W t = t • W 1 :=
  ⟨by simpa only [norm_one] using W.norm_map (1 : ℝ),
    fun t ↦ by simpa only [smul_eq_mul, mul_one] using W.map_smul t (1 : ℝ)⟩

/-- If $W : \mathbb{R} \to \mathbb{R}^2$ is a linear isometry with $W(1) \neq (\pm 1, 0)$ and
$g : \mathbb{R} \to \mathbb{R}^2$ agrees with $s \mapsto (s, 0)$ on $(-\infty, 0)$, then for every
$\varepsilon \ge 0$ there exists $s < 0$ such that $\|P g(s)\| < |s| - 2\varepsilon$ and
$\|P g(s) - W s\| > 2\varepsilon$. -/
theorem exists_neg_norm_starProjection_lt_and_gt_two_mul {ε : ℝ} (hε : 0 ≤ ε)
    {W : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} (hpos : W 1 ≠ !₂[1, 0]) (hneg : W 1 ≠ !₂[-1, 0])
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ∀ s < 0, g s = !₂[s, 0]) :
    ∃ s < 0,
      ‖(LinearMap.range W.toLinearMap).starProjection (g s)‖ < |s| - 2 * ε ∧
        2 * ε < ‖(LinearMap.range W.toLinearMap).starProjection (g s) - W s‖ := by
  obtain ⟨hW1, _⟩ := linearIsometry_real_apply_eq_smul_one W
  set p : ℝ := W 1 0
  set q : ℝ := W 1 1
  have hu_eq : W 1 = !₂[p, q] := vecTwo_ext rfl rfl
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hW1
    rwa [hu_eq, norm_sq_vecTwo, one_pow] at hsq
  have hp_sq_lt : p ^ 2 < 1 := by
    rcases lt_or_eq_of_le (by nlinarith [sq_nonneg q] : p ^ 2 ≤ 1) with hlt | heq
    · exact hlt
    · have hq0 : q = 0 := sq_eq_zero_iff.mp (by linarith)
      rcases sq_eq_one_iff.mp heq with hp1 | hpm1
      · exact False.elim (hpos (by rw [hu_eq, hp1, hq0]))
      · exact False.elim (hneg (by rw [hu_eq, hpm1, hq0]))
  have habs_p_lt : |p| < 1 := by
    rw [← sq_abs] at hp_sq_lt
    nlinarith [abs_nonneg p]
  have hgap : 0 < 1 - |p| := sub_pos.mpr habs_p_lt
  set s : ℝ := -(2 * ε / (1 - |p|) + 1)
  have hs_pos_neg : 0 < 2 * ε / (1 - |p|) + 1 := by positivity
  have hs_neg : s < 0 := neg_lt_zero.mpr hs_pos_neg
  have hs_abs : |s| = 2 * ε / (1 - |p|) + 1 := by
    dsimp only [s]
    rw [abs_neg, abs_of_pos hs_pos_neg]
  have hproj_norm : ‖(LinearMap.range W.toLinearMap).starProjection (g s)‖ = |s| * |p| := by
    rw [hg s hs_neg, starProjection_range_linearIsometry_real, hu_eq, inner_vecTwo, zero_mul,
      add_zero, ← hu_eq, norm_smul, hW1, mul_one, Real.norm_eq_abs, abs_mul]
  have hlt1 : ‖(LinearMap.range W.toLinearMap).starProjection (g s)‖ < |s| - 2 * ε := by
    rw [hproj_norm]
    have hprod : |s| * (1 - |p|) = 2 * ε + (1 - |p|) := by
      rw [hs_abs, add_mul, one_mul, div_mul_cancel₀ _ hgap.ne']
    linarith
  have hlt2 : 2 * ε < ‖(LinearMap.range W.toLinearMap).starProjection (g s) - W s‖ := by
    have hWs_norm : ‖W s‖ = |s| := by rw [W.norm_map, Real.norm_eq_abs]
    have htri := norm_sub_norm_le (W s) ((LinearMap.range W.toLinearMap).starProjection (g s))
    rw [norm_sub_rev, hWs_norm] at htri
    linarith
  exact ⟨s, hs_neg, hlt1, hlt2⟩

/-- When $W : \mathbb{R} \to \mathbb{R}^2$ satisfies $W(1) = (-1, 0)$ and $g(s) = (s, 0)$, the
tangential deviation $\|P g(s) - W s\|$ equals $2 |s|$. -/
theorem norm_starProjection_sub_eq_two_mul_abs_of_neg_fstEuclideanTwo
    {W : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} (hW : W 1 = !₂[-1, 0])
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hg : g s = !₂[s, 0]) :
    ‖(LinearMap.range W.toLinearMap).starProjection (g s) - W s‖ = 2 * |s| := by
  have hWs : W s = !₂[-s, 0] := by
    rw [(linearIsometry_real_apply_eq_smul_one W).2 s, hW, vecTwo_smul, mul_neg, mul_one, mul_zero]
  rw [hg, starProjection_range_linearIsometry_real, hW, inner_vecTwo, vecTwo_smul, hWs, vecTwo_sub]
  have hcoord :
      (!₂[(s * -1 + 0 * 0) * -1 - -s, (s * -1 + 0 * 0) * 0 - 0] : EuclideanSpace ℝ (Fin 2)) =
        !₂[2 * s, 0] :=
    vecTwo_ext (by change (s * -1 + 0 * 0) * -1 - -s = 2 * s; ring)
      (by change (s * -1 + 0 * 0) * 0 - 0 = (0 : ℝ); ring)
  rw [hcoord, norm_vecTwo_zero_right, abs_mul, abs_of_pos zero_lt_two]

/-- When $W(1) = (-1, 0)$ and $g(s) = (s, 0)$, every negative $s \in \mathbb{R}$ with $|s| >
\varepsilon$ satisfies $\|P g(s) - W s\| = 2|s| > 2\varepsilon$. -/
theorem two_mul_lt_norm_starProjection_sub_of_neg_fstEuclideanTwo {ε s : ℝ}
    {W : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} (hW : W 1 = !₂[-1, 0])
    {g : ℝ → EuclideanSpace ℝ (Fin 2)} (hg : ∀ r < 0, g r = !₂[r, 0])
    (hs : s < 0) (habs : ε < |s|) :
    2 * ε < ‖(LinearMap.range W.toLinearMap).starProjection (g s) - W s‖ := by
  rw [norm_starProjection_sub_eq_two_mul_abs_of_neg_fstEuclideanTwo hW (hg s hs)]
  linarith

/-- Shared negative-ray uniqueness principle: if $\varepsilon \ge 0$, $g(s) = (s, 0)$ for all
$s < 0$, and $W : \mathbb{R} \to \mathbb{R}^2$ satisfies $\|P g(s) - W s\| \le 2\varepsilon$ for
all $s < 0$, then $W$ equals `fstEuclideanTwo`. -/
theorem eq_fstEuclideanTwo_of_neg_ray_starProjection_le {ε : ℝ} (hε : 0 ≤ ε)
    {W : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ s < 0, g s = !₂[s, 0])
    (hbound : ∀ s < 0, ‖(LinearMap.range W.toLinearMap).starProjection (g s) - W s‖ ≤ 2 * ε) :
    W = fstEuclideanTwo := by
  apply linearIsometry_real_ext
  rw [fstEuclideanTwo_def]
  by_contra hpos
  by_cases hneg : W 1 = !₂[-1, 0]
  · set s : ℝ := -(ε + 1)
    have hs : s < 0 := by dsimp only [s]; linarith
    have habs : ε < |s| := by
      dsimp only [s]
      rw [abs_neg, abs_of_pos (by positivity)]
      linarith
    have hgt := two_mul_lt_norm_starProjection_sub_of_neg_fstEuclideanTwo hneg hg hs habs
    linarith [hbound s hs]
  · obtain ⟨s, hs, _, hgt⟩ := exists_neg_norm_starProjection_lt_and_gt_two_mul hε hpos hneg hg
    linarith [hbound s hs]

/-! ### Example 1: Parabolic Planar $\varepsilon$-Isometry and Lower Bound $2\varepsilon \le A$ -/

/-- Planar parabolic $\varepsilon$-rough isometric embedding $f_\varepsilon : \mathbb{R} \to
\mathbb{R}^2$ sending $t \le 0$ to $(t, 0)$ and $t \ge 0$ to $(t, \sqrt{2\varepsilon t})$. -/
noncomputable def parabolicApproxIsometry (ε t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t, if t ≤ 0 then 0 else √(2 * ε * t)]

/-- Definitional unfolding of `parabolicApproxIsometry`. -/
theorem parabolicApproxIsometry_def (ε t : ℝ) :
    parabolicApproxIsometry ε t = !₂[t, if t ≤ 0 then 0 else √(2 * ε * t)] := by
  rfl

/-- On $(-\infty, 0]$, `parabolicApproxIsometry ε t` evaluates to $(t, 0)$. -/
theorem parabolicApproxIsometry_of_nonpos {ε t : ℝ} (ht : t ≤ 0) :
    parabolicApproxIsometry ε t = !₂[t, 0] := by
  rw [parabolicApproxIsometry_def, ite_eq_left ht]

/-- On $[0, \infty)$, `parabolicApproxIsometry ε t` evaluates to $(t, \sqrt{2\varepsilon t})$. -/
theorem parabolicApproxIsometry_of_nonneg {ε t : ℝ} (ht : 0 ≤ t) :
    parabolicApproxIsometry ε t = !₂[t, √(2 * ε * t)] := by
  rw [parabolicApproxIsometry_def]
  split_ifs with hle
  · obtain rfl : t = 0 := le_antisymm hle ht
    rw [mul_zero, Real.sqrt_zero]
  · rfl

@[simp, grind =]
theorem parabolicApproxIsometry_zero (ε : ℝ) :
    parabolicApproxIsometry ε 0 = 0 := by
  rw [parabolicApproxIsometry_of_nonpos le_rfl, vecTwo_zero_zero]

/-- For every $\varepsilon \ge 0$, `parabolicApproxIsometry ε` is an $\varepsilon$-rough isometric
embedding of $\mathbb{R}$ into $\mathbb{R}^2$. -/
theorem isRoughIsometricEmbedding_parabolicApproxIsometry {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.IsRoughIsometricEmbedding ε (parabolicApproxIsometry ε) := by
  rw [Metric.isRoughIsometricEmbedding_iff_norm]
  have hord : ∀ {s t : ℝ}, s ≤ t →
      |‖parabolicApproxIsometry ε s - parabolicApproxIsometry ε t‖ - ‖s - t‖| ≤ ε := by
    intro s t hst
    set y : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else √(2 * ε * r)
    have hdiff_sq :
        ‖parabolicApproxIsometry ε s - parabolicApproxIsometry ε t‖ ^ 2 =
          (t - s) ^ 2 + (y t - y s) ^ 2 := by
      rw [parabolicApproxIsometry_def, parabolicApproxIsometry_def, vecTwo_sub, norm_sq_vecTwo]
      ring
    have hy_sq_le : (y t - y s) ^ 2 ≤ 2 * ε * (t - s) := by
      by_cases ht : t ≤ 0
      · have hs : s ≤ 0 := hst.trans ht
        have hyt : y t = 0 := ite_eq_left ht
        have hys : y s = 0 := ite_eq_left hs
        rw [hyt, hys, sub_self, zero_pow two_ne_zero]
        exact mul_nonneg (mul_nonneg zero_le_two hε) (sub_nonneg.mpr hst)
      · push Not at ht
        have hyt : y t = √(2 * ε * t) := ite_eq_right ht.not_ge
        by_cases hs : s ≤ 0
        · have hys : y s = 0 := ite_eq_left hs
          rw [hyt, hys, sub_zero, Real.sq_sqrt (by positivity)]
          nlinarith
        · push Not at hs
          have hys : y s = √(2 * ε * s) := ite_eq_right hs.not_ge
          have hys_nonneg : 0 ≤ y s := hys ▸ Real.sqrt_nonneg _
          have hys_le_yt : y s ≤ y t := by
            rw [hys, hyt]
            exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hst (by positivity))
          have hyt_sq : y t ^ 2 = 2 * ε * t := by rw [hyt, Real.sq_sqrt (by positivity)]
          have hys_sq : y s ^ 2 = 2 * ε * s := by rw [hys, Real.sq_sqrt (by positivity)]
          nlinarith
    have hts_nonneg : 0 ≤ t - s := sub_nonneg.mpr hst
    have hnorm_st : ‖s - t‖ = t - s := by
      rw [norm_sub_rev, Real.norm_of_nonneg hts_nonneg]
    have hlo_sq : (t - s) ^ 2 ≤
        ‖parabolicApproxIsometry ε s - parabolicApproxIsometry ε t‖ ^ 2 := by
      rw [hdiff_sq]
      linarith [sq_nonneg (y t - y s)]
    have hhi_sq :
        ‖parabolicApproxIsometry ε s - parabolicApproxIsometry ε t‖ ^ 2 ≤ (t - s + ε) ^ 2 := by
      rw [hdiff_sq]
      nlinarith [sq_nonneg ε]
    have hlo : t - s ≤ ‖parabolicApproxIsometry ε s - parabolicApproxIsometry ε t‖ := by
      nlinarith [norm_nonneg (parabolicApproxIsometry ε s - parabolicApproxIsometry ε t)]
    have hhi : ‖parabolicApproxIsometry ε s - parabolicApproxIsometry ε t‖ ≤ t - s + ε := by
      nlinarith [norm_nonneg (parabolicApproxIsometry ε s - parabolicApproxIsometry ε t)]
    rw [hnorm_st, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hε, fun s t ↦ ?_⟩
  rcases le_total s t with hst | hts
  · exact hord hst
  · rw [norm_sub_rev (parabolicApproxIsometry ε s), norm_sub_rev s t]
    exact hord hts

/-- For $\varepsilon \ge 0$, a linear isometry $W : \mathbb{R} \to \mathbb{R}^2$ approximates
`parabolicApproxIsometry ε` within $2\varepsilon$ along its range projection if and only if
$W =$ `fstEuclideanTwo`. -/
theorem eq_fstEuclideanTwo_of_parabolicApproxIsometry_bound {ε : ℝ} (hε : 0 ≤ ε)
    {W : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} :
    (∀ t : ℝ,
        ‖(LinearMap.range W.toLinearMap).starProjection (parabolicApproxIsometry ε t) - W t‖ ≤
          2 * ε) ↔
      W = fstEuclideanTwo := by
  refine ⟨fun h ↦ eq_fstEuclideanTwo_of_neg_ray_starProjection_le hε
    (fun _ hs ↦ parabolicApproxIsometry_of_nonpos hs.le) (fun s _ ↦ h s), ?_⟩
  rintro rfl t
  rw [starProjection_range_fstEuclideanTwo, fstEuclideanTwo_def]
  have h0 : parabolicApproxIsometry ε t 0 = t := rfl
  rw [h0, sub_self, norm_zero]
  positivity

/-- For every $\varepsilon \ge 0$, the Hyers–Ulam dyadic limit linear isometry of
`parabolicApproxIsometry ε` equals `fstEuclideanTwo`. -/
theorem hyersUlamLimitLinearIsometry_parabolicApproxIsometry {ε : ℝ} (hε : 0 ≤ ε) :
    hyersUlamLimitLinearIsometry (isRoughIsometricEmbedding_parabolicApproxIsometry hε)
        (parabolicApproxIsometry_zero ε) =
      fstEuclideanTwo :=
  (eq_fstEuclideanTwo_of_parabolicApproxIsometry_bound hε).mp
    (norm_starProjection_sub_hyersUlamLimitLinearIsometry_le
      (isRoughIsometricEmbedding_parabolicApproxIsometry hε) (parabolicApproxIsometry_zero ε))

/-- For $\varepsilon \ge 0$ and $t \ge 0$, the component of `parabolicApproxIsometry ε t`
orthogonal to $\mathrm{Im}\,\mathrm{fstEuclideanTwo}$ has Euclidean norm
$\sqrt{2\varepsilon t}$. -/
theorem norm_one_sub_starProjection_parabolicApproxIsometry {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (LinearMap.range fstEuclideanTwo.toLinearMap).starProjection)
          (parabolicApproxIsometry ε t)‖ = √(2 * ε * t) := by
  rw [one_sub_starProjection_range_fstEuclideanTwo, parabolicApproxIsometry_of_nonneg ht]
  have h1 : (!₂[t, √(2 * ε * t)] : EuclideanSpace ℝ (Fin 2)) 1 = √(2 * ε * t) := rfl
  rw [h1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vecTwo, zero_pow two_ne_zero, zero_add,
    Real.sq_sqrt (by positivity)]

/-- Optimality lower bound $2\varepsilon \le A$: for $\varepsilon > 0$, if some linear isometry
$U : \mathbb{R} \to \mathbb{R}^2$ satisfies $\|P f_\varepsilon(t) - U t\| \le 2\varepsilon$ and
$\|(I - P) f_\varepsilon(t)\| \le \sqrt{A \|t\| + B}$ for all $t \in \mathbb{R}$ where
$f_\varepsilon =$ `parabolicApproxIsometry ε`, then $2\varepsilon \le A$. -/
theorem two_mul_le_of_parabolicApproxIsometry_bound {ε A B : ℝ} (hε : 0 < ε)
    (h : ∃ U : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      ‖(LinearMap.range U.toLinearMap).starProjection (parabolicApproxIsometry ε t) - U t‖ ≤
        2 * ε ∧
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          (LinearMap.range U.toLinearMap).starProjection) (parabolicApproxIsometry ε t)‖ ≤
        √(A * ‖t‖ + B)) :
    2 * ε ≤ A := by
  obtain ⟨U, hU⟩ := h
  obtain rfl : U = fstEuclideanTwo :=
    (eq_fstEuclideanTwo_of_parabolicApproxIsometry_bound hε.le).mp fun t ↦ (hU t).1
  have hlin : ∀ t > 0, 2 * ε * t ≤ A * t + B := by
    intro t ht
    have hle := (hU t).2
    rw [norm_one_sub_starProjection_parabolicApproxIsometry hε.le ht.le,
      Real.norm_of_nonneg ht.le] at hle
    have hpos_lhs : 0 < √(2 * ε * t) := Real.sqrt_pos.mpr (by positivity)
    have hpos_rhs : 0 < √(A * t + B) := hpos_lhs.trans_le hle
    have hnonneg_rhs : 0 ≤ A * t + B := by
      by_contra hneg
      push Not at hneg
      linarith [Real.sqrt_eq_zero_of_nonpos hneg.le]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt hnonneg_rhs] at hsq
  by_contra hlt
  push Not at hlt
  have hgap : 0 < 2 * ε - A := sub_pos.mpr hlt
  set t : ℝ := max 1 ((|B| + 1) / (2 * ε - A))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_ge : (|B| + 1) / (2 * ε - A) ≤ t := le_max_right _ _
  have hmul : |B| + 1 ≤ (2 * ε - A) * t := by
    have h1 := mul_le_mul_of_nonneg_left ht_ge hgap.le
    rwa [mul_div_cancel₀ _ hgap.ne'] at h1
  linarith [hlin t ht_pos, le_abs_self B]

/-! ### Example 2: Point-Spike Planar $\varepsilon$-Isometries and $B = \varepsilon^2$ -/

/-- Planar point-spike $\varepsilon$-rough isometric embedding $f_{\varepsilon, \delta} :
\mathbb{R} \to \mathbb{R}^2$ sending $\delta$ to $(\delta, \varepsilon)$ and every $t \neq \delta$
to $(t, 0)$. -/
noncomputable def spikeApproxIsometry (ε δ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t = δ then !₂[δ, ε] else !₂[t, 0]

/-- Definitional unfolding of `spikeApproxIsometry`. -/
theorem spikeApproxIsometry_def (ε δ t : ℝ) :
    spikeApproxIsometry ε δ t = if t = δ then !₂[δ, ε] else !₂[t, 0] := by
  rfl

@[simp, grind =]
theorem spikeApproxIsometry_self (ε δ : ℝ) :
    spikeApproxIsometry ε δ δ = !₂[δ, ε] := by
  rw [spikeApproxIsometry_def, ite_eq_left rfl]

/-- Away from $\delta$, `spikeApproxIsometry ε δ t` evaluates to $(t, 0)$. -/
theorem spikeApproxIsometry_of_ne {ε δ t : ℝ} (ht : t ≠ δ) :
    spikeApproxIsometry ε δ t = !₂[t, 0] := by
  rw [spikeApproxIsometry_def, ite_eq_right ht]

/-- For every $\delta > 0$, `spikeApproxIsometry ε δ` preserves the origin. -/
theorem spikeApproxIsometry_zero_of_pos (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    spikeApproxIsometry ε δ 0 = 0 := by
  rw [spikeApproxIsometry_of_ne hδ.ne, vecTwo_zero_zero]

/-- For every $\varepsilon \ge 0$ and $\delta \in \mathbb{R}$, `spikeApproxIsometry ε δ` is an
$\varepsilon$-rough isometric embedding of $\mathbb{R}$ into $\mathbb{R}^2$. -/
theorem isRoughIsometricEmbedding_spikeApproxIsometry {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) :
    Metric.IsRoughIsometricEmbedding ε (spikeApproxIsometry ε δ) := by
  rw [Metric.isRoughIsometricEmbedding_iff_norm]
  have hspike : ∀ t : ℝ, t ≠ δ →
      |‖spikeApproxIsometry ε δ δ - spikeApproxIsometry ε δ t‖ - ‖δ - t‖| ≤ ε := by
    intro t ht
    rw [spikeApproxIsometry_self, spikeApproxIsometry_of_ne ht, vecTwo_sub, sub_zero]
    set a : ℝ := ‖δ - t‖
    set b : ℝ := ‖(!₂[δ - t, ε] : EuclideanSpace ℝ (Fin 2))‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hbsq : b ^ 2 = a ^ 2 + ε ^ 2 := by
      dsimp only [a, b]
      rw [norm_sq_vecTwo, Real.norm_eq_abs, sq_abs]
    have hab : a ≤ b := by nlinarith [sq_nonneg ε]
    have hba : b ≤ a + ε := by nlinarith [mul_nonneg ha hε]
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hε, fun s t ↦ ?_⟩
  by_cases hs : s = δ <;> by_cases ht : t = δ
  · rw [hs, ht, sub_self, sub_self, norm_zero, norm_zero, sub_self, abs_zero]
    exact hε
  · rw [hs]
    exact hspike t ht
  · rw [ht, norm_sub_rev (spikeApproxIsometry ε δ s), norm_sub_rev s δ]
    exact hspike s hs
  · rw [spikeApproxIsometry_of_ne hs, spikeApproxIsometry_of_ne ht, vecTwo_sub, sub_zero,
      norm_vecTwo_zero_right, Real.norm_eq_abs, sub_self, abs_zero]
    exact hε

/-- For $\varepsilon \ge 0$ and $\delta > 0$, a linear isometry $W : \mathbb{R} \to \mathbb{R}^2$
approximates `spikeApproxIsometry ε δ` within $2\varepsilon$ along its range projection if and only
if $W =$ `fstEuclideanTwo`. -/
theorem eq_fstEuclideanTwo_of_spikeApproxIsometry_bound {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    {W : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} :
    (∀ t : ℝ,
        ‖(LinearMap.range W.toLinearMap).starProjection (spikeApproxIsometry ε δ t) - W t‖ ≤
          2 * ε) ↔
      W = fstEuclideanTwo := by
  refine ⟨fun h ↦ eq_fstEuclideanTwo_of_neg_ray_starProjection_le hε
    (fun _ hs ↦ spikeApproxIsometry_of_ne (hs.trans hδ).ne) (fun s _ ↦ h s), ?_⟩
  rintro rfl t
  rw [starProjection_range_fstEuclideanTwo, fstEuclideanTwo_def]
  have h0 : spikeApproxIsometry ε δ t 0 = t := by
    rw [spikeApproxIsometry_def]
    split_ifs with htd
    · exact htd.symm
    · rfl
  rw [h0, sub_self, norm_zero]
  positivity

/-- For $\varepsilon \ge 0$ and $\delta > 0$, the Hyers–Ulam dyadic limit linear isometry of
`spikeApproxIsometry ε δ` equals `fstEuclideanTwo`. -/
theorem hyersUlamLimitLinearIsometry_spikeApproxIsometry {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    hyersUlamLimitLinearIsometry (isRoughIsometricEmbedding_spikeApproxIsometry hε δ)
        (spikeApproxIsometry_zero_of_pos ε hδ) =
      fstEuclideanTwo :=
  (eq_fstEuclideanTwo_of_spikeApproxIsometry_bound hε hδ).mp
    (norm_starProjection_sub_hyersUlamLimitLinearIsometry_le
      (isRoughIsometricEmbedding_spikeApproxIsometry hε δ)
      (spikeApproxIsometry_zero_of_pos ε hδ))

/-- For $\varepsilon \ge 0$ and $\delta \in \mathbb{R}$, the component of
`spikeApproxIsometry ε δ δ` orthogonal to $\mathrm{Im}\,\mathrm{fstEuclideanTwo}$ has Euclidean
norm $\varepsilon$. -/
theorem norm_one_sub_starProjection_spikeApproxIsometry_self {ε : ℝ} (hε : 0 ≤ ε) (δ : ℝ) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (LinearMap.range fstEuclideanTwo.toLinearMap).starProjection)
          (spikeApproxIsometry ε δ δ)‖ = ε := by
  rw [one_sub_starProjection_range_fstEuclideanTwo, spikeApproxIsometry_self]
  have h1 : (!₂[δ, ε] : EuclideanSpace ℝ (Fin 2)) 1 = ε := rfl
  rw [h1, norm_vecTwo_zero_left, abs_of_nonneg hε]

/-- Optimality lower bound $\varepsilon^2 \le B$: for $\varepsilon > 0$, if for every $\delta > 0$
some linear isometry $U : \mathbb{R} \to \mathbb{R}^2$ satisfies
$\|P f_{\varepsilon, \delta}(t) - U t\| \le 2\varepsilon$ and
$\|(I - P) f_{\varepsilon, \delta}(t)\| \le \sqrt{A \|t\| + B}$ for all $t \in \mathbb{R}$ where
$f_{\varepsilon, \delta} =$ `spikeApproxIsometry ε δ`, then $\varepsilon^2 \le B$. -/
theorem sq_le_of_forall_pos_spikeApproxIsometry_bound {ε A B : ℝ} (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ U : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      ‖(LinearMap.range U.toLinearMap).starProjection (spikeApproxIsometry ε δ t) - U t‖ ≤
        2 * ε ∧
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          (LinearMap.range U.toLinearMap).starProjection) (spikeApproxIsometry ε δ t)‖ ≤
        √(A * ‖t‖ + B)) :
    ε ^ 2 ≤ B := by
  have hlin : ∀ δ > 0, ε ^ 2 ≤ A * δ + B := by
    intro δ hδ
    obtain ⟨U, hU⟩ := h δ hδ
    obtain rfl : U = fstEuclideanTwo :=
      (eq_fstEuclideanTwo_of_spikeApproxIsometry_bound hε.le hδ).mp fun t ↦ (hU t).1
    have hle := (hU δ).2
    rw [norm_one_sub_starProjection_spikeApproxIsometry_self hε.le δ,
      Real.norm_of_nonneg hδ.le] at hle
    have hpos_rhs : 0 < √(A * δ + B) := hε.trans_le hle
    have hnonneg_rhs : 0 ≤ A * δ + B := by
      by_contra hneg
      push Not at hneg
      linarith [Real.sqrt_eq_zero_of_nonpos hneg.le]
    have hsq := pow_le_pow_left₀ hε.le hle 2
    rwa [Real.sq_sqrt hnonneg_rhs] at hsq
  by_contra hlt
  push Not at hlt
  have hgap : 0 < ε ^ 2 - B := sub_pos.mpr hlt
  have hden : 0 < 2 * (|A| + 1) := by positivity
  set δ : ℝ := (ε ^ 2 - B) / (2 * (|A| + 1))
  have hδ : 0 < δ := div_pos hgap hden
  have hAδ : A * δ ≤ (ε ^ 2 - B) / 2 := by
    have hle1 : A * δ ≤ (|A| + 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hδ.le
    have heq : (|A| + 1) * δ = (ε ^ 2 - B) / 2 := by
      dsimp only [δ]
      have hne : |A| + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  linarith [hlin δ hδ]

/-- Exact optimality $B = \varepsilon^2$: for $\varepsilon > 0$ and $B \le \varepsilon^2$, if the
orthogonal-projection approximation bounds with constants $A, B$ hold across the point-spike family
`spikeApproxIsometry ε δ` for all $\delta > 0$, then $B = \varepsilon^2$. -/
theorem eq_sq_of_forall_pos_spikeApproxIsometry_bound {ε A B : ℝ} (hε : 0 < ε) (hB : B ≤ ε ^ 2)
    (h : ∀ δ > 0, ∃ U : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
      ‖(LinearMap.range U.toLinearMap).starProjection (spikeApproxIsometry ε δ t) - U t‖ ≤
        2 * ε ∧
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          (LinearMap.range U.toLinearMap).starProjection) (spikeApproxIsometry ε δ t)‖ ≤
        √(A * ‖t‖ + B)) :
    B = ε ^ 2 :=
  le_antisymm hB (sq_le_of_forall_pos_spikeApproxIsometry_bound hε h)

/-- Universal planar normal-component bound predicate for constants $A, B \in \mathbb{R}$ at scale
$\varepsilon \in \mathbb{R}$: every origin-preserving $\varepsilon$-rough isometric embedding
$f : \mathbb{R} \to \mathbb{R}^2$ admits a linear isometry $U : \mathbb{R} \to_{\mathrm{li}}
\mathbb{R}^2$ with range projection $P$ satisfying $\|P f(t) - U t\| \le 2\varepsilon$ and
$\|(I - P) f(t)\| \le \sqrt{A \|t\| + B}$ for all $t \in \mathbb{R}$. -/
def IsPlanarNormalBound (ε A B : ℝ) : Prop :=
  ∀ f : ℝ → EuclideanSpace ℝ (Fin 2),
    Metric.IsRoughIsometricEmbedding ε f → f 0 = 0 →
      ∃ U : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
        ‖(LinearMap.range U.toLinearMap).starProjection (f t) - U t‖ ≤ 2 * ε ∧
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
            (LinearMap.range U.toLinearMap).starProjection) (f t)‖ ≤ √(A * ‖t‖ + B)

/-- Definitional unfolding of `IsPlanarNormalBound`. -/
theorem isPlanarNormalBound_def (ε A B : ℝ) :
    IsPlanarNormalBound ε A B =
      ∀ f : ℝ → EuclideanSpace ℝ (Fin 2),
        Metric.IsRoughIsometricEmbedding ε f → f 0 = 0 →
          ∃ U : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
            ‖(LinearMap.range U.toLinearMap).starProjection (f t) - U t‖ ≤ 2 * ε ∧
            ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
                (LinearMap.range U.toLinearMap).starProjection) (f t)‖ ≤ √(A * ‖t‖ + B) := by
  rfl

@[simp, grind =]
theorem isPlanarNormalBound_iff (ε A B : ℝ) :
    IsPlanarNormalBound ε A B ↔
      ∀ f : ℝ → EuclideanSpace ℝ (Fin 2),
        Metric.IsRoughIsometricEmbedding ε f → f 0 = 0 →
          ∃ U : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ t : ℝ,
            ‖(LinearMap.range U.toLinearMap).starProjection (f t) - U t‖ ≤ 2 * ε ∧
            ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
                (LinearMap.range U.toLinearMap).starProjection) (f t)‖ ≤ √(A * ‖t‖ + B) :=
  Iff.rfl

/-- By Šemrl's orthogonal-projection stability theorem, $(A, B) = (6\varepsilon, \varepsilon^2)$
satisfies `IsPlanarNormalBound ε (6 * ε) (ε ^ 2)` for every $\varepsilon \in \mathbb{R}$. -/
theorem isPlanarNormalBound_six_mul_sq (ε : ℝ) :
    IsPlanarNormalBound ε (6 * ε) (ε ^ 2) :=
  fun _ hf hf0 ↦ exists_linearIsometry_orthogonalProjection_approx hf hf0

/-- Joint optimality theorem for planar $\varepsilon$-rough isometric embeddings: for every
$\varepsilon > 0$, $A \le 6\varepsilon$, and $B \le \varepsilon^2$, if `IsPlanarNormalBound ε A B`
holds then $A \in [2\varepsilon, 6\varepsilon]$ and $B = \varepsilon^2$. -/
theorem mem_Icc_and_eq_sq_of_isPlanarNormalBound {ε A B : ℝ} (hε : 0 < ε)
    (hA : A ≤ 6 * ε) (hB : B ≤ ε ^ 2) (h : IsPlanarNormalBound ε A B) :
    A ∈ Set.Icc (2 * ε) (6 * ε) ∧ B = ε ^ 2 :=
  ⟨⟨two_mul_le_of_parabolicApproxIsometry_bound hε
      (h (parabolicApproxIsometry ε) (isRoughIsometricEmbedding_parabolicApproxIsometry hε.le)
        (parabolicApproxIsometry_zero ε)),
    hA⟩,
    eq_sq_of_forall_pos_spikeApproxIsometry_bound hε hB fun δ hδ ↦
      h (spikeApproxIsometry ε δ) (isRoughIsometricEmbedding_spikeApproxIsometry hε.le δ)
        (spikeApproxIsometry_zero_of_pos ε hδ)⟩

end Papers.arxiv_2501_17672
