module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Šemrl, "Approximate isometries of
   Hilbert spaces", arXiv:2501.17672, https://arxiv.org/abs/2501.17672, DOI:
   https://doi.org/10.1090/proc/17383. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HyersUlam
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Stability of Non-Surjective Approximate Isometries of Real Hilbert Spaces

Formalization of Sections 1 and 3 of Peter Šemrl, *Approximate isometries of Hilbert spaces*
(`arXiv:2501.17672`), under standard Lean axioms. All declarations reside inside
`namespace Papers.arxiv_2501_17672`.

For arbitrary complete real Hilbert spaces $H$ and $K$ and any $\varepsilon$-rough isometric
embedding $f : H \to K$ satisfying $f(0) = 0$, this module formalizes:
1. The introductory surjective stability theorems of Hyers–Ulam ($10\varepsilon$) and
   Omladič–Šemrl ($2\varepsilon$), the cited Šemrl–Väisälä left-approximation theorem (with
   nontriviality sharpness at $H = \{0\}$), and the metric-midpoint linearity proof for
   non-surjective Hilbert-space isometries.
2. Every step of Section 3's proof of the main theorem: the dyadic limit isometry $U$, the
   asymptotic left-inverse identity $(T U) z = z$, orthogonal-complement vanishing $T y = 0$ via
   $1 < \frac{(t + 1)a}{\sqrt{t^2 a^2 + 1}}$ for $t > \frac{1 - a^2}{2a^2}$, the action formula
   $T(x + y) = U^{-1} x$, the tangential bound $\|P f(z) - U z\| \le 2\varepsilon$, the
   integer-scaling ball-intersection bounds on $B_1 \cap B_2$, and the dyadic limit passage to
   $\|f(x) - U x\| \le \sqrt{6\varepsilon \|x\| + \varepsilon^2}$.
3. Šemrl's main orthogonal-projection stability theorem, its origin-shift
   corollary for $x \mapsto f(x) - f(0)$, and the deduction of uniform $2\varepsilon$ left-inverse
   approximation via $T = U^{-1} P$ with $f = P f + (I - P) f$.

## Main declarations

* `Papers.arxiv_2501_17672.exists_linearIsometryEquiv_hyersUlamLimit_self_le_ten_mul`,
  `Papers.arxiv_2501_17672.exists_linearIsometryEquiv_hyersUlamLimit_self_le_two_mul`
* `Papers.arxiv_2501_17672.exists_opNorm_eq_one_sub_le_two_mul`,
  `Papers.arxiv_2501_17672.exists_opNorm_le_one_sub_le_two_mul`,
  `Papers.arxiv_2501_17672.not_exists_opNorm_eq_one_left_approx_finZero`
* `Papers.arxiv_2501_17672.eq_half_add_iff_metric_midpoint`,
  `Papers.arxiv_2501_17672.isometry_map_half_add_eq`,
  `Papers.arxiv_2501_17672.linearIsometryOfIsometryMapZero`,
  `Papers.arxiv_2501_17672.isLinearMap_of_isometry_map_zero`
* `Papers.arxiv_2501_17672.tendsto_and_isometry_hyersUlamLimit`,
  `Papers.arxiv_2501_17672.apply_hyersUlamLimit_eq_self_of_norm_sub_le`,
  `Papers.arxiv_2501_17672.apply_eq_zero_of_mem_orthogonal_range`,
  `Papers.arxiv_2501_17672.apply_add_orthogonal_eq_equivRange_symm`,
  `Papers.arxiv_2501_17672.norm_starProjection_sub_le_of_norm_sub_le`,
  `Papers.arxiv_2501_17672.approx_isometry_scaling_bounds`,
  `Papers.arxiv_2501_17672.norm_sub_hyersUlamLimit_le`
* `Papers.arxiv_2501_17672.exists_linearIsometry_orthogonalProjection_approx`,
  `Papers.arxiv_2501_17672.exists_linearIsometry_orthogonalProjection_approx_sub_apply_zero`,
  `Papers.arxiv_2501_17672.orthogonalLeftInverse`,
  `Papers.arxiv_2501_17672.norm_orthogonalLeftInverse_sub_le_of_starProjection_le`

## Source correspondence

Cites `main.tex` (`arXiv:2501.17672`, Sections 1 and 3):
* Origin-normalization equivalence (lines 81–82):
  `Metric.isRoughIsometricEmbedding_sub_apply_zero_iff` and
  `Papers.arxiv_2501_17672.exists_linearIsometry_orthogonalProjection_approx_sub_apply_zero`.
* `\label{maje}` and `\label{ten}` (lines 85–95), plus Omladič–Šemrl $2\varepsilon$ bound
  (line 99):
  `Papers.arxiv_2501_17672.exists_linearIsometryEquiv_hyersUlamLimit_self_le_ten_mul`,
  `Papers.arxiv_2501_17672.exists_linearIsometryEquiv_hyersUlamLimit_self_le_two_mul`.
* `\label{zjus}` and `\label{prd}` (lines 108–115):
  `Papers.arxiv_2501_17672.exists_opNorm_eq_one_sub_le_two_mul`,
  `Papers.arxiv_2501_17672.exists_opNorm_le_one_sub_le_two_mul`,
  `Papers.arxiv_2501_17672.not_exists_opNorm_eq_one_left_approx_finZero`.
* Metric midpoint uniqueness and non-surjective Hilbert Mazur–Ulam linearity (lines 121–128):
  `Papers.arxiv_2501_17672.eq_half_add_iff_metric_midpoint`,
  `Papers.arxiv_2501_17672.isometry_map_half_add_eq`,
  `Papers.arxiv_2501_17672.linearIsometryOfIsometryMapZero`,
  `Papers.arxiv_2501_17672.coe_linearIsometryOfIsometryMapZero`,
  `Papers.arxiv_2501_17672.isLinearMap_of_isometry_map_zero`.
* `\label{tooe}`, and `\label{zzzt}` (lines 136–147):
  `Papers.arxiv_2501_17672.exists_linearIsometry_orthogonalProjection_approx`.
* Deduction of `\label{zjus}` from `\label{uzq}` via $T = U^{-1} P$ and $f = P f + (I - P) f$
  (lines 150–154): `Papers.arxiv_2501_17672.orthogonalLeftInverse`,
  `Papers.arxiv_2501_17672.norm_orthogonalLeftInverse_eq_one`,
  `Papers.arxiv_2501_17672.norm_orthogonalLeftInverse_sub_le_of_starProjection_le`.
* Section 3 dyadic limit and left-inverse identity (lines 210–229):
  `Papers.arxiv_2501_17672.tendsto_and_isometry_hyersUlamLimit`,
  `Papers.arxiv_2501_17672.apply_hyersUlamLimit_eq_self_of_norm_sub_le`.
* `\label{psmkon}` and `\label{mvcc}` (lines 231–280):
  `Papers.arxiv_2501_17672.apply_eq_zero_of_mem_orthogonal_range`,
  `Papers.arxiv_2501_17672.apply_add_orthogonal_eq_equivRange_symm`,
  `Papers.arxiv_2501_17672.norm_starProjection_sub_le_of_norm_sub_le`,
  `Papers.arxiv_2501_17672.norm_starProjection_sub_hyersUlamLimitLinearIsometry_le`.
* `\label{mile}`, and `\label{mil3}` (lines 281–334):
  `Papers.arxiv_2501_17672.approx_isometry_scaling_bounds`,
  `Papers.arxiv_2501_17672.norm_sub_hyersUlamLimit_le`,
  `Papers.arxiv_2501_17672.norm_one_sub_starProjection_hyersUlamLimitLinearIsometry_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_17672

open Filter Function InnerProductSpace Set Topology
open scoped InnerProductSpace LinearIsometry

/-! ### Classical Hyers–Ulam and Omladič–Šemrl Surjective Self-Map Stability -/

section SurjectiveSelfMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Classical Hyers–Ulam stability theorem for surjective self-maps of a real Hilbert space: if
$f : H \to H$ is a surjective $\varepsilon$-rough isometric embedding fixing $0$, then the dyadic
rescaling sequence $2^{-n} f(2^n x)$ converges pointwise to a linear isometric equivalence
$U : H \simeq_{\mathrm{li}} H$ satisfying $\|f(x) - U x\| \le 10\varepsilon$ for all $x \in H$. -/
theorem exists_linearIsometryEquiv_hyersUlamLimit_self_le_ten_mul {ε : ℝ} {f : H → H}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) :
    ∃ U : H ≃ₗᵢ[ℝ] H,
      (∀ x : H, Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)) atTop (𝓝 (U x))) ∧
      ∀ x : H, ‖f x - U x‖ ≤ 10 * ε := by
  refine ⟨hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj, fun x ↦ ?_,
    norm_sub_hyersUlamLimitLinearIsometryEquiv_le_ten_mul hf hf0 hsurj⟩
  rw [hyersUlamLimitLinearIsometryEquiv_apply]
  exact tendsto_hyersUlamLimit hf hf0 x

/-- Optimal Omladič–Šemrl refinement of surjective Hyers–Ulam stability on a real Hilbert space:
for any surjective $\varepsilon$-rough isometric embedding $f : H \to H$ fixing $0$, the dyadic
limit linear isometric equivalence $U : H \simeq_{\mathrm{li}} H$ satisfies the sharp uniform
bound $\|f(x) - U x\| \le 2\varepsilon$ for all $x \in H$. -/
theorem exists_linearIsometryEquiv_hyersUlamLimit_self_le_two_mul {ε : ℝ} {f : H → H}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (hsurj : Surjective f) :
    ∃ U : H ≃ₗᵢ[ℝ] H,
      (∀ x : H, Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)) atTop (𝓝 (U x))) ∧
      ∀ x : H, ‖f x - U x‖ ≤ 2 * ε := by
  refine ⟨hyersUlamLimitLinearIsometryEquiv hf hf0 hsurj, fun x ↦ ?_,
    norm_sub_hyersUlamLimitLinearIsometryEquiv_le hf hf0 hsurj⟩
  rw [hyersUlamLimitLinearIsometryEquiv_apply]
  exact tendsto_hyersUlamLimit hf hf0 x

end SurjectiveSelfMap

/-! ### Cited Šemrl–Väisälä Left-Approximation Theorem -/

section LeftApproxNormOne

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Nontrivial H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Šemrl–Väisälä left-approximation theorem on nontrivial complete real Hilbert spaces: for any
$\varepsilon$-rough isometric embedding $f : H \to K$ fixing $0$, there exists a continuous linear
operator $T : K \to H$ with $\|T\| = 1$ such that $\|T(f(x)) - x\| \le 2\varepsilon$ for every
$x \in H$. -/
theorem exists_opNorm_eq_one_sub_le_two_mul {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    ∃ T : K →L[ℝ] H, ‖T‖ = 1 ∧ ∀ x : H, ‖T (f x) - x‖ ≤ 2 * ε := by
  obtain ⟨T, hT1, hT2⟩ := exists_norm_one_left_approx hf hf0
  exact ⟨T, hT1, hT2.2⟩

end LeftApproxNormOne

section LeftApproxContractive

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Unconditional contractive left-approximation theorem: for any complete real Hilbert spaces
$H, K$ (including $H = \{0\}$) and any $\varepsilon$-rough isometric embedding $f : H \to K$
fixing $0$, there exists a continuous linear contraction $T : K \to H$ ($\|T\| \le 1$) satisfying
$\|T(f(x)) - x\| \le 2\varepsilon$ for every $x \in H$. -/
theorem exists_opNorm_le_one_sub_le_two_mul {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    ∃ T : K →L[ℝ] H, ‖T‖ ≤ 1 ∧ ∀ x : H, ‖T (f x) - x‖ ≤ 2 * ε := by
  obtain ⟨T, hT1, hT2⟩ := exists_contractive_left_approx hf hf0
  exact ⟨T, hT1, hT2.2⟩

end LeftApproxContractive

section LeftApproxSharpness

/-- Sharpness of `[Nontrivial H]` for $\|T\| = 1$: on the zero real Hilbert space
`EuclideanSpace ℝ (Fin 0)` and codomain `ℝ`, for every $\varepsilon > 0$ the zero map is an
origin-preserving $\varepsilon$-rough isometric embedding while no continuous linear operator
$T : \mathbb{R} \to \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,0)$ satisfies
$\|T\| = 1$. -/
theorem not_exists_opNorm_eq_one_left_approx_finZero {ε : ℝ} (hε : 0 < ε) :
    Metric.IsRoughIsometricEmbedding ε (0 : EuclideanSpace ℝ (Fin 0) → ℝ) ∧
      (0 : EuclideanSpace ℝ (Fin 0) → ℝ) 0 = 0 ∧
      ¬∃ T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0),
        ‖T‖ = 1 ∧
        ∀ x : EuclideanSpace ℝ (Fin 0),
          ‖T ((0 : EuclideanSpace ℝ (Fin 0) → ℝ) x) - x‖ ≤ 2 * ε := by
  refine ⟨isRoughIsometricEmbedding_zero_of_subsingleton hε.le, rfl, fun h ↦ ?_⟩
  rcases h with ⟨T, hT⟩
  exact (not_exists_norm_one_left_approx_of_subsingleton
    (H := EuclideanSpace ℝ (Fin 0)) (K := ℝ)).2 ⟨T, hT.1⟩

end LeftApproxSharpness

/-! ### Metric Midpoint Uniqueness and Non-Surjective Hilbert Mazur–Ulam Linearity -/

section MetricMidpoint

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In any normed real inner product space, a vector $m$ is a metric midpoint between $x$ and $y$
($\|x - m\| = \|m - y\|$ and $\|x - y\| = \|x - m\| + \|m - y\|$) if and only if $m$ equals the
algebraic midpoint $\tfrac{1}{2}(x + y)$. -/
theorem eq_half_add_iff_metric_midpoint (x y m : E) :
    (‖x - m‖ = ‖m - y‖ ∧ ‖x - y‖ = ‖x - m‖ + ‖m - y‖) ↔ m = (2 : ℝ)⁻¹ • (x + y) := by
  constructor
  · rintro ⟨h1, h2⟩
    set u : E := x - m
    set v : E := m - y
    have huv_add : u + v = x - y := sub_add_sub_cancel x m y
    have hpara := parallelogram_law_with_norm ℝ u v
    have hdiff_sq : ‖u - v‖ ^ 2 = 0 := by
      have hsum_eq : ‖u + v‖ = 2 * ‖u‖ := by
        rw [huv_add, h2, ← h1]
        ring
      rw [hsum_eq, ← h1] at hpara
      linarith
    have huv_eq : u = v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have h2m : (2 : ℝ) • m = x + y := by
      have hzero : (x - m) - (m - y) = 0 := sub_eq_zero.mpr huv_eq
      calc
        (2 : ℝ) • m = ((1 : ℝ) + 1) • m := by norm_num
        _ = m + m := by rw [add_smul, one_smul]
        _ = (x + y) - ((x - m) - (m - y)) := by abel
        _ = x + y := by rw [hzero, sub_zero]
    rw [← h2m, inv_smul_smul₀ two_ne_zero]
  · rintro rfl
    have hxm : x - (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (x - y) := by
      calc
        x - (2 : ℝ)⁻¹ • (x + y) = (1 : ℝ) • x - ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) := by
          rw [one_smul, smul_add]
        _ = ((1 : ℝ) - (2 : ℝ)⁻¹) • x - (2 : ℝ)⁻¹ • y := by rw [sub_smul]; abel
        _ = (2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • y := by norm_num
        _ = (2 : ℝ)⁻¹ • (x - y) := (smul_sub (2 : ℝ)⁻¹ x y).symm
    have hmy : (2 : ℝ)⁻¹ • (x + y) - y = (2 : ℝ)⁻¹ • (x - y) := by
      calc
        (2 : ℝ)⁻¹ • (x + y) - y = ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) - (1 : ℝ) • y := by
          rw [smul_add, one_smul]
        _ = (2 : ℝ)⁻¹ • x - ((1 : ℝ) - (2 : ℝ)⁻¹) • y := by rw [sub_smul]; abel
        _ = (2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • y := by norm_num
        _ = (2 : ℝ)⁻¹ • (x - y) := (smul_sub (2 : ℝ)⁻¹ x y).symm
    rw [hxm, hmy, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact ⟨rfl, by ring⟩

/-- Every distance-preserving map between normed real inner product spaces preserves algebraic
midpoints $\tfrac{1}{2}(x + y)$, without assuming surjectivity or $f(0) = 0$. -/
theorem isometry_map_half_add_eq {f : E → F} (hf : Isometry f) (x y : E) :
    f ((2 : ℝ)⁻¹ • (x + y)) = (2 : ℝ)⁻¹ • (f x + f y) := by
  set m : E := (2 : ℝ)⁻¹ • (x + y)
  obtain ⟨h1, h2⟩ := (eq_half_add_iff_metric_midpoint x y m).mpr rfl
  have hdist : ∀ a b : E, ‖f a - f b‖ = ‖a - b‖ := fun a b ↦ by
    simpa only [dist_eq_norm] using hf.dist_eq a b
  refine (eq_half_add_iff_metric_midpoint (f x) (f y) (f m)).mp ?_
  rw [hdist x m, hdist m y, hdist x y]
  exact ⟨h1, h2⟩

/-- Non-surjective Mazur–Ulam linearity via metric midpoints: every distance-preserving map
$f : E \to F$ fixing $0$ between normed real inner product spaces is linear and hence bundles as
a real linear isometry $E \to_{\mathrm{li}} F$ with underlying map $f$. -/
noncomputable def linearIsometryOfIsometryMapZero {f : E → F} (hf : Isometry f)
    (hf0 : f 0 = 0) : E →ₗᵢ[ℝ] F :=
  let hhalf : ∀ z : E, f ((2 : ℝ)⁻¹ • z) = (2 : ℝ)⁻¹ • f z := fun z ↦ by
    simpa only [add_zero, hf0] using isometry_map_half_add_eq hf z 0
  let hadd : ∀ x y : E, f (x + y) = f x + f y := fun x y ↦ by
    have h1 := hhalf (x + y)
    rw [isometry_map_half_add_eq hf x y] at h1
    exact smul_right_injective F (inv_ne_zero two_ne_zero) h1.symm
  let fCLM : E →L[ℝ] F := (AddMonoidHom.mk' f hadd).toRealLinearMap hf.continuous
  { fCLM.toLinearMap with norm_map' := hf.norm_map_of_map_zero hf0 }

@[simp, grind =]
theorem coe_linearIsometryOfIsometryMapZero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) :
    ⇑(linearIsometryOfIsometryMapZero hf hf0) = f := by
  rfl

@[grind =]
theorem linearIsometryOfIsometryMapZero_apply {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0)
    (x : E) :
    linearIsometryOfIsometryMapZero hf hf0 x = f x := by
  rfl

/-- Every distance-preserving map $f : E \to F$ fixing $0$ between normed real inner product
spaces is $\mathbb{R}$-linear (`IsLinearMap ℝ f`), deduced directly from midpoint preservation. -/
theorem isLinearMap_of_isometry_map_zero {f : E → F} (hf : Isometry f) (hf0 : f 0 = 0) :
    IsLinearMap ℝ f := by
  rw [← coe_linearIsometryOfIsometryMapZero hf hf0]
  exact ⟨(linearIsometryOfIsometryMapZero hf hf0).map_add,
    (linearIsometryOfIsometryMapZero hf hf0).map_smul⟩

end MetricMidpoint

/-! ### Section 3 Proof Steps for Non-Surjective Approximate Isometries -/

private lemma tendsto_inv_pow_two_atTop :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop

section Section3DyadicSteps

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Hyers–Ulam dyadic limit existence and isometric property between two real Hilbert spaces: for
any $\varepsilon$-rough isometric embedding $f : H \to K$ into a complete real Hilbert space $K$
with $f(0) = 0$, the rescaled sequence $2^{-n} f(2^n x)$ converges for every $x \in H$ to
`hyersUlamLimit f x`, and `hyersUlamLimit f` is distance-preserving. -/
theorem tendsto_and_isometry_hyersUlamLimit {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    (∀ x : H, Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)) atTop
        (𝓝 (hyersUlamLimit f x))) ∧
      Isometry (hyersUlamLimit f) :=
  ⟨tendsto_hyersUlamLimit hf hf0, isometry_hyersUlamLimit hf hf0⟩

/-- Asymptotic left-inverse identity: if $f : H \to K$ is an origin-preserving $\varepsilon$-rough
isometric embedding into a complete real Hilbert space $K$ and $T \in \mathcal{B}(K, H)$ satisfies
$\|T(f(x)) - x\| \le 2\varepsilon$ for all $x \in H$, then $T(U z) = z$ for every $z \in H$, where
$U$ is the Hyers–Ulam dyadic limit of $f$. -/
theorem apply_hyersUlamLimit_eq_self_of_norm_sub_le {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) {T : K →L[ℝ] H}
    (hTf : ∀ x : H, ‖T (f x) - x‖ ≤ 2 * ε) (z : H) :
    T (hyersUlamLimit f z) = z := by
  have hlim₁ :
      Tendsto (fun n : ℕ ↦ T (((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • z))) atTop
        (𝓝 (T (hyersUlamLimit f z))) :=
    (T.continuous.tendsto (hyersUlamLimit f z)).comp (tendsto_hyersUlamLimit hf hf0 z)
  have hlim₂ :
      Tendsto (fun n : ℕ ↦ T (((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • z))) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n)⁻¹ * (2 * ε)) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_pow_two_atTop.mul_const (2 * ε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ norm_nonneg _) fun n ↦ ?_
    have hrew :
        T (((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • z)) - z =
          ((2 : ℝ) ^ n)⁻¹ • (T (f ((2 : ℝ) ^ n • z)) - (2 : ℝ) ^ n • z) := by
      rw [map_smul, smul_sub, inv_smul_smul₀ (by positivity)]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact mul_le_mul_of_nonneg_left (hTf ((2 : ℝ) ^ n • z)) (inv_nonneg.mpr (by positivity))
  exact tendsto_nhds_unique hlim₁ hlim₂

end Section3DyadicSteps

section Section3OrthogonalSteps

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Every bounded linear contraction $T \in \mathcal{B}(K, H)$ ($\|T\| \le 1$, in particular
$\|T\| = 1$) satisfying $T(U z) = z$ for all $z \in H$ vanishes identically on
$(\mathrm{Im}\, U)^\perp$, proved via Šemrl's test vector $t (U w) + u$ with
$1 < \frac{(t + 1)a}{\sqrt{t^2 a^2 + 1}}$ for $t > \frac{1 - a^2}{2a^2}$. -/
theorem apply_eq_zero_of_mem_orthogonal_range {U : H →ₗᵢ[ℝ] K} {T : K →L[ℝ] H}
    (hT : ‖T‖ ≤ 1) (hTU : ∀ z : H, T (U z) = z) {y : K}
    (hy : y ∈ (LinearMap.range U.toLinearMap)ᗮ) :
    T y = 0 := by
  by_contra hTy
  have hy_ne : y ≠ 0 := by rintro rfl; exact hTy (map_zero T)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set u : K := ‖y‖⁻¹ • y
  have hu_mem : u ∈ (LinearMap.range U.toLinearMap)ᗮ := Submodule.smul_mem _ _ hy
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  set w : H := T u
  have hw_ne : w ≠ 0 := by
    dsimp only [w, u]
    rw [map_smul, smul_ne_zero_iff]
    exact ⟨inv_ne_zero hy_pos.ne', hTy⟩
  set a : ℝ := ‖w‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hw_ne
  set t : ℝ := max 1 ((1 - a ^ 2) / (2 * a ^ 2) + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_gt : (1 - a ^ 2) / (2 * a ^ 2) < t := by
    linarith [le_max_right 1 ((1 - a ^ 2) / (2 * a ^ 2) + 1)]
  have hTv : T (t • U w + u) = (t + 1) • w := by
    rw [map_add, map_smul, hTU w, add_smul, one_smul]
  have horth : ⟪t • U w, u⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm u (U w),
      (Submodule.mem_orthogonal' _ u).mp hu_mem (U w) ⟨w, rfl⟩, mul_zero]
  have hv_norm : ‖t • U w + u‖ = √(t ^ 2 * a ^ 2 + 1) := by
    have hv_sq : ‖t • U w + u‖ ^ 2 = t ^ 2 * a ^ 2 + 1 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, hu_norm, one_pow, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow, U.norm_map]
    rw [← hv_sq, Real.sqrt_sq (norm_nonneg _)]
  have hTv_norm : ‖T (t • U w + u)‖ = (t + 1) * a := by
    rw [hTv, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hden_pos : 0 < √(t ^ 2 * a ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hquot_gt : 1 < (t + 1) * a / √(t ^ 2 * a ^ 2 + 1) := by
    rw [one_lt_div hden_pos]
    have h2a_pos : 0 < 2 * a ^ 2 := by positivity
    have hmul := (div_lt_iff₀ h2a_pos).mp ht_gt
    have hsq_lt : (√(t ^ 2 * a ^ 2 + 1)) ^ 2 < ((t + 1) * a) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hquot_le : ‖T (t • U w + u)‖ / ‖t • U w + u‖ ≤ 1 := by
    rw [div_le_one (hv_norm ▸ hden_pos)]
    exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)
  rw [hTv_norm, hv_norm] at hquot_le
  linarith

/-- Contractive orthogonal-sum action formula: if $U : H \to_{\mathrm{li}} K$
is a linear isometry and $T \in \mathcal{B}(K, H)$ satisfies $\|T\| \le 1$ and $T(U z) = z$ for all
$z \in H$, then for every $x \in \mathrm{Im}\, U$ and $y \in (\mathrm{Im}\, U)^\perp$ one has
$T(x + y) = U^{-1} x$. -/
theorem apply_add_orthogonal_eq_equivRange_symm {U : H →ₗᵢ[ℝ] K} {T : K →L[ℝ] H}
    (hT : ‖T‖ ≤ 1) (hTU : ∀ z : H, T (U z) = z) {x y : K}
    (hx : x ∈ LinearMap.range U.toLinearMap)
    (hy : y ∈ (LinearMap.range U.toLinearMap)ᗮ) :
    T (x + y) = U.equivRange.symm ⟨x, hx⟩ := by
  set z : H := U.equivRange.symm ⟨x, hx⟩
  have hUz : U z = x := congrArg Subtype.val (U.equivRange.apply_symm_apply ⟨x, hx⟩)
  rw [← hUz, map_add, hTU z, apply_eq_zero_of_mem_orthogonal_range hT hTU hy, add_zero]

/-- Tangential error bound: when $H$ is complete and $T \in \mathcal{B}(K, H)$
satisfies $\|T\| \le 1$, $T \circ U = \mathrm{id}_H$, and $\|T(f(z)) - z\| \le 2\varepsilon$,
decomposing $f(z) = U z + h(z) + k(z)$ with $h(z) = P(f(z)) - U z \in \mathrm{Im}\, U$ and
$k(z) = (I - P)(f(z)) \in (\mathrm{Im}\, U)^\perp$ yields $\|P(f(z)) - U z\| \le 2\varepsilon$. -/
theorem norm_starProjection_sub_le_of_norm_sub_le [CompleteSpace H] {U : H →ₗᵢ[ℝ] K}
    {T : K →L[ℝ] H} {f : H → K} {ε : ℝ} {z : H}
    (hT : ‖T‖ ≤ 1) (hTU : ∀ w : H, T (U w) = w) (hTf : ‖T (f z) - z‖ ≤ 2 * ε) :
    ‖(LinearMap.range U.toLinearMap).starProjection (f z) - U z‖ ≤ 2 * ε := by
  set K₁ := LinearMap.range U.toLinearMap
  set f₁ : K := K₁.starProjection (f z)
  set k : K := f z - f₁
  set h : K := f₁ - U z
  have hf₁_mem : f₁ ∈ K₁ := K₁.starProjection_apply_mem (f z)
  have hh_mem : h ∈ K₁ := Submodule.sub_mem K₁ hf₁_mem ⟨z, rfl⟩
  have hk_mem : k ∈ K₁ᗮ := K₁.sub_starProjection_mem_orthogonal (f z)
  have hsplit : f z = (U z + h) + k := by
    dsimp only [h, k]
    abel
  have hx_mem : U z + h ∈ K₁ := Submodule.add_mem K₁ ⟨z, rfl⟩ hh_mem
  have hact := apply_add_orthogonal_eq_equivRange_symm hT hTU hx_mem hk_mem
  have hequiv : U.equivRange.symm ⟨U z + h, hx_mem⟩ = z + U.equivRange.symm ⟨h, hh_mem⟩ := by
    apply U.equivRange.injective
    apply Subtype.ext
    rw [U.equivRange.apply_symm_apply, map_add, U.equivRange.apply_symm_apply]
    rfl
  have hT_sub : T (f z) - z = U.equivRange.symm ⟨h, hh_mem⟩ := by
    rw [hsplit, hact, hequiv, add_sub_cancel_left]
  have hh_norm : ‖h‖ = ‖U.equivRange.symm ⟨h, hh_mem⟩‖ :=
    (Submodule.norm_coe ⟨h, hh_mem⟩).symm.trans (U.equivRange.symm.norm_map ⟨h, hh_mem⟩).symm
  rw [hh_norm, ← hT_sub]
  exact hTf

/-- Quantitative integer-scaling and ball-intersection estimates (`\label{mil1}`–`\label{mil3}`)
for an origin-preserving $\varepsilon$-rough isometric embedding $f : H \to K$: for every $x \in H$
and integer $k \ge 1$, setting $B_1 = \{y \in K : \|y\| \le \|x\| + \varepsilon\}$ and
$B_2 = \{y \in K : \|y - f(k x)\| \le (k - 1)\|x\| + \varepsilon\}$, one has
$|\,\|f(x)\| - \|x\|\,| \le \varepsilon$,
$|\,\|f(k x) - f(x)\| - (k - 1)\|x\|\,| \le \varepsilon$,
$|\,\|f(k x)\| - k\|x\|\,| \le \varepsilon$, $f(x) \in B_1 \cap B_2$, and for every
$y \in B_1 \cap B_2$, whenever $k\|x\| - \varepsilon \ge 0$,
$\|y - k^{-1} f(k x)\|^2 \le 6\varepsilon \|x\|(1 - k^{-1}) +
\varepsilon^2(1 - k^{-1} + k^{-2})$. -/
theorem approx_isometry_scaling_bounds {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : H) {k : ℕ}
    (hk : 1 ≤ k) :
    let B₁ : Set K := {y : K | ‖y‖ ≤ ‖x‖ + ε}
    let B₂ : Set K := {y : K | ‖y - f ((k : ℝ) • x)‖ ≤ ((k : ℝ) - 1) * ‖x‖ + ε}
    |‖f x‖ - ‖x‖| ≤ ε ∧
      |‖f ((k : ℝ) • x) - f x‖ - ((k : ℝ) - 1) * ‖x‖| ≤ ε ∧
      |‖f ((k : ℝ) • x)‖ - (k : ℝ) * ‖x‖| ≤ ε ∧
      f x ∈ B₁ ∩ B₂ ∧
      ∀ y ∈ B₁ ∩ B₂, 0 ≤ (k : ℝ) * ‖x‖ - ε →
        ‖y - (k : ℝ)⁻¹ • f ((k : ℝ) • x)‖ ^ 2 ≤
          6 * ε * ‖x‖ * (1 - (k : ℝ)⁻¹) + ε ^ 2 * (1 - (k : ℝ)⁻¹ + ((k : ℝ)⁻¹) ^ 2) := by
  have hf_norm := (Metric.isRoughIsometricEmbedding_iff_norm.mp hf).2
  have hk_one : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := zero_lt_one.trans_le hk_one
  have h1 : |‖f x‖ - ‖x‖| ≤ ε := by
    simpa only [hf0, sub_zero] using hf_norm x 0
  have h2 : |‖f ((k : ℝ) • x) - f x‖ - ((k : ℝ) - 1) * ‖x‖| ≤ ε := by
    have hkx := hf_norm ((k : ℝ) • x) x
    have hnorm : ‖(k : ℝ) • x - x‖ = ((k : ℝ) - 1) * ‖x‖ := by
      rw [show (k : ℝ) • x - x = ((k : ℝ) - 1) • x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hk_one)]
    rwa [hnorm] at hkx
  have h3 : |‖f ((k : ℝ) • x)‖ - (k : ℝ) * ‖x‖| ≤ ε := by
    simpa only [hf0, sub_zero, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] using
      hf_norm ((k : ℝ) • x) 0
  have hfx_B1 : ‖f x‖ ≤ ‖x‖ + ε := by linarith [(abs_sub_le_iff.mp h1).1]
  have hfx_B2 : ‖f x - f ((k : ℝ) • x)‖ ≤ ((k : ℝ) - 1) * ‖x‖ + ε := by
    rw [norm_sub_rev]
    linarith [(abs_sub_le_iff.mp h2).1]
  refine ⟨h1, h2, h3, ⟨hfx_B1, hfx_B2⟩, fun y hy hkx ↦ ?_⟩
  rcases hy with ⟨hy1, hy2⟩
  set w : K := f ((k : ℝ) • x)
  set r : ℝ := ‖x‖
  have hinv_nonneg : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
  have h1inv_nonneg : 0 ≤ 1 - (k : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hk_one)
  have hexp : ‖y - (k : ℝ)⁻¹ • w‖ ^ 2 =
      (k : ℝ)⁻¹ * ‖y - w‖ ^ 2 + (1 - (k : ℝ)⁻¹) * ‖y‖ ^ 2 -
        (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹) * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hinv_nonneg, mul_pow]
    ring
  have hterm1 : (k : ℝ)⁻¹ * ‖y - w‖ ^ 2 ≤ (k : ℝ)⁻¹ * (((k : ℝ) - 1) * r + ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy2 2) hinv_nonneg
  have hterm2 : (1 - (k : ℝ)⁻¹) * ‖y‖ ^ 2 ≤ (1 - (k : ℝ)⁻¹) * (r + ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy1 2) h1inv_nonneg
  have hw_lo : (k : ℝ) * r - ε ≤ ‖w‖ := by linarith [(abs_sub_le_iff.mp h3).2]
  have hterm3 :
      (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹) * ((k : ℝ) * r - ε) ^ 2 ≤
        (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹) * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hkx hw_lo 2)
      (mul_nonneg hinv_nonneg h1inv_nonneg)
  have hpoly :
      (k : ℝ)⁻¹ * (((k : ℝ) - 1) * r + ε) ^ 2 + (1 - (k : ℝ)⁻¹) * (r + ε) ^ 2 -
        (k : ℝ)⁻¹ * (1 - (k : ℝ)⁻¹) * ((k : ℝ) * r - ε) ^ 2 =
      6 * ε * r * (1 - (k : ℝ)⁻¹) + ε ^ 2 * (1 - (k : ℝ)⁻¹ + ((k : ℝ)⁻¹) ^ 2) := by
    have hne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp [hne]
    ring
  linarith

end Section3OrthogonalSteps

section Section3SublinearBound

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Global sublinear bound, proved following Section 3 by substituting
$y = f(x) \in B_1 \cap B_2$ and $k = 2^n$ into `approx_isometry_scaling_bounds` and sending
$n \to \infty$. -/
theorem norm_sub_hyersUlamLimit_le {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : H) :
    ‖f x - hyersUlamLimitLinearIsometry hf hf0 x‖ ≤ √(6 * ε * ‖x‖ + ε ^ 2) := by
  have hε : 0 ≤ ε := hf.nonneg
  rcases eq_or_ne x 0 with rfl | hx_ne
  · rw [hf0, map_zero, sub_zero, norm_zero]
    exact Real.sqrt_nonneg _
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine Real.le_sqrt_of_sq_le ?_
    have hpow_top : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hlhs :
        Tendsto (fun n : ℕ ↦ ‖f x - ((2 : ℝ) ^ n)⁻¹ • f ((2 : ℝ) ^ n • x)‖ ^ 2) atTop
          (𝓝 (‖f x - hyersUlamLimitLinearIsometry hf hf0 x‖ ^ 2)) := by
      rw [hyersUlamLimitLinearIsometry_apply]
      exact ((tendsto_const_nhds.sub (tendsto_hyersUlamLimit hf hf0 x)).norm).pow 2
    have hrhs :
        Tendsto (fun n : ℕ ↦
            6 * ε * ‖x‖ * (1 - ((2 : ℝ) ^ n)⁻¹) +
              ε ^ 2 * (1 - ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ n)⁻¹) ^ 2))
          atTop (𝓝 (6 * ε * ‖x‖ + ε ^ 2)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_pow_two_atTop
      simpa using (h1.const_mul (6 * ε * ‖x‖)).add
        ((h1.add (tendsto_inv_pow_two_atTop.pow 2)).const_mul (ε ^ 2))
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [(hpow_top.atTop_mul_const hx_pos).eventually_gt_atTop ε] with n hn
    have hk : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := Nat.cast_pow 2 n
    obtain ⟨_, _, _, hmem, hball⟩ := approx_isometry_scaling_bounds hf hf0 x hk
    have hpos_kx : 0 < ((2 ^ n : ℕ) : ℝ) * ‖x‖ - ε := by
      rw [hcast]
      linarith
    simpa only [hcast] using hball (f x) hmem hpos_kx.le

end Section3SublinearBound

section Section3LimitCompletion

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Šemrl's tangential bound for the Hyers–Ulam dyadic limit linear isometry $U$,
proved via Section 3's chain (`exists_opNorm_eq_one_sub_le_two_mul`,
`apply_hyersUlamLimit_eq_self_of_norm_sub_le`, and `norm_starProjection_sub_le_of_norm_sub_le`). -/
theorem norm_starProjection_sub_hyersUlamLimitLinearIsometry_le {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : H) :
    ‖(LinearMap.range (hyersUlamLimitLinearIsometry hf hf0).toLinearMap).starProjection (f x) -
        hyersUlamLimitLinearIsometry hf hf0 x‖ ≤ 2 * ε := by
  by_cases hnt : Nontrivial H
  · obtain ⟨T, hT_norm, hTf⟩ := @exists_opNorm_eq_one_sub_le_two_mul H K _ _ _ hnt _ _ _ ε f hf hf0
    have hTU : ∀ w : H, T (hyersUlamLimitLinearIsometry hf hf0 w) = w := fun w ↦ by
      rw [hyersUlamLimitLinearIsometry_apply]
      exact apply_hyersUlamLimit_eq_self_of_norm_sub_le hf hf0 hTf w
    exact norm_starProjection_sub_le_of_norm_sub_le hT_norm.le hTU (hTf x)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    set U := hyersUlamLimitLinearIsometry hf hf0
    have hbot : LinearMap.range U.toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro y ⟨z, rfl⟩
      rw [Subsingleton.elim z 0, map_zero]
    have hproj0 : (LinearMap.range U.toLinearMap).starProjection (f x) = 0 := by
      obtain ⟨z, hz⟩ := (LinearMap.range U.toLinearMap).starProjection_apply_mem (f x)
      rw [← hz, Subsingleton.elim z 0, map_zero]
    rw [hproj0, Subsingleton.elim x 0, map_zero, sub_zero, norm_zero]
    linarith [hf.nonneg]

/-- Šemrl's normal bound for the Hyers–Ulam dyadic limit linear isometry $U$,
deduced from `norm_sub_hyersUlamLimit_le` via contractivity of the complementary orthogonal
projection $I - P$. -/
theorem norm_one_sub_starProjection_hyersUlamLimitLinearIsometry_le {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) (x : H) :
    ‖(ContinuousLinearMap.id ℝ K -
        (LinearMap.range (hyersUlamLimitLinearIsometry hf hf0).toLinearMap).starProjection)
          (f x)‖ ≤ √(6 * ε * ‖x‖ + ε ^ 2) := by
  set U := hyersUlamLimitLinearIsometry hf hf0
  set M := LinearMap.range U.toLinearMap
  have hmem : U x ∈ M := ⟨x, rfl⟩
  have hkill : Mᗮ.starProjection (U x) = 0 := by
    rw [M.starProjection_orthogonal', sub_apply, one_apply_eq_self,
      M.starProjection_eq_self_iff.mpr hmem, sub_self]
  have hrew :
      (ContinuousLinearMap.id ℝ K - M.starProjection) (f x) = Mᗮ.starProjection (f x - U x) := by
    rw [← ContinuousLinearMap.one_def, ← M.starProjection_orthogonal', map_sub, hkill, sub_zero]
  rw [hrew]
  exact (Mᗮ.norm_starProjection_apply_le (f x - U x)).trans (norm_sub_hyersUlamLimit_le hf hf0 x)

/-! ### Šemrl's Main Orthogonal-Projection Stability Theorem and Section 1 Corollaries -/

/-- Šemrl's orthogonal-projection stability theorem for non-surjective approximate isometries of
real Hilbert spaces: for any complete real Hilbert
spaces $H, K$ and any $\varepsilon$-rough isometric embedding $f : H \to K$ satisfying $f(0) = 0$,
there exists a linear isometry $U : H \to_{\mathrm{li}} K$ such that with $P : K \to K$ denoting
the orthogonal projection onto $\mathrm{Im}\, U$, every $x \in H$ satisfies
$\|P f(x) - U x\| \le 2\varepsilon$ and
$\|(I - P) f(x)\| \le \sqrt{6\varepsilon \|x\| + \varepsilon^2}$. -/
theorem exists_linearIsometry_orthogonalProjection_approx {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) (hf0 : f 0 = 0) :
    ∃ U : H →ₗᵢ[ℝ] K,
      ∀ x : H,
        ‖(LinearMap.range U.toLinearMap).starProjection (f x) - U x‖ ≤ 2 * ε ∧
        ‖(ContinuousLinearMap.id ℝ K - (LinearMap.range U.toLinearMap).starProjection) (f x)‖ ≤
          √(6 * ε * ‖x‖ + ε ^ 2) :=
  ⟨hyersUlamLimitLinearIsometry hf hf0, fun x ↦
    ⟨norm_starProjection_sub_hyersUlamLimitLinearIsometry_le hf hf0 x,
      norm_one_sub_starProjection_hyersUlamLimitLinearIsometry_le hf hf0 x⟩⟩

/-- Unnormalized origin-shift corollary of Šemrl's orthogonal-projection stability theorem: for any
$\varepsilon$-rough isometric embedding $f : H \to K$ between complete real Hilbert spaces (without
assuming $f(0) = 0$), there exists a linear isometry $U : H \to_{\mathrm{li}} K$ whose range
orthogonal projection $P$ satisfies $\|P(f(x) - f(0)) - U x\| \le 2\varepsilon$ and
$\|(I - P)(f(x) - f(0))\| \le \sqrt{6\varepsilon \|x\| + \varepsilon^2}$ for all $x \in H$. -/
theorem exists_linearIsometry_orthogonalProjection_approx_sub_apply_zero {ε : ℝ} {f : H → K}
    (hf : Metric.IsRoughIsometricEmbedding ε f) :
    ∃ U : H →ₗᵢ[ℝ] K,
      ∀ x : H,
        ‖(LinearMap.range U.toLinearMap).starProjection (f x - f 0) - U x‖ ≤ 2 * ε ∧
        ‖(ContinuousLinearMap.id ℝ K - (LinearMap.range U.toLinearMap).starProjection)
            (f x - f 0)‖ ≤ √(6 * ε * ‖x‖ + ε ^ 2) :=
  exists_linearIsometry_orthogonalProjection_approx
    (Metric.isRoughIsometricEmbedding_sub_apply_zero_iff.mpr hf) (sub_self (f 0))

end Section3LimitCompletion

section LeftInverseDeduction

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Canonical contractive linear left inverse $T = U^{-1} \circ P \in \mathcal{B}(K, H)$ of a
linear isometry $U : H \to_{\mathrm{li}} K$ out of a complete real Hilbert space $H$. -/
noncomputable def orthogonalLeftInverse (U : H →ₗᵢ[ℝ] K) : K →L[ℝ] H :=
  U.equivRange.symm.toLinearIsometry.toContinuousLinearMap ∘L
    (LinearMap.range U.toLinearMap).orthogonalProjectionOnto

/-- Definitional unfolding of `orthogonalLeftInverse`. -/
theorem orthogonalLeftInverse_def (U : H →ₗᵢ[ℝ] K) :
    orthogonalLeftInverse U =
      U.equivRange.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (LinearMap.range U.toLinearMap).orthogonalProjectionOnto := by
  rfl

@[simp, grind =]
theorem orthogonalLeftInverse_apply_map (U : H →ₗᵢ[ℝ] K) (z : H) :
    orthogonalLeftInverse U (U z) = z := by
  rw [orthogonalLeftInverse_def, ContinuousLinearMap.comp_apply]
  have hproj : (LinearMap.range U.toLinearMap).orthogonalProjectionOnto (U z) = U.equivRange z :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (U.equivRange z)
  rw [hproj]
  exact U.equivRange.symm_apply_apply z

/-- Applying $U$ after `orthogonalLeftInverse U` recovers the orthogonal projection onto
$\mathrm{Im}\, U$. -/
theorem map_orthogonalLeftInverse_apply (U : H →ₗᵢ[ℝ] K) (v : K) :
    U (orthogonalLeftInverse U v) = (LinearMap.range U.toLinearMap).starProjection v := by
  rw [orthogonalLeftInverse_def, ContinuousLinearMap.comp_apply]
  exact congrArg Subtype.val
    (U.equivRange.apply_symm_apply ((LinearMap.range U.toLinearMap).orthogonalProjectionOnto v))

/-- `orthogonalLeftInverse U` is a linear contraction ($\|U^{-1} \circ P\| \le 1$). -/
theorem norm_orthogonalLeftInverse_le (U : H →ₗᵢ[ℝ] K) :
    ‖orthogonalLeftInverse U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← U.norm_map, map_orthogonalLeftInverse_apply]
  exact (LinearMap.range U.toLinearMap).norm_starProjection_apply_le v

/-- When $H$ is nontrivial, `orthogonalLeftInverse U` has operator norm equal to $1$. -/
theorem norm_orthogonalLeftInverse_eq_one [Nontrivial H] (U : H →ₗᵢ[ℝ] K) :
    ‖orthogonalLeftInverse U‖ = 1 := by
  refine le_antisymm (norm_orthogonalLeftInverse_le U) ?_
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hle := (orthogonalLeftInverse U).le_opNorm (U z)
  rw [orthogonalLeftInverse_apply_map, U.norm_map] at hle
  exact (le_mul_iff_one_le_left hz_pos).mp hle

/-- Deduction of uniform $2\varepsilon$ left-inverse approximation and the orthogonal decomposition
$f(x) = P f(x) + (I - P) f(x)$ from tangential projection stability: if $U : H \to_{\mathrm{li}} K$
has range orthogonal projection $P$ and $\|P f(x) - U x\| \le 2\varepsilon$, then
$T = U^{-1} \circ P$ satisfies $\|T f(x) - x\| \le 2\varepsilon$. -/
theorem norm_orthogonalLeftInverse_sub_le_of_starProjection_le {U : H →ₗᵢ[ℝ] K} {f : H → K}
    {ε : ℝ} {x : H}
    (h : ‖(LinearMap.range U.toLinearMap).starProjection (f x) - U x‖ ≤ 2 * ε) :
    ‖orthogonalLeftInverse U (f x) - x‖ ≤ 2 * ε ∧
      f x = (LinearMap.range U.toLinearMap).starProjection (f x) +
        (ContinuousLinearMap.id ℝ K - (LinearMap.range U.toLinearMap).starProjection) (f x) := by
  refine ⟨?_, ?_⟩
  · rw [← U.norm_map, map_sub, map_orthogonalLeftInverse_apply]
    exact h
  · rw [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]

end LeftInverseDeduction

end Papers.arxiv_2501_17672
