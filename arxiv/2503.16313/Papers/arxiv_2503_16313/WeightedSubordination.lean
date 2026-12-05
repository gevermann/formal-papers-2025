module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.SubordinationMajorization

/-!
# Majorization of Subordinate Functions and Weighted Coefficient Functionals (`arXiv:2503.16313`)

Formalizes Section 1 (Introduction) and Section 2 (Majorization of subordinate functions) of
R. S. Khasyanov, *Area functional and majorant series estimates in the class of bounded functions
in the disk* (`arXiv:2503.16313v1`).

On `Metric.ball (0 : ℂ) 1`, we define `discSupNorm` ($\|f\|_\infty$), `discAreaFunctional`
($S_r f$), `circleL2NormSq` ($\|f(rz)\|_2^2$), and `majorantSeries` ($M_r f$), bridging them to
Parseval, planar area, Littlewood's Theorem B (both on `[0, 1)` and on `[0, 1]`), Goluzin's
Theorem C, and Bohr's `1 / 3` theorem in
`PaperLib.Analysis.UnivalentFunctions.SubordinationMajorization`.
We then introduce `weightRatioInf` ($\inf_{n \ge k} c_n / c_{n+1}$), `weightedCoeffSqENNReal`,
`weightedCoeffSq` ($\sum_{n \ge 1} c_n |a_n|^2 r^{2n}$), and `subordinateWeightSup` ($G(r)$),
proving the Goluzin ratio subordination inequality, the generalized Reich theorem on
$G(r) = c_s r^{2s - 2}$ with its unnormalized scaling corollary and extremal attainment regimes
(including Theorem 1(ii) directly under the structural condition `\label{Cond1}`), the
monotone-ratio criterion, Reich's $c_n = n$ instantiation, and an explicit refutation of
universal secondary $z^{s+1}$ extremality in Theorem 1(iv).

## Main declarations

- **Section 1 functionals, Theorem A & Littlewood/Goluzin (Theorems B–C)**: `discSupNorm`,
  `discSupNorm_le_iff`, `discSupNorm_pow_eq_one`, `discAreaFunctional`,
  `discAreaFunctional_eq_pi_mul_tsum`, `discAreaFunctional_const_mul_pow`, `circleL2NormSq`,
  `circleL2NormSq_eq_tsum`, `circleL2NormSq_le_of_isSubordinate`,
  `intervalIntegral_norm_rpow_le_of_isSubordinate`,
  `intervalIntegral_norm_rpow_le_of_isSubordinate_of_le_one`,
  `tsum_ofReal_norm_taylorCoeffZero_sq_mul_pow_le_of_isSubordinate`,
  `tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_isSubordinate`, `goluzin_tsum_ofReal_le`,
  `goluzin_tsum_le`, `majorantSeries`, `majorantSeries_le_one`, `majorantSeries_le_discSupNorm`,
  `exists_gt_one_majorantSeries_of_lt`.
- **Weighted quadratic functionals & Goluzin ratio bound**: `weightRatioInf`,
  `le_weightRatioInf_iff`, `weightRatioInf_eq_div_of_monotoneOn`, `weightedCoeffSqENNReal`,
  `weightedCoeffSq`, `weightedCoeffSq_add_const_mul_pow`,
  `weightedCoeffSq_comp_mul_of_norm_eq_one`, `weightedCoeffSqENNReal_le_of_isSubordinate`,
  `summable_weightedCoeffSq_of_isSubordinate`, `weightedCoeffSq_le_of_isSubordinate`.
- **Subordinate ratio supremum $G(r)$ & generalized Reich theorem**: `subordinateWeightSup`,
  `summable_weightedCoeffSq_of_isSubordinate_of_mem_Icc`,
  `weightedCoeffSq_le_div_mul_of_isSubordinate`, `weightedCoeffSq_le_mul_of_isSubordinate`,
  `subordinateWeightSup_eq`, `subordinateWeightSup_eq_one`, `subordinateWeightSup_attained_rot`,
  `weightedCoeffSq_div_eq_subordinateWeightSup_two`,
  `weightedCoeffSq_div_eq_subordinateWeightSup_two_of_cond`,
  `weightedCoeffSq_div_eq_subordinateWeightSup`,
  `weightedCoeffSq_succ_div_eq_subordinateWeightSup_iff`,
  `weightedCoeffSq_succ_div_eq_subordinateWeightSup_of_monotoneOn`,
  `cond_theorem_one_of_monotoneOn_div`, `weightRatioInf_natCast`,
  `subordinateWeightSup_natCast_sqrt_three_fifths`,
  `not_forall_succ_attains_subordinateWeightSup_at_right_endpoint`.

## Source correspondence

In `main.tex` (`arXiv:2503.16313v1`): Section 1 and Section 2 (Theorem B, and Remark 1).

## Formalization Notes

- On line 220 of `main.tex` (Proposition 1), the RHS
  prints $\sum_{n \ge 1} c_n |a_n|^2 r^{2n}$ in place of $\sum_{n \ge 1} c_n |b_n|^2 r^{2n}$.
- In Theorem 1, part (iv) claims secondary extremality of $z^{s+1}$ at
  $r^2 = \inf_{n \ge s} c_n / c_{n+1}$; this fails when $\inf_{n \ge s} c_n / c_{n+1} <
  c_s / c_{s+1}$ (refuted by `not_forall_succ_attains_subordinateWeightSup_at_right_endpoint`),
  holds iff $r^2 = c_s / c_{s+1}$ (`weightedCoeffSq_succ_div_eq_subordinateWeightSup_iff`), and
  holds automatically under the monotone-ratio hypothesis of Remark 1.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2503_16313

/-! ### 1. Disc Functionals and Classical Bohr Phenomenon Bridges -/

section DiscFunctionals

/-- Uniform supremum norm `sup_{z ∈ B(0, 1)} ‖f z‖` on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def discSupNorm (f : ℂ → ℂ) : ℝ := sSup (norm '' (f '' Metric.ball (0 : ℂ) 1))
/-- Definitional expansion of `discSupNorm`. -/
theorem discSupNorm_def (f : ℂ → ℂ) :
    discSupNorm f = sSup (norm '' (f '' Metric.ball (0 : ℂ) 1)) := by rw [discSupNorm]
/-- Any uniform modulus upper bound on `Metric.ball (0 : ℂ) 1` witnesses `BddAbove`. -/
theorem bddAbove_norm_image_ball_of_forall_norm_le {f : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) := by
  refine ⟨M, ?_⟩; rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hM z hz
/-- The unit-disc supremum norm `discSupNorm f` is always nonnegative. -/
theorem discSupNorm_nonneg (f : ℂ → ℂ) : 0 ≤ discSupNorm f := by
  rw [discSupNorm_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
  exact norm_nonneg (f z)
/-- Pointwise evaluation bound `‖f z‖ ≤ discSupNorm f` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_le_discSupNorm {f : ℂ → ℂ} (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖f z‖ ≤ discSupNorm f :=
  le_csSup hbdd ⟨f z, ⟨z, hz, rfl⟩, rfl⟩
/-- Pointwise modulus bounds on `Metric.ball (0 : ℂ) 1` bound `discSupNorm f` above. -/
theorem discSupNorm_le {f : ℂ → ℂ} {M : ℝ} (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    discSupNorm f ≤ M := by
  rw [discSupNorm_def]
  refine csSup_le ⟨‖f 0‖, f 0, ⟨0, mem_ball_self one_pos, rfl⟩, rfl⟩ ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hM z hz
/-- Least-upper-bound characterization of `discSupNorm` for bounded functions. -/
theorem discSupNorm_le_iff {f : ℂ → ℂ} (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)))
    {M : ℝ} : discSupNorm f ≤ M ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M :=
  ⟨fun h _ hz ↦ (norm_le_discSupNorm hbdd hz).trans h, discSupNorm_le⟩
/-- `discSupNorm` depends only on the values of `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem discSupNorm_congr {f g : ℂ → ℂ} (h : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    discSupNorm f = discSupNorm g := by rw [discSupNorm_def, discSupNorm_def, h.image_eq]
/-- The unit-disc supremum norm of a constant map `z ↦ c` equals `‖c‖`. -/
@[simp] theorem discSupNorm_const (c : ℂ) : discSupNorm (fun _ ↦ c) = ‖c‖ := by
  have hne : (Metric.ball (0 : ℂ) 1).Nonempty := ⟨0, mem_ball_self one_pos⟩
  rw [discSupNorm_def, hne.image_const, Set.image_singleton, csSup_singleton]
/-- `discSupNorm` is homogeneous with respect to complex scalar multiplication. -/
theorem discSupNorm_const_mul (c : ℂ) (f : ℂ → ℂ) :
    discSupNorm (fun z ↦ c * f z) = ‖c‖ * discSupNorm f := by
  by_cases hc : c = 0
  · simp [hc]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1))
  · have hbdd_c : BddAbove (norm '' ((fun z ↦ c * f z) '' Metric.ball (0 : ℂ) 1)) :=
      bddAbove_norm_image_ball_of_forall_norm_le (M := ‖c‖ * discSupNorm f) fun z hz ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_discSupNorm hbdd hz) hc_pos.le
    refine le_antisymm (discSupNorm_le fun z hz ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_discSupNorm hbdd hz) hc_pos.le) ?_
    rw [← le_inv_mul_iff₀ hc_pos]
    exact discSupNorm_le fun z hz ↦ (le_inv_mul_iff₀ hc_pos).mpr
      (by simpa only [norm_mul] using norm_le_discSupNorm hbdd_c hz)
  · have hnbdd_c : ¬ BddAbove (norm '' ((fun z ↦ c * f z) '' Metric.ball (0 : ℂ) 1)) := by
      rintro ⟨M, hM⟩
      exact hbdd (bddAbove_norm_image_ball_of_forall_norm_le (M := M / ‖c‖) fun z hz ↦
        (le_div_iff₀ hc_pos).mpr (by rw [mul_comm, ← norm_mul]; exact hM ⟨_, ⟨z, hz, rfl⟩, rfl⟩))
    rw [discSupNorm_def, discSupNorm_def, Real.sSup_of_not_bddAbove hbdd,
      Real.sSup_of_not_bddAbove hnbdd_c, mul_zero]
/-- Every monomial `z ↦ z ^ k` has bounded modulus image on `Metric.ball (0 : ℂ) 1`. -/
theorem bddAbove_norm_image_ball_pow (k : ℕ) :
    BddAbove (norm '' ((fun z : ℂ ↦ z ^ k) '' Metric.ball (0 : ℂ) 1)) :=
  bddAbove_norm_image_ball_of_forall_norm_le fun z hz ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
/-- Every monomial `z ↦ z ^ k` has unit supremum norm on `Metric.ball (0 : ℂ) 1`. -/
@[simp] theorem discSupNorm_pow_eq_one (k : ℕ) : discSupNorm (fun z : ℂ ↦ z ^ k) = 1 := by
  refine le_antisymm (discSupNorm_le fun z hz ↦ ?_) ?_
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
  · have htend : Tendsto (fun r : ℝ ↦ r ^ k) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using ((continuous_pow k).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
    simpa [norm_pow, Real.norm_of_nonneg hr0.le] using
      norm_le_discSupNorm (bddAbove_norm_image_ball_pow k) hmem

/-- Planar Dirichlet area functional `S_r f = ∫_{B(0, r)} ‖f'(z)‖^2 dA(z)`. -/
noncomputable def discAreaFunctional (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂MeasureTheory.volume
/-- Definitional expansion of `discAreaFunctional`. -/
theorem discAreaFunctional_def (r : ℝ) (f : ℂ → ℂ) :
    discAreaFunctional r f = ∫ z in Metric.ball (0 : ℂ) r, ‖deriv f z‖ ^ 2 ∂MeasureTheory.volume :=
  by rw [discAreaFunctional]
/-- The planar Dirichlet area functional `discAreaFunctional r f` is always nonnegative. -/
theorem discAreaFunctional_nonneg (r : ℝ) (f : ℂ → ℂ) : 0 ≤ discAreaFunctional r f := by
  rw [discAreaFunctional_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
/-- For `r ≤ 0`, `Metric.ball (0 : ℂ) r` is empty and `discAreaFunctional r f` vanishes. -/
theorem discAreaFunctional_of_nonpos {r : ℝ} (hr : r ≤ 0) (f : ℂ → ℂ) :
    discAreaFunctional r f = 0 := by
  rw [discAreaFunctional_def, Metric.ball_eq_empty.mpr hr, setIntegral_empty]
/-- At radius `0`, `discAreaFunctional 0 f = 0`. -/
@[simp] theorem discAreaFunctional_zero (f : ℂ → ℂ) : discAreaFunctional 0 f = 0 :=
  discAreaFunctional_of_nonpos le_rfl f
/-- For `r ≤ 1`, `discAreaFunctional r` depends only on `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem discAreaFunctional_congr {r : ℝ} (hr : r ≤ 1) {f g : ℂ → ℂ}
    (h : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    discAreaFunctional r f = discAreaFunctional r g := by
  rw [discAreaFunctional_def, discAreaFunctional_def]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  rw [(h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (Metric.ball_subset_ball hr hz))).deriv_eq]
/-- Quadratic scaling of `discAreaFunctional` under complex scalar multiplication. -/
theorem discAreaFunctional_const_mul (r : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    discAreaFunctional r (fun z ↦ c * f z) = ‖c‖ ^ 2 * discAreaFunctional r f := by
  rw [discAreaFunctional_def, discAreaFunctional_def, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  rw [deriv_const_mul_field, norm_mul, mul_pow]
/-- Quadratic scaling of `discAreaFunctional` under scalar action `c • f`. -/
theorem discAreaFunctional_smul (r : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    discAreaFunctional r (c • f) = ‖c‖ ^ 2 * discAreaFunctional r f :=
  discAreaFunctional_const_mul r c f
/-- Power-series identity `S_r f = π ∑_{n ≥ 0} n |a_n|^2 r^{2n}` for `0 ≤ r < 1`. -/
theorem discAreaFunctional_eq_pi_mul_tsum {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discAreaFunctional r f =
      Real.pi * ∑' n : ℕ, (n : ℝ) * ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) := by
  rw [discAreaFunctional_def]; exact setIntegral_ball_norm_deriv_sq hf hr0 hr1
private lemma taylorCoeffZero_const_mul_pow (C : ℂ) (k n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ C * z ^ k) n = if n = k then C else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball (f := fun z ↦ C * z ^ k)
    (a := fun m ↦ if m = k then C else 0) (fun z _ ↦ ?_) n
  refine (hasSum_ite_eq k (C * z ^ k)).congr_fun fun m ↦ ?_
  split_ifs with hmk
  · subst hmk; rfl
  · simp
/-- Explicit evaluation `S_r (C z^k) = π k ‖C‖^2 r^{2k}` for `0 ≤ r < 1`. -/
theorem discAreaFunctional_const_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (C : ℂ) (k : ℕ) :
    discAreaFunctional r (fun z ↦ C * z ^ k) = Real.pi * (k : ℝ) * ‖C‖ ^ 2 * r ^ (2 * k) := by
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ C * z ^ k) (Metric.ball (0 : ℂ) 1) := by fun_prop
  rw [discAreaFunctional_eq_pi_mul_tsum hf hr0 hr1, tsum_eq_single k fun n hnk ↦ by
    rw [taylorCoeffZero_const_mul_pow C k n]; simp [hnk]]
  rw [taylorCoeffZero_const_mul_pow C k k]; simp only [ite_true]; ring

/-- Normalized circle $L^2$ mean square `(2π)⁻¹ ∫_0^{2π} ‖f(r e^{iθ})‖^2 dθ`. -/
noncomputable def circleL2NormSq (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
/-- Definitional expansion of `circleL2NormSq`. -/
theorem circleL2NormSq_def (r : ℝ) (f : ℂ → ℂ) :
    circleL2NormSq r f = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by rw [circleL2NormSq]
/-- Circle $L^2$ Parseval identity `circleL2NormSq r f = ∑_{n ≥ 0} |a_n|^2 r^{2n}` on `[0, 1)`. -/
theorem circleL2NormSq_eq_tsum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleL2NormSq r f = ∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n) := by
  rw [circleL2NormSq_def, ← tsum_norm_taylorCoeffZero_sq_mul_pow hf hr0 hr1]
/-- Littlewood $L^2$ subordination `circleL2NormSq r f ≤ circleL2NormSq r g` on `[0, 1)`. -/
theorem circleL2NormSq_le_of_isSubordinate {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleL2NormSq r f ≤ circleL2NormSq r g := by
  rw [circleL2NormSq_def, circleL2NormSq_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
  simpa only [Real.rpow_two] using h.intervalIntegral_norm_rpow_le hg zero_le_two hr0 hr1

/-- **Littlewood's Subordination Theorem (Theorem B, `0 ≤ r < 1`).** If `IsSubordinate f g`
and `g` is holomorphic on `Metric.ball (0 : ℂ) 1`, then for all `p ≥ 0` and `0 ≤ r < 1`,
`∫ θ in 0..2π, ‖f (r e^{iθ})‖^p ≤ ∫ θ in 0..2π, ‖g (r e^{iθ})‖^p`. -/
theorem intervalIntegral_norm_rpow_le_of_isSubordinate {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {p : ℝ} (hp : 0 ≤ p) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
  h.intervalIntegral_norm_rpow_le hg hp hr0 hr1

/-- **Littlewood's Subordination Theorem (Theorem B, full range `0 ≤ r ≤ 1`).** When `f` and `g`
extend continuously to `Metric.closedBall (0 : ℂ) 1` (`DiffContOnCl ℂ`) and `IsSubordinate f g`,
the `L^p` mean inequality holds for every `0 ≤ r ≤ 1` (`p ≥ 0`). -/
theorem intervalIntegral_norm_rpow_le_of_isSubordinate_of_le_one {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1)) {p : ℝ} (hp : 0 ≤ p) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p := by
  rcases eq_or_lt_of_le hr1 with rfl | hr_lt
  · simpa using h.intervalIntegral_norm_rpow_unitCircle_le hf hg hp
  · exact h.intervalIntegral_norm_rpow_le hg.differentiableOn hp hr0 hr_lt

/-- **Littlewood `L^2` Parseval subordination (`0 ≤ r ≤ 1`, extended-real form).** -/
theorem tsum_ofReal_norm_taylorCoeffZero_sq_mul_pow_le_of_isSubordinate {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑' n : ℕ, ENNReal.ofReal (‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n))) ≤
      ∑' n : ℕ, ENNReal.ofReal (‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n)) :=
  h.tsum_ofReal_norm_taylorCoeffZero_sq_mul_pow_le hg hr0 hr1

/-- **Littlewood `L^2` Parseval subordination (`0 ≤ r < 1`, real form).** -/
theorem tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_isSubordinate {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, ‖taylorCoeffZero f n‖ ^ 2 * r ^ (2 * n)) ≤
      ∑' n : ℕ, ‖taylorCoeffZero g n‖ ^ 2 * r ^ (2 * n) :=
  h.tsum_norm_taylorCoeffZero_sq_mul_pow_le hg hr0 hr1

/-- Radial Bohr majorant series `M_r f = ∑_{n ≥ 0} ‖taylorCoeffZero f n‖ r^n`. -/
noncomputable def majorantSeries (r : ℝ) (f : ℂ → ℂ) : ℝ := ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n
/-- Definitional expansion of `majorantSeries`. -/
theorem majorantSeries_def (r : ℝ) (f : ℂ → ℂ) :
    majorantSeries r f = ∑' n : ℕ, ‖taylorCoeffZero f n‖ * r ^ n := by rw [majorantSeries]
/-- At radius `0`, `majorantSeries 0 f = ‖f 0‖`. -/
@[simp] theorem majorantSeries_zero (f : ℂ → ℂ) : majorantSeries 0 f = ‖f 0‖ := by
  rw [majorantSeries_def, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]; simp
/-- Scalar homogeneity `majorantSeries r (fun z ↦ c * f z) = ‖c‖ * majorantSeries r f`. -/
theorem majorantSeries_const_mul (r : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    majorantSeries r (fun z ↦ c * f z) = ‖c‖ * majorantSeries r f := by
  rw [majorantSeries_def, majorantSeries_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [taylorCoeffZero_const_mul, norm_mul, mul_assoc]
/-- Radial monotonicity of `majorantSeries` on `[0, 1)`. -/
theorem majorantSeries_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    majorantSeries r₁ f ≤ majorantSeries r₂ f := by
  rw [majorantSeries_def, majorantSeries_def]
  exact (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf hr₁ (hr.trans_lt hr₂)).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr n) (norm_nonneg _))
    (summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf (hr₁.trans hr) hr₂)
/-- Classical Bohr inequality (`r ∈ [0, 1 / 3]`): `majorantSeries r f ≤ 1` when `‖f z‖ ≤ 1`. -/
theorem majorantSeries_le_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    majorantSeries r f ≤ 1 := by
  rw [majorantSeries_def]; exact tsum_norm_taylorCoeffZero_mul_pow_le_one hf hb hr
/-- Homogeneous Bohr inequality (`r ∈ [0, 1 / 3]`): `majorantSeries r f ≤ discSupNorm f`. -/
theorem majorantSeries_le_discSupNorm {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hbdd : BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) : majorantSeries r f ≤ discSupNorm f := by
  rw [majorantSeries_def, discSupNorm_def]
  exact tsum_norm_taylorCoeffZero_mul_pow_le_sSup hf hbdd hr
/-- Sharpness of the Bohr radius `1 / 3`: for `r ∈ (1 / 3, 1)`, some unit-disc contraction has
`1 < majorantSeries r f`. -/
theorem exists_gt_one_majorantSeries_of_lt {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧ 1 < majorantSeries r f := by
  simp_rw [majorantSeries_def]; exact exists_gt_one_tsum_norm_taylorCoeffZero_mul_pow_of_lt hr

end DiscFunctionals

/-! ### 2. Weight Ratio Infima, Weighted Quadratic Functionals, and Goluzin Ratio Bound -/

section WeightedQuadratic

/-- Tail infimum `inf_{n ≥ k} c_n / c_{n + 1}` of consecutive weight ratios starting at `k`. -/
noncomputable def weightRatioInf (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun n : ℕ ↦ c n / c (n + 1)) '' Set.Ici k)
/-- Definitional expansion of `weightRatioInf`. -/
theorem weightRatioInf_def (c : ℕ → ℝ) (k : ℕ) :
    weightRatioInf c k = sInf ((fun n : ℕ ↦ c n / c (n + 1)) '' Set.Ici k) := by rw [weightRatioInf]
/-- Nonnegative consecutive weight ratios on `Set.Ici k` ensure `BddBelow` of the ratio set. -/
theorem bddBelow_weightRatioSet {c : ℕ → ℝ} {k : ℕ} (hc : ∀ n, k ≤ n → 0 ≤ c n / c (n + 1)) :
    BddBelow ((fun n : ℕ ↦ c n / c (n + 1)) '' Set.Ici k) := by
  refine ⟨0, ?_⟩; rintro _ ⟨n, hn, rfl⟩; exact hc n (Set.mem_Ici.mp hn)
/-- Nonnegative consecutive weight ratios on `Set.Ici k` imply `0 ≤ weightRatioInf c k`. -/
theorem weightRatioInf_nonneg {c : ℕ → ℝ} {k : ℕ} (hc : ∀ n, k ≤ n → 0 ≤ c n / c (n + 1)) :
    0 ≤ weightRatioInf c k := by
  rw [weightRatioInf_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨n, hn, rfl⟩; exact hc n (Set.mem_Ici.mp hn)
/-- For `k ≤ n` and nonnegative tail ratios, `weightRatioInf c k ≤ c n / c (n + 1)`. -/
theorem weightRatioInf_le {c : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hc : ∀ m, k ≤ m → 0 ≤ c m / c (m + 1)) : weightRatioInf c k ≤ c n / c (n + 1) :=
  csInf_le (bddBelow_weightRatioSet hc) ⟨n, Set.mem_Ici.mpr hkn, rfl⟩
/-- Pointwise lower bounds on `c n / c (n + 1)` for `k ≤ n` bound `weightRatioInf c k` below. -/
theorem le_weightRatioInf {c : ℕ → ℝ} {k : ℕ} {x : ℝ} (hx : ∀ n, k ≤ n → x ≤ c n / c (n + 1)) :
    x ≤ weightRatioInf c k := by
  rw [weightRatioInf_def]
  refine le_csInf ⟨c k / c (k + 1), k, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, hn, rfl⟩; exact hx n (Set.mem_Ici.mp hn)
/-- Greatest-lower-bound characterization of `weightRatioInf` under nonnegative ratios. -/
theorem le_weightRatioInf_iff {c : ℕ → ℝ} {k : ℕ} (hc : ∀ m, k ≤ m → 0 ≤ c m / c (m + 1)) {x : ℝ} :
    x ≤ weightRatioInf c k ↔ ∀ n, k ≤ n → x ≤ c n / c (n + 1) :=
  ⟨fun hx _ hkn ↦ hx.trans (weightRatioInf_le hkn hc), le_weightRatioInf⟩
/-- Index monotonicity of `weightRatioInf`: `k₁ ≤ k₂` implies `inf_{≥ k₁} ≤ inf_{≥ k₂}`. -/
theorem weightRatioInf_mono {c : ℕ → ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hc : ∀ n, k₁ ≤ n → 0 ≤ c n / c (n + 1)) : weightRatioInf c k₁ ≤ weightRatioInf c k₂ :=
  le_weightRatioInf fun _ hn ↦ weightRatioInf_le (hk.trans hn) hc
/-- When `n ↦ c n / c (n + 1)` is non-decreasing on `Set.Ici k`, `weightRatioInf c k` equals
`c k / c (k + 1)`. -/
theorem weightRatioInf_eq_div_of_monotoneOn {c : ℕ → ℝ} {k : ℕ}
    (hmono : MonotoneOn (fun n : ℕ ↦ c n / c (n + 1)) (Set.Ici k)) :
    weightRatioInf c k = c k / c (k + 1) := by
  have hlb : ∀ n, k ≤ n → c k / c (k + 1) ≤ c n / c (n + 1) := fun n hn ↦
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hn
  refine le_antisymm ?_ (le_weightRatioInf hlb)
  rw [weightRatioInf_def]
  exact csInf_le ⟨c k / c (k + 1), by rintro _ ⟨n, hn, rfl⟩; exact hlb n (Set.mem_Ici.mp hn)⟩
    ⟨k, Set.mem_Ici.mpr le_rfl, rfl⟩

/-- Extended-real weighted quadratic functional `∑_{n ≥ 1} ENNReal.ofReal (c_n |a_n|^2 r^{2n})`. -/
noncomputable def weightedCoeffSqENNReal (c : ℕ → ℝ) (r : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (c (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)))
/-- Definitional expansion of `weightedCoeffSqENNReal`. -/
theorem weightedCoeffSqENNReal_def (c : ℕ → ℝ) (r : ℝ) (f : ℂ → ℂ) :
    weightedCoeffSqENNReal c r f =
      ∑' n : ℕ, ENNReal.ofReal (c (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) :=
  by rw [weightedCoeffSqENNReal]
/-- Real-valued weighted quadratic Taylor functional `∑_{n ≥ 1} c_n |a_n|^2 r^{2n}`. -/
noncomputable def weightedCoeffSq (c : ℕ → ℝ) (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∑' n : ℕ, c (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))
/-- Definitional expansion of `weightedCoeffSq`. -/
theorem weightedCoeffSq_def (c : ℕ → ℝ) (r : ℝ) (f : ℂ → ℂ) :
    weightedCoeffSq c r f =
      ∑' n : ℕ, c (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) := by
  rw [weightedCoeffSq]
/-- At radius `0`, `weightedCoeffSq c 0 f = 0`. -/
@[simp] theorem weightedCoeffSq_zero_left (c : ℕ → ℝ) (f : ℂ → ℂ) :
    weightedCoeffSq c 0 f = 0 := by rw [weightedCoeffSq_def]; simp
/-- `discAreaFunctional r f = π * weightedCoeffSq (fun n ↦ (n : ℝ)) r f` on `Metric.ball 0 1`. -/
theorem discAreaFunctional_eq_pi_mul_weightedCoeffSq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    discAreaFunctional r f = Real.pi * weightedCoeffSq (fun n : ℕ ↦ (n : ℝ)) r f := by
  rw [discAreaFunctional_def, weightedCoeffSq_def]
  exact setIntegral_ball_norm_deriv_sq_eq_tsum_succ hf hr0 hr1

private lemma taylorCoeffZero_add_const_mul_pow_of_one_le (C₀ C₁ : ℂ) {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    taylorCoeffZero (fun z : ℂ ↦ C₀ + C₁ * z ^ k) n = if n = k then C₁ else 0 := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 0 then C₀ else if m = k then C₁ else 0) * z ^ m)
        (C₀ + C₁ * z ^ k) := fun z _ ↦ by
    have hs : HasSum (fun m : ℕ ↦ (if m = 0 then C₀ else if m = k then C₁ else 0) * z ^ m)
        (∑ m ∈ ({0, k} : Finset ℕ),
          (if m = 0 then C₀ else if m = k then C₁ else 0) * z ^ m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; simp [hm.1, hm.2]
    have hval : ∑ m ∈ ({0, k} : Finset ℕ),
        (if m = 0 then C₀ else if m = k then C₁ else 0) * z ^ m = C₀ + C₁ * z ^ k := by
      rw [Finset.sum_pair hk0.symm]; simp [hk0]
    rwa [hval] at hs
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]; simp [hn0]
/-- Finite-support summability of `weightedCoeffSq` on `z ↦ C₀ + C₁ * z ^ k` (`1 ≤ k`). -/
theorem summable_weightedCoeffSq_add_const_mul_pow (c : ℕ → ℝ) (r : ℝ) (C₀ C₁ : ℂ) {k : ℕ}
    (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ c (n + 1) *
      ‖taylorCoeffZero (fun z ↦ C₀ + C₁ * z ^ k) (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := by
  refine summable_of_ne_finset_zero (s := {k - 1}) fun n hn ↦ ?_
  have hnk : n + 1 ≠ k := by simp only [Finset.mem_singleton] at hn; omega
  rw [taylorCoeffZero_add_const_mul_pow_of_one_le C₀ C₁ hk (by omega)]; simp [hnk]
/-- Evaluation `weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z ^ k) = c k * ‖C₁‖^2 * r^{2k}` (`1 ≤ k`). -/
theorem weightedCoeffSq_add_const_mul_pow (c : ℕ → ℝ) (r : ℝ) (C₀ C₁ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z ^ k) = c k * ‖C₁‖ ^ 2 * r ^ (2 * k) := by
  rw [weightedCoeffSq_def, tsum_eq_single (k - 1) fun n hnk ↦ by
    have hne : n + 1 ≠ k := by omega
    rw [taylorCoeffZero_add_const_mul_pow_of_one_le C₀ C₁ hk (by omega)]; simp [hne]]
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq, taylorCoeffZero_add_const_mul_pow_of_one_le C₀ C₁ hk hk]; simp

private lemma iteratedDeriv_comp_const_mul (u : ℂ) (g : ℂ → ℂ) :
    ∀ (n : ℕ) (z : ℂ), iteratedDeriv n (fun w ↦ g (u * w)) z = u ^ n * iteratedDeriv n g (u * z)
  | 0, _ => by simp
  | n + 1, z => by
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun w ↦ g (u * w)) =
        fun w ↦ u ^ n * iteratedDeriv n g (u * w) from
      funext (iteratedDeriv_comp_const_mul u g n),
      deriv_const_mul_field, deriv_comp_mul_left, iteratedDeriv_succ]
    ring
private lemma norm_taylorCoeffZero_comp_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (g : ℂ → ℂ)
    (n : ℕ) : ‖taylorCoeffZero (fun z ↦ g (u * z)) n‖ = ‖taylorCoeffZero g n‖ := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_comp_const_mul, mul_zero,
    mul_div_assoc, norm_mul, norm_pow, hu, one_pow, one_mul]
/-- Rotational invariance of `weightedCoeffSqENNReal` under `z ↦ g (u * z)` (`‖u‖ = 1`). -/
theorem weightedCoeffSqENNReal_comp_mul_of_norm_eq_one (c : ℕ → ℝ) (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1)
    (g : ℂ → ℂ) :
    weightedCoeffSqENNReal c r (fun z ↦ g (u * z)) = weightedCoeffSqENNReal c r g := by
  rw [weightedCoeffSqENNReal_def, weightedCoeffSqENNReal_def]
  exact tsum_congr fun _ ↦ by rw [norm_taylorCoeffZero_comp_mul_of_norm_eq_one hu]
/-- Rotational invariance of `weightedCoeffSq` under `z ↦ g (u * z)` (`‖u‖ = 1`). -/
theorem weightedCoeffSq_comp_mul_of_norm_eq_one (c : ℕ → ℝ) (r : ℝ) {u : ℂ} (hu : ‖u‖ = 1)
    (g : ℂ → ℂ) : weightedCoeffSq c r (fun z ↦ g (u * z)) = weightedCoeffSq c r g := by
  rw [weightedCoeffSq_def, weightedCoeffSq_def]
  exact tsum_congr fun _ ↦ by rw [norm_taylorCoeffZero_comp_mul_of_norm_eq_one hu]
private lemma isSubordinate_comp_mul_of_norm_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) (g : ℂ → ℂ) :
    IsSubordinate (fun z ↦ g (u * z)) g := by
  refine isSubordinate_iff.mpr ⟨fun z ↦ u * z, isSchwarzMap_iff.mpr ⟨by fun_prop, fun z hz ↦ ?_,
    mul_zero u⟩, fun _ _ ↦ rfl⟩
  rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hu).trans_lt hz

private lemma antitoneOn_Ici_of_succ_le {w : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ n, k ≤ n → w (n + 1) ≤ w n) : AntitoneOn w (Set.Ici k) := by
  have haux : ∀ {a b : ℕ}, k ≤ a → a ≤ b → w b ≤ w a := by
    intro a b hka hab
    induction hab with
    | refl => exact le_rfl
    | @step m ham ih => exact (hstep m (hka.trans ham)).trans ih
  exact fun _ ha _ _ hab ↦ haux (Set.mem_Ici.mp ha) hab
private lemma antitoneOn_mul_pow_of_le_weightRatioInf {c : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hc : ∀ n, 1 ≤ n → 0 < c n) {r : ℝ} (hr0 : 0 ≤ r) (hhi : r ^ 2 ≤ weightRatioInf c k) :
    AntitoneOn (fun n : ℕ ↦ c n * r ^ (2 * n)) (Set.Ici k) := by
  refine antitoneOn_Ici_of_succ_le fun n hkn ↦ ?_
  have hc_nn : ∀ m, k ≤ m → 0 ≤ c m / c (m + 1) := fun m hm ↦
    div_nonneg (hc m (hk.trans hm)).le (hc (m + 1) (by omega)).le
  have hmul : c (n + 1) * r ^ 2 ≤ c n := by
    linarith [(le_div_iff₀ (hc (n + 1) (by omega))).mp (hhi.trans (weightRatioInf_le hkn hc_nn))]
  calc c (n + 1) * r ^ (2 * (n + 1)) = (c (n + 1) * r ^ 2) * r ^ (2 * n) := by ring
    _ ≤ c n * r ^ (2 * n) := mul_le_mul_of_nonneg_right hmul (pow_nonneg hr0 (2 * n))

/-- **Goluzin's Weighted Subordination Theorem (Theorem C, `ℝ≥0∞` form).** If `IsSubordinate f g`,
`g` is holomorphic on `Metric.ball (0 : ℂ) 1`, and `w : ℕ → ℝ` is nonnegative and antitone on
`Set.Ici 1`, then `∑' n, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2)` is at most
`∑' n, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)`. -/
theorem goluzin_tsum_ofReal_le {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {w : ℕ → ℝ}
    (hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n) (hw_anti : AntitoneOn w (Set.Ici 1)) :
    (∑' n : ℕ, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2)) ≤
      ∑' n : ℕ, ENNReal.ofReal (w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2) :=
  h.tsum_ofReal_mul_norm_taylorCoeffZero_sq_le hg hw_nn hw_anti

/-- **Goluzin's Weighted Subordination Theorem (Theorem C, `ℝ` form).** -/
theorem goluzin_tsum_le {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {w : ℕ → ℝ}
    (hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n) (hw_anti : AntitoneOn w (Set.Ici 1))
    (hsum : Summable (fun n : ℕ ↦ w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2)) :
    (∑' n : ℕ, w (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2) ≤
      ∑' n : ℕ, w (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 :=
  h.tsum_mul_norm_taylorCoeffZero_sq_le hg hw_nn hw_anti hsum

/-- Extended-real Goluzin ratio subordination inequality when `r ^ 2 ≤ weightRatioInf c 1`. -/
theorem weightedCoeffSqENNReal_le_of_isSubordinate {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ n → 0 < c n) {r : ℝ} (hr0 : 0 ≤ r) (hhi : r ^ 2 ≤ weightRatioInf c 1) :
    weightedCoeffSqENNReal c r f ≤ weightedCoeffSqENNReal c r g := by
  rw [weightedCoeffSqENNReal_def, weightedCoeffSqENNReal_def]
  simpa only [mul_assoc, mul_comm (r ^ _)] using h.tsum_ofReal_mul_norm_taylorCoeffZero_sq_le hg
    (fun n hn ↦ mul_nonneg (hc n hn).le (pow_nonneg hr0 (2 * n)))
    (antitoneOn_mul_pow_of_le_weightRatioInf le_rfl hc hr0 hhi)
/-- Summability transfer for `weightedCoeffSq` whenever `r ^ 2 ≤ weightRatioInf c 1`. -/
theorem summable_weightedCoeffSq_of_isSubordinate {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ n → 0 < c n) {r : ℝ} (hr0 : 0 ≤ r) (hhi : r ^ 2 ≤ weightRatioInf c 1)
    (hsum : Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)))) :
    Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := by
  simpa only [mul_assoc, mul_comm (r ^ _)] using h.summable_mul_norm_taylorCoeffZero_sq hg
    (fun n hn ↦ mul_nonneg (hc n hn).le (pow_nonneg hr0 (2 * n)))
    (antitoneOn_mul_pow_of_le_weightRatioInf le_rfl hc hr0 hhi)
    (by simpa only [mul_assoc, mul_comm (r ^ _)] using hsum)
/-- Real-valued Goluzin ratio subordination inequality (`Proposition 1`, corrected
RHS `|b_n|^2` vs source typo `|a_n|^2`) when `r ^ 2 ≤ weightRatioInf c 1`. -/
theorem weightedCoeffSq_le_of_isSubordinate {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ n → 0 < c n) {r : ℝ} (hr0 : 0 ≤ r) (hhi : r ^ 2 ≤ weightRatioInf c 1)
    (hsum : Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)))) :
    weightedCoeffSq c r f ≤ weightedCoeffSq c r g := by
  rw [weightedCoeffSq_def, weightedCoeffSq_def]
  simpa only [mul_assoc, mul_comm (r ^ _)] using h.tsum_mul_norm_taylorCoeffZero_sq_le hg
    (fun n hn ↦ mul_nonneg (hc n hn).le (pow_nonneg hr0 (2 * n)))
    (antitoneOn_mul_pow_of_le_weightRatioInf le_rfl hc hr0 hhi)
    (by simpa only [mul_assoc, mul_comm (r ^ _)] using hsum)

end WeightedQuadratic

/-! ### 3. Subordinate Ratio Supremum $G(r)$ and Generalized Reich Majorization -/

section SubordinateWeightSup

/-- Supremum `G(r) = sup_{f ≺ g} (weightedCoeffSq c r f / weightedCoeffSq c r g)` over pairs on
`Metric.ball (0 : ℂ) 1` with `g` holomorphic, `IsSubordinate f g`, and positive summable
denominator `weightedCoeffSq c r g`. -/
noncomputable def subordinateWeightSup (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  sSup { q : ℝ | ∃ f g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧ IsSubordinate f g ∧
    Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ∧
    0 < weightedCoeffSq c r g ∧ q = weightedCoeffSq c r f / weightedCoeffSq c r g }
/-- Definitional expansion of `subordinateWeightSup`. -/
theorem subordinateWeightSup_def (c : ℕ → ℝ) (r : ℝ) :
    subordinateWeightSup c r =
      sSup { q : ℝ | ∃ f g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧ IsSubordinate f g ∧
        Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ∧
        0 < weightedCoeffSq c r g ∧ q = weightedCoeffSq c r f / weightedCoeffSq c r g } := by
  rw [subordinateWeightSup]

private def reichAuxWeight (c : ℕ → ℝ) (r : ℝ) (s n : ℕ) : ℝ :=
  if n < s then c s * r ^ (2 * s) else c n * r ^ (2 * n)
private lemma reichAuxWeight_nonneg {c : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hc : ∀ n, 1 ≤ n → 0 < c n) {r : ℝ} (hr0 : 0 ≤ r) :
    ∀ n, 1 ≤ n → 0 ≤ reichAuxWeight c r s n := fun n hn ↦ by
  dsimp only [reichAuxWeight]; split_ifs
  · exact mul_nonneg (hc s hs).le (pow_nonneg hr0 (2 * s))
  · exact mul_nonneg (hc n hn).le (pow_nonneg hr0 (2 * n))
private lemma antitoneOn_reichAuxWeight {c : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hc : ∀ n, 1 ≤ n → 0 < c n) {r : ℝ} (hr0 : 0 ≤ r) (hhi : r ^ 2 ≤ weightRatioInf c s) :
    AntitoneOn (reichAuxWeight c r s) (Set.Ici 1) := by
  have htail := antitoneOn_mul_pow_of_le_weightRatioInf hs hc hr0 hhi
  refine antitoneOn_Ici_of_succ_le fun n _ ↦ ?_
  dsimp only [reichAuxWeight]
  by_cases hn1 : n + 1 < s
  · have hn : n < s := by omega
    simp [hn1, hn]
  · by_cases hn : n < s
    · have hns : n + 1 = s := by omega
      simp [hn, hns]
    · simp only [hn1, hn, ite_false]
      exact htail (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
private lemma summable_reichAuxWeight_iff {c : ℕ → ℝ} {r : ℝ} {s : ℕ} (ψ : ℂ → ℂ) :
    Summable (fun n : ℕ ↦ reichAuxWeight c r s (n + 1) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2) ↔
      Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := by
  rw [← summable_nat_add_iff (f := fun n ↦ reichAuxWeight c r s (n + 1) *
        ‖taylorCoeffZero ψ (n + 1)‖ ^ 2) s,
    ← summable_nat_add_iff (f := fun n ↦ c (n + 1) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2 *
        r ^ (2 * (n + 1))) s]
  refine summable_congr fun n ↦ ?_
  dsimp only [reichAuxWeight]; split_ifs with hlt
  · omega
  · ring
private lemma tsum_reichAuxWeight_eq {c : ℕ → ℝ} {r : ℝ} {s : ℕ} {ψ : ℂ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)))) :
    (∑' n : ℕ, reichAuxWeight c r s (n + 1) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2) =
      weightedCoeffSq c r ψ + ∑ n ∈ Finset.range (s - 1),
        (c s * r ^ (2 * s) - c (n + 1) * r ^ (2 * (n + 1))) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2 := by
  let corr : ℕ → ℝ := fun n ↦ if n < s - 1 then
    (c s * r ^ (2 * s) - c (n + 1) * r ^ (2 * (n + 1))) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2 else 0
  have hs0 : HasSum corr (∑ n ∈ Finset.range (s - 1), corr n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have hnot : ¬ n < s - 1 := Finset.mem_range.not.mp hn; simp [corr, hnot]
  have hsum_eq : ∑ n ∈ Finset.range (s - 1), corr n = ∑ n ∈ Finset.range (s - 1),
      (c s * r ^ (2 * s) - c (n + 1) * r ^ (2 * (n + 1))) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2 :=
    Finset.sum_congr rfl fun n hn ↦ by simp [corr, Finset.mem_range.mp hn]
  rw [hsum_eq] at hs0
  have hpt : (fun n : ℕ ↦ reichAuxWeight c r s (n + 1) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2) =
      fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero ψ (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) + corr n := by
    ext n; dsimp only [reichAuxWeight, corr]
    by_cases hn : n + 1 < s
    · have hn' : n < s - 1 := by omega
      simp only [hn, hn', ite_true]; ring
    · have hn' : ¬ n < s - 1 := by omega
      simp only [hn, hn', ite_false]; ring
  rw [hpt, weightedCoeffSq_def]; exact (hsum.hasSum.add hs0).tsum_eq

/-- Summability transfer for `weightedCoeffSq` on
`r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s)`. -/
theorem summable_weightedCoeffSq_of_isSubordinate_of_mem_Icc {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {s : ℕ}
    (hs : 2 ≤ s) {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s))
    (hsum : Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)))) :
    Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) :=
  (summable_reichAuxWeight_iff f).mp <|
    h.summable_mul_norm_taylorCoeffZero_sq hg (reichAuxWeight_nonneg (by omega) hc hr0)
      (antitoneOn_reichAuxWeight (by omega) hc hr0 hr.2) ((summable_reichAuxWeight_iff g).mpr hsum)

/-- Unnormalized generalized Reich subordination inequality (`0 < c 1` arbitrary): under
`c 1 * r ^ 2 ≤ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s)` (`1 ≤ n < s`) and
`r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s)`,
`weightedCoeffSq c r f ≤ (c s / c 1) * r ^ (2 * s - 2) * weightedCoeffSq c r g`. -/
theorem weightedCoeffSq_le_div_mul_of_isSubordinate {f g : ℂ → ℂ}
    (h : IsSubordinate f g) (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {s : ℕ}
    (hs : 2 ≤ s) {r : ℝ} (hr0 : 0 ≤ r) {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n)
    (hcond : ∀ n, 1 ≤ n → n < s → c 1 * r ^ 2 ≤ c n * r ^ (2 * n) ∧
      c n * r ^ (2 * n) ≤ c s * r ^ (2 * s))
    (hr : r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s))
    (hsum : Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)))) :
    weightedCoeffSq c r f ≤ (c s / c 1) * r ^ (2 * s - 2) * weightedCoeffSq c r g := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [zero_pow (by omega : 2 * s - 2 ≠ 0)]
  have hs1 : 1 ≤ s := by omega
  have hsum_f := summable_weightedCoeffSq_of_isSubordinate_of_mem_Icc h hg hs hc hr_pos.le hr hsum
  have hgol := h.tsum_mul_norm_taylorCoeffZero_sq_le hg (reichAuxWeight_nonneg hs1 hc hr_pos.le)
    (antitoneOn_reichAuxWeight hs1 hc hr_pos.le hr.2) ((summable_reichAuxWeight_iff g).mpr hsum)
  rw [tsum_reichAuxWeight_eq hsum_f, tsum_reichAuxWeight_eq hsum] at hgol
  have hdrop_f : 0 ≤ ∑ n ∈ Finset.range (s - 1),
      (c s * r ^ (2 * s) - c (n + 1) * r ^ (2 * (n + 1))) * ‖taylorCoeffZero f (n + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun n hn ↦ mul_nonneg
      (sub_nonneg.mpr (hcond (n + 1) (by omega) (by simp only [Finset.mem_range] at hn; omega)).2)
      (sq_nonneg _)
  have hc1_pos : 0 < c 1 := hc 1 le_rfl
  have hr_pow : r ^ (2 * s) = r ^ (2 * s - 2) * r ^ 2 := by rw [← pow_add]; congr 1; omega
  have hfactor_ge : 0 ≤ (c s / c 1) * r ^ (2 * s - 2) - 1 := by
    have h1s := (hcond 1 le_rfl (by omega)).2; rw [pow_two, hr_pow] at h1s
    have hpos : 0 < c 1 * (r * r) := by positivity
    have hdiv : 1 ≤ (c s / c 1) * r ^ (2 * s - 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc1_pos]; nlinarith
    linarith
  have hterm_le : ∀ n ∈ Finset.range (s - 1),
      (c s * r ^ (2 * s) - c (n + 1) * r ^ (2 * (n + 1))) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 ≤
        ((c s / c 1) * r ^ (2 * s - 2) - 1) *
          (c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) := fun n hn ↦ by
    have hlo_n := (hcond (n + 1) (by omega) (by simp only [Finset.mem_range] at hn; omega)).1
    have hcs_nn : 0 ≤ (c s / c 1) * r ^ (2 * s - 2) :=
      mul_nonneg (div_nonneg (hc s hs1).le hc1_pos.le) (pow_nonneg hr_pos.le _)
    have hrem_nn : 0 ≤ (c s / c 1) * r ^ (2 * s - 2) *
        (c (n + 1) * r ^ (2 * (n + 1)) - c 1 * r ^ 2) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 :=
      mul_nonneg (mul_nonneg hcs_nn (sub_nonneg.mpr hlo_n)) (sq_nonneg _)
    have hid : (c s * r ^ (2 * s) - c (n + 1) * r ^ (2 * (n + 1))) *
        ‖taylorCoeffZero g (n + 1)‖ ^ 2 = ((c s / c 1) * r ^ (2 * s - 2) - 1) *
          (c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) -
        (c s / c 1) * r ^ (2 * s - 2) *
          (c (n + 1) * r ^ (2 * (n + 1)) - c 1 * r ^ 2) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 := by
      rw [hr_pow]; field_simp [hc1_pos.ne']; ring
    linarith
  have hpart_le : ∑ n ∈ Finset.range (s - 1),
      c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) ≤ weightedCoeffSq c r g := by
    rw [weightedCoeffSq_def]; exact hsum.sum_le_tsum _ fun n _ ↦
      mul_nonneg (mul_nonneg (hc (n + 1) (by omega)).le (sq_nonneg _)) (pow_nonneg hr_pos.le _)
  have hfin_le : ∑ n ∈ Finset.range (s - 1),
      (c s * r ^ (2 * s) - c (n + 1) * r ^ (2 * (n + 1))) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 ≤
      ((c s / c 1) * r ^ (2 * s - 2) - 1) * weightedCoeffSq c r g :=
    (Finset.sum_le_sum hterm_le).trans <| by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hpart_le hfactor_ge
  linarith
/-- Normalized generalized Reich subordination inequality (`c 1 = 1`) on the `s`-th ratio interval:
`weightedCoeffSq c r f ≤ c s * r ^ (2 * s - 2) * weightedCoeffSq c r g`. -/
theorem weightedCoeffSq_le_mul_of_isSubordinate {f g : ℂ → ℂ} (h : IsSubordinate f g)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {s : ℕ} (hs : 2 ≤ s) {r : ℝ} (hr0 : 0 ≤ r)
    {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1)
    (hcond : ∀ n, 1 ≤ n → n < s → r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s))
    (hr : r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s))
    (hsum : Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)))) :
    weightedCoeffSq c r f ≤ c s * r ^ (2 * s - 2) * weightedCoeffSq c r g := by
  simpa only [hc1, div_one] using weightedCoeffSq_le_div_mul_of_isSubordinate h hg hs hr0 hc
    (fun n hn1 hns ↦ by simpa only [hc1, one_mul] using hcond n hn1 hns) hr hsum

/-- Subordination of `z ↦ C₀ + e^{iφ} C₁ z^k` (`1 ≤ k`) to `z ↦ C₀ + C₁ z`. -/
theorem isSubordinate_add_exp_mul_pow (C₀ C₁ : ℂ) (φ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    IsSubordinate (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ k)
      (fun z ↦ C₀ + C₁ * z) := by
  refine isSubordinate_iff.mpr ⟨fun z ↦ Complex.exp ((φ : ℂ) * Complex.I) * z ^ k,
    isSchwarzMap_iff.mpr ⟨by fun_prop, fun z hz ↦ ?_, by simp [zero_pow (by omega : k ≠ 0)]⟩,
    fun z _ ↦ by dsimp only [Function.comp_apply]; ring⟩
  rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
private lemma weightedCoeffSq_div_add_exp_mul_pow {c : ℕ → ℝ} (hc1 : c 1 = 1) {r : ℝ} (hr : 0 < r)
    (C₀ : ℂ) {C₁ : ℂ} (hC₁ : C₁ ≠ 0) (φ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    weightedCoeffSq c r (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ k) /
      weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z) = c k * r ^ (2 * k - 2) := by
  have hg_eq : (fun z : ℂ ↦ C₀ + C₁ * z) = fun z : ℂ ↦ C₀ + C₁ * z ^ 1 := by ext z; simp
  have hf_eq : (fun z : ℂ ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ k) =
      fun z : ℂ ↦ C₀ + (Complex.exp ((φ : ℂ) * Complex.I) * C₁) * z ^ k := by ext z; ring
  rw [hg_eq, hf_eq, weightedCoeffSq_add_const_mul_pow c r C₀ _ hk,
    weightedCoeffSq_add_const_mul_pow c r C₀ C₁ le_rfl, hc1, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  have hr_pow : r ^ (2 * k) = r ^ (2 * k - 2) * r ^ (2 * 1) := by rw [← pow_add]; congr 1; omega
  have hC₁_ne : ‖C₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hC₁)
  have hr2_ne : r ^ (2 * 1) ≠ 0 := pow_ne_zero 2 hr.ne'
  rw [hr_pow]; field_simp [hC₁_ne, hr2_ne]

/-- Exact formula `subordinateWeightSup c r = c s * r ^ (2 * s - 2)` on
`r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s)` (`2 ≤ s`, `0 ≤ r`, `c 1 = 1`). -/
theorem subordinateWeightSup_eq {s : ℕ} (hs : 2 ≤ s) {r : ℝ} (hr0 : 0 ≤ r) {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1)
    (hcond : ∀ n, 1 ≤ n → n < s → r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s))
    (hr : r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s)) :
    subordinateWeightSup c r = c s * r ^ (2 * s - 2) := by
  rw [subordinateWeightSup_def]
  set S : Set ℝ := { q : ℝ | ∃ f g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
    IsSubordinate f g ∧ Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1))) ∧ 0 < weightedCoeffSq c r g ∧
    q = weightedCoeffSq c r f / weightedCoeffSq c r g }
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hemp : S = ∅ := by ext q; simp [S]
    rw [hemp, Real.sSup_empty, zero_pow (by omega : 2 * s - 2 ≠ 0), mul_zero]
  · have hub : ∀ q ∈ S, q ≤ c s * r ^ (2 * s - 2) := by
      rintro _ ⟨f, g, hg, hsub, hsum, hg_pos, rfl⟩
      exact (div_le_iff₀ hg_pos).mpr
        (weightedCoeffSq_le_mul_of_isSubordinate hsub hg hs hr_pos.le hc hc1 hcond hr hsum)
    have hmem : c s * r ^ (2 * s - 2) ∈ S := by
      have hg_eq : (fun z : ℂ ↦ 0 + (1 : ℂ) * z) = fun z : ℂ ↦ 0 + (1 : ℂ) * z ^ 1 := by ext z; simp
      refine ⟨fun z ↦ 0 + Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * 1 * z ^ s,
        fun z ↦ 0 + 1 * z, by fun_prop, isSubordinate_add_exp_mul_pow 0 1 0 (by omega), ?_, ?_,
        (weightedCoeffSq_div_add_exp_mul_pow hc1 hr_pos 0 one_ne_zero 0 (by omega)).symm⟩
      · rw [hg_eq]; exact summable_weightedCoeffSq_add_const_mul_pow c r 0 1 le_rfl
      · rw [hg_eq, weightedCoeffSq_add_const_mul_pow c r 0 1 le_rfl, hc1]; norm_num; positivity
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨c s * r ^ (2 * s - 2), hub⟩ hmem)
/-- On `0 < r` and `r ^ 2 ≤ weightRatioInf c 1`, `subordinateWeightSup c r = 1`. -/
theorem subordinateWeightSup_eq_one {r : ℝ} (hr : 0 < r) {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ n → 0 < c n) (hhi : r ^ 2 ≤ weightRatioInf c 1) :
    subordinateWeightSup c r = 1 := by
  rw [subordinateWeightSup_def]
  set S : Set ℝ := { q : ℝ | ∃ f g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
    IsSubordinate f g ∧ Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1))) ∧ 0 < weightedCoeffSq c r g ∧
    q = weightedCoeffSq c r f / weightedCoeffSq c r g }
  have hub : ∀ q ∈ S, q ≤ 1 := by
    rintro _ ⟨f, g, hg, hsub, hsum, hg_pos, rfl⟩
    exact (div_le_one hg_pos).mpr (weightedCoeffSq_le_of_isSubordinate hsub hg hc hr.le hhi hsum)
  have hmem : (1 : ℝ) ∈ S := by
    have hg_pos : 0 < weightedCoeffSq c r (fun z ↦ 0 + (1 : ℂ) * z ^ 1) := by
      rw [weightedCoeffSq_add_const_mul_pow c r 0 1 le_rfl, norm_one]
      exact mul_pos (by simpa using hc 1 le_rfl) (pow_pos hr 2)
    exact ⟨_, _, by fun_prop, IsSubordinate.refl _,
      summable_weightedCoeffSq_add_const_mul_pow c r 0 1 le_rfl, hg_pos, (div_self hg_pos.ne').symm⟩
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem)

/-- Precomposition by a rotation `z ↦ e^{iφ} z` (`φ : ℝ`) yields a function subordinate to `g`. -/
theorem isSubordinate_comp_exp_mul_I (φ : ℝ) (g : ℂ → ℂ) :
    IsSubordinate (fun z ↦ g (Complex.exp ((φ : ℂ) * Complex.I) * z)) g :=
  isSubordinate_comp_mul_of_norm_le_one (Complex.norm_exp_ofReal_mul_I φ).le g
/-- Extremal attainment on `r ^ 2 ≤ weightRatioInf c 1` by any rotated map `f(z) = g(e^{iφ} z)`. -/
theorem subordinateWeightSup_attained_rot {r : ℝ} (hr : 0 < r) {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ n → 0 < c n) (hhi : r ^ 2 ≤ weightRatioInf c 1) (φ : ℝ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ c (n + 1) * ‖taylorCoeffZero g (n + 1)‖ ^ 2 *
      r ^ (2 * (n + 1)))) (hg_pos : 0 < weightedCoeffSq c r g) :
    IsSubordinate (fun z ↦ g (Complex.exp ((φ : ℂ) * Complex.I) * z)) g ∧
      DifferentiableOn ℂ (fun z ↦ g (Complex.exp ((φ : ℂ) * Complex.I) * z))
        (Metric.ball (0 : ℂ) 1) ∧
      Summable (fun n : ℕ ↦ c (n + 1) *
        ‖taylorCoeffZero (fun z ↦ g (Complex.exp ((φ : ℂ) * Complex.I) * z)) (n + 1)‖ ^ 2 *
          r ^ (2 * (n + 1))) ∧
      weightedCoeffSq c r (fun z ↦ g (Complex.exp ((φ : ℂ) * Complex.I) * z)) /
        weightedCoeffSq c r g = subordinateWeightSup c r := by
  have hsub := isSubordinate_comp_exp_mul_I φ g
  refine ⟨hsub, hsub.differentiableOn hg,
    summable_weightedCoeffSq_of_isSubordinate hsub hg hc hr.le hhi hsum, ?_⟩
  rw [weightedCoeffSq_comp_mul_of_norm_eq_one c r (Complex.norm_exp_ofReal_mul_I φ) g,
    div_self hg_pos.ne', subordinateWeightSup_eq_one hr hc hhi]
/-- Quadratic extremal attainment at `r ^ 2 = weightRatioInf c 1` when `c 1 = 1` and
`1 ≤ c 2 * r ^ 2` by `g(z) = C₀ + C₁ z` and `f(z) = C₀ + e^{iφ} C₁ z^2` (`C₁ ≠ 0`). -/
theorem weightedCoeffSq_div_eq_subordinateWeightSup_two {r : ℝ} (hr : 0 < r) {c : ℕ → ℝ}
    (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1) (hreq : r ^ 2 = weightRatioInf c 1)
    (hc2 : 1 ≤ c 2 * r ^ 2) (C₀ : ℂ) {C₁ : ℂ} (hC₁ : C₁ ≠ 0) (φ : ℝ) :
    IsSubordinate (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ 2)
        (fun z ↦ C₀ + C₁ * z) ∧
      weightedCoeffSq c r (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ 2) /
        weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z) = subordinateWeightSup c r := by
  refine ⟨isSubordinate_add_exp_mul_pow C₀ C₁ φ (by omega), ?_⟩
  rw [weightedCoeffSq_div_add_exp_mul_pow hc1 hr C₀ hC₁ φ (by omega),
    subordinateWeightSup_eq_one hr hc hreq.le, show 2 * 2 - 2 = 2 from rfl]
  have hc_nn : ∀ m, 1 ≤ m → 0 ≤ c m / c (m + 1) := fun m hm ↦
    div_nonneg (hc m hm).le (hc (m + 1) (by omega)).le
  have hle_div : r ^ 2 ≤ c 1 / c 2 := hreq.le.trans (weightRatioInf_le le_rfl hc_nn)
  rw [hc1] at hle_div
  exact le_antisymm (by linarith [(le_div_iff₀ (hc 2 (by omega))).mp hle_div]) hc2
/-- Degree-`s` affine-monomial extremal attainment on
`r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s)` (`0 < r`, `C₁ ≠ 0`). -/
theorem weightedCoeffSq_div_eq_subordinateWeightSup {s : ℕ} (hs : 2 ≤ s) {r : ℝ} (hr0 : 0 < r)
    {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1)
    (hcond : ∀ n, 1 ≤ n → n < s → r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s))
    (hr : r ^ 2 ∈ Set.Icc (weightRatioInf c (s - 1)) (weightRatioInf c s))
    (C₀ : ℂ) {C₁ : ℂ} (hC₁ : C₁ ≠ 0) (φ : ℝ) :
    IsSubordinate (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ s)
        (fun z ↦ C₀ + C₁ * z) ∧
      weightedCoeffSq c r (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ s) /
        weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z) = subordinateWeightSup c r :=
  ⟨isSubordinate_add_exp_mul_pow C₀ C₁ φ (by omega),
    (weightedCoeffSq_div_add_exp_mul_pow hc1 hr0 C₀ hC₁ φ (by omega)).trans
      (subordinateWeightSup_eq hs hr0.le hc hc1 hcond hr).symm⟩
/-- Necessary and sufficient condition for `g(z) = C₀ + C₁ z`, `f(z) = C₀ + e^{iφ} C₁ z^{s + 1}`
(`C₁ ≠ 0`) to attain `subordinateWeightSup c r` at `r ^ 2 = weightRatioInf c s`. -/
theorem weightedCoeffSq_succ_div_eq_subordinateWeightSup_iff {s : ℕ} (hs : 2 ≤ s) {r : ℝ}
    (hr0 : 0 < r) {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1)
    (hcond : ∀ n, 1 ≤ n → n < s → r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s))
    (hlo : weightRatioInf c (s - 1) ≤ r ^ 2) (hreq : r ^ 2 = weightRatioInf c s)
    (C₀ : ℂ) {C₁ : ℂ} (hC₁ : C₁ ≠ 0) (φ : ℝ) :
    weightedCoeffSq c r (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ (s + 1)) /
        weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z) = subordinateWeightSup c r ↔
      r ^ 2 = c s / c (s + 1) := by
  rw [weightedCoeffSq_div_add_exp_mul_pow hc1 hr0 C₀ hC₁ φ (by omega),
    subordinateWeightSup_eq hs hr0.le hc hc1 hcond ⟨hlo, hreq.le⟩]
  have hexp : 2 * (s + 1) - 2 = (2 * s - 2) + 2 := by omega
  have hr_ne : r ^ (2 * s - 2) ≠ 0 := pow_ne_zero _ hr0.ne'
  have hcs1_pos : 0 < c (s + 1) := hc (s + 1) (by omega)
  rw [hexp, pow_add, show c (s + 1) * (r ^ (2 * s - 2) * r ^ 2) =
    (c (s + 1) * r ^ 2) * r ^ (2 * s - 2) by ring, mul_left_inj' hr_ne, eq_div_iff hcs1_pos.ne',
    mul_comm]
/-- Under `MonotoneOn (fun n ↦ c n / c (n + 1)) (Set.Ici 2)`, the degree-`(s + 1)` affine-monomial
pair automatically attains `subordinateWeightSup c r` at `r ^ 2 = weightRatioInf c s`. -/
theorem weightedCoeffSq_succ_div_eq_subordinateWeightSup_of_monotoneOn {s : ℕ} (hs : 2 ≤ s)
    {r : ℝ} (hr0 : 0 < r) {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1)
    (hcond : ∀ n, 1 ≤ n → n < s → r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s))
    (hlo : weightRatioInf c (s - 1) ≤ r ^ 2) (hreq : r ^ 2 = weightRatioInf c s)
    (hmono : MonotoneOn (fun n : ℕ ↦ c n / c (n + 1)) (Set.Ici 2))
    (C₀ : ℂ) {C₁ : ℂ} (hC₁ : C₁ ≠ 0) (φ : ℝ) :
    IsSubordinate (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ (s + 1))
        (fun z ↦ C₀ + C₁ * z) ∧
      weightedCoeffSq c r (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ (s + 1)) /
        weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z) = subordinateWeightSup c r := by
  refine ⟨isSubordinate_add_exp_mul_pow C₀ C₁ φ (by omega),
    (weightedCoeffSq_succ_div_eq_subordinateWeightSup_iff hs hr0 hc hc1 hcond hlo hreq C₀ hC₁ φ).mpr
      ?_⟩
  rw [hreq]; exact weightRatioInf_eq_div_of_monotoneOn (hmono.mono (Set.Ici_subset_Ici.mpr hs))

/-- Monotone-ratio sufficient criterion: if `2 ≤ s`, `0 ≤ r`, `c n > 0` (`1 ≤ n`), `c 1 = 1`,
`1 / c 2 ≤ r ^ 2`, `weightRatioInf c (s - 1) ≤ r ^ 2`, and `n ↦ c n / c (n + 1)` is non-decreasing
on `Set.Ici 2`, then `r ^ 2 ≤ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s)` for all `1 ≤ n < s`. -/
theorem cond_theorem_one_of_monotoneOn_div {s : ℕ} (hs : 2 ≤ s) {r : ℝ} (hr0 : 0 ≤ r)
    {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1) (hr2 : 1 / c 2 ≤ r ^ 2)
    (hlo : weightRatioInf c (s - 1) ≤ r ^ 2)
    (hmono : MonotoneOn (fun n : ℕ ↦ c n / c (n + 1)) (Set.Ici 2)) :
    ∀ n, 1 ≤ n → n < s → r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s) := by
  have hstep : ∀ k, 1 ≤ k → k < s → c k * r ^ (2 * k) ≤ c (k + 1) * r ^ (2 * (k + 1)) := by
    intro k hk1 hks
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hc2 : 1 ≤ r ^ 2 * c 2 := (div_le_iff₀ (hc 2 (by omega))).mp hr2
      rw [hc1, one_mul]; calc r ^ (2 * 1) = 1 * r ^ 2 := by ring
        _ ≤ (r ^ 2 * c 2) * r ^ 2 := mul_le_mul_of_nonneg_right hc2 (pow_nonneg hr0 2)
        _ = c 2 * r ^ (2 * (1 + 1)) := by ring
    · have hs2 : 2 ≤ s - 1 := by omega
      have hks' : k ≤ s - 1 := by omega
      have hinf_eq : weightRatioInf c (s - 1) = c (s - 1) / c s := by
        have h := weightRatioInf_eq_div_of_monotoneOn (hmono.mono (Set.Ici_subset_Ici.mpr hs2))
        rwa [show s - 1 + 1 = s by omega] at h
      have hk_div : c k / c (k + 1) ≤ r ^ 2 := by
        have hm := hmono (Set.mem_Ici.mpr hk2) (Set.mem_Ici.mpr hs2) hks'
        dsimp only at hm; rw [show s - 1 + 1 = s by omega] at hm; exact hm.trans (hinf_eq ▸ hlo)
      have hk_mul : c k ≤ r ^ 2 * c (k + 1) := (div_le_iff₀ (hc (k + 1) (by omega))).mp hk_div
      calc c k * r ^ (2 * k) ≤ (r ^ 2 * c (k + 1)) * r ^ (2 * k) :=
            mul_le_mul_of_nonneg_right hk_mul (pow_nonneg hr0 (2 * k))
        _ = c (k + 1) * r ^ (2 * (k + 1)) := by ring
  have hchain : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ s → c a * r ^ (2 * a) ≤ c b * r ^ (2 * b) := by
    intro a b ha1 hab hbs; induction hab with
    | refl => exact le_rfl
    | @step m ham ih => exact (ih (by omega)).trans (hstep m (ha1.trans ham) (by omega))
  exact fun n hn1 hns ↦ ⟨by simpa only [hc1, one_mul] using hchain le_rfl hn1 hns.le,
    hchain hn1 hns.le le_rfl⟩

private lemma monotone_natCast_div_succ :
    Monotone (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  intro m n hmn
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hm_pos hn_pos]; have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  push_cast; nlinarith
/-- For Reich's area weights `c n = n`, `weightRatioInf (fun n ↦ (n : ℝ)) k = k / (k + 1)`. -/
theorem weightRatioInf_natCast (k : ℕ) :
    weightRatioInf (fun n : ℕ ↦ (n : ℝ)) k = (k : ℝ) / ((k + 1 : ℕ) : ℝ) :=
  weightRatioInf_eq_div_of_monotoneOn (monotone_natCast_div_succ.monotoneOn _)
/-- Joint non-vacuity instantiation on Reich's area sequence `c n = n` for `s = 2` at `r = √(3 / 5)`
(`r ^ 2 = 3 / 5 ∈ [1 / 2, 2 / 3]`): `subordinateWeightSup (fun n ↦ (n : ℝ)) √(3 / 5) = 6 / 5`. -/
theorem subordinateWeightSup_natCast_sqrt_three_fifths :
    subordinateWeightSup (fun n : ℕ ↦ (n : ℝ)) (Real.sqrt (3 / 5)) = 6 / 5 := by
  have hr_sq : Real.sqrt (3 / 5) ^ 2 = (3 / 5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) := fun _ hn ↦ Nat.cast_pos.mpr (by omega)
  have hlo : weightRatioInf (fun n : ℕ ↦ (n : ℝ)) (2 - 1) ≤ Real.sqrt (3 / 5) ^ 2 := by
    rw [weightRatioInf_natCast, hr_sq]; norm_num
  have hhi : Real.sqrt (3 / 5) ^ 2 ≤ weightRatioInf (fun n : ℕ ↦ (n : ℝ)) 2 := by
    rw [weightRatioInf_natCast, hr_sq]; norm_num
  have hcond := cond_theorem_one_of_monotoneOn_div (s := 2) le_rfl (Real.sqrt_nonneg _) hc
    Nat.cast_one (by rw [hr_sq]; norm_num) hlo (monotone_natCast_div_succ.monotoneOn _)
  rw [subordinateWeightSup_eq (s := 2) le_rfl (Real.sqrt_nonneg _) hc Nat.cast_one hcond
    ⟨hlo, hhi⟩, show 2 * 2 - 2 = 2 from rfl, hr_sq]; norm_num

/-- Under the structural condition `r^2 ≤ c_n r^{2n} ≤ c_s r^{2s}` (`1 ≤ n < s`, `s ≥ 2`),
`1 ≤ c 2 * r ^ 2` holds automatically for `0 < r`, so `g(z) = C₀ + C₁ z` and
`f(z) = C₀ + e^{iφ} C₁ z^2` attain `subordinateWeightSup c r` at `r^2 = weightRatioInf c 1`. -/
theorem weightedCoeffSq_div_eq_subordinateWeightSup_two_of_cond {s : ℕ} (hs : 2 ≤ s) {r : ℝ}
    (hr : 0 < r) {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n) (hc1 : c 1 = 1)
    (hcond : ∀ n, 1 ≤ n → n < s →
      r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s))
    (hreq : r ^ 2 = weightRatioInf c 1) (C₀ : ℂ) {C₁ : ℂ} (hC₁ : C₁ ≠ 0) (φ : ℝ) :
    IsSubordinate (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ 2)
        (fun z ↦ C₀ + C₁ * z) ∧
      weightedCoeffSq c r (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ 2) /
        weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z) = subordinateWeightSup c r := by
  have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
  have hc2_bound : r ^ 2 ≤ c 2 * r ^ 4 := by
    rcases eq_or_lt_of_le hs with rfl | hs3
    · have h12 := (hcond 1 le_rfl (by omega)).2
      rw [hc1, one_mul, show 2 * 1 = 2 from rfl, show 2 * 2 = 4 from rfl] at h12
      exact h12
    · simpa only [show 2 * 2 = 4 from rfl] using (hcond 2 (by omega) hs3).1
  have hc2 : 1 ≤ c 2 * r ^ 2 := by nlinarith
  exact weightedCoeffSq_div_eq_subordinateWeightSup_two hr hc hc1 hreq hc2 C₀ hC₁ φ

/-- **Theorem 1(iv) erratum disproof:** at `r^2 = weightRatioInf c s`, the secondary extremal
`g(z) = C₀ + C₁ z`, `f(z) = C₀ + e^{iφ} C₁ z^{s+1}` does not in general attain
`subordinateWeightSup c r` when `weightRatioInf c s < c s / c (s + 1)`. Witness: `s = 2`,
`r = 1 / 2`, and `c = [1, 8, 16, 64, 64, ...]`. -/
theorem not_forall_succ_attains_subordinateWeightSup_at_right_endpoint :
    ¬ ∀ (s : ℕ), 2 ≤ s → ∀ (r : ℝ), 0 < r → ∀ (c : ℕ → ℝ),
      (∀ n, 1 ≤ n → 0 < c n) → c 1 = 1 →
      (∀ n, 1 ≤ n → n < s →
        r ^ 2 ≤ c n * r ^ (2 * n) ∧ c n * r ^ (2 * n) ≤ c s * r ^ (2 * s)) →
      weightRatioInf c (s - 1) ≤ r ^ 2 → r ^ 2 = weightRatioInf c s →
      ∀ (C₀ C₁ : ℂ), C₁ ≠ 0 → ∀ (φ : ℝ),
        weightedCoeffSq c r (fun z ↦ C₀ + Complex.exp ((φ : ℂ) * Complex.I) * C₁ * z ^ (s + 1)) /
          weightedCoeffSq c r (fun z ↦ C₀ + C₁ * z) = subordinateWeightSup c r := by
  intro hall
  let c : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else if n = 2 then 8 else if n = 3 then 16 else 64
  have hc_pos : ∀ n, 1 ≤ n → 0 < c n := fun n _ ↦ by
    dsimp only [c]; split_ifs <;> norm_num
  have hc_nn1 : ∀ m, 1 ≤ m → 0 ≤ c m / c (m + 1) := fun m hm ↦
    div_nonneg (hc_pos m hm).le (hc_pos (m + 1) (by omega)).le
  have hc_nn2 : ∀ m, 2 ≤ m → 0 ≤ c m / c (m + 1) := fun m hm ↦ hc_nn1 m (by omega)
  have hinf1 : weightRatioInf c 1 ≤ (1 / 2 : ℝ) ^ 2 := by
    have hle := weightRatioInf_le (c := c) (k := 1) (n := 1) le_rfl hc_nn1
    dsimp only [c] at hle; norm_num at hle; linarith
  have hinf2 : (1 / 2 : ℝ) ^ 2 = weightRatioInf c 2 := by
    refine le_antisymm ?_ ?_
    · exact le_weightRatioInf fun n hn ↦ by
        dsimp only [c]; rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | hn4
        · norm_num
        · norm_num
        · have h1 : ¬ n ≤ 1 := by omega
          have h2 : n ≠ 2 := by omega
          have h3 : n ≠ 3 := by omega
          have h1' : ¬ n + 1 ≤ 1 := by omega
          have h2' : n + 1 ≠ 2 := by omega
          have h3' : n + 1 ≠ 3 := by omega
          simp only [h1, h2, h3, h1', h2', h3', ite_false]; norm_num
    · have hle := weightRatioInf_le (c := c) (k := 2) (n := 3) (by omega) hc_nn2
      dsimp only [c] at hle; norm_num at hle; linarith
  have hcond : ∀ n, 1 ≤ n → n < 2 →
      (1 / 2 : ℝ) ^ 2 ≤ c n * (1 / 2 : ℝ) ^ (2 * n) ∧
        c n * (1 / 2 : ℝ) ^ (2 * n) ≤ c 2 * (1 / 2 : ℝ) ^ (2 * 2) := fun n hn1 hn2 ↦ by
    obtain rfl : n = 1 := by omega
    dsimp only [c]; norm_num
  have hc1 : c 1 = 1 := by simp [c]
  have heq := hall 2 le_rfl (1 / 2) (by norm_num) c hc_pos hc1 hcond hinf1 hinf2 0 1 one_ne_zero 0
  have hiff := (weightedCoeffSq_succ_div_eq_subordinateWeightSup_iff (s := 2) le_rfl
    (by norm_num : (0 : ℝ) < 1 / 2) hc_pos hc1 hcond hinf1 hinf2 0 one_ne_zero 0).mp heq
  dsimp only [c] at hiff; norm_num at hiff

end SubordinateWeightSup

end Papers.arxiv_2503_16313
