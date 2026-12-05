module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs
public import Papers.arxiv_2504_00733.DensityConvergence
public import Papers.arxiv_2504_00733.RectangleStepDensity
public import Papers.arxiv_2504_00733.Tightness
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import PaperLib.Analysis.Bochner.CramerWold

import PaperLib.Probability.Distributions.PoissonGaussianLimit
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Main Weak Convergence Theorem for Multiparameter Stochastic Integrals

Formalization of Section 3 of Xavier Bardina and Salim Boukfal,
*Weak convergence of stochastic integrals* (`arXiv:2504.00733`), proved under standard Lean
axioms:

1. **Main convergence theorem (Theorem 3.1, )**: if $\{\theta_n\}_{n \ge 1}$
   are multiparameter integration kernels on $[0, T] = \prod_{i=1}^d [0, T_i]$ whose cumulative
   integrals $\zeta_n(t) = \int_{[0, t]} \theta_n(u)\, du$ converge in finite-dimensional
   distributions to a Brownian sheet $\tilde{W}$, if $\{f_n\}_{n \ge 1}$ converges to $f$ in
   $L^{2q}([0, T])$ ($q \ge 1$), and if the uniform $L^m$-moment bound ($m > 2q$)
   $$\mathbb{E}\!\left[\left|\int_{[0, T]} g_n(u)\,\theta_n(u)\,du\right|^m\right] \le
     C \left(\int_{[0, T]} |g_n(u)|^{2q}\,du\right)^{\frac{m}{2q}}$$
   holds, then the continuous integral processes
   $X_n(t) = \int_{[0, t]} f_n(u)\,\theta_n(u)\,du$ converge in distribution in
   $C([0, T], \mathbb{R})$ to the Wiener integral process $X(t) = \int_{[0, t]} f(u)\,W(du)$
   (`tendstoInDistribution_integral_kernel_of_moment_le`).
2. **Constant-integrand specialization (Remark, line 254)**: taking $f_n = f \in L^{2q}([0, T])$
   for all $n$ yields weak convergence of $\int_{[0, \cdot]} f(u)\,\theta_n(u)\,du$ to
   $\int_{[0, \cdot]} f(u)\,W(du)$ in $C([0, T], \mathbb{R})$
   (`tendstoInDistribution_integral_kernel_const`).
3. **Convergence of moments of rectangular increments (Remark, lines 256–260)**: for every
   $0 \le s \le t \le T$ and integer $k \in \mathbb{N}$ with $k < m$, uniform $L^m$-boundedness
   gives convergence of the $k$-th moments $\mathbb{E}[(\Delta_s X_n(t))^k] \to
   \mathbb{E}[(\Delta_s X(t))^k]$, and for even $k = 2r < m$ gives the Gaussian factorial formula
   $\lim_{n \to \infty} \mathbb{E}[(\Delta_s X_n(t))^{2r}] =
   \frac{(2r)!}{2^r r!} \left(\int_{(s, t]} f(u)^2\,du\right)^r$
   (`tendsto_rectIncrement_moment_of_moment_le`,
   `tendsto_rectIncrement_even_moment_of_moment_le`).

## Main declarations

* `Papers.arxiv_2504_00733.tendstoInDistribution_integral_kernel_of_moment_le`:
  Theorem 3.1, weak convergence in $C([0, T], \mathbb{R})$ of
  $X_n(t) = \int_{[0, t]} f_n(u)\,\theta_n(u)\,du$ to $X(t) = \int_{[0, t]} f(u)\,W(du)$.
* `Papers.arxiv_2504_00733.tendstoInDistribution_integral_kernel_const`:
  Specialization to a constant integrand $f_n = f$.
* `Papers.arxiv_2504_00733.tendsto_rectIncrement_moment_of_moment_le`,
  `Papers.arxiv_2504_00733.tendsto_rectIncrement_even_moment_of_moment_le`:
  Convergence of $k$-th and even Gaussian moments of rectangular increments $\Delta_s X_n(t)$.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Theorem 3.1 (, lines 240–246, proof lines 262–324):
    `tendstoInDistribution_integral_kernel_of_moment_le`.
  * Remark on constant $f_n = f$ (line 254):
    `tendstoInDistribution_integral_kernel_const`.
  * Remark on moments of rectangular increments (lines 256–260):
    `tendsto_rectIncrement_moment_of_moment_le`,
    `tendsto_rectIncrement_even_moment_of_moment_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace ContinuousMap

namespace Papers.arxiv_2504_00733

/-! ### 1. Main Weak Convergence Theorem (Theorem 3.1) -/

section MainConvergence

private lemma rectStepSubmodule_mem_iff_exists_finset_sum {d : ℕ} (T : Fin d → ℝ)
    (p : ℝ≥0∞) {h : Lp ℝ p (boxMeasure T)} :
    h ∈ rectStepSubmodule T p ↔
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (a b : ι → Fin d → ℝ),
        (∀ k, 0 ≤ a k ∧ a k ≤ b k ∧ b k ≤ T) ∧ h = ∑ k : ι,
          c k • indicatorConstLp p (measurableSet_openClosedRect (a k) (b k))
            (measure_ne_top _ _) (1 : ℝ) := by
  refine ⟨fun hh ↦ ?_, fun ⟨ι, _, c, a, b, hab, hh⟩ ↦ hh ▸ sum_mem fun k _ ↦
    Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a k, b k, (hab k).1, (hab k).2.1, (hab k).2.2, rfl⟩)⟩
  · induction hh using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨s, t, hs, hst, htT, rfl⟩
      exact ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ s, fun _ ↦ t, fun _ ↦ ⟨hs, hst, htT⟩, by simp⟩
    | zero =>
      exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim,
        fun k ↦ Empty.elim k, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨ι₁, _, c₁, a₁, b₁, hab₁, rfl⟩; rcases ihy with ⟨ι₂, _, c₂, a₂, b₂, hab₂, rfl⟩
      exact ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim c₁ c₂, Sum.elim a₁ a₂, Sum.elim b₁ b₂,
        fun k ↦ Sum.casesOn k hab₁ hab₂, by simp [Fintype.sum_sum_type]⟩
    | smul r x _ ihx =>
      rcases ihx with ⟨ι₁, _, c₁, a₁, b₁, hab₁, rfl⟩
      exact ⟨ι₁, inferInstance, fun k ↦ r * c₁ k, a₁, b₁, hab₁, by simp [Finset.smul_sum, mul_smul]⟩

private def boxSubMeasure {d : ℕ} (T : Fin d → ℝ) : Measure (paramBox T) :=
  (boxMeasure T).comap Subtype.val

private lemma map_val_boxSubMeasure {d : ℕ} (T : Fin d → ℝ) :
    (boxSubMeasure T).map Subtype.val = boxMeasure T := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_paramBox T)
  rw [boxSubMeasure, hemb.map_comap, Subtype.range_coe, boxMeasure_def,
    Measure.restrict_restrict_of_subset Set.Subset.rfl]

private instance isFiniteMeasure_boxSubMeasure {d : ℕ} (T : Fin d → ℝ) :
    IsFiniteMeasure (boxSubMeasure T) := by
  refine ⟨?_⟩; have hemb := MeasurableEmbedding.subtype_coe (measurableSet_paramBox T)
  rw [boxSubMeasure, hemb.comap_apply, Set.image_univ, Subtype.range_coe]
  exact measure_lt_top (boxMeasure T) _

private def capRect {d : ℕ} (a b r : Fin d → ℝ) : Fin d → ℝ := fun i ↦ max (a i) (min (b i) (r i))

private lemma openClosedRect_inter_Icc_zero {d : ℕ} {a b r : Fin d → ℝ} (ha : 0 ≤ a) :
    openClosedRect a b ∩ Set.Icc (0 : Fin d → ℝ) r = openClosedRect a (capRect a b r) := by
  ext u; simp only [Set.mem_inter_iff, mem_openClosedRect_iff, Set.mem_Icc, Pi.le_def, capRect]
  refine ⟨fun ⟨hab, _, hr⟩ i ↦ ⟨(hab i).1, le_max_of_le_right (le_min (hab i).2 (hr i))⟩,
    fun h ↦ ?_⟩
  have hmin (i : Fin d) : u i ≤ min (b i) (r i) :=
    (le_max_iff.mp (h i).2).resolve_left (not_le.mpr (h i).1)
  exact ⟨fun i ↦ ⟨(h i).1, (le_min_iff.mp (hmin i)).1⟩,
    fun i ↦ (ha i).trans (h i).1.le, fun i ↦ (le_min_iff.mp (hmin i)).2⟩

private lemma indicator_openClosedRect_mul_Icc_zero {d : ℕ} {a b r : Fin d → ℝ} (ha : 0 ≤ a)
    (u : Fin d → ℝ) :
    (openClosedRect a b).indicator (fun _ ↦ (1 : ℝ)) u *
      (Set.Icc (0 : Fin d → ℝ) r).indicator (fun _ ↦ (1 : ℝ)) u =
    (openClosedRect a (capRect a b r)).indicator (fun _ ↦ (1 : ℝ)) u := by
  rw [← openClosedRect_inter_Icc_zero (r := r) ha]
  by_cases h1 : u ∈ openClosedRect a b <;>
    by_cases h2 : u ∈ Set.Icc (0 : Fin d → ℝ) r <;> simp [h1, h2]

private def truncPowBcf (k : ℕ) {R : ℝ} (hR_pos : 0 < R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ max (-(R ^ k)) (min (R ^ k) (x ^ k)), by fun_prop⟩ (2 * R ^ k) fun x y ↦ by
      have hcut (z : ℝ) : |max (-(R ^ k)) (min (R ^ k) (z ^ k))| ≤ R ^ k := by
        rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith [pow_nonneg hR_pos.le k])
          (min_le_left _ _)⟩
      rw [Real.dist_eq]
      calc |max (-(R ^ k)) (min (R ^ k) (x ^ k)) - max (-(R ^ k)) (min (R ^ k) (y ^ k))|
          ≤ |max (-(R ^ k)) (min (R ^ k) (x ^ k))| +
              |max (-(R ^ k)) (min (R ^ k) (y ^ k))| := abs_sub _ _
        _ ≤ R ^ k + R ^ k := add_le_add (hcut x) (hcut y)
        _ = 2 * R ^ k := by ring

private lemma bddContinuous_trunc_pow_err {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} {k : ℕ} {r R : ℝ} (hk_pos : (0 : ℝ) < (k : ℝ))
    (hkr : (k : ℝ) < r) (hR_pos : 0 < R)
    (hg_m : AEMeasurable g μ) (hg_r : Integrable (fun x ↦ |g x| ^ r) μ) :
    |∫ x, (g x) ^ k ∂μ - ∫ x, truncPowBcf k hR_pos (g x) ∂μ| ≤
      (2 / R ^ (r - (k : ℝ))) * ∫ x, |g x| ^ r ∂μ := by
  have hr_pos : 0 < r := hk_pos.trans hkr
  have hδ : 0 < r - (k : ℝ) := sub_pos.mpr hkr
  have hcut_bdd (x : ℝ) : |truncPowBcf k hR_pos x| ≤ R ^ k := by
    change |max (-(R ^ k)) (min (R ^ k) (x ^ k))| ≤ R ^ k
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith [pow_nonneg hR_pos.le k])
      (min_le_left _ _)⟩
  have hpt_err (x : ℝ) : |x ^ k - truncPowBcf k hR_pos x| ≤ (2 / R ^ (r - (k : ℝ))) * |x| ^ r := by
    change |x ^ k - max (-(R ^ k)) (min (R ^ k) (x ^ k))| ≤ _
    by_cases hxR : |x| ≤ R
    · have hxk_le : |x ^ k| ≤ R ^ k := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hxR k
      rw [abs_le] at hxk_le; rw [min_eq_right hxk_le.2, max_eq_right hxk_le.1, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
    · push Not at hxR
      have hRk_le : R ^ k ≤ |x| ^ k := pow_le_pow_left₀ hR_pos.le hxR.le k
      have h1_le : 1 ≤ (|x| / R) ^ (r - (k : ℝ)) :=
        Real.one_le_rpow ((one_le_div hR_pos).mpr hxR.le) hδ.le
      calc |x ^ k - max (-(R ^ k)) (min (R ^ k) (x ^ k))|
          ≤ |x ^ k| + |max (-(R ^ k)) (min (R ^ k) (x ^ k))| := abs_sub _ _
        _ ≤ |x| ^ k + R ^ k := by rw [abs_pow]; exact add_le_add_right (hcut_bdd x) _
        _ ≤ (2 * |x| ^ (k : ℝ)) * (|x| / R) ^ (r - (k : ℝ)) := by
            rw [Real.rpow_natCast]; nlinarith [show (0 : ℝ) ≤ |x| ^ k by positivity]
        _ = (2 / R ^ (r - (k : ℝ))) * (|x| ^ (k : ℝ) * |x| ^ (r - (k : ℝ))) := by
            rw [Real.div_rpow (abs_nonneg x) hR_pos.le (r - (k : ℝ))]; ring
        _ = (2 / R ^ (r - (k : ℝ))) * |x| ^ r := by
            by_cases hx0 : x = 0
            · subst hx0; exfalso; simp at hxR; linarith
            · rw [← Real.rpow_add (abs_pos.mpr hx0), add_sub_cancel]
  have hpow_i : Integrable (fun x ↦ (g x) ^ k) μ := by
    refine (integrable_norm_rpow_of_le hg_m.aestronglyMeasurable hk_pos.le hr_pos.le hkr.le
      (by simpa [Real.norm_eq_abs] using hg_r)).mono' (hg_m.pow_const k).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [Real.norm_eq_abs, Real.rpow_natCast])
  have hφ_i : Integrable (fun x ↦ truncPowBcf k hR_pos (g x)) μ :=
    (integrable_const (R ^ k)).mono'
      ((truncPowBcf k hR_pos).continuous.measurable.comp_aemeasurable hg_m).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hcut_bdd (g x))
  rw [← integral_sub hpow_i hφ_i]
  calc |∫ x, ((g x) ^ k - truncPowBcf k hR_pos (g x)) ∂μ|
      ≤ ∫ x, |(g x) ^ k - truncPowBcf k hR_pos (g x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, (2 / R ^ (r - (k : ℝ))) * |g x| ^ r ∂μ :=
        integral_mono (hpow_i.sub hφ_i).abs (hg_r.const_mul _) fun x ↦ hpt_err (g x)
    _ = (2 / R ^ (r - (k : ℝ))) * ∫ x, |g x| ^ r ∂μ := integral_const_mul _ _

private lemma tendsto_integral_pow_of_tendstoInDistribution_of_rpow_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ} {k : ℕ} {r M : ℝ} (hkr : (k : ℝ) < r) (hM : 0 ≤ M)
    (hYZ : TendstoInDistribution Y atTop Z P P')
    (hY_int : ∀ n, Integrable (fun ω ↦ |Y n ω| ^ r) (P n))
    (hY_bound : ∀ n, ∫ ω, |Y n ω| ^ r ∂(P n) ≤ M)
    (hZ_int : Integrable (fun ω' ↦ |Z ω'| ^ r) P') :
    Tendsto (fun n ↦ ∫ ω, (Y n ω) ^ k ∂(P n)) atTop (𝓝 (∫ ω', (Z ω') ^ k ∂P')) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hδ : 0 < r - (k : ℝ) := sub_pos.mpr hkr
  rw [Metric.tendsto_nhds]; intro ε hε
  let M_tot : ℝ := M + ∫ ω', |Z ω'| ^ r ∂P' + 1
  have hM_tot : 0 < M_tot := by
    have : (0 : ℝ) ≤ ∫ ω', |Z ω'| ^ r ∂P' :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hδ).eventually_gt_atTop (6 * M_tot / ε))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hR_gt : 6 * M_tot / ε < R ^ (r - (k : ℝ)) := hR₀ R (le_max_left R₀ 1)
  let φ : BoundedContinuousFunction ℝ ℝ := truncPowBcf k hR_pos
  have h_weak := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hYZ.forall_aemeasurable hYZ.aemeasurable_limit).mp hYZ) φ
  filter_upwards [Metric.tendsto_nhds.mp h_weak (ε / 3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have herr_n : |∫ ω, (Y n ω) ^ k ∂(P n) - ∫ ω, φ (Y n ω) ∂(P n)| ≤ (2 / R ^ (r - (k : ℝ))) * M :=
    (bddContinuous_trunc_pow_err hk_pos hkr hR_pos (hYZ.forall_aemeasurable n) (hY_int n)).trans
      (mul_le_mul_of_nonneg_left (hY_bound n) (by positivity))
  have herr_Z : |∫ ω', (Z ω') ^ k ∂P' - ∫ ω', φ (Z ω') ∂P'| ≤
      (2 / R ^ (r - (k : ℝ))) * ∫ ω', |Z ω'| ^ r ∂P' :=
    bddContinuous_trunc_pow_err hk_pos hkr hR_pos hYZ.aemeasurable_limit hZ_int
  have h_tail : (2 / R ^ (r - (k : ℝ))) * M +
      (2 / R ^ (r - (k : ℝ))) * ∫ ω', |Z ω'| ^ r ∂P' < ε / 3 := by
    have hmul : 6 * M_tot < ε * R ^ (r - (k : ℝ)) := by
      have h1 := (div_lt_iff₀ hε).mp hR_gt; linarith [mul_comm (R ^ (r - (k : ℝ))) ε]
    have h1 : (2 / R ^ (r - (k : ℝ))) * M + (2 / R ^ (r - (k : ℝ))) * ∫ ω', |Z ω'| ^ r ∂P' ≤
        (2 / R ^ (r - (k : ℝ))) * M_tot := by
      dsimp only [M_tot]
      have : 0 ≤ 2 / R ^ (r - (k : ℝ)) := by positivity
      nlinarith
    have h2 : (2 / R ^ (r - (k : ℝ))) * M_tot < ε / 3 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h1.trans_lt h2
  have ht1 := abs_sub_le (∫ ω, (Y n ω) ^ k ∂(P n)) (∫ ω, φ (Y n ω) ∂(P n)) (∫ ω', (Z ω') ^ k ∂P')
  have ht2 := abs_sub_le (∫ ω, φ (Y n ω) ∂(P n)) (∫ ω', φ (Z ω') ∂P') (∫ ω', (Z ω') ^ k ∂P')
  rw [abs_sub_comm (∫ ω', φ (Z ω') ∂P') (∫ ω', (Z ω') ^ k ∂P')] at ht2; linarith

private lemma ae_eq_wiener_rectIncrement {d : ℕ} {T : Fin d → ℝ} (hT : 0 ≤ T)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {Xlim : Ω' → C(paramBox T, ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf2 : MemLp f 2 (boxMeasure T))
    (hXlim : IsWienerIntegralProcess W P' (hf2.toLp f) Xlim)
    {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (fun ω' ↦ rectIncrement (extendBox hT (Xlim ω')) s t) =ᵐ[P']
      W ((hf2.indicator (measurableSet_openClosedRect s t).nullMeasurableSet).toLp
        ((openClosedRect s t).indicator f)) := by
  let f2_lp : Lp ℝ 2 (boxMeasure T) := hf2.toLp f
  let f_rect_lp : Lp ℝ 2 (boxMeasure T) :=
    (hf2.indicator (measurableSet_openClosedRect s t).nullMeasurableSet).toLp
      ((openClosedRect s t).indicator f)
  have hsum_lp :
      ∑ Jc : Finset (Fin d), ((-1 : ℝ) ^ Jc.card) • mulBoxIndicatorLp T f2_lp (rectCorner s t Jc) =
        f_rect_lp := by
    rw [Lp.ext_iff]
    have hall_fn : ∀ᵐ u ∂(boxMeasure T), ∀ Jc : Finset (Fin d),
        (((-1 : ℝ) ^ Jc.card) • mulBoxIndicatorLp T f2_lp (rectCorner s t Jc)) u =
          (-1 : ℝ) ^ Jc.card *
            (Set.Icc (0 : Fin d → ℝ) (rectCorner s t Jc)).indicator (fun _ ↦ (1 : ℝ)) u * f u := by
      rw [ae_all_iff]; intro Jc
      filter_upwards [Lp.coeFn_smul ((-1 : ℝ) ^ Jc.card)
          (mulBoxIndicatorLp T f2_lp (rectCorner s t Jc)),
        coeFn_mulBoxIndicatorLp T f2_lp (rectCorner s t Jc), hf2.coeFn_toLp] with u h1 h2 h3
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]; dsimp only [f2_lp]
      by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) (rectCorner s t Jc) <;> simp [hu, h3]
    filter_upwards [coeFn_finset_sum_lp (Finset.univ : Finset (Finset (Fin d)))
        (fun Jc ↦ ((-1 : ℝ) ^ Jc.card) • mulBoxIndicatorLp T f2_lp (rectCorner s t Jc)), hall_fn,
      (hf2.indicator (measurableSet_openClosedRect s t).nullMeasurableSet).coeFn_toLp,
      ae_restrict_mem (measurableSet_paramBox T)] with u h1 h2 h3 huT
    rw [h1, h3]; simp_rw [h2, ← Finset.sum_mul, sum_rectCorner_indicator_Icc hs hst huT.1]
    by_cases hu : u ∈ openClosedRect s t <;> simp [hu]
  filter_upwards [hXlim.ae_eq_linear_comb Finset.univ (fun Jc : Finset (Fin d) ↦ (-1 : ℝ) ^ Jc.card)
    (fun Jc ↦ ⟨rectCorner s t Jc,
      ⟨hs.trans (rectCorner_mem_Icc hst Jc).1, (rectCorner_mem_Icc hst Jc).2.trans htT⟩⟩)]
    with ω' hω'
  dsimp only [rectIncrement_def]
  have hLHS : ∑ Jc : Finset (Fin d), (-1 : ℝ) ^ Jc.card *
      extendBox hT (Xlim ω') (rectCorner s t Jc) =
      ∑ Jc : Finset (Fin d), (-1 : ℝ) ^ Jc.card * Xlim ω' ⟨rectCorner s t Jc,
        ⟨hs.trans (rectCorner_mem_Icc hst Jc).1, (rectCorner_mem_Icc hst Jc).2.trans htT⟩⟩ :=
    Finset.sum_congr rfl fun Jc _ ↦ by
      rw [extendBox_coe hT (Xlim ω') ⟨rectCorner s t Jc,
        ⟨hs.trans (rectCorner_mem_Icc hst Jc).1, (rectCorner_mem_Icc hst Jc).2.trans htT⟩⟩]
  rw [hLHS, hω']; exact congrArg (fun g ↦ W g ω') hsum_lp

private lemma norm_sq_rect_toLp {d : ℕ} {T s t : Fin d → ℝ} (hs : 0 ≤ s) (htT : t ≤ T)
    {f : (Fin d → ℝ) → ℝ} (hf2 : MemLp f 2 (boxMeasure T)) :
    ‖(hf2.indicator (measurableSet_openClosedRect s t).nullMeasurableSet).toLp
        ((openClosedRect s t).indicator f)‖ ^ 2 = ∫ u in openClosedRect s t, (f u) ^ 2 := by
  have hmind := hf2.indicator (measurableSet_openClosedRect s t).nullMeasurableSet
  have hsq : (fun x ↦ (openClosedRect s t).indicator f x ^ 2) =
      (openClosedRect s t).indicator (fun u ↦ f u ^ 2) := by
    ext u; by_cases hu : u ∈ openClosedRect s t <;> simp [hu]
  rw [Lp.norm_toLp, hmind.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num [Real.norm_eq_abs, sq_abs]
  rw [hsq, integral_indicator (measurableSet_openClosedRect s t), boxMeasure_def,
    Measure.restrict_restrict_of_subset (openClosedRect_subset_paramBox hs htT)]

end MainConvergence

/-! ### 4. Main Weak Convergence Theorem (Theorem 3.1) and Increment Moments -/

section MainTheorems

variable {d : ℕ} {T : Fin d → ℝ} (hT : 0 ≤ T) {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (hm : 2 * q < (m : ℝ))
  {C : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : MemLp f (ENNReal.ofReal (2 * q)) (boxMeasure T))
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {Wtilde Xlim : Ω' → C(paramBox T, ℝ)}
  (hWtilde : IsBrownianSheet W P' Wtilde)
  (hXlim : IsWienerIntegralProcess W P'
    (MemLp.toLp f (hf.mono_exponent (two_le_ofReal_two_mul hq))) Xlim)
  {θ : (n : ℕ) → (Fin d → ℝ) → Ω n → ℝ} {ζ : (n : ℕ) → (Fin d → ℝ) → Ω n → ℝ}
  {X : (n : ℕ) → Ω n → C(paramBox T, ℝ)}
  (hX_meas : ∀ n, Measurable (X n)) (hXlim_meas : Measurable Xlim)
  (hθ_meas : ∀ n, Measurable (Function.uncurry (θ n)))
  (hζ_eq : ∀ n (t : Fin d → ℝ) ω, ζ n t ω = ∫ u in Set.Icc (0 : Fin d → ℝ) t, θ n u ω)
  (hθ_int : ∀ (n : ℕ) (g : (Fin d → ℝ) → ℝ),
    MemLp g (ENNReal.ofReal (2 * q)) (boxMeasure T) →
    ∀ ω, IntegrableOn (fun u ↦ g u * θ n u ω) (paramBox T) volume)
  (hmom_int : ∀ (n : ℕ) (gn : ℕ → (Fin d → ℝ) → ℝ),
    (∀ k, MemLp (gn k) (ENNReal.ofReal (2 * q)) (boxMeasure T)) →
    Integrable (fun ω ↦ |∫ u in paramBox T, gn n u * θ n u ω| ^ m) (P n))
  (hmom : ∀ (n : ℕ) (gn : ℕ → (Fin d → ℝ) → ℝ),
    (∀ k, MemLp (gn k) (ENNReal.ofReal (2 * q)) (boxMeasure T)) →
    ∫ ω, |∫ u in paramBox T, gn n u * θ n u ω| ^ m ∂(P n) ≤
      C * (∫ u in paramBox T, |gn n u| ^ (2 * q)) ^ ((m : ℝ) / (2 * q)))
  (hζ_fdd : ∀ K : Finset (paramBox T), TendstoInDistribution
    (fun n ω (t : K) ↦ ζ n t.1 ω) atTop (fun ω' (t : K) ↦ Wtilde ω' t) P P')
  {fn : ℕ → (Fin d → ℝ) → ℝ} (hfn : ∀ n, MemLp (fn n) (ENNReal.ofReal (2 * q)) (boxMeasure T))
  (hfn_tendsto : Tendsto (fun n ↦ eLpNorm (fn n - f) (ENNReal.ofReal (2 * q)) (boxMeasure T))
    atTop (𝓝 0))
  (hX_eq : ∀ n ω (t : paramBox T),
    X n ω t = ∫ u in Set.Icc (0 : Fin d → ℝ) t.1, fn n u * θ n u ω)

include hT hq hm hf hWtilde hXlim hX_meas hXlim_meas hθ_meas hζ_eq hθ_int hmom_int hmom hζ_fdd
  hfn hfn_tendsto hX_eq

omit hWtilde hXlim hXlim_meas hθ_meas hζ_eq hζ_fdd in
private lemma isTight_of_kernel_moment_le :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) := by
  let p : ℝ := 2 * q
  have hp2 : 2 ≤ p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  let β : ℝ := (m : ℝ) / p
  have hβ : 1 < β := (one_lt_div hp_pos).mpr hm
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hm_pos : (0 : ℝ) < (m : ℝ) := hp_pos.trans hm
  let C_pos : ℝ := max C 1
  have hC_pos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let c_scale : ℝ := C_pos ^ (1 / β)
  have hc_pos : 0 < c_scale := Real.rpow_pos_of_pos hC_pos _
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_paramBox T)
  let dens_of (φ : (Fin d → ℝ) → ℝ) (u : paramBox T) : ℝ≥0∞ :=
    ENNReal.ofReal (c_scale * |φ u.1| ^ p)
  have hdens_fin {φ : (Fin d → ℝ) → ℝ} (hφ : MemLp φ (ENNReal.ofReal p) (boxMeasure T)) :
      (∫⁻ u, dens_of φ u ∂(boxSubMeasure T)) < ∞ := by
    have hmap := hemb.lintegral_map (μ := boxSubMeasure T)
      (f := fun x ↦ ENNReal.ofReal (c_scale * |φ x| ^ p))
    rw [map_val_boxSubMeasure] at hmap
    rw [← hmap, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_abs_rpow_of_memLp hp_pos hφ).const_mul c_scale)
      (.of_forall fun _ ↦ mul_nonneg hc_pos.le (Real.rpow_nonneg (abs_nonneg _) _))]
    exact ENNReal.ofReal_lt_top
  let μs (n : ℕ) : FiniteMeasure (paramBox T) :=
    ⟨(boxSubMeasure T).withDensity (dens_of (fn n)),
      isFiniteMeasure_withDensity (hdens_fin (hfn n)).ne⟩
  let μ : FiniteMeasure (paramBox T) :=
    ⟨(boxSubMeasure T).withDensity (dens_of f), isFiniteMeasure_withDensity (hdens_fin hf).ne⟩
  let gn (n : ℕ) (s t : Fin d → ℝ) : ℕ → (Fin d → ℝ) → ℝ :=
    fun _ ↦ (openClosedRect s t).indicator (fn n)
  have hgn_mem (n : ℕ) (s t : Fin d → ℝ) (k : ℕ) :
      MemLp (gn n s t k) (ENNReal.ofReal p) (boxMeasure T) :=
    (hfn n).indicator (measurableSet_openClosedRect s t).nullMeasurableSet
  have hinc_eq {n : ℕ} {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (ω : Ω n) :
      rectIncrement (extendBox hT (X n ω)) s t = ∫ u in paramBox T, gn n s t n u * θ n u ω :=
    rectIncrement_kernel_integral_eq hT hs hst htT (hX_eq n ω) (hθ_int n (fn n) (hfn n) ω)
  refine isTightMeasureSet_of_rectIncrement_moment_le hT hX_meas (fun n ω ↦ ?_) hβ hm_pos
    (μ := μ) (μs := μs) ?_ ?_ ?_ ?_
  · rw [vanishesOnAxes_extendBox_iff]; rintro t ⟨i, hi⟩; rw [hX_eq]
    have hvol : volume (Set.Icc (0 : Fin d → ℝ) t.1) = 0 := by
      rw [show Set.Icc (0 : Fin d → ℝ) t.1 = Set.univ.pi fun j ↦ Set.Icc 0 (t.1 j) by
        ext x; simp [Pi.le_def]]
      change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
      rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [Measure.restrict_eq_zero.mpr hvol, integral_zero_measure]
  · rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro g; classical
    let g_ext : (Fin d → ℝ) → ℝ := fun x ↦ if hx : x ∈ paramBox T then g ⟨x, hx⟩ else 0
    have h_int_withDens {φ : (Fin d → ℝ) → ℝ} (hφ : MemLp φ (ENNReal.ofReal p) (boxMeasure T)) :
        ∫ u, g u ∂((boxSubMeasure T).withDensity (dens_of φ)) =
          ∫ x, g_ext x * (c_scale * |φ x| ^ p) ∂(boxMeasure T) := by
      have haesm_r :
          AEMeasurable (fun u : paramBox T ↦ c_scale * |φ u.1| ^ p) (boxSubMeasure T) :=
        (hemb.aemeasurable_map_iff (g := fun x : Fin d → ℝ ↦ c_scale * |φ x| ^ p)).mp (by
          rw [map_val_boxSubMeasure]
          exact ((integrable_abs_rpow_of_memLp hp_pos hφ).const_mul c_scale).aemeasurable)
      have hmap : ∫ y, g_ext y * (c_scale * |φ y| ^ p) ∂((boxSubMeasure T).map Subtype.val) =
          ∫ u, g_ext u.1 * (c_scale * |φ u.1| ^ p) ∂(boxSubMeasure T) := hemb.integral_map _
      rw [map_val_boxSubMeasure] at hmap
      rw [withDensity_congr_ae (f := dens_of φ)
          (g := ENNReal.ofReal ∘ haesm_r.mk (fun u : paramBox T ↦ c_scale * |φ u.1| ^ p))
          (haesm_r.ae_eq_mk.mono fun u hu ↦ by
            dsimp only [dens_of] at hu ⊢; simp only [Function.comp_apply]; rw [hu]),
        integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp haesm_r.measurable_mk)
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (integral_congr_ae (haesm_r.ae_eq_mk.mono fun u hu ↦ ?_)).trans hmap.symm
      dsimp only [Function.comp_apply, g_ext]
      rw [← hu, ENNReal.toReal_ofReal (mul_nonneg hc_pos.le (Real.rpow_nonneg (abs_nonneg _) _))]
      simp only [u.2, ↓reduceDIte, smul_eq_mul, mul_comm]
    rw [Metric.tendsto_nhds]; intro ε hε
    let K_g : ℝ := (‖g‖ + 1) * c_scale
    have hKg_pos : 0 < K_g := by positivity
    have h1 := Metric.tendsto_nhds.mp (tendsto_integral_abs_rpow_sub_rpow hp2 hf hfn hfn_tendsto)
      (ε / K_g) (div_pos hε hKg_pos)
    have hg_meas : Measurable g_ext :=
      Measurable.dite g.continuous.measurable measurable_const (measurableSet_paramBox T)
    have hg_bdd (x : Fin d → ℝ) : |g_ext x| ≤ ‖g‖ := by
      dsimp only [g_ext]; split_ifs with hx
      · exact g.norm_coe_le_norm ⟨x, hx⟩
      · simp [norm_nonneg]
    have hint_mul {φ : (Fin d → ℝ) → ℝ} (hφ : MemLp φ (ENNReal.ofReal p) (boxMeasure T)) :
        Integrable (fun x ↦ g_ext x * (c_scale * |φ x| ^ p)) (boxMeasure T) := by
      refine ((integrable_abs_rpow_of_memLp hp_pos hφ).const_mul (‖g‖ * c_scale)).mono'
        (hg_meas.aestronglyMeasurable.mul
          ((integrable_abs_rpow_of_memLp hp_pos hφ).const_mul c_scale).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg (abs_nonneg _) _))]
      nlinarith [hg_bdd x, mul_nonneg hc_pos.le (Real.rpow_nonneg (abs_nonneg (φ x)) p)]
    refine h1.mono fun n hn ↦ ?_; rw [Real.dist_eq, sub_zero] at hn
    change |∫ u, g u ∂((boxSubMeasure T).withDensity (dens_of (fn n))) -
      ∫ u, g u ∂((boxSubMeasure T).withDensity (dens_of f))| < ε
    rw [h_int_withDens (hfn n), h_int_withDens hf, ← integral_sub (hint_mul (hfn n)) (hint_mul hf)]
    have h_abs_le : |∫ x, (g_ext x * (c_scale * |fn n x| ^ p) - g_ext x * (c_scale * |f x| ^ p))
        ∂(boxMeasure T)| ≤ ‖g‖ * c_scale * ∫ x in paramBox T, |(|fn n x| ^ p - |f x| ^ p)| := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono
        ((hint_mul (hfn n)).sub (hint_mul hf)).abs
        ((((integrable_abs_rpow_of_memLp hp_pos (hfn n)).sub
          (integrable_abs_rpow_of_memLp hp_pos hf)).abs).const_mul (‖g‖ * c_scale)) fun x ↦ ?_)
      rw [show g_ext x * (c_scale * |fn n x| ^ p) - g_ext x * (c_scale * |f x| ^ p) =
          g_ext x * c_scale * (|fn n x| ^ p - |f x| ^ p) by ring,
        abs_mul, abs_mul, abs_of_nonneg hc_pos.le]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hg_bdd x) hc_pos.le) (abs_nonneg _)
    have hint_nn : 0 ≤ ∫ x in paramBox T, |(|fn n x| ^ p - |f x| ^ p)| :=
      setIntegral_nonneg (measurableSet_paramBox T) fun _ _ ↦ abs_nonneg _
    have hlt := mul_lt_mul_of_pos_left hn hKg_pos
    rw [mul_div_cancel₀ _ hKg_pos.ne', abs_of_nonneg hint_nn] at hlt
    dsimp only [K_g] at hlt; nlinarith [norm_nonneg g]
  · intro i x
    have hmeas_x : MeasurableSet ((fun t : paramBox T ↦ t.1 i) ⁻¹' {x}) :=
      ((continuous_apply i).comp continuous_subtype_val).measurable (measurableSet_singleton x)
    rw [Measure.map_apply (f := fun t : paramBox T ↦ t.1 i)
      ((continuous_apply i).comp continuous_subtype_val).measurable (measurableSet_singleton x)]
    change ((boxSubMeasure T).withDensity (dens_of f)) ((fun t : paramBox T ↦ t.1 i) ⁻¹' {x}) = 0
    rw [withDensity_apply (f := dens_of f) hmeas_x]; refine setLIntegral_measure_zero _ _ ?_
    rw [boxSubMeasure, hemb.comap_apply]
    refine measure_mono_null (t := {y : Fin d → ℝ | y i = x})
      (by rintro _ ⟨u, hu, rfl⟩; exact hu) ?_
    rw [boxMeasure_def]
    exact le_antisymm ((Measure.restrict_apply_le (paramBox T) {y : Fin d → ℝ | y i = x}).trans_eq
      (volume_hyperplane_eq_zero i x)) (by positivity)
  · intro n s t hs hst htT
    simpa [Real.rpow_natCast, hinc_eq hs hst htT] using hmom_int n (gn n s t) (hgn_mem n s t)
  · intro n s t hs hst htT
    have hsub := openClosedRect_subset_paramBox hs htT
    have hmeas_val :
        (μs n : Measure (paramBox T)).real {u : paramBox T | u.1 ∈ openClosedRect s t} =
          c_scale * ∫ u in openClosedRect s t, |fn n u| ^ p := by
      have hset_meas : MeasurableSet {u : paramBox T | u.1 ∈ openClosedRect s t} :=
        continuous_subtype_val.measurable (measurableSet_openClosedRect s t)
      rw [Measure.real]; change (((boxSubMeasure T).withDensity (dens_of (fn n)))
        {u : paramBox T | u.1 ∈ openClosedRect s t}).toReal = _
      rw [withDensity_apply (f := dens_of (fn n)) hset_meas, ← lintegral_indicator hset_meas]
      have hmap := hemb.lintegral_map (μ := boxSubMeasure T)
        (f := (openClosedRect s t).indicator fun x ↦ ENNReal.ofReal (c_scale * |fn n x| ^ p))
      rw [map_val_boxSubMeasure, lintegral_indicator (measurableSet_openClosedRect s t)] at hmap
      have hcongr : {u : paramBox T | u.1 ∈ openClosedRect s t}.indicator (dens_of (fn n)) =
          fun u : paramBox T ↦ (openClosedRect s t).indicator
            (fun y ↦ ENNReal.ofReal (c_scale * |fn n y| ^ p)) u.1 := by
        ext u; by_cases hu : u.1 ∈ openClosedRect s t
        · rw [Set.indicator_of_mem (show u ∈ {u | u.1 ∈ openClosedRect s t} from hu),
            Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (show u ∉ {u | u.1 ∈ openClosedRect s t} from hu),
            Set.indicator_of_notMem hu]
      have hint_sub :
          IntegrableOn (fun u ↦ c_scale * |fn n u| ^ p) (openClosedRect s t) volume := by
        have h := ((integrable_abs_rpow_of_memLp hp_pos (hfn n)).integrableOn.mono_set
          hsub).const_mul c_scale
        rwa [boxMeasure_def, Measure.restrict_restrict_of_subset hsub] at h
      rw [hcongr, ← hmap, boxMeasure_def, Measure.restrict_restrict_of_subset hsub,
        ← ofReal_integral_eq_lintegral_ofReal hint_sub
          (.of_forall fun _ ↦ mul_nonneg hc_pos.le (Real.rpow_nonneg (abs_nonneg _) _)),
        integral_const_mul, ENNReal.toReal_ofReal (mul_nonneg hc_pos.le
          (setIntegral_nonneg (measurableSet_openClosedRect s t)
            fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))]
    have hgn_int_eq :
        ∫ u in paramBox T, |gn n s t n u| ^ p = ∫ u in openClosedRect s t, |fn n u| ^ p := by
      have hind : (fun u ↦ |gn n s t n u| ^ p) =
          (openClosedRect s t).indicator (fun u ↦ |fn n u| ^ p) := by
        ext u; by_cases hu : u ∈ openClosedRect s t <;> simp [gn, hu, Real.zero_rpow hp_pos.ne']
      rw [hind, setIntegral_indicator_subset (measurableSet_openClosedRect s t) hsub]
    have h_rhs_eq :
        ((μs n : Measure (paramBox T)).real {u : paramBox T | u.1 ∈ openClosedRect s t}) ^ β =
          C_pos * (∫ u in openClosedRect s t, |fn n u| ^ p) ^ β := by
      rw [hmeas_val, Real.mul_rpow hc_pos.le (setIntegral_nonneg (measurableSet_openClosedRect s t)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; dsimp only [c_scale]
      rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
    rw [h_rhs_eq, ← hgn_int_eq]
    have hpow_nn : 0 ≤ (∫ u in paramBox T, |gn n s t n u| ^ p) ^ β :=
      Real.rpow_nonneg (setIntegral_nonneg (measurableSet_paramBox T)
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have hmom_n := hmom n (gn n s t) (hgn_mem n s t)
    simp_rw [Real.rpow_natCast, hinc_eq hs hst htT]
    exact hmom_n.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hpow_nn)

private lemma fdd_tendsto_of_kernel_moment_le (I : Finset (paramBox T)) :
    TendstoInDistribution (fun n ↦ ContinuousMap.evalFinset I ∘ X n) atTop
      (ContinuousMap.evalFinset I ∘ Xlim) P P' := by
  let p : ℝ := 2 * q
  have hp2 : 2 ≤ p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hp1_fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := hp_pos.trans hm
  have hm_ge1 : 1 ≤ m := by
    by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; subst h0; simp at hm; linarith
  let C_pos : ℝ := max C 1
  have hC_pos : 0 < C_pos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let toEuc : (I → ℝ) → EuclideanSpace ℝ I := WithLp.toLp 2
  let Y_euc (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ I := toEuc (ContinuousMap.evalFinset I (X n ω))
  let Z_euc (ω' : Ω') : EuclideanSpace ℝ I := toEuc (ContinuousMap.evalFinset I (Xlim ω'))
  have hY_euc_meas (n : ℕ) : Measurable (Y_euc n) :=
    (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
      ((ContinuousMap.measurable_evalFinset I).comp (hX_meas n))
  have hZ_euc_meas : Measurable Z_euc :=
    (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp
      ((ContinuousMap.measurable_evalFinset I).comp hXlim_meas)
  suffices h_euc : TendstoInDistribution Y_euc atTop Z_euc P P' by
    simpa [Y_euc, Z_euc, toEuc, Function.comp_def] using
      h_euc.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : I ↦ ℝ))
  refine ⟨fun n ↦ (hY_euc_meas n).aemeasurable, hZ_euc_meas.aemeasurable, ?_⟩
  refine ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto.mpr fun v ↦ ?_
  let φ_v : (Fin d → ℝ) → ℝ :=
    fun u ↦ ∑ t : I, v.ofLp t * (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u
  let M_v : ℝ := ∑ t : I, |v.ofLp t|
  have hφ_meas : Measurable φ_v := Finset.measurable_sum Finset.univ fun t _ ↦
    measurable_const.mul (measurable_const.indicator measurableSet_Icc)
  have hφ_bdd (u : Fin d → ℝ) : |φ_v u| ≤ M_v :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by
      rw [abs_mul]; by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) t.1.1 <;> simp [hu])
  have hM_v0 : 0 ≤ M_v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_mul_memLp (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) :
      MemLp (fun u ↦ g u * φ_v u) (ENNReal.ofReal p) (boxMeasure T) :=
    ((Lp.memLp g).const_mul M_v).mono
      ((Lp.aestronglyMeasurable g).mul hφ_meas.aestronglyMeasurable) (.of_forall fun u ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_v0]
        exact (mul_le_mul_of_nonneg_left (hφ_bdd u) (abs_nonneg _)).trans_eq (mul_comm _ _))
  have h_mul_memLp2 (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) :
      MemLp (fun u ↦ g u * φ_v u) 2 (boxMeasure T) :=
    (h_mul_memLp g).mono_exponent (two_le_ofReal_two_mul hq)
  have h_mul_norm_le (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) :
      (eLpNorm (fun u ↦ g u * φ_v u) (ENNReal.ofReal p) (boxMeasure T)).toReal ≤
        M_v * (eLpNorm g (ENNReal.ofReal p) (boxMeasure T)).toReal := by
    have h1 : eLpNorm (fun u ↦ g u * φ_v u) (ENNReal.ofReal p) (boxMeasure T) ≤
        ENNReal.ofReal M_v * eLpNorm g (ENNReal.ofReal p) (boxMeasure T) := by
      have hsmul : eLpNorm (fun u ↦ M_v * g u) (ENNReal.ofReal p) (boxMeasure T) =
          ENNReal.ofReal M_v * eLpNorm g (ENNReal.ofReal p) (boxMeasure T) := by
        simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM_v0] using
          eLpNorm_const_smul M_v (⇑g) (ENNReal.ofReal p) (boxMeasure T)
      rw [← hsmul]
      refine eLpNorm_mono_ae (h_mul_memLp g).aestronglyMeasurable (.of_forall fun u ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM_v0]
      exact (mul_le_mul_of_nonneg_left (hφ_bdd u) (abs_nonneg _)).trans_eq (mul_comm _ _)
    calc (eLpNorm (fun u ↦ g u * φ_v u) (ENNReal.ofReal p) (boxMeasure T)).toReal
        ≤ (ENNReal.ofReal M_v * eLpNorm g (ENNReal.ofReal p) (boxMeasure T)).toReal :=
          (ENNReal.toReal_le_toReal (h_mul_memLp g).eLpNorm_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp g).eLpNorm_ne_top)).mpr h1
      _ = M_v * (eLpNorm g (ENNReal.ofReal p) (boxMeasure T)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_v0]
  let Jn (n : ℕ) (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) (ω : Ω n) : ℝ :=
    ∫ u in paramBox T, (g u * φ_v u) * θ n u ω
  let J (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) (ω' : Ω') : ℝ :=
    W ((h_mul_memLp2 g).toLp (fun u ↦ g u * φ_v u)) ω'
  have hJn_memLp (n : ℕ) (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) :
      MemLp (Jn n g) (ENNReal.ofReal (m : ℝ)) (P n) := by
    have hsm := StronglyMeasurable.integral_prod_right
      (f := fun ω u ↦ (g u * φ_v u) * θ n u ω) (ν := boxMeasure T)
      ((((Lp.stronglyMeasurable g).measurable.comp measurable_snd).mul
        (hφ_meas.comp measurable_snd)).mul ((hθ_meas n).comp measurable_swap)).stronglyMeasurable
    refine (integrable_norm_rpow_iff hsm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top).mp ?_
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hm_pos.le, Real.rpow_natCast,
      boxMeasure_def] using hmom_int n (fun _ u ↦ g u * φ_v u) (fun _ ↦ h_mul_memLp g)
  have hJn_int (n : ℕ) (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) : Integrable (Jn n g) (P n) :=
    (hJn_memLp n g).integrable (ENNReal.one_le_ofReal.mpr (by exact_mod_cast hm_ge1))
  have hJ_int (g : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) : Integrable (J g) P' :=
    (hWtilde.1.hasLaw _).integrable_comp ((memLp_id_gaussianReal 1).integrable le_rfl)
  let C_bound : ℝ := C_pos ^ (1 / (m : ℝ)) * M_v +
    M_v * ((boxMeasure T Set.univ).toReal) ^ ((1 : ℝ) / 2 - 1 / p)
  have hJn_bound (n : ℕ) (g h : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) :
      ∫ ω, |Jn n g ω - Jn n h ω| ∂(P n) ≤ C_bound * ‖g - h‖ := by
    have hsub_eq (ω : Ω n) : Jn n g ω - Jn n h ω = Jn n (g - h) ω := by
      dsimp only [Jn]
      rw [← integral_sub (hθ_int n _ (h_mul_memLp g) ω) (hθ_int n _ (h_mul_memLp h) ω)]
      refine setIntegral_congr_ae (measurableSet_paramBox T) ?_
      have hgh : ∀ᵐ u ∂(volume.restrict (paramBox T)), (g - h) u = g u - h u := Lp.coeFn_sub g h
      rw [ae_restrict_iff' (measurableSet_paramBox T)] at hgh
      filter_upwards [hgh] with u hu huT; rw [hu huT, sub_mul, sub_mul]
    simp_rw [hsub_eq]
    have h1_le_m := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := P n)
      (f := Jn n (g - h)) (p := 1) (q := ENNReal.ofReal (m : ℝ))
      (ENNReal.one_le_ofReal.mpr (by exact_mod_cast hm_ge1)) zero_lt_one
    simp only [ENNReal.toReal_one, div_self one_ne_zero, measure_univ,
      ENNReal.one_rpow, mul_one] at h1_le_m
    have h1_toReal : ∫ ω, |Jn n (g - h) ω| ∂(P n) ≤
        (∫ ω, |Jn n (g - h) ω| ^ m ∂(P n)) ^ (1 / (m : ℝ)) := by
      have hm_int : Integrable (fun ω ↦ |Jn n (g - h) ω| ^ (m : ℝ)) (P n) := by
        simpa only [Real.rpow_natCast] using
          hmom_int n (fun _ u ↦ (g - h) u * φ_v u) (fun _ ↦ h_mul_memLp (g - h))
      have hm_eq : (eLpNorm (Jn n (g - h)) (ENNReal.ofReal (m : ℝ)) (P n)).toReal =
          (∫ ω, |Jn n (g - h) ω| ^ m ∂(P n)) ^ (1 / (m : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hm_pos).ne'
            ENNReal.ofReal_ne_top (hJn_memLp n (g - h)).aestronglyMeasurable]
        simp only [ENNReal.toReal_ofReal hm_pos.le]; simp_rw [← Real.rpow_natCast]
        rw [integral_eq_lintegral_of_nonneg_ae
            (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hm_int.aestronglyMeasurable,
          ← ENNReal.toReal_rpow]
        congr 2; refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hm_pos.le]
      have hL1 : ∫ ω, |Jn n (g - h) ω| ∂(P n) = (eLpNorm (Jn n (g - h)) 1 (P n)).toReal := by
        simp_rw [← Real.norm_eq_abs]
        rw [eLpNorm_one_eq_lintegral_eNorm (hJn_memLp n (g - h)).aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            (hJn_memLp n (g - h)).aestronglyMeasurable.norm]
        simp_rw [ofReal_norm]
      rw [hL1, ← hm_eq]; exact (ENNReal.toReal_le_toReal
        (memLp_one_iff_integrable.mpr (hJn_int n (g - h))).eLpNorm_ne_top
        (hJn_memLp n (g - h)).eLpNorm_ne_top).mpr h1_le_m
    have hmom_gh : ∫ ω, |Jn n (g - h) ω| ^ m ∂(P n) ≤
        C_pos * (∫ u in paramBox T, |(g - h) u * φ_v u| ^ p) ^ ((m : ℝ) / p) :=
      (hmom n (fun _ u ↦ (g - h) u * φ_v u) (fun _ ↦ h_mul_memLp (g - h))).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg
          (setIntegral_nonneg (measurableSet_paramBox T)
            fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))
    have hpos_int : 0 ≤ ∫ u in paramBox T, |(g - h) u * φ_v u| ^ p :=
      setIntegral_nonneg (measurableSet_paramBox T) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hrpow_gh := Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
      hmom_gh (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg hpos_int _), ← Real.rpow_mul hpos_int,
      show ((m : ℝ) / p) * (1 / (m : ℝ)) = 1 / p by field_simp [hm_pos.ne', hp_pos.ne'],
      ← boxMeasure_def, rpow_integral_toReal_eq_eLpNorm hp_pos (h_mul_memLp (g - h))] at hrpow_gh
    have hmul_c := mul_le_mul_of_nonneg_left (h_mul_norm_le (g - h))
      (Real.rpow_nonneg hC_pos.le (1 / (m : ℝ)))
    rw [← Lp.norm_def (g - h)] at hmul_c
    have hle : C_pos ^ (1 / (m : ℝ)) * M_v ≤ C_bound := by
      dsimp only [C_bound]
      linarith [show 0 ≤ M_v * ((boxMeasure T Set.univ).toReal) ^ ((1 : ℝ) / 2 - 1 / p) by
        positivity]
    nlinarith [norm_nonneg (g - h)]
  have hJ_bound (g h : Lp ℝ (ENNReal.ofReal p) (boxMeasure T)) :
      ∫ ω', |J g ω' - J h ω'| ∂P' ≤ C_bound * ‖g - h‖ := by
    have hsub_eq (ω' : Ω') : J g ω' - J h ω' = J (g - h) ω' := by
      dsimp only [J]; rw [← Pi.sub_apply, ← map_sub]
      refine congrArg (fun x ↦ W x ω') ?_; rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub ((h_mul_memLp2 g).toLp (fun u ↦ g u * φ_v u))
          ((h_mul_memLp2 h).toLp (fun u ↦ h u * φ_v u)),
        (h_mul_memLp2 g).coeFn_toLp, (h_mul_memLp2 h).coeFn_toLp,
        (h_mul_memLp2 (g - h)).coeFn_toLp, Lp.coeFn_sub g h] with u h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply, sub_mul]
    simp_rw [hsub_eq]
    let ψ_gh : Lp ℝ 2 (boxMeasure T) :=
      (h_mul_memLp2 (g - h)).toLp (fun u ↦ (g - h) u * φ_v u)
    have h_le_norm : ∫ ω', |J (g - h) ω'| ∂P' ≤ ‖ψ_gh‖ := by
      change ∫ ω', |W ψ_gh ω'| ∂P' ≤ ‖ψ_gh‖
      have hsq_eq : ∫ ω', |W ψ_gh ω'| ^ (2 : ℝ) ∂P' = ‖ψ_gh‖ ^ 2 := by
        have hg2 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
          (m := (0 : ℝ)) (v := ‖ψ_gh‖₊ ^ 2) 1
        simp only [sub_zero, NNReal.coe_pow, coe_nnNorm, Nat.mul_one, pow_one] at hg2
        norm_num at hg2
        have hcomp := (hWtilde.1.hasLaw ψ_gh).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
        simpa [Real.rpow_two, sq_abs] using hcomp.trans hg2
      have hW_mem2 : MemLp (fun ω' ↦ |W ψ_gh ω'|) (ENNReal.ofReal 2) P' := by
        have h2 : MemLp (W ψ_gh) 2 P' :=
          (memLp_map_measure_iff aestronglyMeasurable_id (hWtilde.1.hasLaw ψ_gh).aemeasurable).mp
            (by rw [(hWtilde.1.hasLaw ψ_gh).map_eq]; exact memLp_id_gaussianReal 2)
        simpa using h2.norm
      have hh2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2))
        (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ zero_le_one)
        hW_mem2 (memLp_const (1 : ℝ))
      simp only [mul_one, Real.one_rpow, integral_const, Measure.real, measure_univ,
        ENNReal.toReal_one, smul_eq_mul, hsq_eq, ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg ψ_gh)] at hh2
      norm_num at hh2; exact hh2
    have h2_le_p := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := boxMeasure T)
      (f := fun u ↦ (g - h) u * φ_v u) (p := 2) (q := ENNReal.ofReal p)
      (two_le_ofReal_two_mul hq) zero_lt_two
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp_pos.le] at h2_le_p
    have h_exp_nonneg : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2; linarith
    have hnorm_ψ : ‖ψ_gh‖ ≤
        M_v * ((boxMeasure T Set.univ).toReal) ^ ((1 : ℝ) / 2 - 1 / p) * ‖g - h‖ := by
      rw [Lp.norm_toLp]
      have htoReal := (ENNReal.toReal_le_toReal (h_mul_memLp2 (g - h)).eLpNorm_ne_top
        (ENNReal.mul_ne_top (h_mul_memLp (g - h)).eLpNorm_ne_top
          (ENNReal.rpow_ne_top_of_nonneg h_exp_nonneg (measure_ne_top _ _)))).mpr h2_le_p
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htoReal
      have hm_n := mul_le_mul_of_nonneg_right (h_mul_norm_le (g - h))
        (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := boxMeasure T Set.univ))
          ((1 : ℝ) / 2 - 1 / p))
      rw [← Lp.norm_def (g - h)] at hm_n; linarith [show (M_v * ‖g - h‖) *
        (boxMeasure T Set.univ).toReal ^ ((1 : ℝ) / 2 - 1 / p) =
        M_v * (boxMeasure T Set.univ).toReal ^ ((1 : ℝ) / 2 - 1 / p) * ‖g - h‖ by ring]
    have hle : M_v * (boxMeasure T Set.univ).toReal ^ ((1 : ℝ) / 2 - 1 / p) ≤ C_bound := by
      dsimp only [C_bound]; linarith [mul_nonneg (Real.rpow_nonneg hC_pos.le (1 / (m : ℝ))) hM_v0]
    nlinarith [norm_nonneg (g - h)]
  have h_dense : ∀ h ∈ rectStepSubmodule T (ENNReal.ofReal p),
      TendstoInDistribution (fun n ↦ Jn n h) atTop (J h) P P' := by
    intro h hh; rw [rectStepSubmodule_mem_iff_exists_finset_sum] at hh
    rcases hh with ⟨ι, _, c, a, b, hab, rfl⟩
    let g_step : Lp ℝ (ENNReal.ofReal p) (boxMeasure T) := ∑ k : ι, c k • indicatorConstLp
      (ENNReal.ofReal p) (measurableSet_openClosedRect (a k) (b k)) (measure_ne_top _ _) (1 : ℝ)
    change TendstoInDistribution (fun n ↦ Jn n g_step) atTop (J g_step) P P'
    let b' (k : ι) (t : I) : Fin d → ℝ := capRect (a k) (b k) t.1.1
    have hb'_bounds (k : ι) (t : I) : a k ≤ b' k t ∧ b' k t ≤ T :=
      ⟨fun i ↦ le_max_left _ _, fun i ↦ max_le ((hab k).2.1 i |>.trans ((hab k).2.2 i))
        ((min_le_left _ _).trans ((hab k).2.2 i))⟩
    let cornerPt (k : ι) (t : I) (Jc : Finset (Fin d)) : paramBox T :=
      ⟨rectCorner (a k) (b' k t) Jc, ⟨(hab k).1.trans (rectCorner_mem_Icc (hb'_bounds k t).1 Jc).1,
        (rectCorner_mem_Icc (hb'_bounds k t).1 Jc).2.trans (hb'_bounds k t).2⟩⟩
    let K : Finset (paramBox T) := Finset.univ.biUnion fun k : ι ↦
      Finset.univ.biUnion fun t : I ↦ Finset.univ.image fun Jc : Finset (Fin d) ↦ cornerPt k t Jc
    have hmemK (k : ι) (t : I) (Jc : Finset (Fin d)) : cornerPt k t Jc ∈ K :=
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ (Finset.mem_univ Jc)⟩⟩
    let Φ (z : K → ℝ) : ℝ := ∑ k : ι, c k * ∑ t : I, v.ofLp t *
      ∑ Jc : Finset (Fin d), (-1 : ℝ) ^ Jc.card * z ⟨cornerPt k t Jc, hmemK k t Jc⟩
    have hae_step : ⇑g_step =ᵐ[boxMeasure T]
        fun u ↦ ∑ k : ι, c k * (openClosedRect (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) u :=
      coeFn_finset_smul_indicatorConstLp (T := T) (p := ENNReal.ofReal p)
        (Finset.univ : Finset ι) c (fun k ↦ openClosedRect (a k) (b k))
        (fun k ↦ measurableSet_openClosedRect (a k) (b k))
    have hJn_eq (n : ℕ) (ω : Ω n) : Jn n g_step ω = Φ (fun p_k : K ↦ ζ n p_k.1.1 ω) := by
      dsimp only [Jn, Φ]
      have hae_res : ∀ᵐ u ∂(volume.restrict (paramBox T)), g_step u =
          ∑ k : ι, c k * (openClosedRect (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) u := hae_step
      rw [ae_restrict_iff' (measurableSet_paramBox T)] at hae_res
      have hcongr1 : ∫ u in paramBox T, (g_step u * φ_v u) * θ n u ω = ∫ u in paramBox T,
          (∑ k : ι, c k * ∑ t : I, v.ofLp t *
            ((openClosedRect (a k) (b' k t)).indicator (fun _ ↦ (1 : ℝ)) u * θ n u ω)) := by
        refine setIntegral_congr_ae (measurableSet_paramBox T) ?_
        filter_upwards [hae_res] with u hu huT
        rw [hu huT]; dsimp only [φ_v]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        calc c k * (openClosedRect (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) u *
              (v.ofLp t * (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u) *
              θ n u ω
            = c k * (v.ofLp t * (((openClosedRect (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) u *
                (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u) * θ n u ω)) := by
              ring
          _ = c k * (v.ofLp t *
                ((openClosedRect (a k) (b' k t)).indicator (fun _ ↦ (1 : ℝ)) u * θ n u ω)) := by
              rw [indicator_openClosedRect_mul_Icc_zero (hab k).1]
      have hterm_int (k : ι) (t : I) : IntegrableOn
          (fun u ↦ (openClosedRect (a k) (b' k t)).indicator (fun _ ↦ (1 : ℝ)) u * θ n u ω)
          (paramBox T) volume :=
        hθ_int n _ ((memLp_const (μ := boxMeasure T) (1 : ℝ)).indicator
          (measurableSet_openClosedRect (a k) (b' k t)).nullMeasurableSet) ω
      rw [hcongr1, MeasureTheory.integral_finsetSum _ (fun k _ ↦
        (MeasureTheory.integrable_finsetSum _ fun t _ ↦ (hterm_int k t).const_mul _).const_mul _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun t _ ↦
        (hterm_int k t).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_const_mul]; congr 1
      have hind_θ : (fun u ↦ (openClosedRect (a k) (b' k t)).indicator (fun _ ↦ (1 : ℝ)) u *
          θ n u ω) = (openClosedRect (a k) (b' k t)).indicator (fun u ↦ θ n u ω) := by
        ext u; by_cases hu : u ∈ openClosedRect (a k) (b' k t) <;> simp [hu]
      have hθ_1_int : IntegrableOn (fun u ↦ θ n u ω) (paramBox T) volume := by
        simpa using hθ_int n (fun _ ↦ (1 : ℝ)) (memLp_const (μ := boxMeasure T) (1 : ℝ)) ω
      rw [hind_θ, setIntegral_indicator_subset (measurableSet_openClosedRect (a k) (b' k t))
          (openClosedRect_subset_paramBox (hab k).1 (hb'_bounds k t).2),
        ← rectIncrement_integral_Icc (hab k).1 (hb'_bounds k t).1 (hb'_bounds k t).2 hθ_1_int,
        rectIncrement_def]
      exact Finset.sum_congr rfl fun Jc _ ↦
        congrArg _ (hζ_eq n (rectCorner (a k) (b' k t) Jc) ω).symm
    have hJ_ae : J g_step =ᵐ[P'] fun ω' ↦ Φ (fun p_k : K ↦ Wtilde ω' p_k.1) := by
      let ind2 (k : ι) (t : I) : Lp ℝ 2 (boxMeasure T) :=
        indicatorConstLp 2 (measurableSet_openClosedRect (a k) (b' k t))
          (measure_ne_top (boxMeasure T) _) (1 : ℝ)
      let rhsLp : Lp ℝ 2 (boxMeasure T) := ∑ k : ι, c k • ∑ t : I, v.ofLp t • ind2 k t
      have hlp_eq : (h_mul_memLp2 g_step).toLp (fun u ↦ g_step u * φ_v u) = rhsLp := by
        rw [Lp.ext_iff]
        have hall_t : ∀ᵐ u ∂(boxMeasure T), ∀ k : ι, (∑ t : I, v.ofLp t • ind2 k t) u =
            ∑ t : I, v.ofLp t * (openClosedRect (a k) (b' k t)).indicator (fun _ ↦ (1 : ℝ)) u := by
          rw [ae_all_iff]; intro k
          exact coeFn_finset_smul_indicatorConstLp (Finset.univ : Finset I) (fun t ↦ v.ofLp t)
            (fun t ↦ openClosedRect (a k) (b' k t))
            (fun t ↦ measurableSet_openClosedRect (a k) (b' k t))
        have hall_smul_k : ∀ᵐ u ∂(boxMeasure T), ∀ k : ι,
            (c k • ∑ t : I, v.ofLp t • ind2 k t) u = c k * (∑ t : I, v.ofLp t • ind2 k t) u := by
          rw [ae_all_iff]; intro k
          filter_upwards [Lp.coeFn_smul (c k) (∑ t : I, v.ofLp t • ind2 k t)] with u hu
          rw [hu, Pi.smul_apply, smul_eq_mul]
        filter_upwards [(h_mul_memLp2 g_step).coeFn_toLp, hae_step,
          coeFn_finset_sum_lp (Finset.univ : Finset ι)
            (fun k ↦ c k • ∑ t : I, v.ofLp t • ind2 k t),
          hall_smul_k, hall_t] with u hu_toLp hap hs2 hsk hst
        rw [hu_toLp, hap, hs2]; dsimp only [φ_v]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsk k, hst k, mul_assoc, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        calc (openClosedRect (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) u *
              (v.ofLp t * (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u)
            = v.ofLp t * ((openClosedRect (a k) (b k)).indicator (fun _ ↦ (1 : ℝ)) u *
                (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u) := by ring
          _ = v.ofLp t * (openClosedRect (a k) (b' k t)).indicator (fun _ ↦ (1 : ℝ)) u := by
              rw [indicator_openClosedRect_mul_Icc_zero (hab k).1]
      have hJ_val : J g_step = W rhsLp := by
        funext ω'; dsimp only [J]; exact congrArg (fun g ↦ W g ω') hlp_eq
      rw [hJ_val]
      have hall_W : ∀ᵐ ω' ∂P', ∀ (k : ι) (t : I) (Jc : Finset (Fin d)),
          Wtilde ω' (cornerPt k t Jc) = W (boxIndicatorLp T (cornerPt k t Jc).1) ω' := by
        rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro t; rw [ae_all_iff]; intro Jc
        exact hWtilde.2 (cornerPt k t Jc)
      filter_upwards [hall_W] with ω' hω'; dsimp only [rhsLp, ind2, Φ]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← sum_rectCorner_boxIndicatorLp (hab k).1 (hb'_bounds k t).1,
        map_sum, Finset.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun Jc _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hω' k t Jc]
    exact ((hζ_fdd K).continuous_comp (by fun_prop : Continuous Φ)).congr
      (fun n ↦ .of_forall fun ω ↦ (hJn_eq n ω).symm) hJ_ae.symm
  let fn_lp (n : ℕ) : Lp ℝ (ENNReal.ofReal p) (boxMeasure T) := (hfn n).toLp (fn n)
  let f_lp : Lp ℝ (ENNReal.ofReal p) (boxMeasure T) := hf.toLp f
  have hfn_lp_tendsto : Tendsto fn_lp atTop (𝓝 f_lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq (n : ℕ) : ‖fn_lp n - f_lp‖ =
        (eLpNorm (fn n - f) (ENNReal.ofReal p) (boxMeasure T)).toReal := by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (fn_lp n) f_lp, (hfn n).coeFn_toLp, hf.coeFn_toLp]
        with u h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
    simp_rw [hnorm_eq]; dsimp only [p]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfn_tendsto
  have h_seq := tendstoInDistribution_seq_of_dense_of_bound
    (dense_rectStepSubmodule hT ENNReal.ofReal_ne_top) hJn_int hJ_int hJn_bound hJ_bound h_dense
    hfn_lp_tendsto
  have h_inner_n (n : ℕ) (ω : Ω n) : Jn n (fn_lp n) ω = ⟪Y_euc n ω, v⟫ := by
    dsimp only [Jn, Y_euc, toEuc]; rw [PiLp.inner_apply]
    have hae : ∀ᵐ u ∂(volume.restrict (paramBox T)), (fn_lp n) u = fn n u := (hfn n).coeFn_toLp
    rw [ae_restrict_iff' (measurableSet_paramBox T)] at hae
    have hcongr : ∫ u in paramBox T, (fn_lp n u * φ_v u) * θ n u ω =
        ∑ t : I, v.ofLp t * ∫ u in Set.Icc (0 : Fin d → ℝ) t.1.1, fn n u * θ n u ω := by
      have h1 : ∫ u in paramBox T, (fn_lp n u * φ_v u) * θ n u ω =
          ∫ u in paramBox T, ∑ t : I, v.ofLp t *
            ((Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u *
              (fn n u * θ n u ω)) := by
        refine setIntegral_congr_ae (measurableSet_paramBox T) ?_
        filter_upwards [hae] with u hu huT
        rw [hu huT]; dsimp only [φ_v]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      have hsub_t (t : I) : Set.Icc (0 : Fin d → ℝ) t.1.1 ⊆ paramBox T := fun u hu ↦
        ⟨hu.1, hu.2.trans t.1.2.2⟩
      have hterm_int (t : I) : IntegrableOn
          (fun u ↦ (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u *
            (fn n u * θ n u ω)) (paramBox T) volume := by
        have hind_i := ((hθ_int n (fn n) (hfn n) ω).mono_set (hsub_t t)).integrable_indicator
          measurableSet_Icc
        refine IntegrableOn.congr_fun hind_i.integrableOn (fun u _ ↦ ?_) (measurableSet_paramBox T)
        by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) t.1.1 <;> simp [hu]
      rw [h1, MeasureTheory.integral_finsetSum _ fun t _ ↦ (hterm_int t).const_mul _]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hind_t : (fun u ↦ (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u *
          (fn n u * θ n u ω)) =
          (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun u ↦ fn n u * θ n u ω) := by
        ext u; by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) t.1.1 <;> simp [hu]
      rw [integral_const_mul, hind_t, setIntegral_indicator_subset measurableSet_Icc (hsub_t t)]
    rw [hcongr]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, ContinuousMap.evalFinset_apply, hX_eq n ω t.1]
  have h_inner_lim : J f_lp =ᵐ[P'] fun ω' ↦ ⟪Z_euc ω', v⟫ := by
    let f2_lp : Lp ℝ 2 (boxMeasure T) := (hf.mono_exponent (two_le_ofReal_two_mul hq)).toLp f
    have hsum_eq : (h_mul_memLp2 f_lp).toLp (fun u ↦ f_lp u * φ_v u) =
        ∑ t : I, v.ofLp t • mulBoxIndicatorLp T f2_lp t.1.1 := by
      rw [Lp.ext_iff]
      have hall_t : ∀ᵐ u ∂(boxMeasure T), ∀ t : I,
          (v.ofLp t • mulBoxIndicatorLp T f2_lp t.1.1) u =
            v.ofLp t * (Set.Icc (0 : Fin d → ℝ) t.1.1).indicator (fun _ ↦ (1 : ℝ)) u * f u := by
        rw [ae_all_iff]; intro t
        filter_upwards [Lp.coeFn_smul (v.ofLp t) (mulBoxIndicatorLp T f2_lp t.1.1),
          coeFn_mulBoxIndicatorLp T f2_lp t.1.1,
          (hf.mono_exponent (two_le_ofReal_two_mul hq)).coeFn_toLp] with u h1 h2 h3
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]; dsimp only [f2_lp]
        by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) t.1.1 <;> simp [hu, h3]
      filter_upwards [(h_mul_memLp2 f_lp).coeFn_toLp, hf.coeFn_toLp,
        coeFn_finset_sum_lp (Finset.univ : Finset I)
          (fun t : I ↦ v.ofLp t • mulBoxIndicatorLp T f2_lp t.1.1), hall_t] with u h1 h2 h3 h4
      rw [h1, h2, h3]; dsimp only [φ_v]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [h4 t]; by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) t.1.1 <;> simp [hu]; ring
    filter_upwards [hXlim.ae_eq_linear_comb Finset.univ (fun t : I ↦ v.ofLp t) (fun t : I ↦ t.1)]
      with ω' hω'
    dsimp only [J, Z_euc, toEuc]; rw [hsum_eq, ← hω', PiLp.inner_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, ContinuousMap.evalFinset_apply]
  have h_dir_t := (h_seq.congr (fun n ↦ .of_forall (h_inner_n n)) h_inner_lim).tendsto
  let μn (n : ℕ) : ProbabilityMeasure (EuclideanSpace ℝ I) := ⟨(P n).map (Y_euc n), inferInstance⟩
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ I) := ⟨P'.map Z_euc, inferInstance⟩
  have hmap_n (n : ℕ) :
      (⟨(P n).map (fun ω ↦ ⟪Y_euc n ω, v⟫), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ProbabilityMeasure.directionalMarginal (μn n) v :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_directionalMarginal (μn n) v,
        Measure.directionalMarginal_def]
      exact (Measure.map_map
        (continuous_id.inner continuous_const).measurable (hY_euc_meas n)).symm)
  have hmap_lim : (⟨P'.map (fun ω' ↦ ⟪Z_euc ω', v⟫), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ProbabilityMeasure.directionalMarginal μ₀ v :=
    ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_directionalMarginal μ₀ v, Measure.directionalMarginal_def]
      exact (Measure.map_map (continuous_id.inner continuous_const).measurable hZ_euc_meas).symm)
  simpa only [hmap_n, hmap_lim] using h_dir_t

/-- **Theorem 3.1 ( of `arXiv:2504.00733`)**: let $T \in \mathbb{R}_+^d$,
$q \ge 1$, $m \in \mathbb{N}$ with $m > 2q$, and let $\{f_n\}_{n \in \mathbb{N}}$ converge to $f$
in $L^{2q}([0, T])$. Suppose $\{\theta_n\}_{n \in \mathbb{N}}$ are jointly measurable integration
kernels whose cumulative integrals $\zeta_n(t) = \int_{[0, t]} \theta_n(u)\, du$ converge in
finite-dimensional distributions to a Brownian sheet $\tilde{W}$, and suppose the uniform
$L^m$-moment bound
$$\mathbb{E}\!\left[\left|\int_{[0, T]} g_n(u)\,\theta_n(u)\,du\right|^m\right] \le
  C \left(\int_{[0, T]} |g_n(u)|^{2q}\,du\right)^{\frac{m}{2q}}$$
holds for all sequences $\{g_n\} \subset L^{2q}([0, T])$. Then the continuous processes
$X_n(t) = \int_{[0, t]} f_n(u)\,\theta_n(u)\,du$ converge in distribution in $C([0, T], \mathbb{R})$
to the Wiener integral process $X(t) = \int_{[0, t]} f(u)\,W(du)$. -/
theorem tendstoInDistribution_integral_kernel_of_moment_le :
    TendstoInDistribution X atTop Xlim P P' := by
  have hcomp_box : CompactSpace (paramBox T) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact (paramBox T))
  rw [tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset]
  exact ⟨isTight_of_kernel_moment_le hT hq hm hf hX_meas hθ_int hmom_int hmom hfn hfn_tendsto hX_eq,
    fdd_tendsto_of_kernel_moment_le hT hq hm hf hWtilde hXlim hX_meas hXlim_meas hθ_meas hζ_eq
      hθ_int hmom_int hmom hζ_fdd hfn hfn_tendsto hX_eq⟩

omit fn hfn hfn_tendsto hX_eq in
/-- **Constant-integrand specialization (Remark, line 254 of `arXiv:2504.00733`)**: taking
$f_n = f \in L^{2q}([0, T])$ for every $n$ in `tendstoInDistribution_integral_kernel_of_moment_le`
yields weak convergence in $C([0, T], \mathbb{R})$ of
$X_n(t) = \int_{[0, t]} f(u)\,\theta_n(u)\,du$ to $\int_{[0, t]} f(u)\,W(du)$. -/
theorem tendstoInDistribution_integral_kernel_const
    (hX_eq : ∀ n ω (t : paramBox T),
      X n ω t = ∫ u in Set.Icc (0 : Fin d → ℝ) t.1, f u * θ n u ω) :
    TendstoInDistribution X atTop Xlim P P' :=
  tendstoInDistribution_integral_kernel_of_moment_le hT hq hm hf hWtilde hXlim hX_meas
    hXlim_meas hθ_meas hζ_eq hθ_int hmom_int hmom hζ_fdd (fun _ ↦ hf) (by simp) hX_eq

/-- **Convergence of $k$-th moments of rectangular increments (Remark, lines 256–260 of
`arXiv:2504.00733`)**: under the hypotheses of Theorem 3.1
(`tendstoInDistribution_integral_kernel_of_moment_le`), for every $0 \le s \le t \le T$ and
integer $k < m$,
$$\lim_{n \to \infty} \mathbb{E}\!\left[(\Delta_s X_n(t))^k\right] =
  \mathbb{E}\!\left[(\Delta_s X(t))^k\right].$$ -/
theorem tendsto_rectIncrement_moment_of_moment_le
    {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {k : ℕ} (hkm : (k : ℝ) < (m : ℝ)) :
    Tendsto (fun n ↦ ∫ ω, (rectIncrement (extendBox hT (X n ω)) s t) ^ k ∂(P n)) atTop
      (𝓝 (∫ ω', (rectIncrement (extendBox hT (Xlim ω')) s t) ^ k ∂P')) := by
  let p : ℝ := 2 * q
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  let ψ_inc : C(paramBox T, ℝ) → ℝ := fun Y ↦ rectIncrement (extendBox hT Y) s t
  have hψ_cont : Continuous ψ_inc := by
    have heq : ψ_inc = fun Y : C(paramBox T, ℝ) ↦
        ∑ Jc : Finset (Fin d), (-1 : ℝ) ^ Jc.card *
          Y ⟨rectCorner s t Jc, ⟨hs.trans (rectCorner_mem_Icc hst Jc).1,
            (rectCorner_mem_Icc hst Jc).2.trans htT⟩⟩ := by
      ext Y; dsimp only [ψ_inc, rectIncrement_def]
      refine Finset.sum_congr rfl fun Jc _ ↦ ?_
      rw [extendBox_coe hT Y ⟨rectCorner s t Jc,
        ⟨hs.trans (rectCorner_mem_Icc hst Jc).1, (rectCorner_mem_Icc hst Jc).2.trans htT⟩⟩]
    rw [heq]; fun_prop
  have h_weak := (tendstoInDistribution_integral_kernel_of_moment_le hT hq hm hf hWtilde hXlim
    hX_meas hXlim_meas hθ_meas hζ_eq hθ_int hmom_int hmom hζ_fdd hfn hfn_tendsto
    hX_eq).continuous_comp hψ_cont
  let gn : ℕ → (Fin d → ℝ) → ℝ := fun n ↦ (openClosedRect s t).indicator (fn n)
  have hgn_mem (n : ℕ) : MemLp (gn n) (ENNReal.ofReal p) (boxMeasure T) :=
    (hfn n).indicator (measurableSet_openClosedRect s t).nullMeasurableSet
  have hinc_n (n : ℕ) (ω : Ω n) :
      rectIncrement (extendBox hT (X n ω)) s t = ∫ u in paramBox T, gn n u * θ n u ω :=
    rectIncrement_kernel_integral_eq hT hs hst htT (hX_eq n ω) (hθ_int n (fn n) (hfn n) ω)
  obtain ⟨B, hB_nonneg, hB⟩ := eLpNorm_toReal_bddAbove_of_sub_tendsto
    (ENNReal.one_le_ofReal.mpr (by linarith)) hf hfn hfn_tendsto
  let C_pos : ℝ := max C 1
  let M : ℝ := C_pos * (B ^ p) ^ ((m : ℝ) / p)
  have hY_bound (n : ℕ) : ∫ ω, |ψ_inc (X n ω)| ^ (m : ℝ) ∂(P n) ≤ M := by
    dsimp only [ψ_inc]; simp_rw [Real.rpow_natCast, hinc_n n]
    refine (hmom n gn hgn_mem).trans ?_
    have hint_le : ∫ u in paramBox T, |gn n u| ^ p ≤ B ^ p := by
      have h1 : ∫ u in paramBox T, |gn n u| ^ p ≤ ∫ u in paramBox T, |fn n u| ^ p := by
        refine setIntegral_mono_on (integrable_abs_rpow_of_memLp hp_pos (hgn_mem n))
          (integrable_abs_rpow_of_memLp hp_pos (hfn n)) (measurableSet_paramBox T) fun u _ ↦ ?_
        by_cases hu : u ∈ openClosedRect s t
        · simp only [gn, Set.indicator_of_mem hu, le_rfl]
        · simp only [gn, Set.indicator_of_notMem hu, abs_zero, Real.zero_rpow hp_pos.ne']
          exact Real.rpow_nonneg (abs_nonneg _) _
      have h2 : ∫ u in paramBox T, |fn n u| ^ p =
          ((eLpNorm (fn n) (ENNReal.ofReal p) (boxMeasure T)).toReal) ^ p := by
        change ∫ u, |fn n u| ^ p ∂(boxMeasure T) = _
        rw [← rpow_integral_toReal_eq_eLpNorm hp_pos (hfn n),
          ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      exact h1.trans (h2.trans_le (Real.rpow_le_rpow ENNReal.toReal_nonneg (hB n) hp_pos.le))
    have hpos_gn : 0 ≤ ∫ u in paramBox T, |gn n u| ^ p :=
      setIntegral_nonneg (measurableSet_paramBox T) fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    exact (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (Real.rpow_nonneg hpos_gn _)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hpos_gn hint_le (by positivity))
        (le_trans zero_le_one (le_max_right C 1)))
  let hf2 : MemLp f 2 (boxMeasure T) := hf.mono_exponent (two_le_ofReal_two_mul hq)
  let f_rect_lp : Lp ℝ 2 (boxMeasure T) :=
    (hf2.indicator (measurableSet_openClosedRect s t).nullMeasurableSet).toLp
      ((openClosedRect s t).indicator f)
  have hZ_int : Integrable (fun ω' ↦ |ψ_inc (Xlim ω')| ^ (m : ℝ)) P' := by
    have hg_int : Integrable (fun x : ℝ ↦ |x| ^ (m : ℝ)) (gaussianReal 0 (‖f_rect_lp‖₊ ^ 2)) := by
      simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal (m : ℝ≥0)).integrable_norm_rpow
        (Nat.cast_ne_zero.mpr (by intro h0; subst h0; simp at hm; linarith)) ENNReal.coe_ne_top
    refine ((hWtilde.1.hasLaw f_rect_lp).integrable_comp hg_int).congr ?_
    filter_upwards [ae_eq_wiener_rectIncrement hT hf2 hXlim hs hst htT] with ω' hω'
    dsimp only [f_rect_lp]; simp only [Function.comp_def, ψ_inc, hω']
  exact tendsto_integral_pow_of_tendstoInDistribution_of_rpow_le hkm
    (mul_nonneg (le_trans zero_le_one (le_max_right C 1))
      (Real.rpow_nonneg (Real.rpow_nonneg hB_nonneg p) _)) h_weak
    (fun n ↦ (hmom_int n gn hgn_mem).congr (.of_forall fun ω ↦ by
      dsimp only [ψ_inc]; rw [Real.rpow_natCast, hinc_n n ω])) hY_bound hZ_int

/-- **Even Gaussian moments of rectangular increments (Remark, lines 256–260 of
`arXiv:2504.00733`)**: for every $0 \le s \le t \le T$ and integer $r \in \mathbb{N}$ with
$2r < m$,
$$\lim_{n \to \infty} \mathbb{E}\!\left[(\Delta_s X_n(t))^{2r}\right] =
  \frac{(2r)!}{2^r r!} \left(\int_{(s, t]} f(u)^2\, du\right)^r.$$ -/
theorem tendsto_rectIncrement_even_moment_of_moment_le
    {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    {r : ℕ} (hrm : ((2 * r : ℕ) : ℝ) < (m : ℝ)) :
    Tendsto (fun n ↦ ∫ ω, (rectIncrement (extendBox hT (X n ω)) s t) ^ (2 * r) ∂(P n)) atTop
      (𝓝 (((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
        (∫ u in openClosedRect s t, (f u) ^ 2) ^ r)) := by
  have hbase := tendsto_rectIncrement_moment_of_moment_le hT hq hm hf hWtilde hXlim
    hX_meas hXlim_meas hθ_meas hζ_eq hθ_int hmom_int hmom hζ_fdd hfn hfn_tendsto hX_eq
    hs hst htT hrm
  let hf2 : MemLp f 2 (boxMeasure T) := hf.mono_exponent (two_le_ofReal_two_mul hq)
  let f_rect_lp : Lp ℝ 2 (boxMeasure T) :=
    (hf2.indicator (measurableSet_openClosedRect s t).nullMeasurableSet).toLp
      ((openClosedRect s t).indicator f)
  have hlim_eq : ∫ ω', (rectIncrement (extendBox hT (Xlim ω')) s t) ^ (2 * r) ∂P' =
      ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
        (∫ u in openClosedRect s t, (f u) ^ 2) ^ r := by
    have hcongr : ∫ ω', (rectIncrement (extendBox hT (Xlim ω')) s t) ^ (2 * r) ∂P' =
        ∫ ω', ((fun x : ℝ ↦ x ^ (2 * r)) ∘ W f_rect_lp) ω' ∂P' :=
      integral_congr_ae ((ae_eq_wiener_rectIncrement hT hf2 hXlim hs hst htT).mono fun ω'
        (hω' : rectIncrement (extendBox hT (Xlim ω')) s t = W f_rect_lp ω') ↦ by
          simp only [Function.comp_def, hω'])
    have hgauss_m := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
      (m := (0 : ℝ)) (v := ‖f_rect_lp‖₊ ^ 2) r
    simp only [sub_zero, NNReal.coe_pow, coe_nnNorm] at hgauss_m
    rw [hcongr, (hWtilde.1.hasLaw f_rect_lp).integral_comp (f := fun x : ℝ ↦ x ^ (2 * r))
      (by fun_prop), hgauss_m]
    have hdfac : (Nat.doubleFactorial (2 * r - 1) : ℝ) =
        ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) := by
      have h01 := integral_pow_gaussianReal_zero_one_even r
      have h01' := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
        (m := (0 : ℝ)) (v := 1) r
      simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h01'
      linarith
    rw [norm_sq_rect_toLp hs htT hf2, hdfac]; ring
  rwa [hlim_eq] at hbase

end MainTheorems

end Papers.arxiv_2504_00733
