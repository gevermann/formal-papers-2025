module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
public import PaperLib.Combinatorics.Analytic.Multivariate.DaffodilUniqueness
public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import PaperLib.Combinatorics.Analytic.Multivariate.LaplaceMethod
public import PaperLib.Combinatorics.Analytic.Multivariate.RankPeriodicity
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2505_06028.BoundarySaddle
public import Papers.arxiv_2505_06028.Defs
public import Papers.arxiv_2505_06028.SaddlePointExistence

public import Papers.arxiv_2505_06028.LaplaceRankPeriodicity
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Multivariate Large Powers Theorems (`arXiv:2505.06028`, Appendix A.2)

Formalization of Appendix A.2 of Emma Caizergues,
François Durand, Marc Noy, Élie de Panafieu, and Vlady Ravelomanana, *Probability of a
Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*
(`arXiv:2505.06028v1`): the multivariate large-powers asymptotic for $[z^{\bm{\kappa}_n}]
A(\bm{z}) B(\bm{z})^n$ with $\bm{\kappa}_n = \bm{\lambda} n + O(n^{\delta})$ ($\delta < 1/2$)
and for positive rational directions $\bm{\lambda} \in \mathbb{Q}_{>0}^d$.

## Main declarations

- `isEquivalent_large_powers_limit`: multivariate large-powers asymptotic along general
  integer index sequences $\bm{\kappa}_n = \bm{\lambda} n + O(n^{\delta})$ with $\delta < 1/2$.
- `isEquivalent_multivariate_large_powers`: multivariate large-powers asymptotic along
  rational ray multiples $n \bm{\lambda} \in \mathbb{N}^d$.

## Source correspondence

- `arxiv.tex`:
  - Appendix A.2 (`\label{sec_appendix-large-powers}`, lines 2452–2853).

## Formalization notes

- In Appendix A.2 (Equation `\label{eq:phi_gaussian}`, line 2667 of `arXiv:2505.06028v1`), the
  quadratic term in the Taylor expansion of $\phi(\bm{\theta})$ is written with a minus sign
  $-\frac{1}{2} \bm{\theta}^{\mathsf{T}} \bm{H} \bm{\theta}$, whereas the second derivative of
  $\phi(\bm{\theta}) = i \bm{\lambda}^{\mathsf{T}} \bm{\theta} -
    \log(B(\bm{\zeta} e^{i\bm{\theta}}) / B(\bm{\zeta}))$
  at $\bm{0}$ is $+\bm{H}$, matching $-n \mathrm{Re}(\phi(\bm{\theta})) =
    -\frac{n}{2} \bm{\theta}^{\mathsf{T}} \bm{H} \bm{\theta} + O(n \varepsilon_n^3)$ at line 2758.
-/
public section

namespace Papers.arxiv_2505_06028

open MeasureTheory Filter Asymptotics MvPowerSeries
open scoped Topology

/-! ### 3. Appendix A.2: Multivariate Large Powers Theorems -/

private lemma cont_finset_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma posDef_lower_norm_sq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    ∃ c > 0, ∀ x : Fin d → ℝ, c * ‖x‖ ^ 2 ≤ dotProduct x (P.mulVec x) := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have hcont : Continuous (fun x : Fin d → ℝ ↦ dotProduct x (P.mulVec x)) := by
      simp only [dotProduct, Matrix.mulVec]; exact cont_finset_sum _ fun j _ ↦
        (continuous_apply j).mul
          (cont_finset_sum _ fun k _ ↦ continuous_const.mul (continuous_apply k))
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn
      ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, by simp [Pi.norm_single]⟩ hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
      have h1 : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀_mem
      rw [h, norm_zero] at h1; norm_num at h1
    refine ⟨dotProduct x₀ (P.mulVec x₀), hP.dotProduct_mulVec_pos hx₀_ne, fun x ↦ ?_⟩
    by_cases hx : x = 0; · subst hx; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmin : dotProduct x₀ (P.mulVec x₀) ≤ dotProduct (‖x‖⁻¹ • x) (P.mulVec (‖x‖⁻¹ • x)) :=
        hx₀_min (by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hnx, inv_mul_cancel₀ hnx.ne'])
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        show ‖x‖⁻¹ * (‖x‖⁻¹ * dotProduct x (P.mulVec x)) = (‖x‖ ^ 2)⁻¹ * dotProduct x (P.mulVec x)
          by ring, le_inv_mul_iff₀ (sq_pos_of_pos hnx)] at hmin; linarith

private lemma integral_mulVec_det' {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) (g : (Fin d → ℝ) → E) :
    ∫ x in (fun y ↦ A.mulVec y) '' s, g x = ∫ y in s, |A.det| • g (A.mulVec y) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hinj : Set.InjOn L s := fun x _ y _ hxy ↦ by
    have hmul : A.mulVec (x - y) = 0 := by simpa [L, Matrix.mulVec_sub, sub_eq_zero] using hxy
    have hinv : A⁻¹.mulVec (A.mulVec (x - y)) = 0 := by rw [hmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] at hinv
    exact sub_eq_zero.mp hinv
  have hdet : L.det = A.det := LinearMap.det_toLin' A
  change ∫ x in L '' s, g x = _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj g, hdet]; rfl

private lemma tendsto_rpow_half_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
  have hscale := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop)).const_mul ((δ ^ d)⁻¹)
  simp only [mul_zero] at hscale
  refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) (hscale.congr fun n ↦ by
    change (δ ^ d)⁻¹ * (((n : ℝ) * δ) ^ d * Real.exp (-((n : ℝ) * δ))) =
      (n : ℝ) ^ d * Real.exp (-(n : ℝ) * δ)
    rw [neg_mul]; field_simp [pow_ne_zero d hδ.ne']; ring)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le; rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

private lemma norm_le_of_fderiv_norm_le' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {δ M : ℝ} (hM : 0 ≤ M) (hg0 : g 0 = 0) (m : ℕ)
    (hdiff : ∀ z ∈ Metric.ball (0 : E) δ, DifferentiableAt ℝ g z)
    (hbound : ∀ z ∈ Metric.ball (0 : E) δ, ‖fderiv ℝ g z‖ ≤ M * ‖z‖ ^ m) :
    ∀ x ∈ Metric.ball (0 : E) δ, ‖g x‖ ≤ M * ‖x‖ ^ (m + 1) := fun x hx ↦ by
  have hs : Metric.closedBall (0 : E) ‖x‖ ⊆ Metric.ball 0 δ := fun z hz ↦ by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hz hx ⊢
    exact hz.trans_lt hx
  simpa [hg0, pow_succ, mul_assoc] using Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz ↦ hdiff z (hs hz)) (fun z hz ↦ (hbound z (hs hz)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (by simpa [dist_zero_right] using hz) m) hM))
    (convex_closedBall 0 ‖x‖) (Metric.mem_closedBall_self (norm_nonneg x))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))

private lemma isBigO_sub_quad_of_contDiffAt_three {d : ℕ} {φ : (Fin d → ℝ) → ℂ}
    (hφ : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = 0) (hdf0 : fderiv ℝ φ 0 = 0)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH_symm : H.IsSymm)
    (hH_entry : ∀ j k : Fin d,
      ((H j k : ℝ) : ℂ) = fderiv ℝ (fun θ ↦ fderiv ℝ φ θ (Pi.single k 1)) 0 (Pi.single j 1)) :
    (fun θ : Fin d → ℝ ↦
      φ θ - (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, ((H j k : ℝ) : ℂ) *
        (θ j : ℂ) * (θ k : ℂ)) =O[𝓝 0] (fun θ ↦ ‖θ‖ ^ 3) := by
  let B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ φ) 0
  have hsymm : IsSymmSndFDerivAt ℝ φ 0 := hφ.isSymmSndFDerivAt (by simp; norm_num)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hφ.contDiffOn (n := 3) (le_refl _) (by simp)
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hf_cd : ∀ z ∈ Metric.ball (0 : Fin d → ℝ) δ₀, ContDiffAt ℝ 3 φ z := fun z hz ↦
    hU_cd.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hball_sub)
  let r : (Fin d → ℝ) → ℂ := fun x ↦ φ x - (1 / 2 : ℝ) • (B x x)
  let D₁ : (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℂ) := fun x ↦ fderiv ℝ φ x - B x
  have hr_fd : ∀ z ∈ Metric.ball (0 : Fin d → ℝ) δ₀, HasFDerivAt r (D₁ z) z := fun z hz ↦ by
    refine ((hf_cd z hz).differentiableAt (by norm_num)).hasFDerivAt.sub
      (((B.hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_smul (1 / 2 : ℝ)).congr_fderiv ?_)
    ext v; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, id_eq]
    rw [hsymm v z, ← two_smul ℝ (B z v), smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hD₁_0 : fderiv ℝ D₁ 0 = 0 := ((((hf_cd 0 (Metric.mem_ball_self hδ₀_pos)).fderiv_right
    (m := 2) (by norm_num) |>.differentiableAt (by norm_num)).hasFDerivAt).sub
    B.hasFDerivAt).fderiv.trans (sub_self B)
  have hD₂_0 : DifferentiableAt ℝ (fderiv ℝ D₁) 0 := ((((hf_cd 0 (Metric.mem_ball_self
    hδ₀_pos)).fderiv_right (m := 2) (by norm_num)).sub B.contDiff.contDiffAt).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hbig : (fun z : Fin d → ℝ ↦ fderiv ℝ D₁ z) =O[𝓝 0] (fun z ↦ z) := by
    simpa [hD₁_0] using hD₂_0.isBigO_sub
  obtain ⟨M₀, hM₀⟩ := hbig.bound
  let M : ℝ := max M₀ 0; obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hM₀
  have hD₁_bd : ∀ x ∈ Metric.ball (0 : Fin d → ℝ) (min δ₀ δ₁), ‖D₁ x‖ ≤ M * ‖x‖ ^ 2 :=
    norm_le_of_fderiv_norm_le' (le_max_right M₀ 0) (by simp [D₁, hdf0]) 1
      (fun z hz ↦ (((hf_cd z (Metric.ball_subset_ball (min_le_left _ _) hz)).fderiv_right (m := 2)
        (by norm_num)).differentiableAt (by norm_num)).sub B.differentiableAt)
      (fun z hz ↦ ((by simpa using hδ₁ (Metric.ball_subset_ball (min_le_right _ _) hz) :
        ‖fderiv ℝ D₁ z‖ ≤ M₀ * ‖z‖).trans (mul_le_mul_of_nonneg_right (le_max_left M₀ 0)
        (norm_nonneg z))).trans_eq (by rw [pow_one]))
  have hr_bd : ∀ x ∈ Metric.ball (0 : Fin d → ℝ) (min δ₀ δ₁), ‖r x‖ ≤ M * ‖x‖ ^ 3 :=
    norm_le_of_fderiv_norm_le' (le_max_right M₀ 0) (by simp [r, hφ0]) 2
      (fun z hz ↦ (hr_fd z (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt)
      (fun z hz ↦ (hr_fd z (Metric.ball_subset_ball (min_le_left _ _) hz)).fderiv ▸ hD₁_bd z hz)
  have hB_entry : ∀ j k : Fin d, B (Pi.single j 1) (Pi.single k 1) = ((H j k : ℝ) : ℂ) := by
    intro j k; rw [hH_entry j k]
    have hd0 := (hφ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).hasFDerivAt.comp 0
      hd0.hasFDerivAt).fderiv.symm ▸ rfl
  refine (isBigO_iff.mpr ⟨M, Filter.Eventually.mono (Metric.ball_mem_nhds 0
    (lt_min hδ₀_pos hδ₁_pos)) fun x hx ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 3)]; exact hr_bd x hx⟩).congr'
    (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
  have hBθ : B θ θ = ∑ j : Fin d, ∑ k : Fin d, ((H j k : ℝ) : ℂ) * (θ j : ℂ) * (θ k : ℂ) := by
    conv_lhs => rw [show θ = ∑ j : Fin d, θ j • Pi.single j (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Complex.real_smul, hB_entry]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show H k j = H j k from congr_fun (congr_fun hH_symm j) k]; ring
  dsimp only [r]; rw [hBθ, Complex.real_smul]; push_cast; rfl

private lemma torus_evalComplex_continuous_and_bound {d : ℕ} (F : MvPowerSeries (Fin d) ℝ)
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hF : F.OnClosedPolydisc ζ) :
    Continuous (fun θ : Fin d → ℝ ↦ F.evalComplex (Complex.torusPoint ζ θ)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : Fin d → ℝ, ‖F.evalComplex (Complex.torusPoint ζ θ)‖ ≤ M := by
  let term : (Fin d →₀ ℕ) → (Fin d → ℝ) → ℂ := fun n θ ↦
    ((MvPowerSeries.coeff n F : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (n j)) *
      Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * (θ j : ℂ))
  let bound : (Fin d →₀ ℕ) → ℝ := fun n ↦ |MvPowerSeries.coeff n F| * ∏ j : Fin d, ζ j ^ (n j)
  have hb_sum : Summable bound := by
    simpa [onClosedPolydisc_def, bound, fun j ↦ abs_of_nonneg (hζ j)] using hF
  have hterm_le : ∀ n θ, ‖term n θ‖ ≤ bound n := fun n θ ↦ by
    have hre : (∑ j : Fin d, Complex.I * (n j : ℂ) * (θ j : ℂ)).re = 0 := by simp [Complex.mul_re]
    simp only [term, bound, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, norm_pow,
      abs_of_nonneg (hζ _), Complex.norm_exp, hre, Real.exp_zero, mul_one, le_refl]
  have heq : (fun θ : Fin d → ℝ ↦ F.evalComplex (Complex.torusPoint ζ θ)) =
      fun θ ↦ ∑' n, term n θ := by
    ext θ; rw [evalComplex_def]; refine tsum_congr fun n ↦ ?_
    simp only [term, Complex.torusPoint_apply, Complex.exp_sum, Finset.prod_mul_distrib, mul_pow,
      ← Complex.exp_nat_mul, mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun j _ ↦ congr_arg Complex.exp (by ring)
  refine ⟨heq ▸ continuous_tsum (fun n ↦ continuous_const.mul (Complex.continuous_exp.comp
      (cont_finset_sum _ fun j _ ↦ continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_apply j))))) hb_sum hterm_le, ∑' n, bound n, tsum_nonneg fun n ↦
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _), fun θ ↦ ?_⟩
  rw [congr_fun heq θ]
  have hgn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm_le n θ) hb_sum
  exact (norm_tsum_le_tsum_norm hgn).trans (hgn.tsum_mono hb_sum fun n ↦ hterm_le n θ)

private lemma phi_derivs_and_contDiff {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {τ lam : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hgrad : B.cumulantGrad τ = lam) :
    let ζ := Real.expVec τ
    let g : (Fin d → ℝ) → ℂ := fun θ ↦ B.evalComplex (Complex.torusPoint ζ θ) / (B.evalReal ζ : ℂ)
    let φ : (Fin d → ℝ) → ℂ :=
      fun θ ↦ Complex.I * ((∑ j : Fin d, lam j * θ j : ℝ) : ℂ) - Complex.log (g θ)
    ∃ r₀ > 0,
      (∀ θ ∈ Metric.ball (0 : Fin d → ℝ) r₀, ‖g θ - 1‖ < 1 / 2 ∧ g θ ∈ Complex.slitPlane) ∧
      ContDiffAt ℝ 3 φ 0 ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      ∀ j k : Fin d, ((B.cumulantHessian τ j k : ℝ) : ℂ) =
        fderiv ℝ (fun θ ↦ fderiv ℝ φ θ (Pi.single k 1)) 0 (Pi.single j 1) := by
  intro ζ g φ
  have hζ_pos := Real.expVec_pos τ; have hB_conv_ζ := mem_logConvDomain_iff.mp hτ_mem
  have hB_closed := hB_conv_ζ.onClosedPolydisc
  have hBZ_pos := evalReal_expVec_pos_of_ne_zero hB hB_closed
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := (MvPowerSeries.contDiff_evalComplex_torusPoint
    (fun j ↦ (hζ_pos j).le) hB_conv_ζ).div_const _
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
  have hg0 : g 0 = 1 := by
    simp only [g, Complex.torusPoint_zero_right, MvPowerSeries.evalComplex_ofReal]
    exact div_self (Complex.ofReal_ne_zero.mpr hBZ_pos.ne')
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp
    (hg_cd.continuous.continuousAt.preimage_mem_nhds
      (by rw [hg0]; exact Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)))
  have hg_lt : ∀ θ ∈ Metric.ball (0 : Fin d → ℝ) r₀, ‖g θ - 1‖ < 1 / 2 := fun θ hθ ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hr₀_ball hθ
  have hg_slit : ∀ θ ∈ Metric.ball (0 : Fin d → ℝ) r₀, g θ ∈ Complex.slitPlane := fun θ hθ ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      linarith [(abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hg_lt θ hθ))).1,
        Complex.sub_re (g θ) 1, Complex.one_re]))
  let L_lam : (Fin d → ℝ) →L[ℝ] ℂ :=
    ∑ l : Fin d, (Complex.I * (lam l : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj l))
  have hL_single : ∀ k, L_lam (Pi.single k 1) = Complex.I * (lam k : ℂ) := fun k ↦ by
    simp only [L_lam, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  have hφ_eq : φ = fun θ ↦ L_lam θ - (Complex.log ∘ g) θ := by
    ext θ; simp only [φ, L_lam, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact congr_arg (· - _) (Finset.sum_congr rfl fun l _ ↦ by ring)
  have hφ_cd : ContDiffAt ℝ 3 φ 0 := by
    rw [hφ_eq]; exact (L_lam.contDiff.contDiffAt.of_le le_top).sub
      (((Complex.contDiffAt_log (hg0 ▸ Complex.one_mem_slitPlane)
        (n := (3 : ℕ∞))).restrict_scalars ℝ).comp 0 (hg_cd.contDiffAt.of_le (by norm_num)))
  let p : (Fin d →₀ ℕ) → ℝ := B.boltzmannProb τ
  have hp_nn : ∀ n, 0 ≤ p n := boltzmannProb_nonneg τ
  let eTerm : (Fin d →₀ ℕ) → (Fin d → ℝ) → ℂ :=
    fun n θ ↦ Complex.exp (∑ l : Fin d, Complex.I * (n l : ℂ) * (θ l : ℂ))
  have heTerm_norm : ∀ n θ, ‖eTerm n θ‖ = 1 := fun n θ ↦ by
    simp [eTerm, Complex.norm_exp, Complex.mul_re]
  have heTerm_shift : ∀ (n : Fin d →₀ ℕ) (θ : Fin d → ℝ) (k : Fin d) (t : ℝ),
      eTerm n (θ + t • Pi.single k 1) =
        eTerm n θ * Complex.exp ((Complex.I * (n k : ℂ)) * (t : ℂ)) := fun n θ k t ↦ by
    simp only [eTerm, ← Complex.exp_add]; congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      mul_add, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
  have hg_series : ∀ θ, g θ = ∑' n : Fin d →₀ ℕ, (p n : ℂ) * eTerm n θ := fun θ ↦ by
    simp only [g, evalComplex_def, div_eq_mul_inv, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_
    have hp_eq : p n = (MvPowerSeries.coeff n B * ∏ l : Fin d, ζ l ^ (n l)) *
        (B.evalReal ζ)⁻¹ := by
      simp [p, ζ, boltzmannProb_def, boltzmannWeight_eq_coeff_mul_prod_exp, Real.expVec_apply,
        div_eq_mul_inv]
    simp only [hp_eq, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_prod,
      Complex.ofReal_pow, eTerm, Complex.exp_sum, Complex.torusPoint_apply, mul_pow,
      Finset.prod_mul_distrib, ← Complex.exp_nat_mul]
    rw [show (∏ l : Fin d, Complex.exp ((n l : ℂ) * (Complex.I * (θ l : ℂ)))) =
      ∏ l : Fin d, Complex.exp (Complex.I * (n l : ℂ) * (θ l : ℂ)) from
        Finset.prod_congr rfl fun l _ ↦ congr_arg Complex.exp (by ring)]; ring
  have hp_prod : ∀ q : Fin d →₀ ℕ, Summable fun n ↦ p n * ∏ l : Fin d, (n l : ℝ) ^ q l :=
    fun q ↦ ((summable_boltzmannWeight_mul_prod_nat hτ_mem q).div_const (B.evalReal ζ)).congr
      fun n ↦ by simp [p, ζ, boltzmannProb_def, div_mul_eq_mul_div]
  have hp_sum0 : Summable p := (hp_prod 0).congr fun n ↦ by simp
  have hfa : ∀ (a : Fin d) (n : Fin d →₀ ℕ),
      (∏ l : Fin d, (n l : ℝ) ^ ((Finsupp.single a 1 : Fin d →₀ ℕ) l)) = (n a : ℝ) :=
    fun a n ↦ by rw [Finset.prod_eq_single a (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
  have hp_1 : ∀ a : Fin d, Summable (fun n ↦ p n * (n a : ℝ)) := fun a ↦
    (hp_prod (Finsupp.single a 1)).congr fun n ↦ by rw [hfa a]
  have hp_jk : ∀ j k : Fin d, Summable (fun n ↦ p n * (n j : ℝ) * (n k : ℝ)) := fun j k ↦
    (hp_prod (Finsupp.single j 1 + Finsupp.single k 1)).congr fun n ↦ by
      simp [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, hfa j, hfa k, mul_assoc]
  have hcexp_line : ∀ (c w : ℂ) (y : ℝ),
      HasDerivAt (fun t : ℝ ↦ c * Complex.exp (w * (t : ℂ)))
        ((c * w) * Complex.exp (w * (y : ℂ))) y := fun c w y ↦
    (((Complex.hasDerivAt_exp (w * (y : ℂ))).comp (y : ℂ)
      ((hasDerivAt_id (y : ℂ)).const_mul w)).comp_ofReal.const_mul c).congr_deriv (by ring)
  have hg_d1_eq : ∀ (k : Fin d) (θ : Fin d → ℝ), fderiv ℝ g θ (Pi.single k 1) =
      ∑' n : Fin d →₀ ℕ, ((p n : ℂ) * (Complex.I * (n k : ℂ))) * eTerm n θ := fun k θ ↦ by
    have hg_line : HasDerivAt (fun t : ℝ ↦ g (θ + t • Pi.single k 1))
        (fderiv ℝ g θ (Pi.single k 1)) 0 := by
      convert ((hg_diff (θ + (0 : ℝ) • Pi.single k 1)).hasFDerivAt.comp_hasDerivAt 0
        (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add θ)) using 1
      · rfl
      · simp
    have hsum0 : Summable fun n : Fin d →₀ ℕ ↦
        ((p n : ℂ) * eTerm n θ) * Complex.exp ((Complex.I * (n k : ℂ)) * ((0 : ℝ) : ℂ)) :=
      Summable.of_norm_bounded hp_sum0 fun n ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn n),
          heTerm_norm, mul_one]; simp
    have htsum := hasDerivAt_tsum (hp_1 k) (fun n y ↦
        hcexp_line ((p n : ℂ) * eTerm n θ) (Complex.I * (n k : ℂ)) y) (fun n y ↦ by
      have hre : (Complex.I * (n k : ℂ) * (y : ℂ)).re = 0 := by simp [Complex.mul_re]
      simp only [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hp_nn n), heTerm_norm, Complex.norm_I,
        Complex.norm_natCast, one_mul, le_refl]) hsum0 0
    have hfun : (fun t : ℝ ↦ g (θ + t • Pi.single k 1)) =
        fun t : ℝ ↦ ∑' n : Fin d →₀ ℕ,
          ((p n : ℂ) * eTerm n θ) * Complex.exp ((Complex.I * (n k : ℂ)) * (t : ℂ)) := by
      ext t; simp_rw [hg_series, heTerm_shift, mul_assoc]
    rw [hfun] at hg_line; rw [hg_line.unique htsum]; refine tsum_congr fun n ↦ by simp; ring
  have hg_d1_0 : ∀ k : Fin d, fderiv ℝ g 0 (Pi.single k 1) = Complex.I * (lam k : ℂ) := fun k ↦ by
    have hlam_k : ∑' n, p n * (n k : ℝ) = lam k := by
      rw [← hgrad, MvPowerSeries.cumulantGrad_apply]
    rw [hg_d1_eq k 0]
    simp_rw [show ∀ n, eTerm n 0 = 1 from fun n ↦ by simp [eTerm], mul_one,
      show ∀ n, (p n : ℂ) * (Complex.I * (n k : ℂ)) = Complex.I * ((p n * (n k : ℝ) : ℝ) : ℂ)
        from fun n ↦ by push_cast; ring, tsum_mul_left, ← Complex.ofReal_tsum, hlam_k]
  have hd1_g : ∀ k : Fin d, HasFDerivAt (fun θ ↦ fderiv ℝ g θ (Pi.single k 1))
      (fderiv ℝ (fun θ ↦ fderiv ℝ g θ (Pi.single k 1)) 0) 0 := by
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
      ((hg_cd.fderiv_right (m := 2) (by simp)).differentiable (by simp)) 0
    exact fun k ↦ (by
      convert ((ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)).hasFDerivAt
        (x := fderiv ℝ g 0)).comp 0 hdiff_fd.hasFDerivAt using 1
      rfl : HasFDerivAt (fun θ ↦ fderiv ℝ g θ (Pi.single k 1)) _ 0).differentiableAt.hasFDerivAt
  have hg_d2_0 : ∀ j k : Fin d,
      fderiv ℝ (fun θ ↦ fderiv ℝ g θ (Pi.single k 1)) 0 (Pi.single j 1) =
        -∑' n : Fin d →₀ ℕ, ((p n * (n j : ℝ) * (n k : ℝ) : ℝ) : ℂ) := fun j k ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (t • Pi.single j 1) (Pi.single k 1))
        (fderiv ℝ (fun θ ↦ fderiv ℝ g θ (Pi.single k 1)) 0 (Pi.single j 1)) 0 := by
      convert (by simpa using hd1_g k :
          HasFDerivAt (fun θ ↦ fderiv ℝ g θ (Pi.single k 1)) _
            ((0 : ℝ) • Pi.single j 1)).comp_hasDerivAt
        0 ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin d → ℝ)) using 1
      · rfl
      · simp
    have hsum0 : Summable fun n : Fin d →₀ ℕ ↦
        ((p n : ℂ) * (Complex.I * (n k : ℂ))) *
          Complex.exp ((Complex.I * (n j : ℂ)) * ((0 : ℝ) : ℂ)) :=
      Summable.of_norm_bounded (hp_1 k) fun n ↦ by
        simp only [norm_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp_nn n), Complex.norm_I,
          Complex.norm_natCast, one_mul, le_refl]
    have htsum := hasDerivAt_tsum (hp_jk j k) (fun n y ↦
        hcexp_line ((p n : ℂ) * (Complex.I * (n k : ℂ))) (Complex.I * (n j : ℂ)) y) (fun n y ↦ by
      have hre : (Complex.I * (n j : ℂ) * (y : ℂ)).re = 0 := by simp [Complex.mul_re]
      simp only [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hp_nn n), Complex.norm_I, Complex.norm_natCast, one_mul]
      ring_nf; rfl) hsum0 0
    have hfun : (fun t : ℝ ↦ fderiv ℝ g (t • Pi.single j 1) (Pi.single k 1)) =
        fun t : ℝ ↦ ∑' n : Fin d →₀ ℕ, ((p n : ℂ) * (Complex.I * (n k : ℂ))) *
          Complex.exp ((Complex.I * (n j : ℂ)) * (t : ℂ)) := by
      ext t; rw [hg_d1_eq]; refine tsum_congr fun n ↦ ?_
      rw [show (t • Pi.single j (1 : ℝ)) = 0 + t • Pi.single j 1 from (zero_add _).symm,
        heTerm_shift, show eTerm n 0 = 1 from by simp [eTerm], one_mul]
    rw [hfun] at hline
    rw [hline.unique htsum, ← tsum_neg]; refine tsum_congr fun n ↦ ?_
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    calc ((p n : ℂ) * (Complex.I * (n k : ℂ))) * (Complex.I * (n j : ℂ))
        = (p n : ℂ) * (n j : ℂ) * (n k : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -((p n : ℂ) * (n j : ℂ) * (n k : ℂ)) := by rw [Complex.I_mul_I]; ring
  have hφ_fd : ∀ θ ∈ Metric.ball (0 : Fin d → ℝ) r₀,
      HasFDerivAt φ (L_lam - (g θ)⁻¹ • fderiv ℝ g θ) θ := fun θ hθ ↦ by
    rw [hφ_eq]; exact L_lam.hasFDerivAt.sub ((Complex.hasDerivAt_log
      (hg_slit θ hθ)).comp_hasFDerivAt θ (hg_diff θ).hasFDerivAt)
  have hdf0 : fderiv ℝ φ 0 = 0 := by
    rw [(hφ_fd 0 (Metric.mem_ball_self hr₀_pos)).fderiv]
    ext θ; conv_lhs => rw [show θ = ∑ k : Fin d, θ k • Pi.single k (1 : ℝ) by
      ext l; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [sub_apply, map_sum, map_smul, zero_apply, hg0, inv_one, one_smul]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hL_single k, hg_d1_0 k, sub_self, smul_zero]
  have hH_eq : ∀ j k : Fin d, ((B.cumulantHessian τ j k : ℝ) : ℂ) =
      fderiv ℝ (fun θ ↦ fderiv ℝ φ θ (Pi.single k 1)) 0 (Pi.single j 1) := fun j k ↦ by
    have hev : (fun θ ↦ fderiv ℝ φ θ (Pi.single k 1)) =ᶠ[𝓝 (0 : Fin d → ℝ)]
        fun θ ↦ Complex.I * (lam k : ℂ) - (g θ)⁻¹ * fderiv ℝ g θ (Pi.single k 1) :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : Fin d → ℝ) hr₀_pos) fun θ hθ ↦ by
        dsimp only; rw [(hφ_fd θ hθ).fderiv]; simp [hL_single k, smul_eq_mul]
    have hinv_fd : HasFDerivAt (fun θ ↦ (g θ)⁻¹) ((-(1 : ℂ)) • fderiv ℝ g 0) 0 := by
      convert (hasDerivAt_inv (hg0 ▸ one_ne_zero : g 0 ≠ 0)).comp_hasFDerivAt 0
        (hg_diff 0).hasFDerivAt using 1
      · rfl
      · simp [hg0]
    have hprod_fd : HasFDerivAt (fun θ ↦ Complex.I * (lam k : ℂ) -
        (g θ)⁻¹ * fderiv ℝ g θ (Pi.single k 1)) _ 0 :=
      (hinv_fd.mul (hd1_g k)).const_sub _
    rw [hev.fderiv_eq, hprod_fd.fderiv]
    simp only [neg_smul, one_smul, smul_neg, neg_add_rev, neg_neg, add_apply,
      smul_apply, smul_eq_mul, neg_apply, hg0, hg_d1_0, hg_d2_0 j k]
    have hH_val : B.cumulantHessian τ j k =
        (∑' n, p n * (n j : ℝ) * (n k : ℝ)) - lam j * lam k := by
      simp only [MvPowerSeries.cumulantHessian_apply, hgrad]
      simp_rw [show ∀ n, B.boltzmannProb τ n * ((n j : ℝ) - lam j) * ((n k : ℝ) - lam k) =
        p n * (n j : ℝ) * (n k : ℝ) - lam k * (p n * (n j : ℝ)) -
          lam j * (p n * (n k : ℝ)) + (lam j * lam k) * p n from fun n ↦ by dsimp [p]; ring]
      have hlj : ∑' n, p n * (n j : ℝ) = lam j := by rw [← hgrad, MvPowerSeries.cumulantGrad_apply]
      have hlk : ∑' n, p n * (n k : ℝ) = lam k := by rw [← hgrad, MvPowerSeries.cumulantGrad_apply]
      rw [(((hp_jk j k).sub ((hp_1 j).mul_left (lam k))).sub ((hp_1 k).mul_left (lam j))).tsum_add
          (hp_sum0.mul_left (lam j * lam k)),
        ((hp_jk j k).sub ((hp_1 j).mul_left (lam k))).tsum_sub ((hp_1 k).mul_left (lam j)),
        (hp_jk j k).tsum_sub ((hp_1 j).mul_left (lam k)), tsum_mul_left, tsum_mul_left,
        tsum_mul_left, hlj, hlk, tsum_boltzmannProb_eq_one hB hB_closed]; ring
    rw [hH_val, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast]; ring_nf; rw [Complex.I_sq]; ring
  exact ⟨r₀, hr₀_pos, fun θ hθ ↦ ⟨hg_lt θ hθ, hg_slit θ hθ⟩, hφ_cd, by simp [φ, hg0], hdf0, hH_eq⟩

/-- Multivariate large powers limit theorem (`arxiv.tex`, Theorem `\label{th_large-powers-limit}`,
lines 2580–2853): asymptotic formula for $[z^{\kappa_n}] A(z) B(z)^n$ when
$\kappa_n = \lambda n + O(n^\delta)$ with $\delta < 1/2$. -/
theorem isEquivalent_large_powers_limit {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    (hB_conv : B.ConvergesNear 0)
    {lam : Fin d → ℝ}
    (hbnd : DoesNotTendToInfOnBoundary B.logConvDomain
      (fun t ↦ B.cumulantGF t - ∑ j : Fin d, lam j * t j))
    {τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_min : ∀ t ∈ B.logConvDomain,
      B.cumulantGF τ - ∑ j : Fin d, lam j * τ j ≤ B.cumulantGF t - ∑ j : Fin d, lam j * t j)
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ)) (hA_ne : A.evalReal (Real.expVec τ) ≠ 0)
    {δ : ℝ} (hδ : δ < 1 / 2) {κ : ℕ → Fin d →₀ ℕ}
    (hκ : ∀ j : Fin d, (fun n : ℕ ↦ (κ n j : ℝ) - lam j * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ δ)) :
    let ζ := Real.expVec τ
    let H := B.cumulantHessian τ
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) (A * B ^ n))
      (fun n : ℕ ↦ (A.evalReal ζ / Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ d * H.det)) *
        (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j))) := by
  intro ζ H
  by_cases hd0 : d = 0
  · subst hd0; refine Asymptotics.IsEquivalent.refl.congr_right (Eventually.of_forall fun n ↦ ?_)
    have hev : ∀ F : MvPowerSeries (Fin 0) ℝ, F.evalReal ζ = MvPowerSeries.coeff 0 F := fun F ↦ by
      rw [evalReal_def, tsum_eq_single (0 : Fin 0 →₀ ℕ) fun m hm ↦
        (hm (Subsingleton.elim m 0)).elim]
      simp
    dsimp only; rw [Subsingleton.elim (κ n) 0, MvPowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, map_pow, ← MvPowerSeries.coeff_zero_eq_constantCoeff, ← hev A, ← hev B]
    simp [Matrix.det_isEmpty]
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0; have hB : B ≠ 0 := ne_zero_of_hasFullRank hd hrank
  have hζ_pos := Real.expVec_pos τ
  have hB_closed := (mem_logConvDomain_iff.mp hτ_mem).onClosedPolydisc
  have hBZ_pos : 0 < B.evalReal ζ := evalReal_expVec_pos_of_ne_zero hB hB_closed
  have hH_posDef := posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank hτ_mem
  have hH_det_pos : 0 < H.det := hH_posDef.det_pos
  obtain ⟨τ₀, ⟨hτ₀_mem, _, hgrad₀⟩, -⟩ :=
    existsUnique_min_cumulantGF_sub_of_doesNotTendToInfOnBoundary hB hrank hB_conv lam hbnd
  have hgrad : B.cumulantGrad τ = lam := (show τ = τ₀ by
    by_contra hne; linarith [hτ_min τ₀ hτ₀_mem,
      MvPowerSeries.cumulantGF_sub_lt_of_cumulantGrad_eq_of_mem_logConvDomain
        hrank hτ₀_mem hτ_mem hgrad₀ hne]) ▸ hgrad₀
  let g : (Fin d → ℝ) → ℂ := fun θ ↦ B.evalComplex (Complex.torusPoint ζ θ) / (B.evalReal ζ : ℂ)
  let a : (Fin d → ℝ) → ℂ := fun θ ↦ A.evalComplex (Complex.torusPoint ζ θ)
  let φ : (Fin d → ℝ) → ℂ :=
    fun θ ↦ Complex.I * ((∑ j : Fin d, lam j * θ j : ℝ) : ℂ) - Complex.log (g θ)
  obtain ⟨r₀, hr₀_pos, hg_ball, hφ_cd, hφ0, hdf0, hH_entry⟩ :=
    phi_derivs_and_contDiff hB hτ_mem hgrad
  obtain ⟨K₀, hK₀⟩ := (isBigO_sub_quad_of_contDiffAt_three hφ_cd hφ0 hdf0
    (isSymm_cumulantHessian B τ) hH_entry).bound
  let M₃ : ℝ := max K₀ 1
  have hM₃_pos : 0 < M₃ := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp (by
    filter_upwards [hK₀] with θ hθ
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg θ) 3)] at hθ
    exact hθ.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (by positivity)) :
    ∀ᶠ θ in 𝓝 (0 : Fin d → ℝ), ‖φ θ - (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
      ((H j k : ℝ) : ℂ) * (θ j : ℂ) * (θ k : ℂ)‖ ≤ M₃ * ‖θ‖ ^ 3)
  obtain ⟨c₀, hc₀_pos, hH_lower⟩ := posDef_lower_norm_sq hH_posDef
  let η : ℝ := min (min r₀ r₁) (min Real.pi (c₀ / (4 * M₃))) / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_η0 : η < min (min r₀ r₁) (min Real.pi (c₀ / (4 * M₃))) := half_lt_self
    (lt_min (lt_min hr₀_pos hr₁_pos) (lt_min Real.pi_pos (div_pos hc₀_pos (by positivity))))
  have hη_lt_r₀ := hη_lt_η0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη_lt_r₁ := hη_lt_η0.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη_lt_pi := hη_lt_η0.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη_le_c := (hη_lt_η0.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  let qH : (Fin d → ℝ) → ℂ := fun y ↦
    (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, ((H j k : ℝ) : ℂ) * (y j : ℂ) * (y k : ℂ)
  have hφ_re_lower : ∀ θ ∈ Metric.ball (0 : Fin d → ℝ) η,
      (c₀ / (4 * (d : ℝ))) * ∑ j : Fin d, θ j ^ 2 ≤ (φ θ).re := fun θ hθ ↦ by
    have hnθ : ‖θ‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hθ
    have hqH_re : (qH θ).re = (1 / 2 : ℝ) * dotProduct θ (H.mulVec θ) := by
      rw [show qH θ = ((1 / 2 * ∑ j : Fin d, ∑ k : Fin d, H j k * θ j * θ k : ℝ) : ℂ) by
        dsimp [qH]; push_cast; rfl, Complex.ofReal_re]
      congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hrem_re : |(φ θ - qH θ).re| ≤ (c₀ / 4) * ‖θ‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans ((hr₁_ball (Metric.ball_subset_ball hη_lt_r₁.le hθ)).trans
        (by calc M₃ * ‖θ‖ ^ 3 = (M₃ * ‖θ‖) * ‖θ‖ ^ 2 := by ring
          _ ≤ (M₃ * (c₀ / (4 * M₃))) * ‖θ‖ ^ 2 := by gcongr; exact hnθ.le.trans hη_le_c
          _ = (c₀ / 4) * ‖θ‖ ^ 2 := by field_simp [hM₃_pos.ne']))
    have hsum_le : ∑ j : Fin d, θ j ^ 2 ≤ (d : ℝ) * ‖θ‖ ^ 2 := by
      calc ∑ j : Fin d, θ j ^ 2
        _ ≤ ∑ _ : Fin d, ‖θ‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs (θ j)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ j) 2
        _ = (d : ℝ) * ‖θ‖ ^ 2 := by simp [nsmul_eq_mul]
    have hquad_re : (c₀ / 4) * ‖θ‖ ^ 2 ≤ (φ θ).re := by
      have hsub : (φ θ).re = (qH θ).re + (φ θ - qH θ).re := by simp
      linarith [hH_lower θ, hqH_re, (abs_le.mp hrem_re).1]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    exact ((mul_le_mul_of_nonneg_left hsum_le (div_nonneg hc₀_pos.le (by positivity))).trans_eq
      (by field_simp [hd_pos.ne'])).trans hquad_re
  obtain ⟨ha_cont, M_A, hM_A_nn, ha_bound⟩ :=
    torus_evalComplex_continuous_and_bound A (fun j ↦ (hζ_pos j).le) hA_conv
  obtain ⟨hg_cont, -⟩ :=
    torus_evalComplex_continuous_and_bound B (fun j ↦ (hζ_pos j).le) hB_closed
  have hg_cont' : Continuous g := hg_cont.div_const _
  let T : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi
  let Q : Set (Fin d → ℝ) := Metric.ball 0 η; let Kr : Set (Fin d → ℝ) := T \ Q
  have hT_compact : IsCompact T := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKr_compact : IsCompact Kr := hT_compact.diff Metric.isOpen_ball
  have hQ_sub_T : Q ⊆ T := fun θ hθ j _ ↦ by
    have hlt := ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm θ j : |θ j| ≤ ‖θ‖).trans_lt
      (by simpa [Q, Metric.mem_ball, dist_zero_right] using hθ : ‖θ‖ < η)).trans hη_lt_pi
    exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2.le⟩
  let integrand : ℕ → (Fin d → ℝ) → ℂ := fun n θ ↦
    a θ * (g θ) ^ n * Complex.exp (-Complex.I * ((∑ j : Fin d, (κ n j : ℝ) * θ j : ℝ) : ℂ))
  have hsplit : ∀ n : ℕ, (∫ θ in T, integrand n θ) =
      (∫ θ in Q, integrand n θ) + ∫ θ in Kr, integrand n θ := fun n ↦ by
    have hInt : IntegrableOn (integrand n) T volume :=
      ((ha_cont.mul (hg_cont'.pow n)).mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (cont_finset_sum Finset.univ
          fun j _ ↦ continuous_const.mul (continuous_apply j)))))).continuousOn.integrableOn_compact
        hT_compact
    rw [← Set.union_sdiff_cancel hQ_sub_T]
    exact setIntegral_union Set.disjoint_sdiff_right hKr_compact.isClosed.measurableSet
      (hInt.mono_set hQ_sub_T) (hInt.mono_set Set.sdiff_subset)
  have htail : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in Kr, integrand n θ) atTop (𝓝 0) := by
    have hpi_mem : (fun _ : Fin d ↦ Real.pi) ∈ Kr := by
      refine ⟨fun _ _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩
      simp only [Q, Metric.mem_ball, dist_zero_right, not_lt]
      have hle : Real.pi ≤ ‖fun _ : Fin d ↦ Real.pi‖ := by
        simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using
          norm_le_pi_norm (fun _ : Fin d ↦ Real.pi) ⟨0, hd⟩
      exact hη_lt_pi.le.trans hle
    obtain ⟨θmax, hθmax_mem, hθmax_max⟩ :=
      hKr_compact.exists_isMaxOn ⟨_, hpi_mem⟩ (continuous_norm.comp hg_cont').continuousOn
    let ρ₀ : ℝ := ‖g θmax‖
    have hρ₀_lt : ρ₀ < 1 := by
      have htp_mem := Complex.polydiscTorus_subset_closedPolydisc ζ
        (Complex.torusPoint_mem_polydiscTorus (fun j ↦ (hζ_pos j).le) θmax)
      have hne_ζ : Complex.torusPoint ζ θmax ≠ fun j ↦ (ζ j : ℂ) := fun heq ↦ by
        have h0_mem : (0 : Fin d → ℝ) ∈ Q := Metric.mem_ball_self hη_pos
        have hθ0 : θmax = 0 := by
          ext j; have hj := congr_fun heq j; rw [Complex.torusPoint_apply] at hj
          obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (mul_left_cancel₀
            (Complex.ofReal_ne_zero.mpr (hζ_pos j).ne') (hj.trans (mul_one _).symm))
          have him : θmax j = (m : ℝ) * (2 * Real.pi) := by
            simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
              congr_arg Complex.im hm
          have hT_j := hθmax_mem.1 j (Set.mem_univ j); rw [him] at hT_j
          have hm0 : m = 0 := by
            by_contra hm_ne; have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
            linarith [(abs_le.mpr ⟨by nlinarith [Real.pi_pos, hT_j.1],
              by nlinarith [Real.pi_pos, hT_j.2]⟩ : |(m : ℝ)| ≤ 1 / 2)]
          simp [him, hm0]
        exact hθmax_mem.2 (hθ0 ▸ h0_mem)
      have hlt_B := lt_of_le_of_ne (MvPowerSeries.norm_evalComplex_le_of_mem_closedPolydisc
        (fun j ↦ (hζ_pos j).le) hB_closed htp_mem) fun hEq ↦ hne_ζ
          (((MvPowerSeries.unique_max_on_closedPolydisc_iff_isAperiodic hrank hζ_pos
            hB_closed).mpr haper) _ htp_mem hEq)
      dsimp [ρ₀, g]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBZ_pos]
      exact (div_lt_one hBZ_pos).mpr hlt_B
    have hρ₀_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) / 2) * ρ₀ ^ n) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le (norm_nonneg (g θmax)) with h0 | hpos
      · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
          simp [ρ₀, ← h0, Nat.pos_iff_ne_zero.mp hn])
      · exact (tendsto_rpow_half_mul_exp_neg (neg_pos.mpr (Real.log_neg hpos hρ₀_lt)) d).congr
          fun n ↦ by rw [show -(n : ℝ) * (-Real.log ρ₀) = (n : ℝ) * Real.log ρ₀ by ring,
            Real.exp_nat_mul, Real.exp_log hpos]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((hρ₀_pow.const_mul (M_A * volume.real Kr)).trans (by simp)))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hint_le : ‖∫ θ in Kr, integrand n θ‖ ≤ (M_A * ρ₀ ^ n) * volume.real Kr :=
      norm_setIntegral_le_of_norm_le_const hKr_compact.measure_lt_top fun θ hθ ↦ by
        have hexp1 : ‖Complex.exp (-Complex.I * ((∑ j : Fin d, (κ n j : ℝ) * θ j : ℝ) : ℂ))‖ =
            1 := by rw [Complex.norm_exp]; simp [Complex.mul_re]
        simp only [integrand, norm_mul, norm_pow, hexp1, mul_one]
        exact mul_le_mul (ha_bound θ) (pow_le_pow_left₀ (norm_nonneg _) (hθmax_max hθ) n)
          (pow_nonneg (norm_nonneg _) n) hM_A_nn
    exact (mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq
      (by ring)
  have hcentral : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in Q, integrand n θ) atTop
      (𝓝 ((A.evalReal ζ : ℂ) * Matrix.complexGaussianIntegral (H.map Complex.ofReal))) := by
    let Fn : ℕ → (Fin d → ℝ) → ℂ := fun n u ↦ if n = 0 then 0 else
      Set.indicator (Metric.ball (0 : Fin d → ℝ) (η * Real.sqrt (n : ℝ)))
        (fun v ↦ let θ := (Real.sqrt (n : ℝ))⁻¹ • v
          a θ * Complex.exp (-(n : ℂ) * φ θ -
            Complex.I * ((∑ j : Fin d, ((κ n j : ℝ) - lam j * (n : ℝ)) * θ j : ℝ) : ℂ))) u
    let c₂ : ℝ := c₀ / (4 * (d : ℝ))
    let bound : (Fin d → ℝ) → ℝ := fun u ↦ M_A * Real.exp (-c₂ * ∑ j : Fin d, u j ^ 2)
    have hbound_int : Integrable bound := by
      let P₀ : Matrix (Fin d) (Fin d) ℝ := (2 * c₂) • 1
      have hP₀ : P₀.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
        (by ext j k; simp [P₀, Matrix.one_apply, eq_comm]) fun x hx ↦ by
          have hc₂_pos : 0 < c₂ := div_pos hc₀_pos (by positivity)
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
          have hsq : 0 < ∑ i : Fin d, x i ^ 2 := Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
            ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
          have hdot : star x ⬝ᵥ P₀.mulVec x = (2 * c₂) * ∑ i : Fin d, x i ^ 2 := by
            simp only [P₀, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct,
              Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hdot]; exact mul_pos (mul_pos zero_lt_two hc₂_pos) hsq
      have hdot_u : ∀ u : Fin d → ℝ, u ⬝ᵥ P₀.mulVec u = 2 * c₂ * ∑ j : Fin d, u j ^ 2 :=
        fun u ↦ by
          simp only [P₀, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [show bound = fun u ↦ M_A * Real.exp (-(u ⬝ᵥ P₀.mulVec u) / 2) from funext fun u ↦ by
        dsimp only [bound]; rw [hdot_u]; congr 2; ring]
      exact hP₀.integrable_exp_neg_dotProduct_mulVec_div_two.const_mul M_A
    have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) volume := fun n ↦ by
      by_cases hn : n = 0; · simp [Fn, hn, aestronglyMeasurable_const]
      · simp only [Fn, hn, ↓reduceIte]
        have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr
          (Nat.pos_of_ne_zero hn))
        let sc : (Fin d → ℝ) → (Fin d → ℝ) := fun v ↦ (Real.sqrt (n : ℝ))⁻¹ • v
        have hsc_cont : Continuous sc := continuous_const_smul _
        have hlin : ∀ w : Fin d → ℝ, Continuous fun v ↦
            Complex.I * ((∑ j : Fin d, w j * sc v j : ℝ) : ℂ) := fun w ↦ continuous_const.mul
          (Complex.continuous_ofReal.comp (cont_finset_sum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hsc_cont)))
        have hφ_cont : ContinuousOn (fun v ↦ φ (sc v)) (Metric.ball 0 (η * Real.sqrt (n : ℝ))) :=
          (hlin lam).continuousOn.sub fun v hv ↦ by
            have hg_sc : Continuous (fun y ↦
                B.evalComplex (Complex.torusPoint (Real.expVec τ) (sc y)) /
                  (B.evalReal (Real.expVec τ) : ℂ)) :=
              (hg_cont.div_const _).comp hsc_cont
            exact (ContinuousAt.comp
              (f := fun y ↦ B.evalComplex (Complex.torusPoint (Real.expVec τ) (sc y)) /
                (B.evalReal (Real.expVec τ) : ℂ))
              (Complex.contDiffAt_log (hg_ball (sc v) (by
                simp only [sc, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                  abs_inv, abs_of_pos hsn] at hv ⊢
                exact ((inv_mul_lt_iff₀ hsn).mpr (mul_comm η _ ▸ hv)).trans hη_lt_r₀)).2
                (n := (1 : ℕ∞))).continuousAt hg_sc.continuousAt).continuousWithinAt
        exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (((ha_cont.comp hsc_cont).continuousOn.mul (Complex.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul hφ_cont).sub (hlin _).continuousOn))).aestronglyMeasurable
            Metric.isOpen_ball.measurableSet)
    have hFn_le : ∀ n : ℕ, ∀ᵐ u ∂volume, ‖Fn n u‖ ≤ bound u := fun n ↦
      Eventually.of_forall fun u ↦ by
        by_cases hn : n = 0; · simp [Fn, hn, bound, mul_nonneg hM_A_nn (Real.exp_pos _).le]
        · simp only [Fn, hn, ↓reduceIte]
          by_cases hu : u ∈ Metric.ball (0 : Fin d → ℝ) (η * Real.sqrt (n : ℝ))
          · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_exp]
            have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            refine mul_le_mul (ha_bound _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM_A_nn
            have hre := hφ_re_lower ((Real.sqrt (n : ℝ))⁻¹ • u) (by
              simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hsn] at hu ⊢; rwa [inv_mul_lt_iff₀ hsn, mul_comm])
            rw [show ∑ j : Fin d, (((Real.sqrt (n : ℝ))⁻¹ • u) j) ^ 2 =
              (n : ℝ)⁻¹ * ∑ j : Fin d, u j ^ 2 by simp only [Pi.smul_apply, smul_eq_mul, mul_pow,
                ← Finset.mul_sum, inv_pow, Real.sq_sqrt hn_pos.le]] at hre
            have hmul := mul_le_mul_of_nonneg_left hre hn_pos.le
            have hcancel : (n : ℝ) * (c₂ * ((n : ℝ)⁻¹ * ∑ j : Fin d, u j ^ 2)) =
                c₂ * ∑ j : Fin d, u j ^ 2 := by field_simp [hn_pos.ne']
            rw [Complex.sub_re, show (-(n : ℂ)) = ((-(n : ℝ) : ℝ) : ℂ) by simp,
              Complex.re_ofReal_mul, show (Complex.I * ((_ : ℝ) : ℂ)).re = 0 by simp, sub_zero]
            linarith
          · rw [Set.indicator_of_notMem hu, norm_zero]
            exact mul_nonneg hM_A_nn (Real.exp_pos _).le
    have hFn_lim : ∀ᵐ u ∂volume, Tendsto (fun n : ℕ ↦ Fn n u) atTop
        (𝓝 ((A.evalReal ζ : ℂ) * Complex.exp (-qH u))) := Eventually.of_forall fun u ↦ by
      have hsqrt_t := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hsqrt_top := Tendsto.const_mul_atTop hη_pos hsqrt_t
      have hinv_zero := tendsto_inv_atTop_zero.comp hsqrt_t
      have ha_lim : Tendsto (fun n : ℕ ↦ a ((Real.sqrt (n : ℝ))⁻¹ • u)) atTop
          (𝓝 (A.evalReal ζ : ℂ)) :=
        (by simp [a, Complex.torusPoint_zero_right, MvPowerSeries.evalComplex_ofReal] :
          a 0 = (A.evalReal ζ : ℂ)) ▸
            ha_cont.continuousAt.tendsto.comp (by simpa using hinv_zero.smul_const u)
      have hrem_zero : Tendsto (fun n : ℕ ↦ -(n : ℂ) *
          (φ ((Real.sqrt (n : ℝ))⁻¹ • u) - qH ((Real.sqrt (n : ℝ))⁻¹ • u))) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
          norm_nonneg _) ?_ ((hinv_zero.const_mul (M₃ * ‖u‖ ^ 3)).trans (by simp)))
        filter_upwards [eventually_ge_atTop 1, hsqrt_top.eventually_gt_atTop ‖u‖] with n hn hu
        have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        rw [norm_mul, norm_neg, Complex.norm_natCast]
        refine (mul_le_mul_of_nonneg_left (hr₁_ball (by
          simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hsn]
          exact ((inv_mul_lt_iff₀ hsn).mpr (mul_comm η _ ▸ hu)).trans hη_lt_r₁))
          hn_pos.le).trans_eq ?_
        dsimp only [Function.comp_def]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn, mul_pow, inv_pow, show
          Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) by rw [pow_succ, Real.sq_sqrt
            hn_pos.le]]
        field_simp [hn_pos.ne', hsn.ne']
      have hφ_lim : Tendsto (fun n : ℕ ↦ -(n : ℂ) * φ ((Real.sqrt (n : ℝ))⁻¹ • u)) atTop
          (𝓝 (-qH u)) := by
        have hsum : Tendsto (fun n : ℕ ↦ -qH u + -(n : ℂ) *
            (φ ((Real.sqrt (n : ℝ))⁻¹ • u) - qH ((Real.sqrt (n : ℝ))⁻¹ • u)))
            atTop (𝓝 (-qH u)) := by
          simpa using (tendsto_const_nhds (x := -qH u)).add hrem_zero
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hq_scale : (n : ℂ) * qH ((Real.sqrt (n : ℝ))⁻¹ • u) = qH u := by
          have hinv_sq : (n : ℂ) * ((Real.sqrt (n : ℝ) : ℂ)⁻¹) ^ 2 = 1 := by
            rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n),
              Complex.ofReal_natCast, mul_inv_cancel₀
              (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]
          simp only [qH, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
            ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          linear_combination ((1 / 2 : ℂ) * ((H j k : ℝ) : ℂ) * (u j : ℂ) * (u k : ℂ)) * hinv_sq
        rw [← hq_scale]; ring
      have hdev_zero : Tendsto (fun n : ℕ ↦ Complex.I * ((∑ j : Fin d,
          ((κ n j : ℝ) - lam j * (n : ℝ)) * ((Real.sqrt (n : ℝ))⁻¹ • u) j : ℝ) : ℂ))
          atTop (𝓝 0) := by
        have hcoord : ∀ j : Fin d, Tendsto (fun n : ℕ ↦
            ((κ n j : ℝ) - lam j * (n : ℝ)) * ((Real.sqrt (n : ℝ))⁻¹ • u) j) atTop (𝓝 0) := by
          intro j; obtain ⟨C_j, hC_j⟩ := (hκ j).bound
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
            norm_nonneg _) ?_ (by simpa [sub_eq_add_neg, neg_sub] using
              (((tendsto_rpow_neg_atTop (sub_pos.mpr hδ : 0 < 1 / 2 - δ)).comp
                tendsto_natCast_atTop_atTop).const_mul (max C_j 0 * |u j|))))
          filter_upwards [hC_j, eventually_ge_atTop 1] with n hn_bd hn1
          have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hsn), Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hn_bd
          refine (mul_le_mul_of_nonneg_right (hn_bd.trans (mul_le_mul_of_nonneg_right
            (le_max_left C_j 0) (Real.rpow_nonneg hn_pos.le _))) (by positivity)).trans_eq ?_
          rw [← mul_assoc, mul_assoc (max C_j 0) ((n : ℝ) ^ δ), ← Real.rpow_add hn_pos,
            show δ + -(1 / 2 : ℝ) = -(1 / 2 - δ) by ring]; ring
        have hsum_z : ∀ s : Finset (Fin d), Tendsto (fun n : ℕ ↦
            ∑ j ∈ s, ((κ n j : ℝ) - lam j * (n : ℝ)) * ((Real.sqrt (n : ℝ))⁻¹ • u) j)
            atTop (𝓝 0) := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => simpa [Finset.sum_insert hj] using (hcoord j).add ih
        have hsum_c : Tendsto (fun n : ℕ ↦ ((∑ j : Fin d, ((κ n j : ℝ) - lam j * (n : ℝ)) *
            ((Real.sqrt (n : ℝ))⁻¹ • u) j : ℝ) : ℂ)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp (hsum_z Finset.univ)
        simpa using hsum_c.const_mul Complex.I
      have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp (hφ_lim.sub hdev_zero)
      rw [sub_zero] at hexp_lim; refine (ha_lim.mul hexp_lim).congr' ?_
      filter_upwards [eventually_ge_atTop 1, hsqrt_top.eventually_gt_atTop ‖u‖] with n hn hu
      have hum : u ∈ Metric.ball (0 : Fin d → ℝ) (η * Real.sqrt (n : ℝ)) := by
        simpa [dist_zero_right] using hu
      simp [Fn, Nat.pos_iff_ne_zero.mp hn, hum]
    have hdct := tendsto_integral_of_dominated_convergence bound hFn_meas hbound_int hFn_le hFn_lim
    rw [integral_const_mul, show (∫ u : Fin d → ℝ, Complex.exp (-qH u)) =
      Matrix.complexGaussianIntegral (H.map Complex.ofReal) from by
        rw [Matrix.complexGaussianIntegral_def]; congr 1; ext u; congr 1
        simp only [qH, Matrix.map_apply]; ring] at hdct
    refine hdct.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let Mn : Matrix (Fin d) (Fin d) ℝ := (Real.sqrt (n : ℝ))⁻¹ • 1
    have hMn_det : |Mn.det| = ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_of_pos
        (pow_pos (inv_pos.mpr hsn) d), inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * d = d / 2 by ring]
    have hcov := integral_mulVec_det' (s := Metric.ball (0 : Fin d → ℝ) (η * Real.sqrt (n : ℝ)))
      (isUnit_iff_ne_zero.mpr <| abs_ne_zero.mp <| by
        rw [hMn_det]; exact inv_ne_zero (Real.rpow_pos_of_pos hn_pos _).ne')
      Metric.isOpen_ball.measurableSet (integrand n)
    rw [show (fun v ↦ Mn.mulVec v) '' Metric.ball (0 : Fin d → ℝ) (η * Real.sqrt (n : ℝ)) = Q by
      ext x; simp only [Mn, Q, Matrix.smul_mulVec, Matrix.one_mulVec, Set.mem_image,
        Metric.mem_ball, dist_zero_right]
      exact ⟨fun ⟨v, hv, hvx⟩ ↦ by
          rw [← hvx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn]
          exact (inv_mul_lt_iff₀ hsn).mpr (mul_comm η _ ▸ hv),
        fun hx ↦ ⟨Real.sqrt (n : ℝ) • x, by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsn, mul_comm]
            exact mul_lt_mul_of_pos_right hx hsn,
          by rw [smul_smul, inv_mul_cancel₀ hsn.ne', one_smul]⟩⟩, hMn_det] at hcov
    simp only [Mn, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul, Complex.ofReal_inv,
      integral_const_mul] at hcov
    simp only [Fn, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte,
      integral_indicator Metric.isOpen_ball.measurableSet]
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun u hu ↦
      show _ = integrand n ((Real.sqrt (n : ℝ))⁻¹ • u) from by
        have hθ_ball : (Real.sqrt (n : ℝ))⁻¹ • u ∈ Metric.ball (0 : Fin d → ℝ) r₀ := by
          simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hsn] at hu ⊢
          exact ((inv_mul_lt_iff₀ hsn).mpr (mul_comm η _ ▸ hu)).trans hη_lt_r₀
        have hg_ne : g ((Real.sqrt (n : ℝ))⁻¹ • u) ≠ 0 :=
          Complex.slitPlane_ne_zero (hg_ball _ hθ_ball).2
        dsimp [integrand]; rw [mul_assoc]; congr 1
        rw [← Complex.exp_log hg_ne, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        simp only [φ, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]
        rw [mul_sub, Finset.mul_sum]
        have hsum : (∑ j : Fin d, -(n : ℂ) * (Complex.I * ((lam j : ℂ) *
              (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ * (u j : ℂ))))) -
            (∑ i : Fin d, Complex.I * (((κ n i : ℂ) - (lam i : ℂ) * (n : ℂ)) *
              (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ * (u i : ℂ)))) =
            ∑ i : Fin d, -Complex.I * ((κ n i : ℂ) *
              (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ * (u i : ℂ))) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        linear_combination hsum),
      hcov, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne')]
  have hT_lim : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ θ in T, integrand n θ) atTop
      (𝓝 ((A.evalReal ζ : ℂ) * Matrix.complexGaussianIntegral (H.map Complex.ofReal))) := by
    simpa only [add_zero] using (hcentral.add htail).congr fun n ↦ by rw [← mul_add, ← hsplit n]
  let scaleFactor : ℕ → ℝ := fun n ↦ B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j)
  have hscale_pos : ∀ n : ℕ, 0 < scaleFactor n := fun n ↦
    div_pos (pow_pos hBZ_pos n) (Finset.prod_pos fun j _ ↦ pow_pos (hζ_pos j) _)
  have hratio_c : ∀ n : ℕ,
      (((MvPowerSeries.coeff (κ n) (A * B ^ n) : ℝ) : ℂ) / (scaleFactor n : ℂ)) =
        (1 / (2 * Real.pi : ℂ) ^ d) * ∫ θ in T, integrand n θ := fun n ↦ by
    have hAB_conv := hA_conv.mul (hB_closed.pow n)
    rw [MvPowerSeries.coeff_eq_torus_integral_Icc hζ_pos hAB_conv (κ n), mul_div_assoc,
      ← integral_div]
    refine congr_arg _ (setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun θ _ ↦ ?_)
    have htp_mem := Complex.polydiscTorus_subset_closedPolydisc ζ
      (Complex.torusPoint_mem_polydiscTorus (fun j ↦ (hζ_pos j).le) θ)
    rw [MvPowerSeries.evalComplex_mul hA_conv (hB_closed.pow n) htp_mem,
      MvPowerSeries.evalComplex_pow hB_closed htp_mem n]
    have hprod_tp : (∏ j : Fin d, Complex.torusPoint ζ θ j ^ (κ n j)) =
        (∏ j : Fin d, (ζ j : ℂ) ^ (κ n j)) * Complex.exp
          (Complex.I * ((∑ j : Fin d, (κ n j : ℝ) * θ j : ℝ) : ℂ)) := by
      simp only [Complex.torusPoint_apply, mul_pow, Finset.prod_mul_distrib, ← Complex.exp_nat_mul,
        ← Complex.exp_sum, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
        Finset.mul_sum]
      exact congr_arg ((∏ j : Fin d, (ζ j : ℂ) ^ (κ n j)) * Complex.exp ·)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    have hscale_c : (scaleFactor n : ℂ) =
        (B.evalReal ζ : ℂ) ^ n / ∏ j : Fin d, (ζ j : ℂ) ^ (κ n j) := by
      dsimp [scaleFactor]; push_cast; rfl
    have hprod_ne : (∏ j : Fin d, (ζ j : ℂ) ^ (κ n j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _
        (Complex.ofReal_ne_zero.mpr (hζ_pos j).ne')
    rw [hprod_tp, hscale_c, div_eq_mul_inv (a θ * B.evalComplex (Complex.torusPoint ζ θ) ^ n),
      mul_inv, ← Complex.exp_neg, ← neg_mul]; simp only [integrand, g, a, div_pow]
    field_simp [hprod_ne, pow_ne_zero n (Complex.ofReal_ne_zero.mpr hBZ_pos.ne')]
  have hlim_c := (hT_lim.const_mul (1 / (2 * Real.pi : ℂ) ^ d)).congr fun n ↦ by
    rw [mul_left_comm, ← hratio_c n]
  rw [Matrix.complexGaussianIntegral_map_ofReal hH_posDef] at hlim_c
  have hlim_re := Complex.continuous_re.continuousAt.tendsto.comp hlim_c
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos (mul_pos zero_lt_two Real.pi_pos) d
  have hc_re : ((1 / (2 * Real.pi : ℂ) ^ d) * ((A.evalReal ζ : ℂ) *
      ((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ))).re =
      A.evalReal ζ / Real.sqrt ((2 * Real.pi) ^ d * H.det) := by
    have hsq2pi : (2 * Real.pi) ^ d =
        Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt ((2 * Real.pi) ^ d) :=
      (Real.mul_self_sqrt h2pi_pos.le).symm
    calc ((1 / (2 * Real.pi : ℂ) ^ d) * ((A.evalReal ζ : ℂ) *
          ((Real.sqrt ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ))).re
        = A.evalReal ζ * (Real.sqrt ((2 * Real.pi) ^ d) / Real.sqrt H.det) /
            (Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt ((2 * Real.pi) ^ d)) := by
          rw [show (1 / (2 * Real.pi : ℂ) ^ d) * ((A.evalReal ζ : ℂ) * ((Real.sqrt
              ((2 * Real.pi) ^ d / H.det) : ℝ) : ℂ)) = (((A.evalReal ζ * Real.sqrt
              ((2 * Real.pi) ^ d / H.det) / (2 * Real.pi) ^ d : ℝ)) : ℂ) by push_cast; ring,
            Complex.ofReal_re, Real.sqrt_div h2pi_pos.le, ← hsq2pi]
      _ = A.evalReal ζ / Real.sqrt ((2 * Real.pi) ^ d * H.det) := by
          rw [Real.sqrt_mul h2pi_pos.le]
          field_simp [(Real.sqrt_pos.mpr h2pi_pos).ne', (Real.sqrt_pos.mpr hH_det_pos).ne']
  have hc_ne : A.evalReal ζ / Real.sqrt ((2 * Real.pi) ^ d * H.det) ≠ 0 :=
    div_ne_zero hA_ne (Real.sqrt_pos.mpr (mul_pos h2pi_pos hH_det_pos)).ne'
  rw [hc_re] at hlim_re
  have hlim_div : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ ((d : ℝ) / 2) * (MvPowerSeries.coeff (κ n) (A * B ^ n) / scaleFactor n)) /
        (A.evalReal ζ / Real.sqrt ((2 * Real.pi) ^ d * H.det))) atTop (𝓝 1) := by
    simpa [div_self hc_ne] using
      hlim_re.div_const (A.evalReal ζ / Real.sqrt ((2 * Real.pi) ^ d * H.det))
  refine Asymptotics.isEquivalent_of_tendsto_one (hlim_div.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_scale : Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ d * H.det) =
      (n : ℝ) ^ ((d : ℝ) / 2) * Real.sqrt ((2 * Real.pi) ^ d * H.det) := by
    rw [show (2 * Real.pi * (n : ℝ)) ^ d * H.det = (n : ℝ) ^ d * ((2 * Real.pi) ^ d * H.det) by
        ring,
      Real.sqrt_mul (pow_nonneg hn_pos.le d), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hn_pos.le, show ((d : ℕ) : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring]
  simp only [Pi.div_apply] at ⊢; rw [hsqrt_scale]
  change _ = MvPowerSeries.coeff (κ n) (A * B ^ n) / ((A.evalReal ζ / ((n : ℝ) ^ ((d : ℝ) / 2) *
    Real.sqrt ((2 * Real.pi) ^ d * H.det))) * scaleFactor n)
  field_simp [hA_ne, (hscale_pos n).ne', (Real.rpow_pos_of_pos hn_pos _).ne',
    (Real.sqrt_pos.mpr (mul_pos h2pi_pos hH_det_pos)).ne']

/-- Multivariate large powers theorem for positive rational directions (`arxiv.tex`, Theorem
`\label{th:multivariate_large_powers}`, lines 2452–2486): asymptotic formula for
$[z^{\lambda n}] A(z) B(z)^n$ along natural $n$ for which $\lambda n \in \mathbb{N}^d$. -/
theorem isEquivalent_multivariate_large_powers {d : ℕ} {B A : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hrank : B.HasFullRank) (haper : B.IsAperiodic)
    (hB_conv : B.ConvergesNear 0)
    {lam : Fin d → ℚ} (hlam : ∀ j : Fin d, 0 < lam j)
    (hbnd : DoesNotTendToInfOnBoundary B.logConvDomain
      (fun t ↦ B.cumulantGF t - ∑ j : Fin d, (lam j : ℝ) * t j))
    {τ : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain)
    (hτ_min : ∀ t ∈ B.logConvDomain,
      B.cumulantGF τ - ∑ j : Fin d, (lam j : ℝ) * τ j ≤
        B.cumulantGF t - ∑ j : Fin d, (lam j : ℝ) * t j)
    (hA_conv : A.OnClosedPolydisc (Real.expVec τ)) (hA_ne : A.evalReal (Real.expVec τ) ≠ 0) :
    let ζ := Real.expVec τ
    let H := B.cumulantHessian τ
    let κ : ℕ → Fin d →₀ ℕ := fun n ↦
      Finsupp.equivFunOnFinite.symm fun j ↦ ((n : ℚ) * lam j).num.toNat
    Asymptotics.IsEquivalent
      (atTop ⊓ Filter.principal {n : ℕ | ∀ j : Fin d, ∃ k : ℕ, (n : ℚ) * lam j = k})
      (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) (A * B ^ n))
      (fun n : ℕ ↦ (A.evalReal ζ / Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ d * H.det)) *
        (B.evalReal ζ ^ n / ∏ j : Fin d, ζ j ^ (κ n j))) := by
  intro ζ H κ
  let κ' : ℕ → Fin d →₀ ℕ := fun n ↦
    Finsupp.equivFunOnFinite.symm fun j ↦ Nat.floor ((n : ℝ) * (lam j : ℝ))
  have hκ' : ∀ j : Fin d, (fun n ↦ (κ' n j : ℝ) - (lam j : ℝ) * (n : ℝ)) =O[atTop]
      (fun n ↦ (n : ℝ) ^ (0 : ℝ)) := fun j ↦ Asymptotics.isBigO_iff.mpr ⟨1, by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hn_nn : 0 ≤ (n : ℝ) * (lam j : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (by exact_mod_cast (hlam j).le)
    have h1 : (κ' n j : ℝ) ≤ (n : ℝ) * (lam j : ℝ) := by simpa [κ'] using Nat.floor_le hn_nn
    have h2 : (n : ℝ) * (lam j : ℝ) < (κ' n j : ℝ) + 1 := by
      simpa [κ'] using Nat.lt_floor_add_one ((n : ℝ) * (lam j : ℝ))
    rw [Real.rpow_zero, norm_one, mul_one, Real.norm_eq_abs, abs_le]; constructor <;> linarith⟩
  have hmono := (isEquivalent_large_powers_limit hrank haper hB_conv hbnd hτ_mem hτ_min hA_conv
    hA_ne (by norm_num : (0 : ℝ) < 1 / 2) hκ').mono (inf_le_left : atTop ⊓ Filter.principal
    {n : ℕ | ∀ j : Fin d, ∃ k : ℕ, (n : ℚ) * lam j = k} ≤ atTop)
  have hev_eq : ∀ᶠ n : ℕ in
      atTop ⊓ Filter.principal {n : ℕ | ∀ j : Fin d, ∃ k : ℕ, (n : ℚ) * lam j = k},
      κ' n = κ n := Filter.mem_inf_of_right (Filter.eventually_principal.mpr fun n hn ↦ by
    ext j; obtain ⟨k, hk⟩ := hn j
    have hreal : (n : ℝ) * (lam j : ℝ) = (k : ℝ) := by exact_mod_cast hk
    simp [κ', κ, hreal, hk, Nat.floor_natCast])
  exact (hmono.congr_left (hev_eq.mono fun n hn ↦ by simp [hn])).congr_right
    (hev_eq.mono fun n hn ↦ by simp [ζ, H, hn])

end Papers.arxiv_2505_06028

end
