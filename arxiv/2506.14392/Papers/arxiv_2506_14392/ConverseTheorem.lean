module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.Defs
public import Papers.arxiv_2506_14392.Transform
public import Papers.arxiv_2506_14392.BaskakovBasisBasic
public import Papers.arxiv_2506_14392.BaskakovBasis
public import Papers.arxiv_2506_14392.MKZBasic
public import Papers.arxiv_2506_14392.MKZSobolev
public import Papers.arxiv_2506_14392.MKZOperators
public import Papers.arxiv_2506_14392.DirectTheorem
public import Papers.arxiv_2506_14392.ConverseCounterexample
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 6, Strong Converse Inequality (Theorem 1.2), and Remark 1.1

Proves the Voronovskaya-type inequality (Lemma 6.1, eq. (6.1)), the Bernstein-type inequality
`\|\widetilde{D} \widetilde{M}_n f\| \le 17 n \|f\|` (Lemma 6.2, eqs. (6.2)–(6.4)), the strong
converse inequality of Type B (Theorem 1.2, eqs. (6.10)–(6.11)), the two-sided K-functional
equivalence (Remark 1.1), and a non-vacuity witness demonstrating joint satisfiability of the
Sobolev and approximation hypotheses.
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology

/-! ### 1. Lemma 6.1: Voronovskaya-Type Inequality -/

/-- Lemma 6.1, eq. (6.1) (pointwise, `2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:757-784`):
For `n ≥ 1`, `f ∈ W^2_0(\varphi)[0, 1)`, `\widetilde{D} f ∈ W^2(\varphi)[0, 1)`, and
`\widetilde{D}^2 f ∈ W^2(\varphi)[0, 1)` (invoked implicitly in the paper's proof at
`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:778` via Proposition 3.1(f); see
`voronovskaya_counterexample_without_inW2Phi` for its necessity),
`|\widetilde{M}_n(f, x) - f(x) + \lambda(n) \widetilde{D}^2 f(x)| ≤ \theta(n) ‖\widetilde{D}^3 f‖`.
Note that the paper's hypothesis `\widetilde{D} f ∈ W^2_0(\varphi)[0, 1)` implies
`\widetilde{D} f ∈ W^2(\varphi)[0, 1)`. -/
theorem abs_voronovskaya_le {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f)
    (hwd : InW2Phi (wD f)) (hwd2 : InW2Phi (wD (wD f))) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |modMKZGSOp n f x - f x + lambdaSeq n * wD (wD f) x| ≤
      thetaSeq n * essSupIco (wD (wD (wD f))) := by
  rw [modMKZGSOp_sub_eq_neg_tsum hn hf hwd hx, lambdaSeq_def]
  have hterm_bdd : ∀ j : ℕ,
      |mkzGSOp (j + n) (wD (wD f)) x| ≤ essSupIco (wD (wD f)) := fun j => by
    rw [← wD_mkzGSOp_eq_of_inW2Phi hwd (by omega) hx]
    exact abs_wD_mkzGSOp_le hwd (by omega) hx
  have hsum1 : Summable (fun j : ℕ =>
      (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        mkzGSOp (j + n) (wD (wD f)) x) := by
    refine Summable.of_norm_bounded ((summable_lambdaSeq hn).mul_right (essSupIco (wD (wD f))))
      fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hterm_bdd j) (by positivity)
  have hsum2 : Summable (fun j : ℕ =>
      (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) * wD (wD f) x) :=
    (summable_lambdaSeq hn).mul_right _
  have hcomb : -(∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        mkzGSOp (j + n) (wD (wD f)) x) +
      (∑' j : ℕ, (1 : ℝ) / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) * wD (wD f) x =
      ∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        (wD (wD f) x - mkzGSOp (j + n) (wD (wD f)) x) := by
    rw [← tsum_mul_right, add_comm, ← sub_eq_add_neg, ← hsum2.tsum_sub hsum1]
    exact tsum_congr fun j => by ring
  rw [hcomb]
  have hterm_le : ∀ j : ℕ,
      |(1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        (wD (wD f) x - mkzGSOp (j + n) (wD (wD f)) x)| ≤
      (1 / (((j + n : ℕ) : ℝ) ^ 2 * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        essSupIco (wD (wD (wD f))) := fun j => by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
    have hjack := abs_mkzGSOp_sub_le hwd2 (n := j + n) (by omega) hx
    have hjn : (((j + n : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjn1 : (((j + n : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    calc (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
            |mkzGSOp (j + n) (wD (wD f)) x - wD (wD f) x|
        ≤ (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
            ((1 / ((j + n : ℕ) : ℝ)) * essSupIco (wD (wD (wD f)))) :=
          mul_le_mul_of_nonneg_left hjack (by positivity)
      _ = (1 / (((j + n : ℕ) : ℝ) ^ 2 * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
            essSupIco (wD (wD (wD f))) := by field_simp [hjn, hjn1]
  have hsum_dom : Summable (fun j : ℕ =>
      (1 / (((j + n : ℕ) : ℝ) ^ 2 * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        essSupIco (wD (wD (wD f)))) :=
    (summable_thetaSeq hn).mul_right _
  have hsum_abs : Summable (fun j : ℕ =>
      |(1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        (wD (wD f) x - mkzGSOp (j + n) (wD (wD f)) x)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hsum_dom
  have hsum_norm : Summable (fun j : ℕ =>
      ‖(1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
        (wD (wD f) x - mkzGSOp (j + n) (wD (wD f)) x)‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  calc |∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          (wD (wD f) x - mkzGSOp (j + n) (wD (wD f)) x)|
      ≤ ∑' j : ℕ, |(1 / (((j + n : ℕ) : ℝ) * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          (wD (wD f) x - mkzGSOp (j + n) (wD (wD f)) x)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, (1 / (((j + n : ℕ) : ℝ) ^ 2 * (((j + n : ℕ) : ℝ) + 1) ^ 2)) *
          essSupIco (wD (wD (wD f))) :=
        hsum_abs.tsum_le_tsum hterm_le hsum_dom
    _ = thetaSeq n * essSupIco (wD (wD (wD f))) := by rw [tsum_mul_right, thetaSeq_def]

/-- Lemma 6.1, eq. (6.1) (uniform norm, `2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:757-784`):
`‖\widetilde{M}_n f - f + \lambda(n) \widetilde{D}^2 f‖_{[0, 1)} ≤
\theta(n) ‖\widetilde{D}^3 f‖_{L_∞[0, 1)}`. -/
theorem supNormIco_voronovskaya_le {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} (hf : InW2PhiZero f)
    (hwd : InW2PhiZero (wD f)) (hwd2 : InW2Phi (wD (wD f))) :
    supNormIco (fun x => modMKZGSOp n f x - f x + lambdaSeq n * wD (wD f) x) ≤
      thetaSeq n * essSupIco (wD (wD (wD f))) := by
  rw [supNormIco_def]
  exact ciSup_le fun x =>
    abs_voronovskaya_le (by omega) hf ((inW2PhiZero_iff _).mp hwd).1 hwd2 x.2

/-- Lemma 6.1 in `CB01` form (`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:757-784`): when `g2 : CB01`
represents `\widetilde{D}^2 f` on `[0, 1)`,
`‖\widetilde{M}_n f - f + \lambda(n) g2‖ ≤ \theta(n) ‖\widetilde{D}^3 f‖`. -/
theorem norm_voronovskaya_le {n : ℕ} (hn : 1 ≤ n) (f g2 : CB01)
    (hf : InW2PhiZero (extendIco f)) (hwd : InW2Phi (wD (extendIco f)))
    (hwd2 : InW2Phi (wD (wD (extendIco f))))
    (hg2 : ∀ x ∈ Set.Ico (0 : ℝ) 1, extendIco g2 x = wD (wD (extendIco f)) x) :
    ‖modMKZGSCLM n hn f - f + lambdaSeq n • g2‖ ≤
      thetaSeq n * essSupIco (wD (wD (wD (extendIco f)))) := by
  have htheta_nn : 0 ≤ thetaSeq n := by
    rw [thetaSeq_def]; exact tsum_nonneg fun _ => by positivity
  refine (BoundedContinuousFunction.norm_le
    (mul_nonneg htheta_nn (essSupIco_nonneg _))).mpr fun x => ?_
  change ‖modMKZGSCLM n hn f x - f x + lambdaSeq n * g2 x‖ ≤ _
  rw [Real.norm_eq_abs, modMKZGSCLM_apply, ← extendIco_of_mem f x.2,
    ← extendIco_of_mem g2 x.2, hg2 x.1 x.2]
  exact abs_voronovskaya_le hn hf hwd hwd2 x.2

/-! ### 2. Lemma 6.2: Bernstein-Type Inequality -/

private theorem diff_modBaskakovBasis_Ioi {n k : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (modBaskakovBasis n k) y ∧
    DifferentiableAt ℝ (deriv (modBaskakovBasis n k)) y := by
  have hEq : modBaskakovBasis n k =ᶠ[𝓝 y]
      fun t => (1 - (n : ℝ)⁻¹ * baskakovT n k t) * baskakovBasis n k t := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact modBaskakovBasis_eq hn ht.le
  have hd1 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (modBaskakovBasis n k)
        ((-(n : ℝ)⁻¹ * deriv (baskakovT n k) t) * baskakovBasis n k t +
          (1 - (n : ℝ)⁻¹ * baskakovT n k t) * deriv (baskakovBasis n k) t) t := by
    intro t ht
    have hEq_t : modBaskakovBasis n k =ᶠ[𝓝 t]
        fun s => (1 - (n : ℝ)⁻¹ * baskakovT n k s) * baskakovBasis n k s := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact modBaskakovBasis_eq hn hs.le
    have hT := (hasDerivAt_baskakovT (n := n) (k := k) ht).differentiableAt.hasDerivAt
    have hP := (hasDerivAt_baskakovBasis (n := n) (k := k) hn ht.le).differentiableAt.hasDerivAt
    have hfactor : HasDerivAt (fun s => 1 - (n : ℝ)⁻¹ * baskakovT n k s)
        (-(n : ℝ)⁻¹ * deriv (baskakovT n k) t) t := by
      convert (hT.const_mul (n : ℝ)⁻¹).const_sub (1 : ℝ) using 1; ring
    exact (hfactor.mul hP).congr_of_eventuallyEq hEq_t
  refine ⟨(hd1 y hy).differentiableAt, ?_⟩
  have hderiv_eq : deriv (modBaskakovBasis n k) =ᶠ[𝓝 y] fun t =>
      (-(n : ℝ)⁻¹ * deriv (baskakovT n k) t) * baskakovBasis n k t +
      (1 - (n : ℝ)⁻¹ * baskakovT n k t) * deriv (baskakovBasis n k) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact (hd1 t ht).deriv
  have hT1 := (hasDerivAt_baskakovT (n := n) (k := k) hy).differentiableAt
  have hT2 := (hasDerivAt_deriv_baskakovT (n := n) (k := k) hy).differentiableAt
  have hP1 := (hasDerivAt_baskakovBasis (n := n) (k := k) hn hy.le).differentiableAt
  have hP2 := (hasDerivAt_deriv_baskakovBasis (n := n) (k := k) hn hy.le).differentiableAt
  have hcomb : DifferentiableAt ℝ (fun t =>
      (-(n : ℝ)⁻¹ * deriv (baskakovT n k) t) * baskakovBasis n k t +
      (1 - (n : ℝ)⁻¹ * baskakovT n k t) * deriv (baskakovBasis n k) t) y :=
    ((hT2.const_mul (-(n : ℝ)⁻¹)).mul hP1).add
      (((differentiableAt_const (1 : ℝ)).sub (hT1.const_mul (n : ℝ)⁻¹)).mul hP2)
  exact hcomb.congr_of_eventuallyEq hderiv_eq

/-- Basis transfer identity for `\widetilde{D} \widetilde{P}_{n,k}` on `(0, 1)`:
`\widetilde{D} \widetilde{P}_{n,k}(x) = w(\sigma(x)) ((n + k)/n)
\widetilde{\mathcal{D}} \widetilde{\mathcal{P}}_{n,k}(\sigma(x))`. -/
private theorem wD_modMKZBasis_eq_weightW_wcD {n k : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    wD (modMKZBasis n k) x =
      weightW (sigmaMap x) * (((n : ℝ) + k) / (n : ℝ)) *
        wcD (modBaskakovBasis n k) (sigmaMap x) := by
  have hev : transformT (modBaskakovBasis n k) =ᶠ[𝓝 x]
      fun t => ((n : ℝ) / ((n : ℝ) + k)) * modMKZBasis n k t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact transformT_modBaskakovBasis hn (Set.Ioo_subset_Ico_self ht)
  have hF1 : ∀ᶠ y in 𝓝 (sigmaMap x), DifferentiableAt ℝ (modBaskakovBasis n k) y := by
    filter_upwards [isOpen_Ioi.mem_nhds (sigmaMap_mem_Ioi hx)] with y hy
    exact (diff_modBaskakovBasis_Ioi hn hy).1
  have hF2 : DifferentiableAt ℝ (deriv (modBaskakovBasis n k)) (sigmaMap x) :=
    (diff_modBaskakovBasis_Ioi hn (sigmaMap_mem_Ioi hx)).2
  have hT := wD_transformT_eq hx hF1 hF2
  rw [transformT_eq_weightW_mul hx.2.ne] at hT
  have hwD_scale : wD (transformT (modBaskakovBasis n k)) x =
      ((n : ℝ) / ((n : ℝ) + k)) * wD (modMKZBasis n k) x := by
    have hd1 : deriv (transformT (modBaskakovBasis n k)) =ᶠ[𝓝 x]
        fun t => ((n : ℝ) / ((n : ℝ) + k)) * deriv (modMKZBasis n k) t := by
      filter_upwards [hev.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq, deriv_const_mul_field]
    rw [wD_apply, wD_apply, hd1.deriv_eq, deriv_const_mul_field]; ring
  rw [hwD_scale] at hT
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
  calc wD (modMKZBasis n k) x
      = (((n : ℝ) + k) / (n : ℝ)) * (((n : ℝ) / ((n : ℝ) + k)) * wD (modMKZBasis n k) x) := by
        field_simp [hn0, hnk]
    _ = (((n : ℝ) + k) / (n : ℝ)) *
          (weightW (sigmaMap x) * wcD (modBaskakovBasis n k) (sigmaMap x)) := by rw [hT]
    _ = weightW (sigmaMap x) * (((n : ℝ) + k) / (n : ℝ)) *
          wcD (modBaskakovBasis n k) (sigmaMap x) := by ring

private theorem hasDerivAt_mkzBasis_all (n k : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (mkzBasis n k) t ∧ DifferentiableAt ℝ (deriv (mkzBasis n k)) t := by
  have hfun : mkzBasis n k = fun u : ℝ =>
      ((n + k).choose k : ℝ) * u ^ k * (1 - u) ^ (n + 1) := funext (mkzBasis_apply n k)
  have hsm : ContDiff ℝ 2 (mkzBasis n k) := by rw [hfun]; fun_prop
  exact ⟨hsm.differentiable (by norm_num) t, hsm.differentiable_deriv_two t⟩

private theorem wD_modMKZBasis_expand (n k : ℕ) (x : ℝ) :
    wD (modMKZBasis n k) x =
      wD (mkzBasis n k) x -
      (n : ℝ)⁻¹ *
        ((if k = 0 then (0 : ℝ) else ((k : ℝ) - 1) * ((n : ℝ) + k) * wD (mkzBasis n (k - 1)) x) -
          2 * (k : ℝ) * ((n : ℝ) + k) * wD (mkzBasis n k) x +
          ((k : ℝ) + 1) * ((n : ℝ) + k) * wD (mkzBasis n (k + 1)) x) := by
  have hfun : modMKZBasis n k = fun t =>
      mkzBasis n k t - (n : ℝ)⁻¹ *
        ((if k = 0 then (0 : ℝ) else ((k : ℝ) - 1) * ((n : ℝ) + k) * mkzBasis n (k - 1) t) -
          2 * (k : ℝ) * ((n : ℝ) + k) * mkzBasis n k t +
          ((k : ℝ) + 1) * ((n : ℝ) + k) * mkzBasis n (k + 1) t) := by
    ext t; rw [modMKZBasis_apply, wD_mkzBasis_eq]
  have hsm : ∀ j, ContDiff ℝ 2 (mkzBasis n j) := fun j => by
    have : mkzBasis n j = fun u : ℝ => ((n + j).choose j : ℝ) * u ^ j * (1 - u) ^ (n + 1) :=
      funext (mkzBasis_apply n j)
    rw [this]; fun_prop
  have hlin_wD : ∀ (c₁ c₂ : ℝ) (u v : ℝ → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      wD (fun t => c₁ * u t + c₂ * v t) x = c₁ * wD u x + c₂ * wD v x := by
    intro c₁ c₂ u v hu hv
    have hd1 : deriv (fun t => c₁ * u t + c₂ * v t) = fun t => c₁ * deriv u t + c₂ * deriv v t := by
      ext t
      have hu' := (hu.differentiable (by norm_num) t).hasDerivAt.const_mul c₁
      have hv' := (hv.differentiable (by norm_num) t).hasDerivAt.const_mul c₂
      exact (hu'.add hv').deriv
    have hd2 : deriv (deriv (fun t => c₁ * u t + c₂ * v t)) x =
        c₁ * deriv (deriv u) x + c₂ * deriv (deriv v) x := by
      rw [hd1]
      have hu' := (hu.differentiable_deriv_two x).hasDerivAt.const_mul c₁
      have hv' := (hv.differentiable_deriv_two x).hasDerivAt.const_mul c₂
      exact (hu'.add hv').deriv
    rw [wD_apply, wD_apply, wD_apply, hd2]; ring
  have hlin_sub : ∀ (c₁ c₂ : ℝ) (u v : ℝ → ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      wD (fun t => c₁ * u t - c₂ * v t) x = c₁ * wD u x - c₂ * wD v x := by
    intro c₁ c₂ u v hu hv
    have : (fun t => c₁ * u t - c₂ * v t) = fun t => c₁ * u t + (-c₂) * v t := by ext t; ring
    rw [this, hlin_wD c₁ (-c₂) u v hu hv]; ring
  rw [hfun]
  have htridiag_sm : ContDiff ℝ 2 (fun t =>
      (if k = 0 then (0 : ℝ) else ((k : ℝ) - 1) * ((n : ℝ) + k) * mkzBasis n (k - 1) t) -
        2 * (k : ℝ) * ((n : ℝ) + k) * mkzBasis n k t +
        ((k : ℝ) + 1) * ((n : ℝ) + k) * mkzBasis n (k + 1) t) := by
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, zero_sub]
      exact (((contDiff_const.mul (hsm 0)).neg).add (contDiff_const.mul (hsm 1)))
    · simp only [hk, ↓reduceIte]
      exact (((contDiff_const.mul (hsm (k - 1))).sub
        (contDiff_const.mul (hsm k))).add (contDiff_const.mul (hsm (k + 1))))
  have hstep1 := hlin_sub 1 (n : ℝ)⁻¹ (mkzBasis n k) _ (hsm k) htridiag_sm
  simp only [one_mul] at hstep1
  rw [hstep1]
  congr 2
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, Nat.cast_zero, zero_sub]
    have hfun' : (fun t => -(2 * (0 : ℝ) * ((n : ℝ) + 0) * mkzBasis n 0 t) +
          (0 + 1) * ((n : ℝ) + 0) * mkzBasis n (0 + 1) t) =
        fun t => 0 * mkzBasis n 0 t + (n : ℝ) * mkzBasis n 1 t := by ext t; ring
    rw [hfun', hlin_wD 0 (n : ℝ) (mkzBasis n 0) (mkzBasis n 1) (hsm 0) (hsm 1)]
    ring
  · simp only [hk, ↓reduceIte]
    have hsm12 : ContDiff ℝ 2 (fun t =>
        ((k : ℝ) - 1) * ((n : ℝ) + k) * mkzBasis n (k - 1) t -
        2 * (k : ℝ) * ((n : ℝ) + k) * mkzBasis n k t) :=
      (contDiff_const.mul (hsm (k - 1))).sub (contDiff_const.mul (hsm k))
    have h1 := hlin_wD 1 (((k : ℝ) + 1) * ((n : ℝ) + k)) _ (mkzBasis n (k + 1))
      hsm12 (hsm (k + 1))
    simp only [one_mul] at h1
    rw [h1, hlin_sub (((k : ℝ) - 1) * ((n : ℝ) + k)) (2 * (k : ℝ) * ((n : ℝ) + k))
      (mkzBasis n (k - 1)) (mkzBasis n k) (hsm (k - 1)) (hsm k)]

private theorem summable_poly_mul_wD_mkzBasis {n d : ℕ} {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ k, |a k| ≤ C * ((k : ℝ) + 1) ^ d) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable (fun k : ℕ => a k * wD (mkzBasis n k) x) := by
  have hC_nn : 0 ≤ C := by
    have h0 := ha 0; simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hmid : Summable (fun k : ℕ => 2 * (k : ℝ) * ((n : ℝ) + k) * a k * mkzBasis n k x) := by
    refine summable_mul_mkzBasis (n := n) (d := d + 2) (C := 2 * C * ((n : ℝ) + 1))
      (fun k => ?_) hx_abs
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) * ((n : ℝ) + k))]
    have hk1 : (k : ℝ) * ((n : ℝ) + k) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    calc 2 * (k : ℝ) * ((n : ℝ) + k) * |a k|
        ≤ 2 * (((n : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) * (C * ((k : ℝ) + 1) ^ d) :=
          mul_le_mul (by linarith) (ha k) (abs_nonneg _) (by positivity)
      _ = 2 * C * ((n : ℝ) + 1) * ((k : ℝ) + 1) ^ (d + 2) := by rw [pow_add]; ring
  have hup : Summable (fun m : ℕ => (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) * mkzBasis n m x) := by
    refine summable_mul_mkzBasis (n := n) (d := d + 2) (C := C * ((n : ℝ) + 2) * 2 ^ d)
      (fun m => ?_) hx_abs
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ((n : ℝ) + m + 1))]
    have hm1 : (m : ℝ) * ((n : ℝ) + m + 1) ≤ ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have h2 : (((m + 1 : ℕ) : ℝ) + 1) ^ d ≤ 2 ^ d * ((m : ℝ) + 1) ^ d := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d; push_cast; linarith
    calc (m : ℝ) * ((n : ℝ) + m + 1) * |a (m + 1)|
        ≤ (((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2) * (C * (2 ^ d * ((m : ℝ) + 1) ^ d)) :=
          mul_le_mul hm1 ((ha (m + 1)).trans (by gcongr)) (abs_nonneg _) (by positivity)
      _ = C * ((n : ℝ) + 2) * 2 ^ d * ((m : ℝ) + 1) ^ (d + 2) := by rw [pow_add]; ring
  have hdn : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else
      (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1) * mkzBasis n m x) := by
    refine (summable_mul_mkzBasis (n := n) (d := d + 2) (C := C * ((n : ℝ) + 1))
      (a := fun m => if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1))
      (fun m => ?_) hx_abs).congr (fun m => by cases m <;> simp)
    cases m with
    | zero =>
      simp only [↓reduceIte, abs_zero, Nat.cast_zero, zero_add, one_pow, mul_one]; positivity
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) := by
        push_cast; have : (n : ℝ) + ((j : ℝ) + 1) - 1 = (n : ℝ) + j := by ring
        rw [this]; positivity
      rw [abs_mul, abs_of_nonneg hnn]
      have hj1 : ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) ≤
          ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast
        have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
      have hp : ((j : ℝ) + 1) ^ d ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d; push_cast; linarith
      calc ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) * |a j|
          ≤ (((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2) *
              (C * (((j + 1 : ℕ) : ℝ) + 1) ^ d) :=
            mul_le_mul hj1 ((ha j).trans (by gcongr)) (abs_nonneg _) (by positivity)
        _ = C * ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ (d + 2) := by rw [pow_add]; ring
  have hk_dn : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * mkzBasis n (k - 1) x) := by
    rw [← summable_nat_add_iff 1]
    refine hup.congr fun m => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hk_up : Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * mkzBasis n (k + 1) x) := by
    refine ((summable_nat_add_iff 1).mpr hdn).congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  exact ((hk_dn.sub hmid).add hk_up).congr fun k => by
    rw [wD_mkzBasis_eq]; cases k <;> simp <;> ring

/-- Termwise `\widetilde{D}` representation of `\widetilde{M}_n f` on `(0, 1)`:
`\widetilde{D} \widetilde{M}_n(f, x) = \sum_{k=0}^∞ u_{n,k}(f) \widetilde{D} \widetilde{P}_{n,k}`
evaluated at `x`. -/
private theorem wD_modMKZGSOp_eq_tsum {n : ℕ} (hn : 1 ≤ n) (f : CB01) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    wD (modMKZGSOp n (extendIco f)) x =
      ∑' k : ℕ, mkzDurrmeyerCoeff n k (extendIco f) * wD (modMKZBasis n k) x := by
  let a : ℕ → ℝ := fun k => mkzDurrmeyerCoeff n k (extendIco f)
  have ha : ∀ k, |a k| ≤ ‖f‖ * ((k : ℝ) + 1) ^ 0 := fun k => by
    simpa [a] using abs_mkzDurrmeyerCoeff_le_of_bdd hn (intervalIntegrable_extendIco f)
      (fun t _ => abs_extendIco_le f t)
  let b : ℕ → ℝ := fun m =>
    (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) -
    2 * (m : ℝ) * ((n : ℝ) + m) * a m +
    (if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1))
  have hb : ∀ m, |b m| ≤ (4 * ‖f‖ * ((n : ℝ) + 2)) * ((m : ℝ) + 1) ^ 2 := fun m => by
    dsimp only [b]
    have ha_le : ∀ j, |a j| ≤ ‖f‖ := fun j => by simpa using ha j
    have h1 : |(m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1)| ≤
        ‖f‖ * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) * ((n : ℝ) + m + 1))]
      have hm1 : (m : ℝ) * ((n : ℝ) + m + 1) ≤ ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
      calc (m : ℝ) * ((n : ℝ) + m + 1) * |a (m + 1)|
          ≤ (((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2) * ‖f‖ :=
            mul_le_mul hm1 (ha_le (m + 1)) (abs_nonneg _) (by positivity)
        _ = ‖f‖ * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by ring
    have h2 : |2 * (m : ℝ) * ((n : ℝ) + m) * a m| ≤
        2 * ‖f‖ * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) * ((n : ℝ) + m))]
      have hm2 : 2 * (m : ℝ) * ((n : ℝ) + m) ≤ 2 * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
      calc 2 * (m : ℝ) * ((n : ℝ) + m) * |a m|
          ≤ (2 * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2) * ‖f‖ :=
            mul_le_mul hm2 (ha_le m) (abs_nonneg _) (by positivity)
        _ = 2 * ‖f‖ * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by ring
    have h3 : |if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1)| ≤
        ‖f‖ * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
      cases m with
      | zero => simp only [↓reduceIte, abs_zero]; positivity
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) := by
          push_cast; have : (n : ℝ) + ((j : ℝ) + 1) - 1 = (n : ℝ) + j := by ring
          rw [this]; positivity
        rw [abs_mul, abs_of_nonneg hnn]
        have hj1 : ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) ≤
            ((n : ℝ) + 2) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast
          have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 := by positivity
          have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
        calc ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) * |a j|
            ≤ (((n : ℝ) + 2) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2) * ‖f‖ :=
              mul_le_mul hj1 (ha_le j) (abs_nonneg _) (by positivity)
          _ = ‖f‖ * ((n : ℝ) + 2) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by ring
    calc |(m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) - 2 * (m : ℝ) * ((n : ℝ) + m) * a m +
            (if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1))|
        ≤ |(m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) - 2 * (m : ℝ) * ((n : ℝ) + m) * a m| +
            |if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1)| := abs_add_le _ _
      _ ≤ (|(m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1)| + |2 * (m : ℝ) * ((n : ℝ) + m) * a m|) +
            |if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1)| := by
          linarith [abs_sub ((m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1))
            (2 * (m : ℝ) * ((n : ℝ) + m) * a m)]
      _ ≤ (4 * ‖f‖ * ((n : ℝ) + 2)) * ((m : ℝ) + 1) ^ 2 := by linarith
  have hwD_M_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      wD (mkzGSOp n (extendIco f)) t = ∑' m : ℕ, b m * mkzBasis n m t := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht_abs : |t| < 1 := abs_lt.mpr ht_Ioo
    have hfunM : mkzGSOp n (extendIco f) = fun z => ∑' k, a k * mkzBasis n k z :=
      funext (mkzGSOp_def n (extendIco f))
    rw [hfunM, wD_tsum_mul_mkzBasis ha ht_Ioo]
    have hmid : Summable (fun k : ℕ => 2 * (k : ℝ) * ((n : ℝ) + k) * a k * mkzBasis n k t) := by
      refine summable_mul_mkzBasis (n := n) (d := 2) (C := 2 * ‖f‖ * ((n : ℝ) + 1))
        (fun k => ?_) ht_abs
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) * ((n : ℝ) + k))]
      have hk1 : (k : ℝ) * ((n : ℝ) + k) ≤ ((n : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) ^ 2 := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
      calc 2 * (k : ℝ) * ((n : ℝ) + k) * |a k|
          ≤ (2 * (((n : ℝ) + 1) * ((k : ℝ) + 1) ^ 2)) * ‖f‖ :=
            mul_le_mul (by linarith) (by simpa using ha k) (abs_nonneg _) (by positivity)
        _ = 2 * ‖f‖ * ((n : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by ring
    have hup : Summable (fun m : ℕ =>
        (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) * mkzBasis n m t) := by
      refine summable_mul_mkzBasis (n := n) (d := 2) (C := ‖f‖ * ((n : ℝ) + 2))
        (fun m => ?_) ht_abs
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ((n : ℝ) + m + 1))]
      have hm1 : (m : ℝ) * ((n : ℝ) + m + 1) ≤ ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
      calc (m : ℝ) * ((n : ℝ) + m + 1) * |a (m + 1)|
          ≤ (((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2) * ‖f‖ :=
            mul_le_mul hm1 (by simpa using ha (m + 1)) (abs_nonneg _) (by positivity)
        _ = ‖f‖ * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by ring
    have hdn : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else
        (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1) * mkzBasis n m t) := by
      refine (summable_mul_mkzBasis (n := n) (d := 2) (C := ‖f‖ * ((n : ℝ) + 1))
        (a := fun m => if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1))
        (fun m => ?_) ht_abs).congr (fun m => by cases m <;> simp)
      cases m with
      | zero => simp only [↓reduceIte, abs_zero]; positivity
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) := by
          push_cast; have : (n : ℝ) + ((j : ℝ) + 1) - 1 = (n : ℝ) + j := by ring
          rw [this]; positivity
        rw [abs_mul, abs_of_nonneg hnn]
        have hj1 : ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) ≤
            ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast
          have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 := by positivity
          have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) := by positivity
          nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
        calc ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) * |a j|
            ≤ (((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2) * ‖f‖ :=
              mul_le_mul hj1 (by simpa using ha j) (abs_nonneg _) (by positivity)
          _ = ‖f‖ * ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by ring
    have hk_dn : Summable (fun k : ℕ =>
        if k = 0 then (0 : ℝ) else ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * mkzBasis n (k - 1) t) := by
      rw [← summable_nat_add_iff 1]
      refine hup.congr fun m => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring
    have hk_up : Summable (fun k : ℕ =>
        ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * mkzBasis n (k + 1) t) := by
      refine ((summable_nat_add_iff 1).mpr hdn).congr fun k => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring
    have hshift1 : (∑' k : ℕ, if k = 0 then (0 : ℝ) else
          ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * mkzBasis n (k - 1) t) =
        ∑' m : ℕ, (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) * mkzBasis n m t := by
      rw [hk_dn.tsum_eq_zero_add]; simp only [↓reduceIte, zero_add]
      refine tsum_congr fun m => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring
    have hshift2 : (∑' k : ℕ, ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * mkzBasis n (k + 1) t) =
        ∑' m : ℕ, if m = 0 then (0 : ℝ) else
          (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1) * mkzBasis n m t := by
      symm; rw [hdn.tsum_eq_zero_add]; simp only [↓reduceIte, zero_add]
      refine tsum_congr fun k => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring
    have hexp : ∑' k : ℕ, a k * wD (mkzBasis n k) t =
        (∑' k : ℕ, if k = 0 then (0 : ℝ) else
          ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * mkzBasis n (k - 1) t) -
        (∑' k : ℕ, 2 * (k : ℝ) * ((n : ℝ) + k) * a k * mkzBasis n k t) +
        (∑' k : ℕ, ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * mkzBasis n (k + 1) t) := by
      rw [← hk_dn.tsum_sub hmid, ← (hk_dn.sub hmid).tsum_add hk_up]
      refine tsum_congr fun k => ?_
      rw [wD_mkzBasis_eq]; cases k <;> simp <;> ring
    rw [hexp, hshift1, hshift2, ← hup.tsum_sub hmid, ← (hup.sub hmid).tsum_add hdn]
    refine tsum_congr fun m => ?_
    dsimp only [b]; cases m <;> simp; ring
  have hx_Ioo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hmod_ev : modMKZGSOp n (extendIco f) =ᶠ[𝓝 x]
      fun t => (∑' k : ℕ, a k * mkzBasis n k t) - (n : ℝ)⁻¹ * (∑' m : ℕ, b m * mkzBasis n m t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [modMKZGSOp_eq_mkzGSOp_sub_wD hn (intervalIntegrable_extendIco f)
        (Set.Ioo_subset_Ico_self ht), mkzGSOp_def, hwD_M_eq t ht]
  have hd1_a : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun z => ∑' k, a k * mkzBasis n k z) t := fun t ht =>
    (hasDerivAt_tsum_mul_mkzBasis ha ⟨by linarith [ht.1], ht.2⟩).differentiableAt
  have hd1_b : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun z => ∑' m, b m * mkzBasis n m z) t := fun t ht =>
    (hasDerivAt_tsum_mul_mkzBasis hb ⟨by linarith [ht.1], ht.2⟩).differentiableAt
  have hd2_a : DifferentiableAt ℝ (deriv (fun z => ∑' k, a k * mkzBasis n k z)) x :=
    (hasDerivAt_deriv_tsum_mul_mkzBasis ha hx_Ioo).differentiableAt
  have hd2_b : DifferentiableAt ℝ (deriv (fun z => ∑' m, b m * mkzBasis n m z)) x :=
    (hasDerivAt_deriv_tsum_mul_mkzBasis hb hx_Ioo).differentiableAt
  have hderiv1 : deriv (modMKZGSOp n (extendIco f)) =ᶠ[𝓝 x] fun t =>
      deriv (fun z => ∑' k, a k * mkzBasis n k z) t -
      (n : ℝ)⁻¹ * deriv (fun z => ∑' m, b m * mkzBasis n m z) t := by
    filter_upwards [hmod_ev.eventuallyEq_nhds, isOpen_Ioo.mem_nhds hx] with t ht htIoo
    rw [ht.deriv_eq]
    exact ((hd1_a t htIoo).hasDerivAt.sub ((hd1_b t htIoo).hasDerivAt.const_mul (n : ℝ)⁻¹)).deriv
  have hwD_split : wD (modMKZGSOp n (extendIco f)) x =
      wD (fun z => ∑' k, a k * mkzBasis n k z) x -
      (n : ℝ)⁻¹ * wD (fun z => ∑' m, b m * mkzBasis n m z) x := by
    have hd2 : HasDerivAt (fun t =>
        deriv (fun z => ∑' k, a k * mkzBasis n k z) t -
          (n : ℝ)⁻¹ * deriv (fun z => ∑' m, b m * mkzBasis n m z) t)
        (deriv (deriv (fun z => ∑' k, a k * mkzBasis n k z)) x -
          (n : ℝ)⁻¹ * deriv (deriv (fun z => ∑' m, b m * mkzBasis n m z)) x) x :=
      hd2_a.hasDerivAt.sub (hd2_b.hasDerivAt.const_mul (n : ℝ)⁻¹)
    rw [wD_apply, hderiv1.deriv_eq, hd2.deriv, wD_apply, wD_apply]
    ring
  rw [hwD_split, wD_tsum_mul_mkzBasis ha hx_Ioo, wD_tsum_mul_mkzBasis hb hx_Ioo]
  have hs_a : Summable (fun k : ℕ => a k * wD (mkzBasis n k) x) :=
    summable_poly_mul_wD_mkzBasis ha hx_Ioo
  have hs_mid : Summable (fun m : ℕ =>
      2 * (m : ℝ) * ((n : ℝ) + m) * a m * wD (mkzBasis n m) x) := by
    refine summable_poly_mul_wD_mkzBasis (n := n) (d := 2) (C := 2 * ‖f‖ * ((n : ℝ) + 1))
      (fun m => ?_) hx_Ioo
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) * ((n : ℝ) + m))]
    have hm1 : (m : ℝ) * ((n : ℝ) + m) ≤ ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    calc 2 * (m : ℝ) * ((n : ℝ) + m) * |a m|
        ≤ (2 * (((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2)) * ‖f‖ :=
          mul_le_mul (by linarith) (by simpa using ha m) (abs_nonneg _) (by positivity)
      _ = 2 * ‖f‖ * ((n : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 := by ring
  have hs_up : Summable (fun m : ℕ =>
      (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) * wD (mkzBasis n m) x) := by
    refine summable_poly_mul_wD_mkzBasis (n := n) (d := 2) (C := ‖f‖ * ((n : ℝ) + 2))
      (fun m => ?_) hx_Ioo
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ((n : ℝ) + m + 1))]
    have hm1 : (m : ℝ) * ((n : ℝ) + m + 1) ≤ ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) ^ 2 := by positivity
      have : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    calc (m : ℝ) * ((n : ℝ) + m + 1) * |a (m + 1)|
        ≤ (((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2) * ‖f‖ :=
          mul_le_mul hm1 (by simpa using ha (m + 1)) (abs_nonneg _) (by positivity)
      _ = ‖f‖ * ((n : ℝ) + 2) * ((m : ℝ) + 1) ^ 2 := by ring
  have hs_dn : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else
      (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1) * wD (mkzBasis n m) x) := by
    refine (summable_poly_mul_wD_mkzBasis (n := n) (d := 2) (C := ‖f‖ * ((n : ℝ) + 1))
      (a := fun m => if m = 0 then (0 : ℝ) else (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1))
      (fun m => ?_) hx_Ioo).congr (fun m => by cases m <;> simp)
    cases m with
    | zero => simp only [↓reduceIte, abs_zero]; positivity
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) := by
        push_cast; have : (n : ℝ) + ((j : ℝ) + 1) - 1 = (n : ℝ) + j := by ring
        rw [this]; positivity
      rw [abs_mul, abs_of_nonneg hnn]
      have hj1 : ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) ≤
          ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast
        have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) ^ 2 := by positivity
        have : (0 : ℝ) ≤ (n : ℝ) * (j : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
      calc ((j + 1 : ℕ) : ℝ) * ((n : ℝ) + (j + 1 : ℕ) - 1) * |a j|
          ≤ (((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2) * ‖f‖ :=
            mul_le_mul hj1 (by simpa using ha j) (abs_nonneg _) (by positivity)
        _ = ‖f‖ * ((n : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by ring
  have hs_k_dn : Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else
        ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * wD (mkzBasis n (k - 1)) x) := by
    rw [← summable_nat_add_iff 1]
    refine hs_up.congr fun m => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hs_k_up : Summable (fun k : ℕ =>
      ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * wD (mkzBasis n (k + 1)) x) := by
    refine ((summable_nat_add_iff 1).mpr hs_dn).congr fun k => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring
  have hb_expand : ∑' m : ℕ, b m * wD (mkzBasis n m) x =
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else
        ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * wD (mkzBasis n (k - 1)) x) -
      (∑' k : ℕ, 2 * (k : ℝ) * ((n : ℝ) + k) * a k * wD (mkzBasis n k) x) +
      (∑' k : ℕ, ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * wD (mkzBasis n (k + 1)) x) := by
    have hsplit : ∑' m : ℕ, b m * wD (mkzBasis n m) x =
        (∑' m : ℕ, (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) * wD (mkzBasis n m) x) -
        (∑' m : ℕ, 2 * (m : ℝ) * ((n : ℝ) + m) * a m * wD (mkzBasis n m) x) +
        (∑' m : ℕ, if m = 0 then (0 : ℝ) else
          (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1) * wD (mkzBasis n m) x) := by
      rw [← hs_up.tsum_sub hs_mid, ← (hs_up.sub hs_mid).tsum_add hs_dn]
      refine tsum_congr fun m => ?_
      dsimp only [b]; cases m <;> simp; ring
    have hsh1 : (∑' k : ℕ, if k = 0 then (0 : ℝ) else
          ((k : ℝ) - 1) * ((n : ℝ) + k) * a k * wD (mkzBasis n (k - 1)) x) =
        ∑' m : ℕ, (m : ℝ) * ((n : ℝ) + m + 1) * a (m + 1) * wD (mkzBasis n m) x := by
      rw [hs_k_dn.tsum_eq_zero_add]; simp only [↓reduceIte, zero_add]
      refine tsum_congr fun m => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring
    have hsh2 : (∑' k : ℕ, ((k : ℝ) + 1) * ((n : ℝ) + k) * a k * wD (mkzBasis n (k + 1)) x) =
        ∑' m : ℕ, if m = 0 then (0 : ℝ) else
          (m : ℝ) * ((n : ℝ) + m - 1) * a (m - 1) * wD (mkzBasis n m) x := by
      symm; rw [hs_dn.tsum_eq_zero_add]; simp only [↓reduceIte, zero_add]
      refine tsum_congr fun k => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring
    rw [hsplit, hsh1, hsh2]
  rw [hb_expand, ← hs_k_dn.tsum_sub hs_mid, ← (hs_k_dn.sub hs_mid).tsum_add hs_k_up,
    ← tsum_mul_left, ← hs_a.tsum_sub (((hs_k_dn.sub hs_mid).add hs_k_up).mul_left (n : ℝ)⁻¹)]
  refine tsum_congr fun k => ?_
  dsimp only [a]
  rw [wD_modMKZBasis_expand n k x]
  cases k with
  | zero => simp only [↓reduceIte, Nat.cast_zero, zero_mul, mul_zero, zero_sub, zero_add]; ring
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    ring

/-- Lemma 6.2 (pointwise): For `n ≥ 17`, `f ∈ C[0, 1)`, and `x ∈ [0, 1)`,
`|\widetilde{D} \widetilde{M}_n(f, x)| ≤ 17 n ‖f‖`. -/
theorem abs_wD_modMKZGSOp_le {n : ℕ} (hn : 17 ≤ n) (f : CB01) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |wD (modMKZGSOp n (extendIco f)) x| ≤ 17 * (n : ℝ) * ‖f‖ := by
  have hn1 : 1 ≤ n := by omega
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · simp only [wD_apply, phiWeight_apply, sub_zero, one_pow, mul_one, zero_mul, abs_zero]
    positivity
  · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
    have hy_pos : 0 < sigmaMap x := sigmaMap_mem_Ioi hxIoo
    have hw_nn : 0 ≤ weightW (sigmaMap x) := by rw [weightW_apply]; positivity
    have hcoeff : ∀ k : ℕ, |mkzDurrmeyerCoeff n k (extendIco f)| ≤ ‖f‖ := fun k =>
      abs_mkzDurrmeyerCoeff_le_of_bdd hn1 (intervalIntegrable_extendIco f)
        (fun t _ => abs_extendIco_le f t)
    have hsum_dom : Summable (fun k : ℕ =>
        (‖f‖ * weightW (sigmaMap x)) *
          ((((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) (sigmaMap x)|)) :=
      (summable_abs_wcD_modBaskakovBasis hn1 hy_pos).mul_left _
    have hterm_le : ∀ k : ℕ,
        |mkzDurrmeyerCoeff n k (extendIco f) * wD (modMKZBasis n k) x| ≤
        (‖f‖ * weightW (sigmaMap x)) *
          ((((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) (sigmaMap x)|) := fun k => by
      rw [wD_modMKZBasis_eq_weightW_wcD hn1 hxIoo, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hw_nn, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + k) / (n : ℝ))]
      have hc := mul_le_mul_of_nonneg_right (hcoeff k)
        (by positivity : 0 ≤ weightW (sigmaMap x) * (((n : ℝ) + k) / (n : ℝ)) *
          |wcD (modBaskakovBasis n k) (sigmaMap x)|)
      linarith
    have hsum_abs : Summable (fun k : ℕ =>
        |mkzDurrmeyerCoeff n k (extendIco f) * wD (modMKZBasis n k) x|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hsum_dom
    have hsum_norm : Summable (fun k : ℕ =>
        ‖mkzDurrmeyerCoeff n k (extendIco f) * wD (modMKZBasis n k) x‖) := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    rw [wD_modMKZGSOp_eq_tsum hn1 f hxIoo]
    calc |∑' k : ℕ, mkzDurrmeyerCoeff n k (extendIco f) * wD (modMKZBasis n k) x|
        ≤ ∑' k : ℕ, |mkzDurrmeyerCoeff n k (extendIco f) * wD (modMKZBasis n k) x| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (‖f‖ * weightW (sigmaMap x)) *
            ((((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) (sigmaMap x)|) :=
          hsum_abs.tsum_le_tsum hterm_le hsum_dom
      _ = (weightW (sigmaMap x) * ∑' k : ℕ,
            (((n : ℝ) + k) / (n : ℝ)) * |wcD (modBaskakovBasis n k) (sigmaMap x)|) * ‖f‖ := by
          rw [tsum_mul_left]; ring
      _ ≤ (17 * (n : ℝ)) * ‖f‖ :=
          mul_le_mul_of_nonneg_right
            (weightW_mul_tsum_abs_wcD_modBaskakovBasis_le hn hy_pos) (norm_nonneg f)

/-- Lemma 6.2, eq. (6.2) (`CB01` norm form):
For `n ≥ 17` and `f ∈ C[0, 1)`, `‖\widetilde{D} \widetilde{M}_n f‖ ≤ 17 n ‖f‖`. -/
theorem norm_wDModMKZGSCLM_apply_le {n : ℕ} (hn : 17 ≤ n) (f : CB01) :
    ‖wDModMKZGSCLM n (by omega) f‖ ≤ 17 * (n : ℝ) * ‖f‖ := by
  have hn1 : 1 ≤ n := by omega
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [Real.norm_eq_abs, ← extendIco_of_mem _ x.2, ← wD_extendIco_modMKZGSCLM hn1 f x.2]
  have hcongr : wD (extendIco (modMKZGSCLM n hn1 f)) x.1 = wD (modMKZGSOp n (extendIco f)) x.1 := by
    rcases eq_or_lt_of_le x.2.1 with hx0 | hxpos
    · simp [← hx0, wD_apply, phiWeight_apply]
    · have hxIoo : x.1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, x.2.2⟩
      have hev : extendIco (modMKZGSCLM n hn1 f) =ᶠ[𝓝 x.1] modMKZGSOp n (extendIco f) := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
        exact extendIco_modMKZGSCLM n hn1 f (Set.Ioo_subset_Ico_self ht)
      rw [wD_apply, wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq)]
  rw [hcongr]
  exact abs_wD_modMKZGSOp_le hn f x.2

/-- Lemma 6.2 (operator norm form): `‖\widetilde{D} \widetilde{M}_n‖ ≤ 17 n` for `n ≥ 17`. -/
theorem norm_wDModMKZGSCLM_le {n : ℕ} (hn : 17 ≤ n) :
    ‖wDModMKZGSCLM n (by omega)‖ ≤ 17 * (n : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_wDModMKZGSCLM_apply_le hn)

/-! ### 3. Theorem 1.2 (Strong Converse Inequality) and Remark 1.1 -/

/-- Helper relating `wD^2 (M_n^3 f)` and `wD^3 (M_n^3 f)` to iterated `CB01` operators. -/
private theorem wD_iter_modMKZGSCLM_cube {n : ℕ} (hn : 1 ≤ n) (f : CB01) :
    (∀ x ∈ Set.Ico (0 : ℝ) 1,
      extendIco (modMKZGSCLM n hn (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn f))) x =
        wD (wD (extendIco
          (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f))))) x) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1,
      extendIco (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn f))) x =
        wD (wD (wD (extendIco
          (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f)))))) x) := by
  have heq1 : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f)))) x =
        extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (wDModMKZGSCLM n hn f))) x := by
    intro x hx
    rw [wD_extendIco_modMKZGSCLM hn _ hx, wDModMKZGSCLM_comm_modMKZGSCLM hn _,
      wDModMKZGSCLM_comm_modMKZGSCLM hn _]
  have heq2 : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      extendIco (modMKZGSCLM n hn (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn f))) x =
        wD (wD (extendIco
          (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f))))) x := by
    intro x hx
    have hcongr : wD (wD (extendIco
          (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f))))) x =
        wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (wDModMKZGSCLM n hn f)))) x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simp [wD_apply, phiWeight_apply]
      · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
        have hev : wD (extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f))))
            =ᶠ[𝓝 x] extendIco (modMKZGSCLM n hn (modMKZGSCLM n hn (wDModMKZGSCLM n hn f))) := by
          filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
          exact heq1 t (Set.Ioo_subset_Ico_self ht)
        rw [wD_apply, wD_apply, Filter.EventuallyEq.deriv_eq (by
          filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq)]
    rw [hcongr, wD_extendIco_modMKZGSCLM hn _ hx, wDModMKZGSCLM_comm_modMKZGSCLM hn _]
  refine ⟨heq2, fun x hx => ?_⟩
  have hcongr : wD (wD (wD (extendIco
        (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f)))))) x =
      wD (extendIco (modMKZGSCLM n hn (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn f)))) x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [wD_apply, phiWeight_apply]
    · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
      have hev : wD (wD (extendIco
            (modMKZGSCLM n hn (modMKZGSCLM n hn (modMKZGSCLM n hn f)))))
          =ᶠ[𝓝 x] extendIco (modMKZGSCLM n hn (wDModMKZGSCLM n hn (wDModMKZGSCLM n hn f))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
        exact (heq2 t (Set.Ioo_subset_Ico_self ht)).symm
      rw [wD_apply, wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq)]
  rw [hcongr, wD_extendIco_modMKZGSCLM hn _ hx]

/-- Theorem 1.2 (explicit constants `C = 299 = 10 + 17^2` and `L = 136 / 3 = 8 · 17 / 3`):
For every `f ∈ C[0, 1)`, `n ≥ 17`, and `ℓ ≥ (136 / 3) n`,
`K(f, 1 / n^2) ≤ 299 (ℓ^2 / n^2) (‖\widetilde{M}_n f - f‖ + ‖\widetilde{M}_ℓ f - f‖)`. -/
theorem theorem_1_2_explicit {n : ℕ} (hn : 17 ≤ n) (f : CB01) {ℓ : ℕ}
    (hℓ : (136 / 3 : ℝ) * (n : ℝ) ≤ (ℓ : ℝ)) :
    kFunctional f (1 / (n : ℝ) ^ 2) ≤
      299 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        (‖modMKZGSCLM n (by omega) f - f‖ +
          ‖modMKZGSCLM ℓ (by
            have hn17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
            exact_mod_cast hℓ1) f - f‖) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn17R : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
    exact_mod_cast this
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let M := modMKZGSCLM n hn1
  let Mℓ := modMKZGSCLM ℓ hℓ1
  let DM := wDModMKZGSCLM n hn1
  let g := M (M (M f))
  let g2 := M (DM (DM f))
  let g3 := DM (DM (DM f))
  obtain ⟨hg2_eq, hg3_eq⟩ := wD_iter_modMKZGSCLM_cube hn1 f
  have hreg1 : InW2PhiZero (extendIco g) := inW2PhiZero_extendIco_modMKZGSCLM hn1 (M (M f))
  have hreg2 : InW2Phi (wD (extendIco g)) :=
    ((inW2PhiZero_iff _).mp (inW2PhiZero_wD_modMKZGSCLM_sq hn1 (M f))).1
  have hreg3 : InW2Phi (wD (wD (extendIco g))) :=
    ((inW2PhiZero_iff _).mp (inW2PhiZero_wD_sq_modMKZGSCLM_cube hn1 f)).1
  have hess2 : essSupIco (wD (wD (extendIco g))) = ‖g2‖ := by
    rw [← essSupIco_eq_norm_bcf g2, essSupIco_def, essSupIco_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using (hg2_eq x hx).symm
  have hess3 : essSupIco (wD (wD (wD (extendIco g)))) = ‖g3‖ := by
    rw [← essSupIco_eq_norm_bcf g3, essSupIco_def, essSupIco_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx using (hg3_eq x hx).symm
  have hvor := norm_voronovskaya_le hℓ1 g g2 hreg1 hreg2 hreg3 hg2_eq
  rw [hess3] at hvor
  have hlam_nn : 0 ≤ lambdaSeq ℓ := by
    rw [lambdaSeq_def]; exact tsum_nonneg fun _ => by positivity
  have htheta_nn : 0 ≤ thetaSeq ℓ := by
    rw [thetaSeq_def]; exact tsum_nonneg fun _ => by positivity
  have htri_lam : lambdaSeq ℓ * ‖g2‖ ≤
      ‖Mℓ g - g + lambdaSeq ℓ • g2‖ + ‖Mℓ g - g‖ := by
    have heq : lambdaSeq ℓ • g2 = (Mℓ g - g + lambdaSeq ℓ • g2) - (Mℓ g - g) := by abel
    have hnorm : ‖lambdaSeq ℓ • g2‖ = lambdaSeq ℓ * ‖g2‖ := by
      rw [norm_smul (lambdaSeq ℓ) g2, Real.norm_of_nonneg hlam_nn]
    calc lambdaSeq ℓ * ‖g2‖
        = ‖lambdaSeq ℓ • g2‖ := hnorm.symm
      _ = ‖(Mℓ g - g + lambdaSeq ℓ • g2) - (Mℓ g - g)‖ := congrArg norm heq
      _ ≤ ‖Mℓ g - g + lambdaSeq ℓ • g2‖ + ‖Mℓ g - g‖ := norm_sub_le _ _
  have hcomm_Mℓ : Mℓ g - g = M (M (M (Mℓ f - f))) := by
    dsimp only [g, M, Mℓ]
    rw [modMKZGSCLM_comm hℓ1 hn1 (modMKZGSCLM n hn1 (modMKZGSCLM n hn1 f)),
      modMKZGSCLM_comm hℓ1 hn1 (modMKZGSCLM n hn1 f),
      modMKZGSCLM_comm hℓ1 hn1 f, map_sub, map_sub, map_sub]
  have hMℓ_bound : ‖Mℓ g - g‖ ≤ 15 * ‖Mℓ f - f‖ := by
    rw [hcomm_Mℓ]
    have h1 := norm_modMKZGSCLM_apply_le hn2 (M (M (Mℓ f - f)))
    have h2 := norm_modMKZGSCLM_apply_le hn2 (M (Mℓ f - f))
    have h3 := norm_modMKZGSCLM_apply_le hn2 (Mℓ f - f)
    have h6 : Real.sqrt 6 * (Real.sqrt 6 * Real.sqrt 6) ≤ 15 := by
      have hsq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      have hlt : Real.sqrt 6 ≤ 5 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have hstep : ‖M (M (M (Mℓ f - f)))‖ ≤
        (Real.sqrt 6 * (Real.sqrt 6 * Real.sqrt 6)) * ‖Mℓ f - f‖ := by
      calc ‖M (M (M (Mℓ f - f)))‖
          ≤ Real.sqrt 6 * ‖M (M (Mℓ f - f))‖ := h1
        _ ≤ Real.sqrt 6 * (Real.sqrt 6 * ‖M (Mℓ f - f)‖) :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 6 * (Real.sqrt 6 * (Real.sqrt 6 * ‖Mℓ f - f‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        _ = (Real.sqrt 6 * (Real.sqrt 6 * Real.sqrt 6)) * ‖Mℓ f - f‖ := by ring
    exact hstep.trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))
  have hg3_bound : ‖g3‖ ≤ 17 * (n : ℝ) * ((17 * (n : ℝ)) ^ 2 * ‖M f - f‖ + ‖g2‖) := by
    have hb1 : ‖g3‖ ≤ 17 * (n : ℝ) * ‖DM (DM f)‖ := norm_wDModMKZGSCLM_apply_le hn (DM (DM f))
    have hsplit : DM (DM f) = DM (DM (f - M f)) + g2 := by
      have hcomm : DM (DM (M f)) = g2 := by
        dsimp only [g2, DM, M]
        rw [wDModMKZGSCLM_comm_modMKZGSCLM hn1 f, wDModMKZGSCLM_comm_modMKZGSCLM hn1 _]
      rw [map_sub, map_sub, hcomm]; abel
    have hb2 : ‖DM (DM (f - M f))‖ ≤ (17 * (n : ℝ)) ^ 2 * ‖M f - f‖ := by
      have ha := norm_wDModMKZGSCLM_apply_le hn (DM (f - M f))
      have hb := norm_wDModMKZGSCLM_apply_le hn (f - M f)
      rw [norm_sub_rev f (M f)] at hb
      calc ‖DM (DM (f - M f))‖
          ≤ 17 * (n : ℝ) * ‖DM (f - M f)‖ := ha
        _ ≤ 17 * (n : ℝ) * (17 * (n : ℝ) * ‖M f - f‖) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (17 * (n : ℝ)) ^ 2 * ‖M f - f‖ := by ring
    have hDM2 : ‖DM (DM f)‖ ≤ (17 * (n : ℝ)) ^ 2 * ‖M f - f‖ + ‖g2‖ := by
      rw [hsplit]
      linarith [norm_add_le (DM (DM (f - M f))) g2]
    exact hb1.trans (mul_le_mul_of_nonneg_left hDM2 (by positivity))
  have hmain1 : (1 / (3 * (ℓ : ℝ) ^ 2)) * ‖g2‖ ≤
      (4 / (9 * (ℓ : ℝ) ^ 3)) * (17 * (n : ℝ) * ((17 * (n : ℝ)) ^ 2 * ‖M f - f‖ + ‖g2‖)) +
      15 * ‖Mℓ f - f‖ := by
    have hlam_lo := inv_three_mul_sq_le_lambdaSeq hℓ1
    have htheta_hi := thetaSeq_le hℓ1
    calc (1 / (3 * (ℓ : ℝ) ^ 2)) * ‖g2‖
        ≤ lambdaSeq ℓ * ‖g2‖ := mul_le_mul_of_nonneg_right hlam_lo (norm_nonneg _)
      _ ≤ thetaSeq ℓ * ‖g3‖ + 15 * ‖Mℓ f - f‖ := by linarith
      _ ≤ (4 / (9 * (ℓ : ℝ) ^ 3)) * ‖g3‖ + 15 * ‖Mℓ f - f‖ := by
          linarith [mul_le_mul_of_nonneg_right htheta_hi (norm_nonneg g3)]
      _ ≤ (4 / (9 * (ℓ : ℝ) ^ 3)) * (17 * (n : ℝ) * ((17 * (n : ℝ)) ^ 2 * ‖M f - f‖ + ‖g2‖)) +
            15 * ‖Mℓ f - f‖ := by
          linarith [mul_le_mul_of_nonneg_left hg3_bound
            (by positivity : (0 : ℝ) ≤ 4 / (9 * (ℓ : ℝ) ^ 3))]
  have hcoeff_absorb : (4 / (3 * (ℓ : ℝ) ^ 3)) * (17 * (n : ℝ)) ≤ 1 / (2 * (ℓ : ℝ) ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hℓ_pos]
  have hcoeff_main : (8 / (3 * (ℓ : ℝ))) * (17 ^ 3 * (n : ℝ)) ≤ 17 ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h610 : (1 / (n : ℝ) ^ 2) * ‖g2‖ ≤
      289 * ‖M f - f‖ + 90 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖Mℓ f - f‖ := by
    have hmul3 : (1 / (ℓ : ℝ) ^ 2) * ‖g2‖ ≤
        (4 / (3 * (ℓ : ℝ) ^ 3)) * (17 ^ 3 * (n : ℝ) ^ 3) * ‖M f - f‖ +
        (4 / (3 * (ℓ : ℝ) ^ 3)) * (17 * (n : ℝ)) * ‖g2‖ + 45 * ‖Mℓ f - f‖ := by
      have h3 := mul_le_mul_of_nonneg_left hmain1 (by norm_num : (0 : ℝ) ≤ 3)
      have hl : 3 * ((1 / (3 * (ℓ : ℝ) ^ 2)) * ‖g2‖) = (1 / (ℓ : ℝ) ^ 2) * ‖g2‖ := by ring
      have hr : 3 * ((4 / (9 * (ℓ : ℝ) ^ 3)) *
            (17 * (n : ℝ) * ((17 * (n : ℝ)) ^ 2 * ‖M f - f‖ + ‖g2‖)) + 15 * ‖Mℓ f - f‖) =
          (4 / (3 * (ℓ : ℝ) ^ 3)) * (17 ^ 3 * (n : ℝ) ^ 3) * ‖M f - f‖ +
          (4 / (3 * (ℓ : ℝ) ^ 3)) * (17 * (n : ℝ)) * ‖g2‖ + 45 * ‖Mℓ f - f‖ := by ring
      linarith
    have hhalf : (1 / (2 * (ℓ : ℝ) ^ 2)) * ‖g2‖ ≤
        (4 / (3 * (ℓ : ℝ) ^ 3)) * (17 ^ 3 * (n : ℝ) ^ 3) * ‖M f - f‖ + 45 * ‖Mℓ f - f‖ := by
      have h1 : (4 / (3 * (ℓ : ℝ) ^ 3)) * (17 * (n : ℝ)) * ‖g2‖ ≤
          (1 / (2 * (ℓ : ℝ) ^ 2)) * ‖g2‖ :=
        mul_le_mul_of_nonneg_right hcoeff_absorb (norm_nonneg _)
      have h2 : (1 / (ℓ : ℝ) ^ 2) * ‖g2‖ - (1 / (2 * (ℓ : ℝ) ^ 2)) * ‖g2‖ =
          (1 / (2 * (ℓ : ℝ) ^ 2)) * ‖g2‖ := by ring
      linarith
    have hscale := mul_le_mul_of_nonneg_left hhalf
      (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2)
    have hl : (2 * (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((1 / (2 * (ℓ : ℝ) ^ 2)) * ‖g2‖) =
        (1 / (n : ℝ) ^ 2) * ‖g2‖ := by field_simp [hℓ_pos.ne', hn_pos.ne']
    have hr : (2 * (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ((4 / (3 * (ℓ : ℝ) ^ 3)) * (17 ^ 3 * (n : ℝ) ^ 3) * ‖M f - f‖ + 45 * ‖Mℓ f - f‖) =
        ((8 / (3 * (ℓ : ℝ))) * (17 ^ 3 * (n : ℝ))) * ‖M f - f‖ +
        90 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖Mℓ f - f‖ := by
      field_simp [hℓ_pos.ne', hn_pos.ne']; ring
    rw [hl, hr] at hscale
    have h289 : ((8 / (3 * (ℓ : ℝ))) * (17 ^ 3 * (n : ℝ))) * ‖M f - f‖ ≤ 289 * ‖M f - f‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have h611 : ‖f - g‖ ≤ 10 * ‖M f - f‖ := by
    have hsplit : f - g = (f - M f) + M (f - M f) + M (M (f - M f)) := by
      dsimp only [g, M]; rw [map_sub, map_sub]; abel
    have h1 := norm_modMKZGSCLM_apply_le hn2 (f - M f)
    have h2 := norm_modMKZGSCLM_apply_le hn2 (M (f - M f))
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hlt3 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2' : ‖M (M (f - M f))‖ ≤ 6 * ‖f - M f‖ := by
      calc ‖M (M (f - M f))‖
          ≤ Real.sqrt 6 * ‖M (f - M f)‖ := h2
        _ ≤ Real.sqrt 6 * (Real.sqrt 6 * ‖f - M f‖) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (Real.sqrt 6 * Real.sqrt 6) * ‖f - M f‖ := by ring
        _ = 6 * ‖f - M f‖ := by rw [h6]
    have htri : ‖f - g‖ ≤ ‖f - M f‖ + ‖M (f - M f)‖ + ‖M (M (f - M f))‖ := by
      rw [hsplit]
      linarith [norm_add_le ((f - M f) + M (f - M f)) (M (M (f - M f))),
        norm_add_le (f - M f) (M (f - M f))]
    rw [norm_sub_rev f (M f)] at htri h1 h2'
    nlinarith [norm_nonneg (M f - f)]
  have hK := kFunctional_le f g (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2) hreg1 hreg2
  rw [hess2] at hK
  have hratio : (1 : ℝ) ≤ (ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hn_pos)]
    have hn_le_ℓ : (n : ℝ) ≤ (ℓ : ℝ) := by linarith
    nlinarith
  have hcomb : 299 * ‖M f - f‖ + 90 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖Mℓ f - f‖ ≤
      299 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * (‖M f - f‖ + ‖Mℓ f - f‖) := by
    have h1 : 299 * ‖M f - f‖ ≤ 299 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖M f - f‖ := by
      have := mul_le_mul_of_nonneg_right hratio (norm_nonneg (M f - f))
      nlinarith
    have h2 : 90 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖Mℓ f - f‖ ≤
        299 * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖Mℓ f - f‖ := by
      have : (0 : ℝ) ≤ ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖Mℓ f - f‖ := by positivity
      nlinarith
    linarith
  linarith

/-- Theorem 1.2 (Strong Converse Inequality of Type B):
There exist universal constants `C > 0` and `L ≥ 1` (explicitly `C = 299` and `L = 136 / 3`) such
that for every `f ∈ C[0, 1)`, `n ≥ 17`, and `ℓ ≥ L n`,
`K(f, 1 / n^2) ≤ C (ℓ^2 / n^2) (‖\widetilde{M}_n f - f‖ + ‖\widetilde{M}_ℓ f - f‖)`. -/
theorem theorem_1_2 :
    ∃ C L : ℝ, 0 < C ∧ ∃ (_ : 1 ≤ L),
      ∀ (n : ℕ) (hn : 17 ≤ n) (f : CB01) (ℓ : ℕ) (hℓ : L * (n : ℝ) ≤ (ℓ : ℝ)),
        kFunctional f (1 / (n : ℝ) ^ 2) ≤
          C * ((ℓ : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            (‖modMKZGSCLM n (by omega) f - f‖ +
              ‖modMKZGSCLM ℓ (by
                have hn17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
                exact_mod_cast hℓ1) f - f‖) := by
  refine ⟨299, 136 / 3, by norm_num, by norm_num, ?_⟩
  intro n hn f ℓ hℓ
  exact theorem_1_2_explicit hn f hℓ

/-- Monotonicity of the K-functional in `t`: for `0 ≤ t₁ ≤ t₂`, `K(f, t₁) ≤ K(f, t₂)`. -/
theorem kFunctional_mono (f : CB01) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    kFunctional f t₁ ≤ kFunctional f t₂ := by
  rw [kFunctional_def f t₂]
  have hne : ({ r : ℝ | ∃ g : CB01,
      InW2PhiZero (extendIco g) ∧ InW2Phi (wD (extendIco g)) ∧
      r = ‖f - g‖ + t₂ * essSupIco (wD (wD (extendIco g))) }).Nonempty := by
    have h0' := ((inW2PhiZero_iff _).mp
      (inW2PhiZero_wD_modMKZGSCLM_sq (n := 1) le_rfl (0 : CB01))).1
    exact ⟨_, modMKZGSCLM 1 le_rfl (modMKZGSCLM 1 le_rfl 0),
      inW2PhiZero_extendIco_modMKZGSCLM (n := 1) le_rfl _, h0', rfl⟩
  refine le_csInf hne ?_
  rintro r ⟨g, hg, hg_wd, rfl⟩
  exact (kFunctional_le f g ht₁ hg hg_wd).trans (by
    linarith [mul_le_mul_of_nonneg_right hle (essSupIco_nonneg (wD (wD (extendIco g))))])

/-- Remark 1.1 (two-sided K-functional equivalence):
There exists a natural number `k ≥ 1` (explicitly `k = 46`) and constants `c₁, c₂ > 0` such that
for all `n ≥ 17` and `f ∈ C[0, 1)`,
`K(f, 1 / n^2) \sim ‖\widetilde{M}_n f - f‖ + ‖\widetilde{M}_{k n} f - f‖`. -/
theorem remark_1_1 :
    ∃ k : ℕ, ∃ (_ : 1 ≤ k), ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ) (hn : 17 ≤ n) (f : CB01),
        c₁ * (‖modMKZGSCLM n (by omega) f - f‖ +
              ‖modMKZGSCLM (k * n) (by nlinarith) f - f‖) ≤
          kFunctional f (1 / (n : ℝ) ^ 2) ∧
        kFunctional f (1 / (n : ℝ) ^ 2) ≤
          c₂ * (‖modMKZGSCLM n (by omega) f - f‖ +
                ‖modMKZGSCLM (k * n) (by nlinarith) f - f‖) := by
  refine ⟨46, by norm_num, 1 / (2 * (Real.sqrt 6 + 1)), 299 * 46 ^ 2, by positivity,
    by norm_num, ?_⟩
  intro n hn f
  have hkn2 : 2 ≤ 46 * n := by omega
  have h1 := theorem_1_1 (by omega : 2 ≤ n) f
  have h2 := theorem_1_1 hkn2 f
  have hmono : kFunctional f (1 / ((46 * n : ℕ) : ℝ) ^ 2) ≤ kFunctional f (1 / (n : ℝ) ^ 2) := by
    refine kFunctional_mono f (by positivity) ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hlow : (1 / (2 * (Real.sqrt 6 + 1))) *
      (‖modMKZGSCLM n (by omega) f - f‖ + ‖modMKZGSCLM (46 * n) (by omega) f - f‖) ≤
      kFunctional f (1 / (n : ℝ) ^ 2) := by
    have hpos : 0 < 2 * (Real.sqrt 6 + 1) := by positivity
    rw [one_div, inv_mul_le_iff₀ hpos]
    have h2' : ‖modMKZGSCLM (46 * n) (by omega) f - f‖ ≤
        (Real.sqrt 6 + 1) * kFunctional f (1 / (n : ℝ) ^ 2) :=
      h2.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    linarith
  have hℓ : (136 / 3 : ℝ) * (n : ℝ) ≤ ((46 * n : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hhi := theorem_1_2_explicit hn f hℓ
  have hratio : ((46 * n : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 = (46 : ℝ) ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  rw [hratio] at hhi
  exact ⟨hlow, hhi⟩

/-! ### 4. Non-Vacuity Witness for Joint Sobolev and Main-Theorem Hypotheses -/

/-- Non-vacuity witness: the quadratic function `f(x) = x^2` on `[0, 1)` is a nontrivial element
of `CB01` satisfying all joint regularity hypotheses of Lemma 5.2, Lemma 6.1, Theorem 1.1, and
Theorem 1.2 simultaneously (`f ∈ W^2_0(\varphi)`, `\widetilde{D} f ∈ W^2_0(\varphi)`,
`\widetilde{D}^2 f ∈ W^2(\varphi)`), with `‖f‖ = 1` and `\widetilde{D}^2 f ≠ 0`. -/
theorem nonvacuity_witness_sq :
    ∃ f : CB01,
      ‖f‖ = 1 ∧
      InW2PhiZero (extendIco f) ∧
      InW2PhiZero (wD (extendIco f)) ∧
      InW2Phi (wD (wD (extendIco f))) ∧
      wD (wD (extendIco f)) (1 / 2) = -(1 / 4 : ℝ) := by
  let f : CB01 := BoundedContinuousFunction.mkOfBound
    ⟨fun x : Set.Ico (0 : ℝ) 1 => x.1 ^ 2, by fun_prop⟩ 1
    (fun x y => by
      rw [Real.dist_eq]
      change |x.1 ^ 2 - y.1 ^ 2| ≤ 1
      have hx0 : 0 ≤ x.1 ^ 2 := sq_nonneg x.1
      have hx1 : x.1 ^ 2 ≤ 1 := by nlinarith [x.2.1, x.2.2]
      have hy0 : 0 ≤ y.1 ^ 2 := sq_nonneg y.1
      have hy1 : y.1 ^ 2 ≤ 1 := by nlinarith [y.2.1, y.2.2]
      rw [abs_le]; constructor <;> linarith)
  have hf_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, extendIco f x = x ^ 2 := fun x hx => by
    rw [extendIco_of_mem f hx]; rfl
  have hnorm : ‖f‖ = 1 := by
    refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun x => ?_) ?_
    · change ‖x.1 ^ 2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [x.2.1, x.2.2]
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between hlt
      have hr_pos : 0 < r := by
        have := norm_nonneg f; linarith
      let s : ℝ := Real.sqrt (max r 0)
      have hs_Ico : s ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨Real.sqrt_nonneg _, ?_⟩
        rw [Real.sqrt_lt' zero_lt_one]
        simpa [max_eq_left hr_pos.le] using hr2
      have hle := f.norm_coe_le_norm ⟨s, hs_Ico⟩
      change ‖s ^ 2‖ ≤ ‖f‖ at hle
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sq_sqrt (le_max_right _ _),
        max_eq_left hr_pos.le] at hle
      linarith
  have hpoly_w20 : ∀ (p : ℝ → ℝ), ContDiff ℝ 2 p →
      InW2PhiZero p := fun p hp => by
    have hp_d1 : ContDiff ℝ 1 (deriv p) :=
      (hp.of_le (by norm_num : ((1 : WithTop ℕ∞) + 1) ≤ 2)).deriv'
    have hp_d2 : Continuous (deriv (deriv p)) := hp_d1.continuous_deriv_one
    have hwD_cont : Continuous (wD p) := by
      have : wD p = fun t => t * (1 - t) ^ 2 * deriv (deriv p) t := by
        ext t; rw [wD_apply, phiWeight_apply]
      rw [this]; fun_prop
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hwD_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
    refine (inW2PhiZero_iff p).mpr
      ⟨(inW2Phi_iff p).mpr ⟨hp.continuous.continuousOn, ?_, ?_, ?_⟩, ?_⟩
    · rw [locallyAbsolutelyContinuousOn_iff]
      intro a b _ _
      exact (hp.of_le
        (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn.absolutelyContinuousOnInterval
    · rw [locallyAbsolutelyContinuousOn_iff]
      intro a b _ _
      exact hp_d1.contDiffOn.absolutelyContinuousOnInterval
    · refine memLp_top_of_bound (hwD_cont.continuousOn.aestronglyMeasurable measurableSet_Ico) B
        (ae_restrict_of_forall_mem measurableSet_Ico fun x hx =>
          hB x ⟨hx.1, hx.2.le⟩)
    · have h0 : wD p 0 = 0 := by simp [wD_apply, phiWeight_apply]
      have ht : Tendsto (wD p) (𝓝[>] (0 : ℝ)) (𝓝 (wD p 0)) :=
        (hwD_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0] at ht
  have hsq_w20 : InW2PhiZero (fun x : ℝ => x ^ 2) := hpoly_w20 _ (by fun_prop)
  have hf_w20 : InW2PhiZero (extendIco f) :=
    inW2PhiZero_congr_Ico (fun x hx => (hf_eq x hx).symm) hsq_w20
  have hwD_sq : ∀ x : ℝ, wD (fun t : ℝ => t ^ 2) x = 2 * x * (1 - x) ^ 2 := fun x => by
    have hd1 : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
      ext t; rw [(hasDerivAt_pow 2 t).deriv]; norm_num
    have hd2 : deriv (deriv (fun t : ℝ => t ^ 2)) x = 2 := by
      rw [hd1]; simp
    rw [wD_apply, phiWeight_apply, hd2]; ring
  have hwD_f_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      wD (extendIco f) x = 2 * x * (1 - x) ^ 2 := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [wD_apply, phiWeight_apply]
    · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
      have hev : extendIco f =ᶠ[𝓝 x] fun t : ℝ => t ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
        exact hf_eq t (Set.Ioo_subset_Ico_self ht)
      rw [wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq), ← wD_apply, hwD_sq]
  have hp1_w20 : InW2PhiZero (fun x : ℝ => 2 * x * (1 - x) ^ 2) := hpoly_w20 _ (by fun_prop)
  have hwd_w20 : InW2PhiZero (wD (extendIco f)) :=
    inW2PhiZero_congr_Ico (fun x hx => (hwD_f_eq x hx).symm) hp1_w20
  have hwD_p1 : ∀ x : ℝ,
      wD (fun t : ℝ => 2 * t * (1 - t) ^ 2) x = x * (1 - x) ^ 2 * (12 * x - 8) := fun x => by
    have hd1 : deriv (fun t : ℝ => 2 * t * (1 - t) ^ 2) = fun t => 6 * t ^ 2 - 8 * t + 2 := by
      ext t
      have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2)
      have h2 : HasDerivAt (fun y : ℝ => 2 * y * (1 - y) ^ 2)
          (2 * 1 * (1 - t) ^ 2 + 2 * t * ((2 : ℕ) * (1 - t) ^ (2 - 1) * (0 - 1))) t :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [h2.deriv]; push_cast; ring
    have hd2 : deriv (deriv (fun t : ℝ => 2 * t * (1 - t) ^ 2)) x = 12 * x - 8 := by
      rw [hd1]
      have h1 := (((hasDerivAt_pow 2 x).const_mul (6 : ℝ)).sub
        ((hasDerivAt_id x).const_mul (8 : ℝ))).add (hasDerivAt_const x (2 : ℝ))
      have h2 : HasDerivAt (fun y : ℝ => 6 * y ^ 2 - 8 * y + 2)
          (6 * ((2 : ℕ) * x ^ (2 - 1)) - 8 * 1 + 0) x :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      rw [h2.deriv]; push_cast; ring
    rw [wD_apply, phiWeight_apply, hd2]
  have hwD2_f_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      wD (wD (extendIco f)) x = x * (1 - x) ^ 2 * (12 * x - 8) := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [wD_apply, phiWeight_apply]
    · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx.2⟩
      have hev : wD (extendIco f) =ᶠ[𝓝 x] fun t : ℝ => 2 * t * (1 - t) ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
        exact hwD_f_eq t (Set.Ioo_subset_Ico_self ht)
      rw [wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq), ← wD_apply, hwD_p1]
  have hp2_w20 : InW2PhiZero (fun x : ℝ => x * (1 - x) ^ 2 * (12 * x - 8)) :=
    hpoly_w20 _ (by fun_prop)
  have hwd2_w2 : InW2Phi (wD (wD (extendIco f))) :=
    ((inW2PhiZero_iff _).mp
      (inW2PhiZero_congr_Ico (fun x hx => (hwD2_f_eq x hx).symm) hp2_w20)).1
  have hval : wD (wD (extendIco f)) (1 / 2) = -(1 / 4 : ℝ) := by
    rw [hwD2_f_eq (1 / 2) (by norm_num)]; norm_num
  exact ⟨f, hnorm, hf_w20, hwd_w20, hwd2_w2, hval⟩

end

end Papers.arxiv_2506_14392
