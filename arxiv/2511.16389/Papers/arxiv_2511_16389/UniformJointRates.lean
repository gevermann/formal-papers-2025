module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.UniformRates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Joint Uniform Convergence Rates (Theorems 3.11 and 3.12 / Appendix 3.10 and 3.11)

This module proves the joint uniform almost complete convergence rates over
$S_{\mathcal{E}} \times S_{\mathbb{R}}$ for the bias-reduced conditional CDF and conditional
density estimators in Birke and Greger (`arXiv:2511.16389v1`), under standard Lean axioms:

- `Papers.«arxiv-2511.16389».UniformJointBiasExpansion`: uniform radial Taylor expansion ($B_0$)
  jointly over $S_{\mathcal{E}} \times S_{\mathbb{R}}$.
- `Papers.«arxiv-2511.16389».IsSecondOrderSymmKernel.exists_lipschitzWith_of_apply_one_eq_zero`:
  global Lipschitz extension of a compactly supported second-order symmetric kernel with $K_0(1)=0$.
- `Papers.«arxiv-2511.16389».uniform_joint_bias_bound_T2`: joint uniform $O(h_0(n)^2)$
  bias-reduction bound over $S_{\mathcal{E}} \times S_{\mathbb{R}}$.
- `Papers.«arxiv-2511.16389».uniformRate_biasReducedCdfEst`: joint uniform conditional CDF rate
  (`\label{GLTVF}`, compiled Theorem 3.11 / Appendix 3.10).
- `Papers.«arxiv-2511.16389».uniformRate_biasReducedDensEst`: joint uniform conditional density
  rate (`\label{GLTD}`, compiled Theorem 3.12 / Appendix 3.11).

## Source correspondence & errata

- `biasreduct_check.2_eingereicht.tex`, Section 3.4 (lines 573--607)
  and Appendix A.4 (`\label{ProofGKR}`, lines 872--900).
- Theorem `\label{GLTD}` (line 602) states only that $K_0$ is bounded, whereas `\label{ProofGKR}`
  (lines 890--891) requires global Lipschitz continuity of $K_0$; see
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_16389

/-! ### 1. Joint Uniform Bias-Reduction Predicate and Kernel Lipschitz Helper -/

section Definitions

/-- Uniform joint functional radial Taylor expansion ($B_0$) for a family of conditional mean
functions $(x, y) \mapsto m(x, y)$ over $S_{\mathcal{E}} \times S_{\mathbb{R}}$: uniform global
boundedness of $m$, radial conditional differences $\varphi_{y, \chi}$ with uniformly bounded
first and second Taylor coefficients, and uniform $O(h)$ convergence of the first-order
kernel moment ratio to $M_{0,\chi} / M_{1,\chi}$. -/
@[expose]
def UniformJointBiasExpansion {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (K : ℝ → ℝ) (S_E : Set E) (S_Y : Set ℝ)
    (m : E → ℝ → ℝ) : Prop :=
  (∃ M_m ≥ 0, ∀ x y, |m x y| ≤ M_m) ∧
    ∃ (phi : ℝ → E → ℝ → ℝ) (phi'₀ : ℝ → E → ℝ) (τ₀ : E → ℝ → ℝ)
      (δ₀ M_φ1 M_φ2 C_τ η_τ : ℝ),
      0 < δ₀ ∧ 0 ≤ M_φ1 ∧ 0 ≤ M_φ2 ∧ 0 ≤ C_τ ∧ 0 < η_τ ∧
      ∀ y ∈ S_Y, ∀ χ ∈ S_E,
        IsCondRadialDiff P X₀ (fun x ↦ m x y) χ (phi y χ) ∧
        |phi'₀ y χ| ≤ M_φ1 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) δ₀, |phi y χ s - phi'₀ y χ * s| ≤ M_φ2 * s ^ 2) ∧
        (∀ h ∈ Set.Ioo (0 : ℝ) η_τ,
          |(∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) /
              (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) -
            kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)| ≤ C_τ * h)

/-- Definitional unfolding of `UniformJointBiasExpansion`. -/
lemma uniformJointBiasExpansion_def {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    (P : Measure Ω) (X₀ : Ω → E) (K : ℝ → ℝ) (S_E : Set E) (S_Y : Set ℝ)
    (m : E → ℝ → ℝ) :
    UniformJointBiasExpansion P X₀ K S_E S_Y m =
      ((∃ M_m ≥ 0, ∀ x y, |m x y| ≤ M_m) ∧
        ∃ (phi : ℝ → E → ℝ → ℝ) (phi'₀ : ℝ → E → ℝ) (τ₀ : E → ℝ → ℝ)
          (δ₀ M_φ1 M_φ2 C_τ η_τ : ℝ),
          0 < δ₀ ∧ 0 ≤ M_φ1 ∧ 0 ≤ M_φ2 ∧ 0 ≤ C_τ ∧ 0 < η_τ ∧
          ∀ y ∈ S_Y, ∀ χ ∈ S_E,
            IsCondRadialDiff P X₀ (fun x ↦ m x y) χ (phi y χ) ∧
            |phi'₀ y χ| ≤ M_φ1 ∧
            (∀ s ∈ Set.Icc (0 : ℝ) δ₀, |phi y χ s - phi'₀ y χ * s| ≤ M_φ2 * s ^ 2) ∧
            (∀ h ∈ Set.Ioo (0 : ℝ) η_τ,
              |(∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) /
                  (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) -
                kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)| ≤ C_τ * h)) := rfl

/-- Characterization of `UniformJointBiasExpansion`. -/
@[simp, grind =]
lemma uniformJointBiasExpansion_iff {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} {X₀ : Ω → E} {K : ℝ → ℝ} {S_E : Set E} {S_Y : Set ℝ}
    {m : E → ℝ → ℝ} :
    UniformJointBiasExpansion P X₀ K S_E S_Y m ↔
      (∃ M_m ≥ 0, ∀ x y, |m x y| ≤ M_m) ∧
        ∃ (phi : ℝ → E → ℝ → ℝ) (phi'₀ : ℝ → E → ℝ) (τ₀ : E → ℝ → ℝ)
          (δ₀ M_φ1 M_φ2 C_τ η_τ : ℝ),
          0 < δ₀ ∧ 0 ≤ M_φ1 ∧ 0 ≤ M_φ2 ∧ 0 ≤ C_τ ∧ 0 < η_τ ∧
          ∀ y ∈ S_Y, ∀ χ ∈ S_E,
            IsCondRadialDiff P X₀ (fun x ↦ m x y) χ (phi y χ) ∧
            |phi'₀ y χ| ≤ M_φ1 ∧
            (∀ s ∈ Set.Icc (0 : ℝ) δ₀, |phi y χ s - phi'₀ y χ * s| ≤ M_φ2 * s ^ 2) ∧
            (∀ h ∈ Set.Ioo (0 : ℝ) η_τ,
              |(∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) /
                  (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) -
                kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)| ≤ C_τ * h) := Iff.rfl

/-- Any `IsSecondOrderSymmKernel` satisfying $K_0(1) = 0$ is globally Lipschitz on $\mathbb{R}$. -/
theorem IsSecondOrderSymmKernel.exists_lipschitzWith_of_apply_one_eq_zero {K₀ : ℝ → ℝ}
    (hK₀ : IsSecondOrderSymmKernel K₀) (hK₀_one : K₀ 1 = 0) :
    ∃ L : ℝ≥0, LipschitzWith L K₀ := by
  obtain ⟨L, hL⟩ := hK₀.2.2.2.2
  have hK₀_neg1 : K₀ (-1) = 0 := by rw [hK₀.2.2.1 1, hK₀_one]
  let clamp : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hK₀_clamp : ∀ x, K₀ x = K₀ (clamp x) := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · dsimp [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
    · rw [hK₀.1 x hx]
      rcases not_and_or.mp hx with hlt | hgt
      · push Not at hlt
        have hmin : min 1 x = x := min_eq_right (by linarith)
        have hmax : max (-1) (min 1 x) = -1 := by rw [hmin]; exact max_eq_left hlt.le
        dsimp [clamp]; rw [hmax, hK₀_neg1]
      · push Not at hgt
        have hmin : min 1 x = 1 := min_eq_left hgt.le
        have hmax : max (-1) (min 1 x) = 1 := by rw [hmin]; exact max_eq_right (by norm_num)
        dsimp [clamp]; rw [hmax, hK₀_one]
  have hclamp_lip : LipschitzWith 1 clamp :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [hK₀_clamp x, hK₀_clamp y]
  exact (hL.dist_le_mul (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)).trans
    (mul_le_mul_of_nonneg_left (by simpa using hclamp_lip.dist_le_mul x y) L.2)

end Definitions

/-! ### 2. Private Helpers for Joint Discretization, Entropy, and Grid Concentration -/

section Helpers

private lemma integrable_kernel_norm_div {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) (χ : E) (h : ℝ) :
    Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h)) P :=
  Integrable.of_bound
    (hK.measurable.comp
      (((continuous_sub_right χ).norm.measurable.comp hX₀).div_const h)).aestronglyMeasurable
    (K 0) (.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)

private lemma kernel_integral_pos_of_smallBall {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀)
    {S_E : Set E} (hSE_ne : S_E.Nonempty)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1_ctrl : UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E} (hχ : χ ∈ S_E) {h : ℝ} (hh : 0 < h) :
    0 < ∫ ω, K (‖X₀ ω - χ‖ / h) ∂P := by
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  obtain ⟨_, hlo, _⟩ := hB1_ctrl.integral_kernel_sandwich (c_lo := K 1) (c_hi := K 0)
    hK.2.2.1 (fun t ht ↦ hK.bounds_on_Icc ht) (fun t ht ↦ hK.1 t ht) hK.measurable
    hX₀.aemeasurable hχ hh
  exact (mul_pos (mul_pos hκ₁ hK.2.2.1) (hB1_ctrl.ell_pos hSE_ne hh)).trans hlo

private lemma entropy_sqrt_lower_bound_of_B3 {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E}
    {S_E : Set E} (hSE_ne : S_E.Nonempty)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1_ctrl : UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂)
    {h₀ d_n : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n)
    (hd_bds : ∀ᶠ n in atTop, 0 < d_n n ∧ d_n n ≤ 1)
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * d_n n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n) :
    ∀ᶠ n : ℕ in atTop,
      κ₁ / (n : ℝ) ≤ Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) /
        ((n : ℝ) * d_n n * ℓ (h₀ n))) ∧
      0 < Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) /
        ((n : ℝ) * d_n n * ℓ (h₀ n))) := by
  have ⟨χ₀, hχ₀⟩ := hSE_ne
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hℓ₀_pos : ∀ n, 0 < ℓ (h₀ n) := fun n ↦ hB1_ctrl.ell_pos hSE_ne (hh₀_pos n)
  filter_upwards [hB3_bounds, hd_bds, eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)]
    with n ⟨hlo, _⟩ ⟨hd_p, hd_1⟩ hn_exp
  have hexp_le : Real.exp 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hn_exp)
  have hn_pos : (0 : ℝ) < n := (Real.exp_pos 1).trans_le hexp_le
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
  have hℓ_le : ℓ (h₀ n) ≤ κ₁⁻¹ := by
    have h1 := ((uniformSmallBallControl_iff.mp hB1_ctrl).2.2.2.2.2.1 χ₀ hχ₀
      (h₀ n) (hh₀_pos n)).1.le.trans measureReal_le_one
    rwa [mul_comm, ← le_div_iff₀ hκ₁, one_div] at h1
  set den : ℝ := (n : ℝ) * d_n n * ℓ (h₀ n)
  have hden_pos : 0 < den := mul_pos (mul_pos hn_pos hd_p) (hℓ₀_pos n)
  have hden_le : den ≤ (n : ℝ) / κ₁ := by
    calc den ≤ (n : ℝ) * 1 * κ₁⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_1 hn_pos.le) hℓ_le (hℓ₀_pos n).le
            (mul_nonneg hn_pos.le zero_le_one)
      _ = (n : ℝ) / κ₁ := by ring
  have hlb1 : κ₁ / (n : ℝ) ≤ Real.log (n : ℝ) / den := by
    calc κ₁ / (n : ℝ) = 1 / ((n : ℝ) / κ₁) := by field_simp [hκ₁.ne', hn_pos.ne']
      _ ≤ 1 / den := one_div_le_one_div_of_le hden_pos hden_le
      _ ≤ Real.log (n : ℝ) / den := div_le_div_of_nonneg_right hlog_ge1 hden_pos.le
  have hsq_le : (Real.log (n : ℝ) / den) ^ 2 ≤ kolmogorovEntropy S_E (Real.log n / n) / den := by
    rw [div_pow, sq den, ← div_div]; exact div_le_div_of_nonneg_right hlo.le hden_pos.le
  have hlb2 : Real.log (n : ℝ) / den ≤
      Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / den) := by
    rw [← Real.sqrt_sq (div_nonneg (by linarith) hden_pos.le)]
    exact Real.sqrt_le_sqrt hsq_le
  exact ⟨hlb1.trans hlb2, (div_pos hκ₁ hn_pos).trans_le (hlb1.trans hlb2)⟩

private lemma sSup_image_prod_abs_le_of_forall {α β : Type*} {A : Set α} {B : Set β}
    (hA : A.Nonempty) (hB : B.Nonempty) {f : α × β → ℝ} {c : ℝ}
    (hpt : ∀ p ∈ A ×ˢ B, |f p| ≤ c) :
    |sSup ((fun p ↦ |f p|) '' (A ×ˢ B))| ≤ c := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hbdd : BddAbove ((fun p ↦ |f p|) '' (A ×ˢ B)) :=
    ⟨c, by rintro _ ⟨p, hp, rfl⟩; exact hpt p hp⟩
  have hnn : 0 ≤ sSup ((fun p ↦ |f p|) '' (A ×ˢ B)) :=
    (abs_nonneg _).trans (le_csSup hbdd (Set.mem_image_of_mem _ (Set.mk_mem_prod ha₀ hb₀)))
  rw [abs_of_nonneg hnn]
  exact csSup_le ⟨_, Set.mem_image_of_mem _ (Set.mk_mem_prod ha₀ hb₀)⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact hpt p hp)

private lemma summable_of_nonneg_of_eventually_le' {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hle
  exact (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun k ↦ hf (k + N))
    (fun k ↦ hN (k + N) (Nat.le_add_left N k)) ((summable_nat_add_iff N).mpr hg))

private lemma le_fold_max_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ι} (hr : r ∈ s) :
    f r ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hr
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]; rcases Finset.mem_insert.mp hr with rfl | hrs
    · exact le_max_left _ _
    · exact (ih hrs).trans (le_max_right _ _)

private lemma fold_max_zero_nonneg' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma summable_exp_entropy_of_B5 {Ψ : ℕ → ℝ} {k β : ℝ} (hk : 0 < k)
    (hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (k / 2) * Real.exp ((1 - β) * Ψ n))) :
    Summable (fun n : ℕ ↦ Real.exp ((1 - β) * Ψ n)) := by
  refine summable_of_nonneg_of_eventually_le' (fun _ ↦ Real.exp_nonneg _) ?_ hsum
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_rpow hn1 (by positivity))

private lemma summable_exp_entropy_of_B5_prime {Ψ b : ℕ → ℝ} {β : ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ 1)
    (hsum : Summable (fun n : ℕ ↦ ((n : ℝ) / b n ^ (3 / 2 : ℝ)) * Real.exp ((1 - β) * Ψ n))) :
    Summable (fun n : ℕ ↦ Real.exp ((1 - β) * Ψ n)) := by
  refine summable_of_nonneg_of_eventually_le' (fun _ ↦ Real.exp_nonneg _) ?_ hsum
  filter_upwards [hb, eventually_ge_atTop (1 : ℕ)] with n ⟨hb_pos, hb_le1⟩ hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hb32 : b n ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hb_pos.le hb_le1 (by norm_num)
  have h1_le : 1 ≤ (n : ℝ) / b n ^ (3 / 2 : ℝ) :=
    (one_le_div (Real.rpow_pos_of_pos hb_pos _)).mpr (hb32.trans hn1)
  exact le_mul_of_one_le_left (Real.exp_nonneg _) h1_le

private lemma cdfKernelEst_monotone_y {E Ω : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) (h : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) :
    Monotone (fun y ↦ cdfKernelEst K h n X Y χ y ω) := by
  intro y₁ y₂ hy₁₂
  dsimp only
  rw [cdfKernelEst_apply, cdfKernelEst_apply,
    functionalKernelEst_eq_ite, functionalKernelEst_eq_ite]
  set D : ℝ := ∑ k : Fin n, K (‖X k ω - χ‖ / h)
  split_ifs with hD0
  · exact le_rfl
  · have hD_pos : 0 < D := lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ hK.nonneg _) (Ne.symm hD0)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) hD_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg _)
    exact Set.indicator_le_indicator_of_subset (Set.Iic_subset_Iic.mpr hy₁₂)
      (fun _ ↦ zero_le_one) (Y k ω)

private lemma firstDeriv_bound_of_secondDeriv_bound {E : Type*} {f f' f'' : E → ℝ → ℝ}
    {M_f M_f2 : ℝ} (hf_bdd : ∀ x u, |f x u| ≤ M_f)
    (hf1 : ∀ x u, HasDerivAt (f x) (f' x u) u) (hf2 : ∀ x u, HasDerivAt (f' x) (f'' x u) u)
    (hf2_bdd : ∀ x u, |f'' x u| ≤ M_f2) (x : E) (y₁ y₂ : ℝ) :
    |f x y₁ - f x y₂| ≤ (2 * M_f + M_f2 / 2) * |y₁ - y₂| := by
  have hf'_bdd : ∀ u : ℝ, |f' x u| ≤ 2 * M_f + M_f2 / 2 := fun u ↦ by
    have hf'_lip : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
        |f' x (u + s) - f' x u| ≤ M_f2 * s := fun s hs ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f' x) (f' := f'' x)
        (s := Set.univ) (x := u) (y := u + s)
        (fun t _ ↦ (hf2 x t).hasDerivWithinAt)
        (fun t _ ↦ by simpa [Real.norm_eq_abs] using hf2_bdd x t)
        convex_univ trivial trivial
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left,
        abs_of_nonneg (interior_subset hs).1] at hmvt
    have h2 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t * f' x u) (1 * f' x u) s :=
      fun s ↦ (hasDerivAt_id s).mul_const (f' x u)
    have h3 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * M_f2) ((2 * s ^ 1 * 1 / 2) * M_f2) s :=
      fun s ↦ (((hasDerivAt_id s).pow 2).div_const 2).mul_const M_f2
    let r : ℝ → ℝ := fun s ↦ f x (u + s) - f x u - s * f' x u - (s ^ 2 / 2) * M_f2
    have hr_deriv : ∀ s : ℝ, HasDerivAt r (f' x (u + s) - f' x u - s * M_f2) s := fun s ↦
      ((((hf1 x (u + s)).comp s ((hasDerivAt_id s).const_add u)).sub_const (f x u)).sub
        (h2 s)).sub (h3 s) |>.congr_deriv (by ring)
    have hr_anti : AntitoneOn r (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s _ ↦ (hr_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hr_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hr_deriv s).deriv]; linarith [(abs_le.mp (hf'_lip s hs)).2]
    have hpos := hr_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [r] at hpos
    norm_num at hpos
    let r' : ℝ → ℝ := fun s ↦ -f x (u + s) + f x u + s * f' x u - (s ^ 2 / 2) * M_f2
    have hr'_deriv : ∀ s : ℝ, HasDerivAt r' (-(f' x (u + s) - f' x u) - s * M_f2) s := fun s ↦
      (((((hf1 x (u + s)).comp s ((hasDerivAt_id s).const_add u)).neg).add_const (f x u)).add
        (h2 s)).sub (h3 s) |>.congr_deriv (by ring)
    have hr'_anti : AntitoneOn r' (Set.Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s _ ↦ (hr'_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hr'_deriv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hr'_deriv s).deriv]; linarith [(abs_le.mp (hf'_lip s hs)).1]
    have hneg := hr'_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [r'] at hneg
    norm_num at hneg
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;>
      linarith [(abs_le.mp (hf_bdd x (u + 1))).1, (abs_le.mp (hf_bdd x (u + 1))).2,
        (abs_le.mp (hf_bdd x u)).1, (abs_le.mp (hf_bdd x u)).2]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f x) (f' := f' x)
    (s := Set.univ) (x := y₂) (y := y₁)
    (fun u _ ↦ (hf1 x u).hasDerivWithinAt)
    (fun u _ ↦ by simpa [Real.norm_eq_abs] using hf'_bdd u)
    convex_univ trivial trivial
  simpa [Real.norm_eq_abs] using hmvt

/-- Shared stochastic denominator lower bound and finite $y$-grid concentration bundle over
$S_{\mathcal{E}} \times G_n$ for bias-reduced functional estimators. -/
private theorem exists_uniform_grid_stochastic_bound {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {G_n : ℕ → Finset ℝ} (_hG_ne : ∀ n, (G_n n).Nonempty)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    {h₀ d_n : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    (hd_bds : ∀ᶠ n in atTop, 0 < d_n n ∧ d_n n ≤ 1)
    (hent_prod : ∀ c : ℝ, 0 < c → ∃ lam : ℝ, 0 < lam ∧
      Summable (fun n : ℕ ↦ ((G_n n).card : ℝ) *
        Real.exp (kolmogorovEntropy S_E (Real.log n / n)) *
        Real.exp (-c * lam ^ 2 * kolmogorovEntropy S_E (Real.log n / n))))
    {β : ℝ} (hβ : 1 < β)
    (hB3_sum : Summable (fun n : ℕ ↦ Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * d_n n * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * d_n n * ℓ (h₀ n) / Real.log n)
    {Φ : ℕ → ℝ → ℝ → ℝ} (hΦ_meas : ∀ n, ∀ g_y ∈ G_n n, Measurable (Φ n g_y))
    {C_Φ1 M_Φ v_Φ : ℝ} (hC_Φ1 : 0 ≤ C_Φ1) (hM_Φ : 0 ≤ M_Φ) (hv_Φ : 0 < v_Φ)
    (hB2_first : ∀ᶠ n : ℕ in atTop, ∀ g_y ∈ G_n n,
      P[fun ω ↦ |Φ n g_y (Y 0 ω)| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ C_Φ1)
    (hB2_mom : ∀ᶠ n : ℕ in atTop, ∀ g_y ∈ G_n n, ∀ m : ℕ, 2 ≤ m →
      Integrable (fun ω ↦ |Φ n g_y (Y 0 ω)| ^ m) P ∧
      P[fun ω ↦ |Φ n g_y (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
        fun _ ↦ (m ! : ℝ) / 2 * (M_Φ / d_n n) ^ (m - 2) * (v_Φ / d_n n))
    {M_ub : ℕ → ℝ} (hM_ub_nn : ∀ n, 0 ≤ M_ub n)
    (hΦ_ub : ∀ n, ∀ g_y ∈ G_n n, ∀ y', |Φ n g_y y'| ≤ M_ub n)
    (hμe_le : ∀ i n, ∀ g_y ∈ G_n n, ∀ χ ∈ S_E,
      |(∫ ω', Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P) /
        (∫ ω', K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P)| ≤ C_Φ1) :
    ∃ (W_single : Fin B → ℕ → Ω → ℝ) (C_st : ℝ) (Bad_D : ℕ → Set Ω),
      0 < C_st ∧
      Summable (fun n : ℕ ↦ P.real {ω | C_st * Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) /
        ((n : ℝ) * d_n n * ℓ (h₀ n))) < |∑ i : Fin B, |g i| * W_single i n ω|}) ∧
      Summable (fun n ↦ P.real (Bad_D n)) ∧
      ∀ᶠ n : ℕ in atTop, ∀ ω, ω ∉ Bad_D n →
        (∀ i : Fin B, 0 ≤ W_single i n ω) ∧
        (∀ i : Fin B, ∀ χ ∈ S_E,
          0 < ((n : ℝ) * ∫ ω', K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P)⁻¹ *
            ∑ k ∈ Finset.range n, K (‖X k ω - χ‖ / (C i * h₀ n))) ∧
        (∀ i : Fin B, ∀ g_y ∈ G_n n, ∀ χ ∈ S_E,
          |functionalKernelEst K (C i * h₀ n) (Φ n g_y) n X Y χ ω -
            (∫ ω', Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P) /
              (∫ ω', K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P)| ≤ W_single i n ω) := by
  classical
  obtain ⟨hB1_ctrl, _, hB1_scale⟩ := uniformSmallBallRegularity_iff.mp hB1
  let Ψ : ℕ → ℝ := fun n ↦ kolmogorovEntropy S_E (Real.log n / n)
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (Ψ n / ((n : ℝ) * d_n n * ℓ (h₀ n)))
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ Real.sqrt_nonneg _
  have h_ratio := tendsto_entropy_div_atTop hSE_ne hB1 hh₀_pos hd_bds hB3_bounds
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp h_ratio
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hK1_pos : 0 < K 1 := hK.2.2.1
  let h_i : Fin B → ℕ → ℝ := fun i n ↦ C i * h₀ n
  have hh_i_pos : ∀ i n, 0 < h_i i n := fun i n ↦ mul_pos (hC_pos i) (hh₀_pos n)
  have hh_i_tendsto : ∀ i, Tendsto (h_i i) atTop (𝓝 0) := fun i ↦ by
    simpa [h_i, mul_zero] using hh₀_tendsto.const_mul (C i)
  have h_ell_i : ∀ i : Fin B, ∃ c_lo > 0, ∃ c_hi > 0,
      ∀ᶠ n in atTop, c_lo * ℓ (h₀ n) ≤ ℓ (h_i i n) ∧ ℓ (h_i i n) ≤ c_hi * ℓ (h₀ n) := fun i ↦ by
    obtain ⟨c_lo, hc_lo, c_hi, hc_hi, η_c, hη_c, hsc⟩ := hB1_scale (C i) (hC_pos i)
    refine ⟨c_lo, hc_lo, c_hi, hc_hi, ?_⟩
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hh₀_tendsto η_c hη_c)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh₀_pos n)] at hn
    exact hsc (h₀ n) ⟨hh₀_pos n, hn⟩
  let μK : Fin B → ℕ → E → ℝ := fun i n χ ↦ ∫ ω', K (‖X 0 ω' - χ‖ / h_i i n) ∂P
  let f_hat : Fin B → ℕ → E → Ω → ℝ := fun i n χ ω ↦
    ((n : ℝ) * μK i n χ)⁻¹ * ∑ k ∈ Finset.range n, K (‖X k ω - χ‖ / h_i i n)
  let e_hat : Fin B → ℕ → ℝ → E → Ω → ℝ := fun i n g_y χ ω ↦
    ((n : ℝ) * μK i n χ)⁻¹ *
      ∑ k ∈ Finset.range n, Φ n g_y (Y k ω) * K (‖X k ω - χ‖ / h_i i n)
  let μe : Fin B → ℕ → ℝ → E → ℝ := fun i n g_y χ ↦
    (∫ ω', Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ
  have hμK_pos : ∀ i n, ∀ χ ∈ S_E, 0 < μK i n χ := fun i n χ hχ ↦
    kernel_integral_pos_of_smallBall (hX_meas 0) hSE_ne hB1_ctrl hK hχ (hh_i_pos i n)
  have hμK_lb : ∀ i n, ∀ χ ∈ S_E, κ₁ * K 1 * ℓ (h_i i n) ≤ μK i n χ := fun i n χ hχ ↦ by
    obtain ⟨_, hlo, _⟩ := hB1_ctrl.integral_kernel_sandwich (c_lo := K 1) (c_hi := K 0)
      hK1_pos (fun t ht ↦ hK.bounds_on_Icc ht) (fun t ht ↦ hK.1 t ht) hK.measurable
      (hX_meas 0).aemeasurable hχ (hh_i_pos i n)
    linarith
  let R_D : Fin B → ℕ → Ω → ℝ := fun i n ω ↦
    sSup ((fun χ ↦ |f_hat i n χ ω - 1|) '' S_E)
  let R_N : Fin B → ℕ → Ω → ℝ := fun i n ω ↦
    (G_n n).fold max 0 (fun g_y ↦ sSup ((fun χ ↦ |e_hat i n g_y χ ω - μe i n g_y χ|) '' S_E))
  have hRD_bigO : ∀ i : Fin B, IsBigOAlmostCompletely P (R_D i) u := fun i ↦ by
    obtain ⟨c_lo, hc_lo, _, _, hell⟩ := h_ell_i i
    have h1 := isBigOAlmostCompletely_sSup_empirical_sub hX_meas hY_meas h_indep h_id
      hSE_ne hSE_tb hK hB1 hh₀_pos (hh_i_pos i) (hh_i_tendsto i) hc_lo hell
      hd_bds hβ hB3_sum hB3_bounds
      (Φ := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
      zero_le_one zero_le_one zero_lt_two
      (Eventually.of_forall fun _ ↦ by
        rw [condExp_const (hX_meas 0).comap_le]; exact Eventually.of_forall fun _ ↦ by simp)
      (by
        filter_upwards [hd_bds] with n ⟨hd_p, hd_1⟩ m hm2
        refine ⟨integrable_const _, ?_⟩
        rw [condExp_const (hX_meas 0).comap_le]
        refine Eventually.of_forall fun _ ↦ ?_
        have h2 : (2 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le hm2
        have h1_le_d : 1 ≤ (1 / d_n n) ^ (m - 2) :=
          one_le_pow₀ ((one_le_div hd_p).mpr hd_1)
        have hd2_ge1 : 1 ≤ 2 / d_n n :=
          (one_le_div hd_p).mpr (hd_1.trans (by norm_num))
        simp only [abs_one, one_pow]
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith only [h2]) h1_le_d) hd2_ge1)
    have hcongr : ∀ n ω, R_D i n ω = sSup ((fun χ ↦ |((n : ℝ) * μK i n χ)⁻¹ *
          (∑ k ∈ Finset.range n, (1 : ℝ) * K (‖X k ω - χ‖ / h_i i n)) -
        (∫ ω', (1 : ℝ) * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ|) '' S_E) := fun n ω ↦ by
      dsimp only [R_D, f_hat]; congr 1; ext _; simp only [Set.mem_image]
      refine exists_congr fun χ ↦ and_congr_right fun hχ ↦ ?_
      simp only [one_mul]; rw [show (∫ ω', K (‖X 0 ω' - χ‖ / h_i i n) ∂P) = μK i n χ from rfl,
        div_self (hμK_pos i n χ hχ).ne']
    simpa only [funext₂ hcongr] using h1
  have hRN_bigO : ∀ i : Fin B, IsBigOAlmostCompletely P (R_N i) u := fun i ↦ by
    obtain ⟨c_lo, hc_lo, _, _, hell⟩ := h_ell_i i
    have h1 := isBigOAlmostCompletely_sSup_prod_empirical_sub hX_meas hY_meas h_indep h_id
      hSE_ne hSE_tb hK hB1 hh₀_pos (hh_i_pos i) (hh_i_tendsto i) hc_lo hell
      hd_bds hent_prod hB3_bounds hΦ_meas hC_Φ1 hM_Φ hv_Φ hB2_first hB2_mom
    simpa only [e_hat, μe, μK, R_N] using h1
  have hRD_bdd : ∀ i n ω, BddAbove ((fun χ ↦ |f_hat i n χ ω - 1|) '' S_E) := fun i n ω ↦ by
    let cK : ℝ := κ₁ * K 1 * ℓ (h_i i n)
    have hcK : 0 < cK := mul_pos (mul_pos hκ₁ hK1_pos) (hB1_ctrl.ell_pos hSE_ne (hh_i_pos i n))
    refine ⟨((n : ℝ) * cK)⁻¹ * ((n : ℝ) * K 0) + 1, ?_⟩
    rintro _ ⟨χ, hχ, rfl⟩
    have hf_nn : 0 ≤ f_hat i n χ ω :=
      mul_nonneg (inv_nonneg.mpr (by positivity [hμK_pos i n χ hχ]))
        (Finset.sum_nonneg fun k _ ↦ hK.nonneg _)
    have hf_le : f_hat i n χ ω ≤ ((n : ℝ) * cK)⁻¹ * ((n : ℝ) * K 0) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [f_hat]
      · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
        dsimp [f_hat]
        exact mul_le_mul (inv_anti₀ (mul_pos hnp hcK)
          (mul_le_mul_of_nonneg_left (hμK_lb i n χ hχ) hnp.le))
          ((Finset.sum_le_sum fun k _ ↦ hK.le_zero _).trans_eq (by simp))
          (Finset.sum_nonneg fun k _ ↦ hK.nonneg _) (inv_nonneg.mpr (mul_pos hnp hcK).le)
    calc |f_hat i n χ ω - 1| ≤ |f_hat i n χ ω| + 1 := by simpa using abs_sub (f_hat i n χ ω) 1
      _ = f_hat i n χ ω + 1 := by rw [abs_of_nonneg hf_nn]
      _ ≤ ((n : ℝ) * cK)⁻¹ * ((n : ℝ) * K 0) + 1 := add_le_add hf_le le_rfl
  have hRN_bdd : ∀ i n, ∀ g_y ∈ G_n n, ∀ ω,
      BddAbove ((fun χ ↦ |e_hat i n g_y χ ω - μe i n g_y χ|) '' S_E) :=
    fun i n g_y hg_y ω ↦ by
      let cK : ℝ := κ₁ * K 1 * ℓ (h_i i n)
      have hcK : 0 < cK := mul_pos (mul_pos hκ₁ hK1_pos) (hB1_ctrl.ell_pos hSE_ne (hh_i_pos i n))
      refine ⟨((n : ℝ) * cK)⁻¹ * ((n : ℝ) * (M_ub n * K 0)) + C_Φ1, ?_⟩
      rintro _ ⟨χ, hχ, rfl⟩
      have he_le : |e_hat i n g_y χ ω| ≤ ((n : ℝ) * cK)⁻¹ * ((n : ℝ) * (M_ub n * K 0)) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp [e_hat]
        · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
          have hsum_ub : ∑ k ∈ Finset.range n, |Φ n g_y (Y k ω) * K (‖X k ω - χ‖ / h_i i n)| ≤
              (n : ℝ) * (M_ub n * K 0) := by
            calc ∑ k ∈ Finset.range n, |Φ n g_y (Y k ω) * K (‖X k ω - χ‖ / h_i i n)|
                ≤ ∑ _ ∈ Finset.range n, (M_ub n * K 0) := Finset.sum_le_sum fun k _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
                  exact mul_le_mul (hΦ_ub n g_y hg_y (Y k ω)) (hK.le_zero _)
                    (hK.nonneg _) (hM_ub_nn n)
              _ = (n : ℝ) * (M_ub n * K 0) := by simp
          dsimp [e_hat]
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_pos hnp (hμK_pos i n χ hχ)).le)]
          exact mul_le_mul (inv_anti₀ (mul_pos hnp hcK)
            (mul_le_mul_of_nonneg_left (hμK_lb i n χ hχ) hnp.le))
            ((Finset.abs_sum_le_sum_abs _ _).trans hsum_ub)
            (abs_nonneg _) (inv_nonneg.mpr (mul_pos hnp hcK).le)
      calc |e_hat i n g_y χ ω - μe i n g_y χ| ≤ |e_hat i n g_y χ ω| + |μe i n g_y χ| := abs_sub _ _
        _ ≤ ((n : ℝ) * cK)⁻¹ * ((n : ℝ) * (M_ub n * K 0)) + C_Φ1 :=
            add_le_add he_le (hμe_le i n g_y hg_y χ hχ)
  let W_single : Fin B → ℕ → Ω → ℝ := fun i n ω ↦ 2 * R_N i n ω + 2 * C_Φ1 * R_D i n ω
  have hW_stoch_u : IsBigOAlmostCompletely P (fun n ω ↦ ∑ i : Fin B, |g i| * W_single i n ω) u :=
    IsBigOAlmostCompletely.finset_sum_mul Finset.univ (fun i ↦ |g i|)
      (Eventually.of_forall hu_nn) fun i _ ↦
        ((hRN_bigO i).const_mul (Eventually.of_forall hu_nn) 2).add
          ((hRD_bigO i).const_mul (Eventually.of_forall hu_nn) (2 * C_Φ1))
  rw [isBigOAlmostCompletely_iff] at hW_stoch_u
  obtain ⟨C_st, hC_st, hsum_st⟩ := hW_stoch_u
  let C_Di : Fin B → ℝ := fun i ↦ (isBigOAlmostCompletely_iff.mp (hRD_bigO i)).choose
  have hC_Di : ∀ i, 0 < C_Di i :=
    fun i ↦ (isBigOAlmostCompletely_iff.mp (hRD_bigO i)).choose_spec.1
  have hsum_Di : ∀ i, Summable (fun n ↦ P.real {ω | C_Di i * u n < |R_D i n ω|}) :=
    fun i ↦ (isBigOAlmostCompletely_iff.mp (hRD_bigO i)).choose_spec.2
  let Bad_D : ℕ → Set Ω := fun n ↦ {ω | ∃ i : Fin B, C_Di i * u n < |R_D i n ω|}
  have hBad_all : Summable (fun n ↦ P.real (Bad_D n)) := by
    have hsum_fin : Summable (fun n ↦ ∑ i : Fin B, P.real {ω | C_Di i * u n < |R_D i n ω|}) :=
      summable_sum fun i _ ↦ hsum_Di i
    refine summable_of_nonneg_of_eventually_le' (fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) hsum_fin
    have heq : Bad_D n = ⋃ i ∈ (Finset.univ : Finset (Fin B)),
        {ω | C_Di i * u n < |R_D i n ω|} := by ext ω; simp [Bad_D]
    rw [heq]
    exact measureReal_biUnion_finset_le Finset.univ _
  have hCD_small : ∀ᶠ n in atTop, ∀ i : Fin B, C_Di i * u n < 1 / 2 := by
    rw [Filter.eventually_all]
    intro i
    have ht : Tendsto (fun n ↦ C_Di i * u n) atTop (𝓝 0) := by
      simpa [mul_zero] using hu_tendsto.const_mul (C_Di i)
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨W_single, C_st, Bad_D, hC_st, hsum_st, hBad_all, ?_⟩
  filter_upwards [hCD_small, eventually_ge_atTop (1 : ℕ)] with n hCDn hn1 ω hnot_bad
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hRD_le : ∀ i : Fin B, |R_D i n ω| ≤ C_Di i * u n := by
    simpa [Bad_D] using hnot_bad
  have hW_nn : ∀ i : Fin B, 0 ≤ W_single i n ω := fun i ↦
    add_nonneg (mul_nonneg zero_le_two (fold_max_zero_nonneg' _ _))
      (mul_nonneg (by positivity) (by
        obtain ⟨χ₀, hχ₀⟩ := hSE_ne
        exact (abs_nonneg _).trans (le_csSup (hRD_bdd i n ω) (Set.mem_image_of_mem _ hχ₀))))
  have hf_half : ∀ i : Fin B, ∀ χ ∈ S_E, 1 / 2 ≤ f_hat i n χ ω := fun i χ hχ ↦ by
    have h1 : |f_hat i n χ ω - 1| ≤ R_D i n ω :=
      le_csSup (hRD_bdd i n ω) (Set.mem_image_of_mem _ hχ)
    have hRD_nn : 0 ≤ R_D i n ω := (abs_nonneg _).trans h1
    have h2 : R_D i n ω < 1 / 2 := by
      have h3 := hRD_le i
      rw [abs_of_nonneg hRD_nn] at h3
      exact h3.trans_lt (hCDn i)
    linarith [(abs_le.mp h1).1]
  refine ⟨hW_nn, fun i χ hχ ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hf_half i χ hχ), ?_⟩
  intro i g_y hg_y χ hχ
  have hfi_pos : 0 < f_hat i n χ ω := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hf_half i χ hχ)
  have hfi_ne : f_hat i n χ ω ≠ 0 := hfi_pos.ne'
  have hμp : 0 < μK i n χ := hμK_pos i n χ hχ
  have hden_ne : ∑ k : Fin n, K (‖X k ω - χ‖ / h_i i n) ≠ 0 := by
    intro h0; apply hfi_ne; dsimp [f_hat]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ K (‖X k ω - χ‖ / h_i i n)) n] at h0; rw [h0, mul_zero]
  have hnw : functionalKernelEst K (h_i i n) (Φ n g_y) n X Y χ ω =
      e_hat i n g_y χ ω / f_hat i n χ ω := by
    rw [functionalKernelEst_eq_div_of_ne_zero _ Y hden_ne]
    dsimp [e_hat, f_hat]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Φ n g_y (Y k ω) * K (‖X k ω - χ‖ / h_i i n)) n,
      Fin.sum_univ_eq_sum_range (fun k ↦ K (‖X k ω - χ‖ / h_i i n)) n]
    have hscale_ne : ((n : ℝ) * μK i n χ)⁻¹ ≠ 0 := inv_ne_zero (mul_pos hn_pos hμp).ne'
    field_simp [hscale_ne, hden_ne]
  have hfrac : e_hat i n g_y χ ω / f_hat i n χ ω - μe i n g_y χ =
      (e_hat i n g_y χ ω - μe i n g_y χ) / f_hat i n χ ω +
      (μe i n g_y χ * (1 - f_hat i n χ ω)) / f_hat i n χ ω := by
    field_simp [hfi_ne]; ring
  have h1_le : |e_hat i n g_y χ ω - μe i n g_y χ| ≤ R_N i n ω :=
    (le_csSup (hRN_bdd i n g_y hg_y ω) (Set.mem_image_of_mem _ hχ)).trans
      (le_fold_max_zero (G_n n)
        (fun g' ↦ sSup ((fun χ' ↦ |e_hat i n g' χ' ω - μe i n g' χ'|) '' S_E)) hg_y)
  have h2_le : |f_hat i n χ ω - 1| ≤ R_D i n ω :=
    le_csSup (hRD_bdd i n ω) (Set.mem_image_of_mem _ hχ)
  have hq1 : |(e_hat i n g_y χ ω - μe i n g_y χ) / f_hat i n χ ω| ≤ 2 * R_N i n ω := by
    rw [abs_div, abs_of_pos hfi_pos]
    exact (div_le_div₀ ((abs_nonneg _).trans h1_le) h1_le (by norm_num)
      (hf_half i χ hχ)).trans_eq (by ring)
  have hq2 : |(μe i n g_y χ * (1 - f_hat i n χ ω)) / f_hat i n χ ω| ≤ 2 * C_Φ1 * R_D i n ω := by
    rw [abs_div, abs_of_pos hfi_pos, abs_mul, abs_sub_comm]
    have hnum : |μe i n g_y χ| * |f_hat i n χ ω - 1| ≤ C_Φ1 * R_D i n ω :=
      mul_le_mul (hμe_le i n g_y hg_y χ hχ) h2_le (abs_nonneg _) hC_Φ1
    exact (div_le_div₀ (mul_nonneg hC_Φ1 ((abs_nonneg _).trans h2_le)) hnum (by norm_num)
      (hf_half i χ hχ)).trans_eq (by ring)
  rw [hnw, hfrac]; exact (abs_add_le _ _).trans (add_le_add hq1 hq2)

end Helpers

/-! ### 3. Joint Uniform Bias Cancellation and Joint Uniform Rates (Theorems 3.10 and 3.11) -/

section JointUniformRates

/-- Joint uniform bias-reduction cancellation bound (`T_2(χ, y) = O(h_0(n)^2)`) over
$S_{\mathcal{E}} \times S_{\mathbb{R}}$ under `UniformJointBiasExpansion` and OLS intercept and
orthogonality constraints `∑ i, g i = 1`, `∑ i, g i * C i = 0`. -/
theorem uniform_joint_bias_bound_T2 {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) {S_Y : Set ℝ}
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallControl P X₀ S_E ℓ ν₀ κ₁ κ₂)
    {m : E → ℝ → ℝ} (hB0 : UniformJointBiasExpansion P X₀ K S_E S_Y m)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0)) :
    ∃ C_T2 ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ y ∈ S_Y, ∀ χ ∈ S_E,
      (∀ i : Fin B, 0 < ∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) ∧
      |∑ i : Fin B, g i *
        ((∫ ω, m (X₀ ω) y * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) - m χ y| ≤ C_T2 * h₀ n ^ 2 := by
  obtain ⟨_, phi, phi'₀, τ₀, δ₀, M_φ1, M_φ2, C_τ, η_τ,
    hδ₀, hM1, hM2, hCτ, hητ, hB0_pt⟩ := uniformJointBiasExpansion_iff.mp hB0
  let C_max : ℝ := Finset.univ.fold max 1 C
  have hC_max_pos : 0 < C_max := zero_lt_one.trans_le (by
    dsimp [C_max]; classical
    induction (Finset.univ : Finset (Fin B)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih)
  have hC_le_max : ∀ i : Fin B, C i ≤ C_max := fun i ↦ by
    refine (le_fold_max_zero Finset.univ C (Finset.mem_univ i)).trans ?_
    dsimp [C_max]; classical
    induction (Finset.univ : Finset (Fin B)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha]; exact max_le_max le_rfl ih
  let η : ℝ := min δ₀ η_τ / C_max
  have hη : 0 < η := div_pos (lt_min hδ₀ hητ) hC_max_pos
  let C_T2 : ℝ := ∑ i : Fin B, |g i| * (M_φ1 * C i ^ 2 * C_τ + M_φ2 * C i ^ 2)
  refine ⟨C_T2, Finset.sum_nonneg fun i _ ↦ by positivity [hC_pos i], ?_⟩
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hh₀_tendsto η hη)] with
    n hn y hy χ hχ
  have hh₀_lt : h₀ n < η := by simpa [Real.dist_eq, abs_of_pos (hh₀_pos n)] using hn
  obtain ⟨hrad, hφ1, hφ2, hτ⟩ := hB0_pt y hy χ hχ
  have hμK_pos : ∀ i : Fin B, 0 < ∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P := fun i ↦
    kernel_integral_pos_of_smallBall hX₀ hSE_ne hB1 hK hχ (mul_pos (hC_pos i) (hh₀_pos n))
  refine ⟨hμK_pos, ?_⟩
  have hi_decomp : ∀ i : Fin B,
      (∫ ω, m (X₀ ω) y * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) - m χ y =
      phi'₀ y χ * C i * h₀ n * (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)) +
      (phi'₀ y χ * (C i * h₀ n) *
        ((∫ ω, (‖X₀ ω - χ‖ / (C i * h₀ n)) * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
          (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) -
          kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)) +
      (∫ ω, (phi y χ ‖X₀ ω - χ‖ - phi'₀ y χ * ‖X₀ ω - χ‖) *
        K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) := fun i ↦ by
    set hi : ℝ := C i * h₀ n
    have hhi_pos : 0 < hi := mul_pos (hC_pos i) (hh₀_pos n)
    have hhi_δ₀ : hi ≤ δ₀ := ((mul_le_mul_of_nonneg_right (hC_le_max i) (hh₀_pos n).le).trans
      (mul_le_mul_of_nonneg_left hh₀_lt.le hC_max_pos.le)).trans
      ((mul_div_cancel₀ _ hC_max_pos.ne').le.trans (min_le_left _ _))
    have hK_int := integrable_kernel_norm_div hX₀ hK χ hi (P := P)
    have hrad_i := (isCondRadialDiff_iff.mp hrad).2.2 K hK.measurable
      ⟨K 0, fun _ ↦ by rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
      (fun t ht ↦ hK.1 t fun hm ↦ ht.not_ge hm.2) hi hhi_pos
    have h1 : ∫ ω, m (X₀ ω) y * K (‖X₀ ω - χ‖ / hi) ∂P = m χ y * ∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P +
        ∫ ω, phi y χ ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / hi) ∂P := by
      have heq : (fun ω ↦ m (X₀ ω) y * K (‖X₀ ω - χ‖ / hi)) =
          fun ω ↦ m χ y * K (‖X₀ ω - χ‖ / hi) + (m (X₀ ω) y - m χ y) * K (‖X₀ ω - χ‖ / hi) := by
        ext ω; ring
      rw [heq, integral_add (hK_int.const_mul _) hrad_i.1, integral_const_mul, hrad_i.2]
    have hphi_split : ∫ ω, phi y χ ‖X₀ ω - χ‖ * K (‖X₀ ω - χ‖ / hi) ∂P =
        (phi'₀ y χ * hi) * ∫ ω, (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi) ∂P +
        ∫ ω, (phi y χ ‖X₀ ω - χ‖ - phi'₀ y χ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / hi) ∂P := by
      have hN_meas : Measurable (fun ω ↦ ‖X₀ ω - χ‖) :=
        (continuous_sub_right χ).norm.measurable.comp hX₀
      have hint1 : Integrable (fun ω ↦ (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi)) P :=
        hK_int.mono' ((hN_meas.div_const hi).mul
          (hK.measurable.comp (hN_meas.div_const hi))).aestronglyMeasurable (.of_forall fun ω ↦ by
            by_cases hmem : ‖X₀ ω - χ‖ / hi ∈ Set.Icc (0 : ℝ) 1
            · rw [Real.norm_of_nonneg (mul_nonneg hmem.1 (hK.nonneg _))]
              exact mul_le_of_le_one_left (hK.nonneg _) hmem.2
            · simp [hK.1 _ hmem])
      have hint2 : Integrable (fun ω ↦ (phi y χ ‖X₀ ω - χ‖ - phi'₀ y χ * ‖X₀ ω - χ‖) *
          K (‖X₀ ω - χ‖ / hi)) P :=
        (hK_int.const_mul (M_φ2 * hi ^ 2)).mono'
          (((hrad.2.1.comp hN_meas).sub (measurable_const.mul hN_meas)).mul
            (hK.measurable.comp (hN_meas.div_const hi))).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
            by_cases hmem : ‖X₀ ω - χ‖ / hi ∈ Set.Icc (0 : ℝ) 1
            · have hle : ‖X₀ ω - χ‖ ≤ hi := (div_le_one hhi_pos).mp hmem.2
              exact mul_le_mul_of_nonneg_right ((hφ2 _ ⟨norm_nonneg _, hle.trans hhi_δ₀⟩).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) hM2))
                (hK.nonneg _)
            · simp [hK.1 _ hmem])
      rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint2]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; field_simp [hhi_pos.ne']; ring
    rw [h1, hphi_split, add_div, add_div, mul_div_cancel_right₀ _ (hμK_pos i).ne', mul_div_assoc]
    dsimp only [hi]; ring
  have hsum_eq : ∑ i : Fin B, g i *
      ((∫ ω, m (X₀ ω) y * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
        (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) - m χ y =
      ∑ i : Fin B, g i * (phi'₀ y χ * (C i * h₀ n) *
          ((∫ ω, (‖X₀ ω - χ‖ / (C i * h₀ n)) * K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) /
            (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) -
            kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ)) +
        (∫ ω, (phi y χ ‖X₀ ω - χ‖ - phi'₀ y χ * ‖X₀ ω - χ‖) *
          K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / (C i * h₀ n)) ∂P)) := by
    have h0 : m χ y = ∑ i : Fin B, g i * m χ y := by rw [← Finset.sum_mul, hg_one, one_mul]
    rw [h0, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub, hi_decomp, mul_add]
    rw [Finset.sum_add_distrib]
    have hcancel : ∑ i : Fin B, g i *
        (phi'₀ y χ * C i * h₀ n * (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))) = 0 := by
      have heq : ∀ i : Fin B, g i *
          (phi'₀ y χ * C i * h₀ n * (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))) =
          (g i * C i) * (phi'₀ y χ * h₀ n *
            (kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))) := fun _ ↦ by ring
      simp_rw [heq, ← Finset.sum_mul, hg_orth, zero_mul]
    rw [hcancel, zero_add]
  rw [hsum_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  set hi : ℝ := C i * h₀ n
  have hhi_pos : 0 < hi := mul_pos (hC_pos i) (hh₀_pos n)
  have hhi_lt : hi < min δ₀ η_τ :=
    (mul_le_mul_of_nonneg_right (hC_le_max i) (hh₀_pos n).le).trans_lt
      ((mul_lt_mul_of_pos_left hh₀_lt hC_max_pos).trans_eq
        (by dsimp [η]; field_simp [hC_max_pos.ne']))
  have hterm1 : |phi'₀ y χ * hi *
      ((∫ ω, (‖X₀ ω - χ‖ / hi) * K (‖X₀ ω - χ‖ / hi) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P) -
        kernelMomentZero K (τ₀ χ) / kernelMomentOne K (τ₀ χ))| ≤
      M_φ1 * C i ^ 2 * C_τ * h₀ n ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hhi_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hφ1 hhi_pos.le)
      (hτ hi ⟨hhi_pos, hhi_lt.trans_le (min_le_right _ _)⟩)
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp [hi]; ring)
  have hterm2 : |(∫ ω, (phi y χ ‖X₀ ω - χ‖ - phi'₀ y χ * ‖X₀ ω - χ‖) *
        K (‖X₀ ω - χ‖ / hi) ∂P) / (∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P)| ≤
      M_φ2 * C i ^ 2 * h₀ n ^ 2 := by
    rw [abs_div, abs_of_pos (hμK_pos i), div_le_iff₀ (hμK_pos i), ← Real.norm_eq_abs]
    calc ‖∫ ω, (phi y χ ‖X₀ ω - χ‖ - phi'₀ y χ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / hi) ∂P‖
        ≤ ∫ ω, ‖(phi y χ ‖X₀ ω - χ‖ - phi'₀ y χ * ‖X₀ ω - χ‖) * K (‖X₀ ω - χ‖ / hi)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (M_φ2 * hi ^ 2) * K (‖X₀ ω - χ‖ / hi) ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_kernel_norm_div hX₀ hK χ hi (P := P)).const_mul _) (.of_forall fun ω ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
          by_cases hmem : ‖X₀ ω - χ‖ / hi ∈ Set.Icc (0 : ℝ) 1
          · have hdist_le : ‖X₀ ω - χ‖ ≤ hi := (div_le_one hhi_pos).mp hmem.2
            have hs_mem : ‖X₀ ω - χ‖ ∈ Set.Icc (0 : ℝ) δ₀ :=
              ⟨norm_nonneg _, hdist_le.trans (hhi_lt.trans_le (min_le_left _ _)).le⟩
            refine mul_le_mul_of_nonneg_right ((hφ2 _ hs_mem).trans ?_) (hK.nonneg _)
            exact mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith [norm_nonneg (X₀ ω - χ)]) hdist_le) hM2
          · simp [hK.1 _ hmem]
      _ = (M_φ2 * C i ^ 2 * h₀ n ^ 2) * ∫ ω, K (‖X₀ ω - χ‖ / hi) ∂P := by
          rw [integral_const_mul]; dsimp [hi]; ring
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    (abs_nonneg _)).trans_eq (by ring)

/-- **Theorem 3.10 (`\label{GLTVF}`)**: Joint uniform almost complete convergence rate over
$S_{\mathcal{E}} \times S_{\mathbb{R}}$ for the bias-reduced functional conditional distribution
estimator $\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y)$ under assumptions $B_0$--$B_5$:
$$\sup_{\chi \in S_{\mathcal{E}}} \sup_{y \in S_{\mathbb{R}}}
  |\widehat{F}_{Y, B}^{\mathcal{X}}(\chi, y) - F_Y^{\mathcal{X}}(\chi, y)| =
  O(h_0(n)^2) + O_{\mathrm{a.co.}}\!\left(\sqrt{\frac{\Psi_{S_{\mathcal{E}}}(\log n / n)}{
    n \ell(h_0(n))}}\right).$$ -/
theorem uniformRate_biasReducedCdfEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {S_R : Set ℝ} (hSR_ne : S_R.Nonempty) (hSR_bdd : ∃ M ≥ 0, S_R ⊆ Set.Icc (-M) M)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    {F : E → ℝ → ℝ}
    (hcm : ∀ y, IsCondMeanVersion P (X 0) ((Set.Iic y).indicator 1 ∘ Y 0) (fun x ↦ F x y))
    (hB0 : UniformJointBiasExpansion P (X 0) K S_E univ F)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {k L_F : ℝ} (hk : 0 < k) (hLF : 0 ≤ L_F)
    (hB4 : ∀ x, ∀ y₁ y₂, |F x y₁ - F x y₂| ≤ L_F * |y₁ - y₂| ^ k)
    {β : ℝ} (hβ : 1 < β)
    (hB5_sum : Summable (fun n : ℕ ↦
      (n : ℝ) ^ (k / 2) * Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * ℓ (h₀ n)) <
        kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) <
        (n : ℝ) * ℓ (h₀ n) / Real.log n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun p : E × ℝ ↦
        |biasReducedCdfEst K C g (h₀ n) n X Y p.1 p.2 ω - F p.1 p.2|) '' (S_E ×ˢ S_R)))
      (fun n ↦ h₀ n ^ 2 +
        Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / ((n : ℝ) * ℓ (h₀ n)))) := by
  classical
  obtain ⟨M, hM, hSR_sub⟩ := hSR_bdd
  obtain ⟨hB1_ctrl, _, _⟩ := uniformSmallBallRegularity_iff.mp hB1
  obtain ⟨C_T2, _, hT2_ev⟩ := uniform_joint_bias_bound_T2 (hX_meas 0) hK hSE_ne
    hB1_ctrl hB0 hC_pos hg_one hg_orth hh₀_pos hh₀_tendsto
  let Ψ : ℕ → ℝ := fun n ↦ kolmogorovEntropy S_E (Real.log n / n)
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (Ψ n / ((n : ℝ) * ℓ (h₀ n)))
  let w : ℕ → ℝ := fun n ↦ h₀ n ^ 2 + u n
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ Real.sqrt_nonneg _
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hu_lb : ∀ᶠ n : ℕ in atTop, κ₁ / (n : ℝ) ≤ u n ∧ 0 < u n := by
    simpa only [u, Ψ, mul_one] using entropy_sqrt_lower_bound_of_B3 hSE_ne hB1_ctrl hh₀_pos
      (d_n := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
      (by simpa only [mul_one] using hB3_bounds)
  let δ : ℕ → ℝ := fun n ↦ if 0 < u n then (u n) ^ (1 / k) else 1
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    dsimp [δ]; split_ifs with hu; · exact Real.rpow_pos_of_pos hu _
    · exact zero_lt_one
  have hgrid_ex : ∀ n : ℕ, ∃ G : Finset ℝ, G.Nonempty ∧ (↑G : Set ℝ) ⊆ Set.Icc (-M) M ∧
      (G.card : ℝ) ≤ 2 * M / δ n + 3 ∧
      ∀ y ∈ S_R, ∃ g_lo ∈ G, ∃ g_hi ∈ G, g_lo ≤ y ∧ y ≤ g_hi ∧ g_hi - g_lo ≤ δ n :=
    fun n ↦ exists_finset_bracket_Icc_card_le hSR_sub hM (hδ_pos n)
  let G_n : ℕ → Finset ℝ := fun n ↦ (hgrid_ex n).choose
  have hG_ne : ∀ n, (G_n n).Nonempty := fun n ↦ (hgrid_ex n).choose_spec.1
  have hG_card : ∀ n, ((G_n n).card : ℝ) ≤ 2 * M / δ n + 3 := fun n ↦ (hgrid_ex n).choose_spec.2.2.1
  have hG_br : ∀ n, ∀ y ∈ S_R, ∃ g_lo ∈ G_n n, ∃ g_hi ∈ G_n n,
      g_lo ≤ y ∧ y ≤ g_hi ∧ g_hi - g_lo ≤ δ n := fun n ↦ (hgrid_ex n).choose_spec.2.2.2
  let h_i : Fin B → ℕ → ℝ := fun i n ↦ C i * h₀ n
  let μK : Fin B → ℕ → E → ℝ := fun i n χ ↦ ∫ ω', K (‖X 0 ω' - χ‖ / h_i i n) ∂P
  let μe : Fin B → ℕ → ℝ → E → ℝ := fun i n g_y χ ↦
    (∫ ω', (Set.Iic g_y).indicator (1 : ℝ → ℝ) (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ
  have hμK_pos : ∀ i n, ∀ χ ∈ S_E, 0 < μK i n χ := fun i n χ hχ ↦
    kernel_integral_pos_of_smallBall (hX_meas 0) hSE_ne hB1_ctrl hK hχ
      (mul_pos (hC_pos i) (hh₀_pos n))
  have hμe_le : ∀ i n, ∀ g_y ∈ G_n n, ∀ χ ∈ S_E, |μe i n g_y χ| ≤ 1 := fun i n g_y _ χ hχ ↦ by
    dsimp [μe]
    rw [abs_div, abs_of_pos (hμK_pos i n χ hχ), div_le_one (hμK_pos i n χ hχ), ← Real.norm_eq_abs]
    calc ‖∫ ω', (Set.Iic g_y).indicator (1 : ℝ → ℝ) (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P‖
        ≤ ∫ ω', ‖(Set.Iic g_y).indicator (1 : ℝ → ℝ) (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω', K (‖X 0 ω' - χ‖ / h_i i n) ∂P :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (integrable_kernel_norm_div (hX_meas 0) hK χ (h_i i n) (P := P))
            (.of_forall fun ω' ↦ by
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
              exact mul_le_of_le_one_left (hK.nonneg _)
                (by by_cases hy : Y 0 ω' ∈ Set.Iic g_y <;> simp [hy]))
      _ = μK i n χ := rfl
  obtain ⟨W_single, C_st, Bad_D, _, hsum_st, hBad_all, hgood_ev⟩ :=
    exists_uniform_grid_stochastic_bound (C := C) (g := g) hX_meas hY_meas h_indep h_id
      hSE_ne hSE_tb hG_ne hK hC_pos hh₀_pos hh₀_tendsto hB1
      (d_n := fun _ ↦ 1) (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, le_rfl⟩)
      (fun c hc ↦ by
        obtain ⟨lam, hlam, hsum⟩ := exists_summable_rpow_mul_exp_entropy_of_B5 hk hβ
          (Eventually.of_forall fun n ↦ kolmogorovEntropy_nonneg S_E (Real.log n / n))
          hB5_sum (γ := 1 / k) (by positivity) hc
        let C_g : ℝ := 2 * M * (κ₁⁻¹) ^ (1 / k) + 1
        refine ⟨lam, hlam, summable_of_nonneg_of_eventually_le' (fun _ ↦ by positivity) ?_
          (hsum.mul_left C_g)⟩
        filter_upwards [hu_lb, eventually_ge_atTop (1 : ℕ)] with n ⟨hulb, hupos⟩ _
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hδ_eq : δ n = (u n) ^ (1 / k) := by simp only [δ, hupos, ↓reduceIte]
        have hinv_le : (u n)⁻¹ ≤ κ₁⁻¹ * (n : ℝ) :=
          (inv_anti₀ (div_pos hκ₁ hn_pos) hulb).trans_eq (by field_simp [hκ₁.ne', hn_pos.ne'])
        have hrpow_le : (δ n)⁻¹ ≤ (κ₁⁻¹) ^ (1 / k) * (n : ℝ) ^ (1 / k) := by
          rw [hδ_eq, ← Real.inv_rpow hupos.le, ← Real.mul_rpow (inv_nonneg.mpr hκ₁.le) hn_pos.le]
          exact Real.rpow_le_rpow (inv_nonneg.mpr hupos.le) hinv_le (by positivity)
        have hcard_le : ((G_n n).card : ℝ) ≤ C_g * ((n : ℝ) ^ (1 / k) + 3) := by
          calc ((G_n n).card : ℝ) ≤ 2 * M / δ n + 3 := hG_card n
            _ = 2 * M * (δ n)⁻¹ + 3 := by rw [div_eq_mul_inv]
            _ ≤ 2 * M * ((κ₁⁻¹) ^ (1 / k) * (n : ℝ) ^ (1 / k)) + 3 :=
                add_le_add (mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg zero_le_two hM)) le_rfl
            _ ≤ C_g * ((n : ℝ) ^ (1 / k) + 3) := by
                have hMκ : 0 ≤ 2 * M * (κ₁⁻¹) ^ (1 / k) :=
                  mul_nonneg (mul_nonneg zero_le_two hM)
                    (Real.rpow_nonneg (inv_nonneg.mpr hκ₁.le) _)
                dsimp [C_g]; linarith only [hMκ, Real.rpow_nonneg hn_pos.le (1 / k)]
        calc ((G_n n).card : ℝ) * Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n)
            ≤ (C_g * ((n : ℝ) ^ (1 / k) + 3)) * Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)) (Real.exp_nonneg _)
          _ = C_g * (((n : ℝ) ^ (1 / k) + 3) * Real.exp (Ψ n) *
                Real.exp (-c * lam ^ 2 * Ψ n)) := by ring)
      hβ (summable_exp_entropy_of_B5 hk hB5_sum)
      (by simpa only [mul_one] using hB3_bounds)
      (Φ := fun _ g_y ↦ (Set.Iic g_y).indicator 1)
      (fun _ _ _ ↦ measurable_const.indicator measurableSet_Iic)
      zero_le_one zero_le_one zero_lt_two
      (Eventually.of_forall fun _ g_y _ ↦
        (condExp_abs_indicator_Iic_bounds (hX_meas 0) (hY_meas 0) g_y).2.1)
      (Eventually.of_forall fun _ g_y _ m hm2 ↦
        (condExp_abs_indicator_Iic_bounds (hX_meas 0) (hY_meas 0) g_y).2.2 m hm2)
      (M_ub := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (fun _ g_y _ y' ↦ by by_cases hy : y' ∈ Set.Iic g_y <;> simp [hy])
      hμe_le
  let W_stoch : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : Fin B, |g i| * W_single i n ω
  let C_grid : ℝ := (∑ i : Fin B, |g i|) * L_F + L_F
  let C_tot : ℝ := max (C_T2 + 1) (3 * C_st + C_grid + 1)
  have hC_tot : 0 < C_tot := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsum_st' : Summable (fun n : ℕ ↦ P.real {ω | C_st * u n < |W_stoch n ω|}) := by
    simpa only [u, Ψ, W_stoch, mul_one] using hsum_st
  rw [isBigOAlmostCompletely_iff]
  refine ⟨C_tot, hC_tot, summable_of_nonneg_of_eventually_le' (fun _ ↦ measureReal_nonneg) ?_
    (hsum_st'.add hBad_all)⟩
  filter_upwards [hT2_ev, hgood_ev, hu_lb] with n hT2n hgood ⟨_, hupos⟩
  have hw_nn : 0 ≤ w n := add_nonneg (sq_nonneg _) (hu_nn n)
  have hδ_pow : (δ n) ^ k = u n := by
    have hδ_eq : δ n = (u n) ^ (1 / k) := by simp only [δ, hupos, ↓reduceIte]
    rw [hδ_eq, ← Real.rpow_mul hupos.le, one_div_mul_cancel hk.ne', Real.rpow_one]
  refine (measureReal_mono (s₂ := {ω | C_st * u n < |W_stoch n ω|} ∪ Bad_D n) fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! hnot
  obtain ⟨hW_le, hnot_bad⟩ := hnot
  obtain ⟨hW_single_nn, _, hsingle_est⟩ := hgood ω hnot_bad
  have hW_nn : 0 ≤ W_stoch n ω :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hW_single_nn i)
  rw [abs_of_nonneg hW_nn] at hW_le
  have hgrid_pt : ∀ g_y ∈ G_n n, ∀ χ ∈ S_E,
      |biasReducedCdfEst K C g (h₀ n) n X Y χ g_y ω - F χ g_y| ≤
        W_stoch n ω + C_T2 * h₀ n ^ 2 := fun g_y hg_y χ hχ ↦ by
    have hsum_id : biasReducedCdfEst K C g (h₀ n) n X Y χ g_y ω - F χ g_y =
        (∑ i : Fin B, g i * (cdfKernelEst K (h_i i n) n X Y χ g_y ω - μe i n g_y χ)) +
        ∑ i : Fin B, g i * (μe i n g_y χ - F χ g_y) := by
      have hm0 : F χ g_y = ∑ i : Fin B, g i * F χ g_y := by rw [← Finset.sum_mul, hg_one, one_mul]
      conv_lhs => rw [biasReducedCdfEst_apply, biasReducedFunctionalEst_apply, hm0]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cdfKernelEst_apply]; dsimp only [h_i]; ring
    have hstoch_s : |∑ i : Fin B, g i * (cdfKernelEst K (h_i i n) n X Y χ g_y ω - μe i n g_y χ)| ≤
        W_stoch n ω :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsingle_est i g_y hg_y χ hχ) (abs_nonneg _))
    have hbias_s : |∑ i : Fin B, g i * (μe i n g_y χ - F χ g_y)| ≤ C_T2 * h₀ n ^ 2 := by
      have hpull_eq : ∀ i : Fin B, μe i n g_y χ =
          (∫ ω', F (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ := fun i ↦ by
        let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h_i i n)
        have hgX_meas : Measurable gX :=
          hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
        have hgX_bdd : ∃ M_K, ∀ x, |gX x| ≤ M_K := ⟨K 0, fun x ↦ by
          rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
        exact congrArg (· / μK i n χ) ((hcm g_y).integral_mul_comp (hX_meas 0) hgX_meas hgX_bdd)
      have heq : (∑ i : Fin B, g i *
          ((∫ ω', F (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - F χ g_y)) =
          (∑ i : Fin B, g i * ((∫ ω', F (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P) /
            (∫ ω', K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P))) - F χ g_y := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg_one, one_mul]; rfl
      simp_rw [hpull_eq]; rw [heq]; exact (hT2n g_y trivial χ hχ).2
    rw [hsum_id]; exact (abs_add_le _ _).trans (add_le_add hstoch_s hbias_s)
  have hpt_le : ∀ p ∈ S_E ×ˢ S_R,
      |biasReducedCdfEst K C g (h₀ n) n X Y p.1 p.2 ω - F p.1 p.2| ≤ C_tot * w n := by
    rintro ⟨χ, y⟩ ⟨hχ, hy⟩
    obtain ⟨g_lo, hg_lo, g_hi, hg_hi, hlo_y, hy_hi, hdiff_le⟩ := hG_br n y hy
    have hgap_nn : 0 ≤ g_hi - g_lo := by linarith
    have hgap_pow : |g_hi - g_lo| ^ k ≤ u n := by
      rw [abs_of_nonneg hgap_nn]; exact (Real.rpow_le_rpow hgap_nn hdiff_le hk.le).trans_eq hδ_pow
    have hμe_diff : ∀ i : Fin B, μe i n g_hi χ - μe i n g_lo χ ≤ L_F * u n := fun i ↦ by
      have hμp : 0 < μK i n χ := hμK_pos i n χ hχ
      let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h_i i n)
      have hgX_meas : Measurable gX :=
        hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
      have hgX_bdd : ∃ M_K, ∀ x, |gX x| ≤ M_K := ⟨K 0, fun x ↦ by
        rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
      have hint_lo := ((hcm g_lo).integrable_mul_comp (hX_meas 0) hgX_meas hgX_bdd).2
      have hint_hi := ((hcm g_hi).integrable_mul_comp (hX_meas 0) hgX_meas hgX_bdd).2
      have hpull_lo := (hcm g_lo).integral_mul_comp (hX_meas 0) hgX_meas hgX_bdd
      have hpull_hi := (hcm g_hi).integral_mul_comp (hX_meas 0) hgX_meas hgX_bdd
      have hdiff_eq : μe i n g_hi χ - μe i n g_lo χ =
          (∫ ω', (F (X 0 ω') g_hi - F (X 0 ω') g_lo) * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) /
            μK i n χ := by
        change (∫ ω', ((Set.Iic g_hi).indicator 1 ∘ Y 0) ω' * gX (X 0 ω') ∂P) / μK i n χ -
            (∫ ω', ((Set.Iic g_lo).indicator 1 ∘ Y 0) ω' * gX (X 0 ω') ∂P) / μK i n χ = _
        rw [hpull_hi, hpull_lo, ← sub_div, ← integral_sub hint_hi hint_lo]
        refine congrArg (· / μK i n χ) (integral_congr_ae (.of_forall fun ω' ↦ ?_))
        dsimp [gX]; ring
      rw [hdiff_eq, div_le_iff₀ hμp]
      calc ∫ ω', (F (X 0 ω') g_hi - F (X 0 ω') g_lo) * K (‖X 0 ω' - χ‖ / h_i i n) ∂P
          ≤ ∫ ω', (L_F * u n) * K (‖X 0 ω' - χ‖ / h_i i n) ∂P := by
            refine integral_mono ((hint_hi.sub hint_lo).congr
                (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, gX]; ring))
              ((integrable_kernel_norm_div (hX_meas 0) hK χ (h_i i n) (P := P)).const_mul _)
              fun ω' ↦ ?_
            have hF_diff : F (X 0 ω') g_hi - F (X 0 ω') g_lo ≤ L_F * u n :=
              ((le_abs_self _).trans (hB4 (X 0 ω') g_hi g_lo)).trans
                (mul_le_mul_of_nonneg_left hgap_pow hLF)
            exact mul_le_mul_of_nonneg_right hF_diff (hK.nonneg _)
        _ = (L_F * u n) * μK i n χ := integral_const_mul _ _
    have hvar_y : |biasReducedCdfEst K C g (h₀ n) n X Y χ y ω -
        biasReducedCdfEst K C g (h₀ n) n X Y χ g_lo ω| ≤
        2 * W_stoch n ω + (∑ i : Fin B, |g i|) * L_F * u n := by
      rw [biasReducedCdfEst_apply, biasReducedCdfEst_apply, biasReducedFunctionalEst_apply,
        biasReducedFunctionalEst_apply, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, ← cdfKernelEst_apply]
      calc |∑ i : Fin B, g i * (cdfKernelEst K (h_i i n) n X Y χ y ω -
              cdfKernelEst K (h_i i n) n X Y χ g_lo ω)|
          ≤ ∑ i : Fin B, |g i * (cdfKernelEst K (h_i i n) n X Y χ y ω -
              cdfKernelEst K (h_i i n) n X Y χ g_lo ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin B, |g i| * (2 * W_single i n ω + L_F * u n) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hmon1 := cdfKernelEst_monotone_y hK (h_i i n) n X Y χ ω hlo_y
            have hmon2 := cdfKernelEst_monotone_y hK (h_i i n) n X Y χ ω hy_hi
            rw [abs_of_nonneg (sub_nonneg.mpr hmon1)]
            calc cdfKernelEst K (h_i i n) n X Y χ y ω -
                  cdfKernelEst K (h_i i n) n X Y χ g_lo ω
                ≤ |cdfKernelEst K (h_i i n) n X Y χ g_hi ω - μe i n g_hi χ| +
                  |cdfKernelEst K (h_i i n) n X Y χ g_lo ω - μe i n g_lo χ| +
                  (μe i n g_hi χ - μe i n g_lo χ) := by
                  linarith [le_abs_self (cdfKernelEst K (h_i i n) n X Y χ g_hi ω - μe i n g_hi χ),
                    neg_le_abs (cdfKernelEst K (h_i i n) n X Y χ g_lo ω - μe i n g_lo χ)]
              _ ≤ W_single i n ω + W_single i n ω + L_F * u n :=
                  add_le_add (add_le_add (hsingle_est i g_hi hg_hi χ hχ)
                    (hsingle_est i g_lo hg_lo χ hχ)) (hμe_diff i)
              _ = 2 * W_single i n ω + L_F * u n := by ring
        _ = 2 * W_stoch n ω + (∑ i : Fin B, |g i|) * L_F * u n := by
            have heq : ∀ i : Fin B, |g i| * (2 * W_single i n ω + L_F * u n) =
                2 * (|g i| * W_single i n ω) + (|g i| * L_F) * u n := fun _ ↦ by ring
            simp_rw [heq]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    have hF_y : |F χ g_lo - F χ y| ≤ L_F * u n := by
      have hsub_le : |g_lo - y| ≤ |g_hi - g_lo| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo_y), abs_of_nonneg hgap_nn]; linarith
      exact (hB4 χ g_lo y).trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (abs_nonneg _) hsub_le hk.le).trans hgap_pow) hLF)
    have htri : |biasReducedCdfEst K C g (h₀ n) n X Y χ y ω - F χ y| ≤
        |biasReducedCdfEst K C g (h₀ n) n X Y χ g_lo ω - F χ g_lo| +
          |biasReducedCdfEst K C g (h₀ n) n X Y χ y ω -
            biasReducedCdfEst K C g (h₀ n) n X Y χ g_lo ω| + |F χ g_lo - F χ y| := by
      have hde : biasReducedCdfEst K C g (h₀ n) n X Y χ y ω - F χ y =
          (biasReducedCdfEst K C g (h₀ n) n X Y χ g_lo ω - F χ g_lo) +
          (biasReducedCdfEst K C g (h₀ n) n X Y χ y ω -
            biasReducedCdfEst K C g (h₀ n) n X Y χ g_lo ω) + (F χ g_lo - F χ y) := by ring
      rw [hde]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hu_tot : 3 * (C_st * u n) + C_grid * u n ≤ C_tot * u n := by
      rw [show 3 * (C_st * u n) + C_grid * u n = (3 * C_st + C_grid) * u n by ring]
      exact mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (hu_nn n)
    calc |biasReducedCdfEst K C g (h₀ n) n X Y χ y ω - F χ y|
        ≤ (W_stoch n ω + C_T2 * h₀ n ^ 2) +
            (2 * W_stoch n ω + (∑ i : Fin B, |g i|) * L_F * u n) + L_F * u n :=
          htri.trans (add_le_add (add_le_add (hgrid_pt g_lo hg_lo χ hχ) hvar_y) hF_y)
      _ = C_T2 * h₀ n ^ 2 + (3 * W_stoch n ω + C_grid * u n) := by dsimp [C_grid]; ring
      _ ≤ C_T2 * h₀ n ^ 2 + (3 * (C_st * u n) + C_grid * u n) :=
          add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hW_le (by norm_num)) le_rfl)
      _ ≤ C_tot * h₀ n ^ 2 + C_tot * u n :=
          add_le_add (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
            (le_max_left _ _)) (sq_nonneg _)) hu_tot
      _ = C_tot * w n := by dsimp [w]; ring
  exact hω.not_ge (sSup_image_prod_abs_le_of_forall hSE_ne hSR_ne hpt_le)

/-- **Theorem 3.11 (`\label{GLTD}`)**: Joint uniform almost complete convergence rate over
$S_{\mathcal{E}} \times S_{\mathbb{R}}$ for the bias-reduced double-kernel conditional density
estimator $\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y)$ under assumptions $B_0$--$B_3$, $B_4'$,
$B_5'$, and global Lipschitz continuity of $K_0$:
$$\sup_{\chi \in S_{\mathcal{E}}} \sup_{y \in S_{\mathbb{R}}}
  |\widehat{f}_{Y, B}^{\mathcal{X}}(\chi, y) - f_Y^{\mathcal{X}}(\chi, y)| =
  O(h_0(n)^2) + O(b_n^2) + O_{\mathrm{a.co.}}\!\left(\sqrt{\frac{
    \Psi_{S_{\mathcal{E}}}(\log n / n)}{n b_n \ell(h_0(n))}}\right).$$ -/
theorem uniformRate_biasReducedDensEst {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (h_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (h_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    {S_E : Set E} (hSE_ne : S_E.Nonempty) (hSE_tb : TotallyBounded S_E)
    {S_R : Set ℝ} (hSR_ne : S_R.Nonempty) (hSR_bdd : ∃ M ≥ 0, S_R ⊆ Set.Icc (-M) M)
    {K K₀ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hK₀ : IsSecondOrderSymmKernel K₀)
    (hK₀_lip : ∃ L_K0 : ℝ≥0, LipschitzWith L_K0 K₀) {C g : Fin B → ℝ} (hC_pos : ∀ i, 0 < C i)
    (hg_one : ∑ i : Fin B, g i = 1) (hg_orth : ∑ i : Fin B, g i * C i = 0)
    {h₀ b : ℕ → ℝ} (hh₀_pos : ∀ n, 0 < h₀ n) (hh₀_tendsto : Tendsto h₀ atTop (𝓝 0))
    (hb_pos : ∀ n, 0 < b n) (hb_le1 : ∀ᶠ n in atTop, b n ≤ 1)
    {f f' f'' : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hcd : ProbabilityTheory.IsCondDensity P (MeasurableSpace.comap (X 0) inferInstance) (Y 0)
      (fun ω u ↦ f (X 0 ω) u)) {M_f M_f2 : ℝ} (hM_f : 0 ≤ M_f) (hf_bdd : ∀ x u, |f x u| ≤ M_f)
    (hM_f2 : 0 ≤ M_f2) (hf1 : ∀ x u, HasDerivAt (f x) (f' x u) u)
    (hf2 : ∀ x u, HasDerivAt (f' x) (f'' x u) u) (hf2_bdd : ∀ x u, |f'' x u| ≤ M_f2)
    (hB0 : UniformJointBiasExpansion P (X 0) K S_E univ f)
    {ℓ ν₀ : ℝ → ℝ} {κ₁ κ₂ : ℝ} (hB1 : UniformSmallBallRegularity P (X 0) S_E ℓ ν₀ κ₁ κ₂)
    {β : ℝ} (hβ : 1 < β)
    (hB5'_sum : Summable (fun n : ℕ ↦
      ((n : ℝ) / b n ^ (3 / 2 : ℝ)) * Real.exp ((1 - β) * kolmogorovEntropy S_E (Real.log n / n))))
    (hB3_bounds : ∀ᶠ n : ℕ in atTop,
      (Real.log n) ^ 2 / ((n : ℝ) * b n * ℓ (h₀ n)) < kolmogorovEntropy S_E (Real.log n / n) ∧
      kolmogorovEntropy S_E (Real.log n / n) < (n : ℝ) * b n * ℓ (h₀ n) / Real.log n) :
    IsBigOAlmostCompletely P
      (fun n ω ↦ sSup ((fun p : E × ℝ ↦
        |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y p.1 p.2 ω - f p.1 p.2|) '' (S_E ×ˢ S_R)))
      (fun n ↦ h₀ n ^ 2 + b n ^ 2 +
        Real.sqrt (kolmogorovEntropy S_E (Real.log n / n) / ((n : ℝ) * b n * ℓ (h₀ n)))) := by
  classical
  obtain ⟨M, hM, hSR_sub⟩ := hSR_bdd
  obtain ⟨M_K0, hM_K0, hK₀_bdd⟩ := hK₀.exists_le
  obtain ⟨L_K0, hL_K0⟩ := hK₀_lip
  obtain ⟨hB1_ctrl, _, _⟩ := uniformSmallBallRegularity_iff.mp hB1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hB0_pt⟩ := uniformJointBiasExpansion_iff.mp hB0
  obtain ⟨C_T2, _, hT2_ev⟩ := uniform_joint_bias_bound_T2 (hX_meas 0) hK hSE_ne
    hB1_ctrl hB0 hC_pos hg_one hg_orth hh₀_pos hh₀_tendsto
  let Ψ : ℕ → ℝ := fun n ↦ kolmogorovEntropy S_E (Real.log n / n)
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (Ψ n / ((n : ℝ) * b n * ℓ (h₀ n)))
  let w : ℕ → ℝ := fun n ↦ h₀ n ^ 2 + b n ^ 2 + u n
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ Real.sqrt_nonneg _
  have hb_bds : ∀ᶠ n in atTop, 0 < b n ∧ b n ≤ 1 := by
    filter_upwards [hb_le1] with n hn; exact ⟨hb_pos n, hn⟩
  have hκ₁ : 0 < κ₁ := (uniformSmallBallControl_iff.mp hB1_ctrl).1
  have hu_lb : ∀ᶠ n : ℕ in atTop, κ₁ / (n : ℝ) ≤ u n ∧ 0 < u n :=
    entropy_sqrt_lower_bound_of_B3 hSE_ne hB1_ctrl hh₀_pos hb_bds hB3_bounds
  let δ : ℕ → ℝ := fun n ↦ if 0 < u n then b n ^ 2 * u n else 1
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    dsimp [δ]; split_ifs with hu; · exact mul_pos (pow_pos (hb_pos n) 2) hu
    · exact zero_lt_one
  have hgrid_ex : ∀ n : ℕ, ∃ G : Finset ℝ, G.Nonempty ∧ (↑G : Set ℝ) ⊆ Set.Icc (-M) M ∧
      (G.card : ℝ) ≤ 2 * M / δ n + 3 ∧ ∀ y ∈ S_R, ∃ g ∈ G, |y - g| ≤ δ n :=
    fun n ↦ exists_finset_cover_Icc_card_le hSR_sub hM (hδ_pos n)
  let G_n : ℕ → Finset ℝ := fun n ↦ (hgrid_ex n).choose
  have hG_ne : ∀ n, (G_n n).Nonempty := fun n ↦ (hgrid_ex n).choose_spec.1
  have hG_card : ∀ n, ((G_n n).card : ℝ) ≤ 2 * M / δ n + 3 := fun n ↦ (hgrid_ex n).choose_spec.2.2.1
  have hG_cov : ∀ n, ∀ y ∈ S_R, ∃ g ∈ G_n n, |y - g| ≤ δ n := fun n ↦ (hgrid_ex n).choose_spec.2.2.2
  let h_i : Fin B → ℕ → ℝ := fun i n ↦ C i * h₀ n
  let Φ : ℕ → ℝ → ℝ → ℝ := fun n g_y u' ↦ (b n)⁻¹ * K₀ ((g_y - u') / b n)
  let R : ℕ → ℝ → E → ℝ := fun n g_y x ↦ (∫ u', Φ n g_y u' * f x u') - f x g_y
  let C_f2 : ℝ := M_f2 / 2 * ∫ t, t ^ 2 * K₀ t
  have hΦ_props : ∀ n g_y, Measurable (Φ n g_y) ∧
      (P[fun ω ↦ |Φ n g_y (Y 0 ω)| | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P] fun _ ↦ M_f) ∧
      (∀ m : ℕ, 2 ≤ m → Integrable (fun ω ↦ |Φ n g_y (Y 0 ω)| ^ m) P ∧
        P[fun ω ↦ |Φ n g_y (Y 0 ω)| ^ m | MeasurableSpace.comap (X 0) inferInstance] ≤ᵐ[P]
          fun _ ↦ (m ! : ℝ) / 2 * (M_K0 / b n) ^ (m - 2) * ((2 * M_K0 * M_f + 1) / b n)) :=
    fun n g_y ↦ condDensity_kernel_condExp_bounds (hX_meas 0) (hY_meas 0) hK₀ hf_meas hcd
      hM_f hf_bdd hM_K0 hK₀_bdd g_y (hb_pos n)
  have hΦ_ub_pt : ∀ n g_y y', |Φ n g_y y'| ≤ (b n)⁻¹ * M_K0 := fun n g_y y' ↦ by
    dsimp [Φ]; rw [abs_mul, abs_of_pos (inv_pos.mpr (hb_pos n)), abs_of_nonneg (hK₀.2.1 _)]
    exact mul_le_mul_of_nonneg_left (hK₀_bdd _) (inv_nonneg.mpr (hb_pos n).le)
  let μK : Fin B → ℕ → E → ℝ := fun i n χ ↦ ∫ ω', K (‖X 0 ω' - χ‖ / h_i i n) ∂P
  let μe : Fin B → ℕ → ℝ → E → ℝ := fun i n g_y χ ↦
    (∫ ω', Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ
  have hμK_pos : ∀ i n, ∀ χ ∈ S_E, 0 < μK i n χ := fun i n χ hχ ↦
    kernel_integral_pos_of_smallBall (hX_meas 0) hSE_ne hB1_ctrl hK hχ
      (mul_pos (hC_pos i) (hh₀_pos n))
  have hμe_le : ∀ i n, ∀ g_y ∈ G_n n, ∀ χ ∈ S_E, |μe i n g_y χ| ≤ M_f := fun i n g_y _ χ hχ ↦ by
    dsimp [μe]
    rw [abs_div, abs_of_pos (hμK_pos i n χ hχ), div_le_iff₀ (hμK_pos i n χ hχ), ← Real.norm_eq_abs]
    have hK_meas_x : Measurable (fun x : E ↦ K (‖x - χ‖ / h_i i n)) :=
      hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
    have hK_ω_int := integrable_kernel_norm_div (hX_meas 0) hK χ (h_i i n) (P := P)
    have hΦ_abs_int : Integrable (fun ω' ↦ |Φ n g_y (Y 0 ω')|) P :=
      Integrable.of_bound
        (continuous_abs.measurable.comp ((hΦ_props n g_y).1.comp (hY_meas 0))).aestronglyMeasurable
        ((b n)⁻¹ * M_K0) (.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact hΦ_ub_pt n g_y (Y 0 ω'))
    have hprod_int : Integrable (fun ω' ↦ |Φ n g_y (Y 0 ω')| * K (‖X 0 ω' - χ‖ / h_i i n)) P :=
      (hΦ_abs_int.mul_const (K 0)).mono'
        ((continuous_abs.measurable.comp ((hΦ_props n g_y).1.comp (hY_meas 0))).mul
          (hK_meas_x.comp (hX_meas 0))).aestronglyMeasurable
        (.of_forall fun ω' ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hK.nonneg _))]
          exact mul_le_mul_of_nonneg_left (hK.le_zero _) (abs_nonneg _))
    have hK_sm : StronglyMeasurable[MeasurableSpace.comap (X 0) inferInstance]
        (fun ω' ↦ K (‖X 0 ω' - χ‖ / h_i i n)) :=
      hK_meas_x.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    calc ‖∫ ω', Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P‖
        ≤ ∫ ω', ‖Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ = ∫ ω', |Φ n g_y (Y 0 ω')| * K (‖X 0 ω' - χ‖ / h_i i n) ∂P :=
          integral_congr_ae (.of_forall fun _ ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)])
      _ = ∫ ω', P[fun ω'' ↦ |Φ n g_y (Y 0 ω'')| * K (‖X 0 ω'' - χ‖ / h_i i n) |
            MeasurableSpace.comap (X 0) inferInstance] ω' ∂P :=
          (integral_condExp (hX_meas 0).comap_le).symm
      _ ≤ ∫ ω', M_f * K (‖X 0 ω' - χ‖ / h_i i n) ∂P := by
          refine integral_mono_ae integrable_condExp (Integrable.const_mul hK_ω_int M_f) ?_
          filter_upwards [condExp_mul_of_aestronglyMeasurable_right
            hK_sm.aestronglyMeasurable hprod_int hΦ_abs_int, (hΦ_props n g_y).2.1] with ω' h1 h2
          change P[((fun ω'' ↦ |Φ n g_y (Y 0 ω'')|) * (fun ω'' ↦ K (‖X 0 ω'' - χ‖ / h_i i n))) |
            MeasurableSpace.comap (X 0) inferInstance] ω' ≤ M_f * K (‖X 0 ω' - χ‖ / h_i i n)
          rw [h1]; dsimp only [Pi.mul_apply]
          exact mul_le_mul_of_nonneg_right h2 (hK.nonneg _)
      _ = M_f * μK i n χ := integral_const_mul _ _
  obtain ⟨W_single, C_st, Bad_D, _, hsum_st, hBad_all, hgood_ev⟩ :=
    exists_uniform_grid_stochastic_bound (C := C) (g := g) hX_meas hY_meas h_indep h_id
      hSE_ne hSE_tb hG_ne hK hC_pos hh₀_pos hh₀_tendsto hB1 hb_bds
      (fun c hc ↦ by
        obtain ⟨lam, hlam, hsum⟩ := exists_summable_div_sq_mul_exp_entropy_of_B5_prime hβ
          hb_bds (Eventually.of_forall fun n ↦ kolmogorovEntropy_nonneg S_E (Real.log n / n))
          hB5'_sum hc
        let C_g : ℝ := 2 * M * κ₁⁻¹ + 1
        refine ⟨lam, hlam, summable_of_nonneg_of_eventually_le' (fun _ ↦ by positivity) ?_
          (hsum.mul_left C_g)⟩
        filter_upwards [hu_lb, hb_bds, eventually_ge_atTop (1 : ℕ)] with
          n ⟨hulb, hupos⟩ ⟨hb_p, _⟩ _
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hb2_pos : 0 < b n ^ 2 := pow_pos hb_p 2
        have hδ_eq : δ n = b n ^ 2 * u n := by simp only [δ, hupos, ↓reduceIte]
        have hinv_le : (u n)⁻¹ ≤ κ₁⁻¹ * (n : ℝ) :=
          (inv_anti₀ (div_pos hκ₁ hn_pos) hulb).trans_eq (by field_simp [hκ₁.ne', hn_pos.ne'])
        have hcard_le : ((G_n n).card : ℝ) ≤ C_g * ((n : ℝ) / b n ^ 2 + 3) := by
          calc ((G_n n).card : ℝ) ≤ 2 * M / δ n + 3 := hG_card n
            _ = 2 * M / (b n ^ 2 * u n) + 3 := by rw [hδ_eq]
            _ = (2 * M / b n ^ 2) * (u n)⁻¹ + 3 := by ring
            _ ≤ (2 * M / b n ^ 2) * (κ₁⁻¹ * (n : ℝ)) + 3 :=
                add_le_add (mul_le_mul_of_nonneg_left hinv_le
                  (div_nonneg (mul_nonneg zero_le_two hM) hb2_pos.le)) le_rfl
            _ = (2 * M * κ₁⁻¹) * ((n : ℝ) / b n ^ 2) + 3 := by ring
            _ ≤ C_g * ((n : ℝ) / b n ^ 2 + 3) := by
                have hMκ : 0 ≤ 2 * M * κ₁⁻¹ :=
                  mul_nonneg (mul_nonneg zero_le_two hM) (inv_nonneg.mpr hκ₁.le)
                dsimp [C_g]; linarith only [hMκ, div_nonneg hn_pos.le hb2_pos.le]
        calc ((G_n n).card : ℝ) * Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n)
            ≤ (C_g * ((n : ℝ) / b n ^ 2 + 3)) * Real.exp (Ψ n) * Real.exp (-c * lam ^ 2 * Ψ n) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcard_le (Real.exp_nonneg _)) (Real.exp_nonneg _)
          _ = C_g * (((n : ℝ) / b n ^ 2 + 3) * Real.exp (Ψ n) *
                Real.exp (-c * lam ^ 2 * Ψ n)) := by ring)
      hβ (summable_exp_entropy_of_B5_prime hb_bds hB5'_sum) hB3_bounds
      (Φ := Φ) (fun n g_y _ ↦ (hΦ_props n g_y).1) hM_f hM_K0 (by positivity)
      (Eventually.of_forall fun n g_y _ ↦ (hΦ_props n g_y).2.1)
      (Eventually.of_forall fun n g_y _ m hm2 ↦ (hΦ_props n g_y).2.2 m hm2)
      (M_ub := fun n ↦ (b n)⁻¹ * M_K0) (fun n ↦ by positivity [hb_pos n])
      (fun n g_y _ y' ↦ hΦ_ub_pt n g_y y') hμe_le
  let W_stoch : ℕ → Ω → ℝ := fun n ω ↦ ∑ i : Fin B, |g i| * W_single i n ω
  let M_f1 : ℝ := 2 * M_f + M_f2 / 2
  let C_grid : ℝ := (∑ i : Fin B, |g i|) * (L_K0 : ℝ) + M_f1
  let C_b : ℝ := (∑ i : Fin B, |g i|) * C_f2
  let C_tot : ℝ := max (C_T2 + 1) (max (C_b + 1) (C_st + C_grid + 1))
  have hC_tot : 0 < C_tot := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rw [isBigOAlmostCompletely_iff]
  refine ⟨C_tot, hC_tot, summable_of_nonneg_of_eventually_le' (fun _ ↦ measureReal_nonneg) ?_
    (hsum_st.add hBad_all)⟩
  filter_upwards [hT2_ev, hgood_ev, hu_lb, hb_bds, eventually_ge_atTop (1 : ℕ)] with
    n hT2n hgood ⟨_, hupos⟩ ⟨hb_p, hb_1⟩ _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hw_nn : 0 ≤ w n := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hu_nn n)
  have hδ_eq : δ n = b n ^ 2 * u n := by simp only [δ, hupos, ↓reduceIte]
  refine (measureReal_mono (s₂ := {ω | C_st * u n < |W_stoch n ω|} ∪ Bad_D n) fun ω hω ↦ ?_).trans
    (measureReal_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! hnot
  obtain ⟨hW_le, hnot_bad⟩ := hnot
  obtain ⟨hW_single_nn, hdenom_pos, hsingle_est⟩ := hgood ω hnot_bad
  have hW_nn : 0 ≤ W_stoch n ω :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hW_single_nn i)
  rw [abs_of_nonneg hW_nn] at hW_le
  have hgrid_pt : ∀ g_y ∈ G_n n, ∀ χ ∈ S_E,
      |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ g_y ω - f χ g_y| ≤
        W_stoch n ω + (C_T2 * h₀ n ^ 2 + C_b * b n ^ 2) := fun g_y hg_y χ hχ ↦ by
    have hsum_id : biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ g_y ω - f χ g_y =
        (∑ i : Fin B, g i * (densKernelEst K K₀ (h_i i n) (b n) n X Y χ g_y ω - μe i n g_y χ)) +
        ∑ i : Fin B, g i * (μe i n g_y χ - f χ g_y) := by
      have hm0 : f χ g_y = ∑ i : Fin B, g i * f χ g_y := by rw [← Finset.sum_mul, hg_one, one_mul]
      conv_lhs => rw [biasReducedDensEst_apply, biasReducedFunctionalEst_apply, hm0]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [densKernelEst_apply]; dsimp only [h_i]; ring
    have hstoch_s : |∑ i : Fin B,
        g i * (densKernelEst K K₀ (h_i i n) (b n) n X Y χ g_y ω - μe i n g_y χ)| ≤
        W_stoch n ω :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsingle_est i g_y hg_y χ hχ) (abs_nonneg _))
    have hbias_s : |∑ i : Fin B, g i * (μe i n g_y χ - f χ g_y)| ≤
        C_T2 * h₀ n ^ 2 + C_b * b n ^ 2 := by
      have hint : Integrable (Φ n g_y ∘ Y 0) P :=
        Integrable.of_bound ((hΦ_props n g_y).1.comp (hY_meas 0)).aestronglyMeasurable
          ((b n)⁻¹ * M_K0) (.of_forall fun ω' ↦ by
            rw [Real.norm_eq_abs]; exact hΦ_ub_pt n g_y (Y 0 ω'))
      have hcm0 := isCondMeanVersion_of_isCondDensity (P := P) (X₀ := X 0) (Y₀ := Y 0)
        (Φ := Φ n g_y) hf_meas (hΦ_props n g_y).1 hint hcd
      have heq_cm : (fun x ↦ f x g_y + R n g_y x) = fun x ↦ ∫ u', Φ n g_y u' * f x u' := by
        ext x; dsimp [R]; ring
      have hcm' : IsCondMeanVersion P (X 0) (fun ω' ↦ Φ n g_y (Y 0 ω'))
          (fun x ↦ f x g_y + R n g_y x) := by
        simpa only [Function.comp_def, heq_cm] using hcm0
      have hμe_split : ∀ i : Fin B, μe i n g_y χ - f χ g_y =
          ((∫ ω', f (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - f χ g_y) +
          (∫ ω', R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ := fun i ↦ by
        let gX : E → ℝ := fun x ↦ K (‖x - χ‖ / h_i i n)
        have hgX_meas : Measurable gX :=
          hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const _)
        have hgX_bdd : ∃ M_K, ∀ x, |gX x| ≤ M_K := ⟨K 0, fun x ↦ by
          rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
        have hpull := hcm'.integral_mul_comp (hX_meas 0) hgX_meas hgX_bdd
        have hK_int := integrable_kernel_norm_div (hX_meas 0) hK χ (h_i i n) (P := P)
        have hrad_int := (isCondRadialDiff_iff.mp (hB0_pt g_y trivial χ hχ).1).2.2 K hK.measurable
          ⟨K 0, fun _ ↦ by rw [abs_of_nonneg (hK.nonneg _)]; exact hK.le_zero _⟩
          (fun t ht ↦ hK.1 t fun hm ↦ ht.not_ge hm.2) (h_i i n) (mul_pos (hC_pos i) (hh₀_pos n))
        have hm_int : Integrable (fun ω' ↦ f (X 0 ω') g_y * gX (X 0 ω')) P := by
          have hcongr : (fun ω' ↦ f (X 0 ω') g_y * gX (X 0 ω')) =
              fun ω' ↦ (f (X 0 ω') g_y - f χ g_y) * K (‖X 0 ω' - χ‖ / h_i i n) +
                f χ g_y * gX (X 0 ω') := by ext ω'; dsimp [gX]; ring
          rw [hcongr]; exact hrad_int.1.add (Integrable.const_mul hK_int (f χ g_y))
        have hR_int : Integrable (fun ω' ↦ R n g_y (X 0 ω') * gX (X 0 ω')) P := by
          have htot := (hcm'.integrable_mul_comp (hX_meas 0) hgX_meas hgX_bdd).2
          have hcongr : (fun ω' ↦ R n g_y (X 0 ω') * gX (X 0 ω')) =
              fun ω' ↦ (f (X 0 ω') g_y + R n g_y (X 0 ω')) * gX (X 0 ω') -
                f (X 0 ω') g_y * gX (X 0 ω') := by ext ω'; ring
          rw [hcongr]; exact htot.sub hm_int
        have hnum : ∫ ω', Φ n g_y (Y 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P =
            (∫ ω', f (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) +
              ∫ ω', R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P := by
          have hcongr : (fun ω' ↦ (f (X 0 ω') g_y + R n g_y (X 0 ω')) * gX (X 0 ω')) =
              fun ω' ↦ f (X 0 ω') g_y * gX (X 0 ω') + R n g_y (X 0 ω') * gX (X 0 ω') := by
            ext ω'; ring
          change ∫ ω', Φ n g_y (Y 0 ω') * gX (X 0 ω') ∂P = _
          rw [hpull, hcongr, integral_add hm_int hR_int]
        dsimp [μe]
        rw [hnum, add_div]; ring
      have hR_term : ∀ i : Fin B,
          |(∫ ω', R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ| ≤
          C_f2 * b n ^ 2 := fun i ↦ by
        have hμp : 0 < μK i n χ := hμK_pos i n χ hχ
        rw [abs_div, abs_of_pos hμp, div_le_iff₀ hμp, ← Real.norm_eq_abs]
        calc ‖∫ ω', R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P‖
            ≤ ∫ ω', ‖R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n)‖ ∂P :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ω', (C_f2 * b n ^ 2) * K (‖X 0 ω' - χ‖ / h_i i n) ∂P := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                ((integrable_kernel_norm_div (hX_meas 0) hK χ (h_i i n) (P := P)).const_mul _)
                (.of_forall fun ω' ↦ ?_)
              dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
              refine mul_le_mul_of_nonneg_right ?_ (hK.nonneg _)
              exact condDensity_secondOrder_taylor_bound hK₀ hM_f2 hf1 hf2 hf2_bdd
                (hb_pos n) (X 0 ω') g_y
          _ = (C_f2 * b n ^ 2) * μK i n χ := integral_const_mul _ _
      simp_rw [hμe_split, mul_add, Finset.sum_add_distrib]
      have hR_sum : |∑ i : Fin B, g i *
          ((∫ ω', R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)| ≤
          C_b * b n ^ 2 := by
        calc |∑ i : Fin B, g i *
              ((∫ ω', R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)|
            ≤ ∑ i : Fin B, |g i *
                ((∫ ω', R n g_y (X 0 ω') * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin B, |g i| * (C_f2 * b n ^ 2) := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR_term i) (abs_nonneg _)
          _ = C_b * b n ^ 2 := by
              dsimp [C_b]; simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hT2_pt : |∑ i : Fin B, g i *
          ((∫ ω', f (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - f χ g_y)| ≤
          C_T2 * h₀ n ^ 2 := by
        have heq : (∑ i : Fin B, g i *
            ((∫ ω', f (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / h_i i n) ∂P) / μK i n χ - f χ g_y)) =
            (∑ i : Fin B, g i * ((∫ ω', f (X 0 ω') g_y * K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P) /
              (∫ ω', K (‖X 0 ω' - χ‖ / (C i * h₀ n)) ∂P))) - f χ g_y := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hg_one, one_mul]; rfl
        rw [heq]; exact (hT2n g_y trivial χ hχ).2
      exact (abs_add_le _ _).trans (add_le_add hT2_pt hR_sum)
    rw [hsum_id]; exact (abs_add_le _ _).trans (add_le_add hstoch_s hbias_s)
  have hpt_le : ∀ p ∈ S_E ×ˢ S_R,
      |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y p.1 p.2 ω - f p.1 p.2| ≤ C_tot * w n := by
    rintro ⟨χ, y⟩ ⟨hχ, hy⟩
    obtain ⟨g_y, hg_y, hy_gy⟩ := hG_cov n y hy
    rw [hδ_eq] at hy_gy
    have hvar_y : |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω -
        biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ g_y ω| ≤
        (∑ i : Fin B, |g i|) * (L_K0 : ℝ) * u n := by
      rw [biasReducedDensEst_apply, biasReducedDensEst_apply, biasReducedFunctionalEst_apply,
        biasReducedFunctionalEst_apply, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, ← densKernelEst_apply]
      calc |∑ i : Fin B, g i * (densKernelEst K K₀ (h_i i n) (b n) n X Y χ y ω -
              densKernelEst K K₀ (h_i i n) (b n) n X Y χ g_y ω)|
          ≤ ∑ i : Fin B, |g i * (densKernelEst K K₀ (h_i i n) (b n) n X Y χ y ω -
              densKernelEst K K₀ (h_i i n) (b n) n X Y χ g_y ω)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin B, |g i| * ((L_K0 : ℝ) * u n) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            let fh : ℝ := ((n : ℝ) * μK i n χ)⁻¹ *
              ∑ k ∈ Finset.range n, K (‖X k ω - χ‖ / h_i i n)
            have hfh_pos : 0 < fh := hdenom_pos i χ hχ
            have hμp : 0 < μK i n χ := hμK_pos i n χ hχ
            have hden_ne : ∑ k : Fin n, K (‖X k ω - χ‖ / h_i i n) ≠ 0 := by
              intro h0; apply hfh_pos.ne'; dsimp [fh]
              rw [Fin.sum_univ_eq_sum_range (fun k ↦ K (‖X k ω - χ‖ / h_i i n)) n] at h0
              rw [h0, mul_zero]
            have hnw : ∀ z : ℝ, densKernelEst K K₀ (h_i i n) (b n) n X Y χ z ω =
                (((n : ℝ) * μK i n χ)⁻¹ *
                  ∑ k ∈ Finset.range n, Φ n z (Y k ω) * K (‖X k ω - χ‖ / h_i i n)) / fh :=
              fun z ↦ by
                rw [densKernelEst_apply, functionalKernelEst_eq_div_of_ne_zero _ Y hden_ne]
                dsimp [fh, Φ]
                rw [Fin.sum_univ_eq_sum_range (fun k ↦
                      (b n)⁻¹ * K₀ ((z - Y k ω) / b n) * K (‖X k ω - χ‖ / h_i i n)) n,
                  Fin.sum_univ_eq_sum_range (fun k ↦ K (‖X k ω - χ‖ / h_i i n)) n]
                have hscale_ne : ((n : ℝ) * μK i n χ)⁻¹ ≠ 0 := inv_ne_zero (mul_pos hn_pos hμp).ne'
                field_simp [hscale_ne, hden_ne]
            rw [hnw y, hnw g_y, ← sub_div, abs_div, abs_of_pos hfh_pos, div_le_iff₀ hfh_pos]
            have hnum_diff : (((n : ℝ) * μK i n χ)⁻¹ *
                  ∑ k ∈ Finset.range n, Φ n y (Y k ω) * K (‖X k ω - χ‖ / h_i i n)) -
                (((n : ℝ) * μK i n χ)⁻¹ *
                  ∑ k ∈ Finset.range n, Φ n g_y (Y k ω) * K (‖X k ω - χ‖ / h_i i n)) =
                ((n : ℝ) * μK i n χ)⁻¹ * ∑ k ∈ Finset.range n,
                  (Φ n y (Y k ω) - Φ n g_y (Y k ω)) * K (‖X k ω - χ‖ / h_i i n) := by
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              refine congrArg (((n : ℝ) * μK i n χ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
              ring
            rw [hnum_diff, abs_mul,
              abs_of_nonneg (inv_nonneg.mpr (mul_pos hn_pos hμp).le)]
            have hΦ_lip : ∀ k ∈ Finset.range n,
                |Φ n y (Y k ω) - Φ n g_y (Y k ω)| ≤ (L_K0 : ℝ) * u n := fun k _ ↦ by
              dsimp [Φ]
              rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hb_p)]
              have hdist : |K₀ ((y - Y k ω) / b n) - K₀ ((g_y - Y k ω) / b n)| ≤
                  (L_K0 : ℝ) * (|y - g_y| / b n) := by
                have hd := hL_K0.dist_le_mul ((y - Y k ω) / b n) ((g_y - Y k ω) / b n)
                rw [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div,
                  abs_of_pos hb_p] at hd
                exact hd
              calc (b n)⁻¹ * |K₀ ((y - Y k ω) / b n) - K₀ ((g_y - Y k ω) / b n)|
                  ≤ (b n)⁻¹ * ((L_K0 : ℝ) * (|y - g_y| / b n)) :=
                    mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hb_p.le)
                _ ≤ (b n)⁻¹ * ((L_K0 : ℝ) * (b n ^ 2 * u n / b n)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (div_le_div_of_nonneg_right hy_gy hb_p.le) L_K0.2)
                      (inv_nonneg.mpr hb_p.le)
                _ = (L_K0 : ℝ) * u n := by field_simp [hb_p.ne']
            calc ((n : ℝ) * μK i n χ)⁻¹ *
                  |∑ k ∈ Finset.range n,
                    (Φ n y (Y k ω) - Φ n g_y (Y k ω)) * K (‖X k ω - χ‖ / h_i i n)|
                ≤ ((n : ℝ) * μK i n χ)⁻¹ *
                  ∑ k ∈ Finset.range n, ((L_K0 : ℝ) * u n) * K (‖X k ω - χ‖ / h_i i n) := by
                  refine mul_le_mul_of_nonneg_left
                    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
                    (inv_nonneg.mpr (mul_pos hn_pos hμp).le)
                  rw [abs_mul, abs_of_nonneg (hK.nonneg _)]
                  exact mul_le_mul_of_nonneg_right (hΦ_lip k hk) (hK.nonneg _)
              _ = ((L_K0 : ℝ) * u n) * fh := by rw [← Finset.mul_sum]; dsimp [fh]; ring
        _ = (∑ i : Fin B, |g i|) * (L_K0 : ℝ) * u n := by
            simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hf_y : |f χ g_y - f χ y| ≤ M_f1 * u n := by
      have h1 := firstDeriv_bound_of_secondDeriv_bound hf_bdd hf1 hf2 hf2_bdd χ g_y y
      have hgy_y : |g_y - y| ≤ b n ^ 2 * u n := by rw [abs_sub_comm]; exact hy_gy
      have h2 : |g_y - y| ≤ u n := hgy_y.trans
        (mul_le_of_le_one_left (hu_nn n) (pow_le_one₀ hb_p.le hb_1))
      exact h1.trans (mul_le_mul_of_nonneg_left h2
        (add_nonneg (mul_nonneg zero_le_two hM_f) (div_nonneg hM_f2 zero_le_two)))
    have htri : |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω - f χ y| ≤
        |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ g_y ω - f χ g_y| +
          |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω -
            biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ g_y ω| + |f χ g_y - f χ y| := by
      have hde : biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω - f χ y =
          (biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ g_y ω - f χ g_y) +
          (biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω -
            biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ g_y ω) + (f χ g_y - f χ y) := by ring
      rw [hde]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hu_tot : C_st * u n + C_grid * u n ≤ C_tot * u n := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
        ((le_max_right _ _).trans (le_max_right _ _))) (hu_nn n)
    calc |biasReducedDensEst K K₀ C g (h₀ n) (b n) n X Y χ y ω - f χ y|
        ≤ (W_stoch n ω + (C_T2 * h₀ n ^ 2 + C_b * b n ^ 2)) +
            (∑ i : Fin B, |g i|) * (L_K0 : ℝ) * u n + M_f1 * u n :=
          htri.trans (add_le_add (add_le_add (hgrid_pt g_y hg_y χ hχ) hvar_y) hf_y)
      _ = C_T2 * h₀ n ^ 2 + C_b * b n ^ 2 + (W_stoch n ω + C_grid * u n) := by dsimp [C_grid]; ring
      _ ≤ C_T2 * h₀ n ^ 2 + C_b * b n ^ 2 + (C_st * u n + C_grid * u n) :=
          add_le_add le_rfl (add_le_add hW_le le_rfl)
      _ ≤ C_tot * h₀ n ^ 2 + C_tot * b n ^ 2 + C_tot * u n :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
              (le_max_left _ _)) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
              ((le_max_left _ _).trans (le_max_right _ _))) (sq_nonneg _))) hu_tot
      _ = C_tot * w n := by dsimp [w]; ring
  exact hω.not_ge (sSup_image_prod_abs_le_of_forall hSE_ne hSR_ne hpt_le)

end JointUniformRates

end Papers.arxiv_2511_16389
