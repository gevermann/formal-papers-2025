module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Yiwen Guo, and Yisen Wang,
   "Identifying and Understanding Cross-Class Features in Adversarial Training",
   arXiv:2506.05032 (v1), https://arxiv.org/abs/2506.05032. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05032.HigherDimModel
public import Papers.arxiv_2506_05032.RobustThreshold

/-!
# Higher-Dimensional Feature Elimination and Adversarial Accuracy Monotonicity

This module formalizes the `6K`-dimensional feature-elimination threshold theorem (via
Cauchy–Schwarz on the nonnegative orthant) and ray/uniform pairwise adversarial accuracy
monotonicity from Appendix E.1 of Zeming Wei, Yiwen Guo, and Yisen Wang,
*"Identifying and Understanding Cross-Class Features in Adversarial Training"*
(`arXiv:2506.05032v1`):

1. **Higher-dimensional feature elimination (`Appendix E.1`)**:
   - `Papers.arxiv_2506_05032.hdThreshold`: critical perturbation threshold
     $\epsilon_0^{(K)} = \frac{1}{2}(\mu - \sigma / \sqrt{K \pi}) \in (0, \mu / 2)$.
   - `Papers.arxiv_2506_05032.hdOptW1`, `Papers.arxiv_2506_05032.hdOptW2`,
     `Papers.arxiv_2506_05032.isMinOn_hdRobustRisk_iff`, and
     `Papers.arxiv_2506_05032.hd_train_robust_threshold`: global minimization on the nonnegative
     orthant via Cauchy–Schwarz characterizes the unique optimal vector weights
     $w_1^{*,k}, w_2^{*,k}$.
2. **Higher-dimensional pairwise adversarial accuracy monotonicity**:
   - `Papers.arxiv_2506_05032.hd_robust_acc_ray_strictMonoOn_of_var_pos`,
     `Papers.arxiv_2506_05032.hd_robust_acc_ray_strictMonoOn`, and
     `Papers.arxiv_2506_05032.hd_robust_acc_uniform_strictMonoOn`: strict monotonicity of
     pairwise adversarial accuracy along nonnegative rays $w_2 = t \cdot w_1$ ($t \in [0, 1]$) and
     for uniform block weights $w_2 \equiv c_2 \in [0, c_1]$.

## Main declarations

- `Papers.arxiv_2506_05032.hdThreshold`,
  `Papers.arxiv_2506_05032.hdThreshold_mem_Ioo`,
  `Papers.arxiv_2506_05032.hdOptW1`,
  `Papers.arxiv_2506_05032.hdOptW2`,
  `Papers.arxiv_2506_05032.isMinOn_hdRobustRisk_iff`,
  `Papers.arxiv_2506_05032.hd_train_robust_threshold`.
- `Papers.arxiv_2506_05032.hd_robust_acc_ray_strictMonoOn_of_var_pos`,
  `Papers.arxiv_2506_05032.hd_robust_acc_ray_strictMonoOn`,
  `Papers.arxiv_2506_05032.hd_robust_acc_uniform_strictMonoOn`.

## Source correspondence

- Appendix E.1: `6K`-dimensional extensions ($K \ge 1$) of
  `\label{th:train robust}` and `\label{th:robust acc}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2506_05032

/-! ### Higher-dimensional feature elimination and accuracy monotonicity -/

section HighDimTheorems

/-- Critical perturbation threshold $\epsilon_0^{(K)} = \frac{1}{2}(\mu - \sigma / \sqrt{K \pi})$
for the `6K`-dimensional model. -/
noncomputable def hdThreshold (K : ℕ) (μ σ : ℝ) : ℝ :=
  (μ - σ / √((K : ℝ) * π)) / 2

/-- Definitional expansion of `hdThreshold`. -/
lemma hdThreshold_def (K : ℕ) (μ σ : ℝ) :
    hdThreshold K μ σ = (μ - σ / √((K : ℝ) * π)) / 2 :=
  rfl

/-- Unique optimal class-specific weight vector `w₁^*` minimizing `hdRobustRisk` on the nonnegative
orthant. -/
noncomputable def hdOptW1 (K : ℕ) (μ lam ε : ℝ) (_k : Fin K) : ℝ :=
  max ((μ - 2 * ε) / lam) 0

/-- Definitional expansion of `hdOptW1`. -/
lemma hdOptW1_def (K : ℕ) (μ lam ε : ℝ) (k : Fin K) :
    hdOptW1 K μ lam ε k = max ((μ - 2 * ε) / lam) 0 :=
  rfl

/-- Unique optimal cross-class weight vector `w₂^*` minimizing `hdRobustRisk` on the nonnegative
orthant for `0 ≤ ε < μ / 2`. -/
noncomputable def hdOptW2 (K : ℕ) (μ σ lam ε : ℝ) (_k : Fin K) : ℝ :=
  max ((μ - 2 * ε - σ / √((K : ℝ) * π)) / lam) 0

/-- Definitional expansion of `hdOptW2`. -/
lemma hdOptW2_def (K : ℕ) (μ σ lam ε : ℝ) (k : Fin K) :
    hdOptW2 K μ σ lam ε k = max ((μ - 2 * ε - σ / √((K : ℝ) * π)) / lam) 0 :=
  rfl

/-- Under `K ≥ 1`, `0 < σ`, and `σ < √(K * π) * μ`, `hdThreshold K μ σ` lies in `(0, μ / 2)`. -/
theorem hdThreshold_mem_Ioo {K : ℕ} [NeZero K] {μ σ : ℝ} (hσ_pos : 0 < σ)
    (hσ_lt : σ < √((K : ℝ) * π) * μ) :
    hdThreshold K μ σ ∈ Set.Ioo 0 (μ / 2) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hKpi : 0 < √((K : ℝ) * π) := Real.sqrt_pos.mpr (mul_pos hK pi_pos)
  have hdiv : σ / √((K : ℝ) * π) < μ := (div_lt_iff₀ hKpi).mpr (by linarith)
  have hpos : 0 < σ / √((K : ℝ) * π) := div_pos hσ_pos hKpi
  rw [hdThreshold_def, Set.mem_Ioo]
  constructor <;> linarith

private lemma hd_sum_le_sqrt_mul_norm {K : ℕ} (w : Fin K → ℝ) :
    ∑ k : Fin K, w k ≤ √(K : ℝ) * √(∑ k : Fin K, w k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K)) (fun _ ↦ (1 : ℝ)) w
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsq : (∑ k : Fin K, w k) ^ 2 ≤ (√(K : ℝ) * √(∑ k : Fin K, w k ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K),
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k))]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma hd_const_of_sum_eq_sqrt_mul_norm {K : ℕ} [NeZero K] (w : Fin K → ℝ)
    (heq : ∑ k : Fin K, w k = √(K : ℝ) * √(∑ k : Fin K, w k ^ 2)) :
    ∀ k : Fin K, w k = (∑ j : Fin K, w j) / K := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  set m : ℝ := (∑ j : Fin K, w j) / K
  have hsq : (∑ k : Fin K, w k) ^ 2 = (K : ℝ) * ∑ k : Fin K, w k ^ 2 := by
    have := congrArg (· ^ 2) heq
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K),
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w k))] at this
  have hvar : ∑ k : Fin K, (w k - m) ^ 2 = 0 := by
    have hid : ∑ k : Fin K, (w k - m) ^ 2 =
        (∑ k : Fin K, w k ^ 2) - 2 * m * (∑ k : Fin K, w k) + (K : ℝ) * m ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hid]
    have hK0 : (K : ℝ) ≠ 0 := hK.ne'
    dsimp only [m]
    field_simp [hK0]
    nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w k - m)] at hvar
  intro k
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hvar k (Finset.mem_univ k)))

private lemma hd_quad2_rStar_eq {K : ℕ} [NeZero K] (μ σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ε : ℝ) :
    max (-(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam) 0 =
      √(K : ℝ) * max ((μ - 2 * ε - σ / √((K : ℝ) * π)) / lam) 0 := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hKsqrt : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK
  have hid : -(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam =
      √(K : ℝ) * ((μ - 2 * ε - σ / √((K : ℝ) * π)) / lam) := by
    rw [Real.sqrt_mul hK.le]
    field_simp [hlam.ne', hKsqrt.ne']
    ring
  rw [hid, mul_max_of_nonneg _ _ hKsqrt.le, mul_zero]

private lemma hd_quad2_lower {K : ℕ} (μ σ : ℝ) {lam ε : ℝ} (hlam : 0 < lam)
    (hε_lt : ε < μ / 2) (v : Fin K → ℝ) :
    let a : ℝ := -(μ - 2 * ε) * √(K : ℝ) + σ / √π
    let rStar : ℝ := max (-a / lam) 0
    a * rStar + (lam / 2) * rStar ^ 2 ≤
      (-μ + 2 * ε) * (∑ k : Fin K, v k) + (σ / √π) * √(∑ k : Fin K, v k ^ 2) +
        (lam / 2) * (∑ k : Fin K, v k ^ 2) := by
  intro a rStar
  set r : ℝ := √(∑ k : Fin K, v k ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ∑ k : Fin K, v k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k))
  have hcs : ∑ k : Fin K, v k ≤ √(K : ℝ) * r := hd_sum_le_sqrt_mul_norm v
  have hneg : -μ + 2 * ε < 0 := by linarith
  have hlin : (-μ + 2 * ε) * (√(K : ℝ) * r) ≤ (-μ + 2 * ε) * (∑ k : Fin K, v k) :=
    mul_le_mul_of_nonpos_left hcs hneg.le
  have hq : a * rStar + (lam / 2) * rStar ^ 2 ≤ a * r + (lam / 2) * r ^ 2 :=
    quad1d_opt_le a hlam hr_nonneg
  have hEq : a * r + (lam / 2) * r ^ 2 =
      (-μ + 2 * ε) * (√(K : ℝ) * r) + (σ / √π) * r + (lam / 2) * (∑ k : Fin K, v k ^ 2) := by
    rw [← hr_sq]
    dsimp only [a]
    ring
  linarith

private lemma hd_quad2_opt_val {K : ℕ} [NeZero K] (μ σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (ε : ℝ) :
    let a : ℝ := -(μ - 2 * ε) * √(K : ℝ) + σ / √π
    let rStar : ℝ := max (-a / lam) 0
    (-μ + 2 * ε) * (∑ k : Fin K, hdOptW2 K μ σ lam ε k) +
        (σ / √π) * √(∑ k : Fin K, hdOptW2 K μ σ lam ε k ^ 2) +
        (lam / 2) * (∑ k : Fin K, hdOptW2 K μ σ lam ε k ^ 2) =
      a * rStar + (lam / 2) * rStar ^ 2 := by
  intro a rStar
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set c₂ : ℝ := max ((μ - 2 * ε - σ / √((K : ℝ) * π)) / lam) 0
  have hc₂_nn : 0 ≤ c₂ := le_max_right _ 0
  have hrStar_eq : rStar = √(K : ℝ) * c₂ := hd_quad2_rStar_eq μ σ hlam ε
  have hsum1 : ∑ k : Fin K, hdOptW2 K μ σ lam ε k = (K : ℝ) * c₂ := by
    simp only [hdOptW2_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rfl
  have hsum2 : ∑ k : Fin K, hdOptW2 K μ σ lam ε k ^ 2 = (K : ℝ) * c₂ ^ 2 := by
    simp only [hdOptW2_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rfl
  have hnorm : √(∑ k : Fin K, hdOptW2 K μ σ lam ε k ^ 2) = rStar := by
    rw [hsum2, Real.sqrt_mul hKnn, Real.sqrt_sq hc₂_nn, hrStar_eq]
  have hKs : √(K : ℝ) * √(K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKnn
  rw [hsum1, hnorm, hsum2, hrStar_eq]
  have hident : ∀ y : ℝ,
      (-μ + 2 * ε) * ((K : ℝ) * y) + (σ / √π) * (√(K : ℝ) * y) +
          (lam / 2) * ((K : ℝ) * y ^ 2) =
        (-(μ - 2 * ε) * √(K : ℝ) + σ / √π) * (√(K : ℝ) * y) +
          (lam / 2) * (√(K : ℝ) * y) ^ 2 := by
    intro y
    calc
      (-μ + 2 * ε) * ((K : ℝ) * y) + (σ / √π) * (√(K : ℝ) * y) +
          (lam / 2) * ((K : ℝ) * y ^ 2)
        = (-μ + 2 * ε) * ((√(K : ℝ) * √(K : ℝ)) * y) + (σ / √π) * (√(K : ℝ) * y) +
            (lam / 2) * ((√(K : ℝ) * √(K : ℝ)) * y ^ 2) := by rw [hKs]
      _ = (-(μ - 2 * ε) * √(K : ℝ) + σ / √π) * (√(K : ℝ) * y) +
            (lam / 2) * (√(K : ℝ) * y) ^ 2 := by ring
  exact hident c₂

private lemma hd_quad2_eq_opt_of_val_eq {K : ℕ} [NeZero K] {μ σ lam ε : ℝ} (hlam : 0 < lam)
    (hε_lt : ε < μ / 2) {w₂ : Fin K → ℝ} (hw₂' : ∀ k, 0 ≤ w₂ k)
    (h2_eq :
      (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) + (σ / √π) * √(∑ k : Fin K, w₂ k ^ 2) +
          (lam / 2) * (∑ k : Fin K, w₂ k ^ 2) =
        (-(μ - 2 * ε) * √(K : ℝ) + σ / √π) *
            max (-(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam) 0 +
          (lam / 2) * max (-(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam) 0 ^ 2) :
    w₂ = hdOptW2 K μ σ lam ε := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hKnn : (0 : ℝ) ≤ K := hK.le
  set a : ℝ := -(μ - 2 * ε) * √(K : ℝ) + σ / √π
  set rStar : ℝ := max (-a / lam) 0
  set c₂ : ℝ := max ((μ - 2 * ε - σ / √((K : ℝ) * π)) / lam) 0
  have hrStar_eq : rStar = √(K : ℝ) * c₂ := hd_quad2_rStar_eq μ σ hlam ε
  set r : ℝ := √(∑ k : Fin K, w₂ k ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ∑ k : Fin K, w₂ k ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg (w₂ k))
  have hneg : -μ + 2 * ε < 0 := by linarith
  have hlin : (-μ + 2 * ε) * (√(K : ℝ) * r) ≤ (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) :=
    mul_le_mul_of_nonpos_left (hd_sum_le_sqrt_mul_norm w₂) hneg.le
  have h2_eq' :
      (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) + (σ / √π) * r +
          (lam / 2) * (∑ k : Fin K, w₂ k ^ 2) =
        a * rStar + (lam / 2) * rStar ^ 2 :=
    h2_eq
  have hq_eq : a * r + (lam / 2) * r ^ 2 = a * rStar + (lam / 2) * rStar ^ 2 := by
    have hq_le : a * rStar + (lam / 2) * rStar ^ 2 ≤ a * r + (lam / 2) * r ^ 2 :=
      quad1d_opt_le a hlam hr_nonneg
    have hq_ge : a * r + (lam / 2) * r ^ 2 ≤ a * rStar + (lam / 2) * rStar ^ 2 := by
      rw [← h2_eq', ← hr_sq]
      dsimp only [a]
      linarith
    exact le_antisymm hq_ge hq_le
  have hr_eq : r = rStar := by
    by_contra hne
    exact (quad1d_opt_lt_of_ne a hlam hr_nonneg hne).ne hq_eq.symm
  have hcs_eq : ∑ k : Fin K, w₂ k = √(K : ℝ) * r := by
    have hmul_eq : (-μ + 2 * ε) * (√(K : ℝ) * r) = (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) := by
      have hsum_eq : a * r + (lam / 2) * r ^ 2 =
          (-μ + 2 * ε) * (√(K : ℝ) * r) + (σ / √π) * r + (lam / 2) * (∑ k : Fin K, w₂ k ^ 2) := by
        rw [← hr_sq]
        dsimp only [a]
        ring
      linarith [h2_eq', hq_eq, hsum_eq]
    exact (mul_left_cancel₀ hneg.ne hmul_eq).symm
  have hconst := hd_const_of_sum_eq_sqrt_mul_norm w₂ hcs_eq
  set m : ℝ := (∑ j : Fin K, w₂ j) / K
  have hm_nn : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun j _ ↦ hw₂' j) hKnn
  have hsum_m : ∑ k : Fin K, w₂ k ^ 2 = (K : ℝ) * m ^ 2 := by
    calc
      ∑ k : Fin K, w₂ k ^ 2 = ∑ _k : Fin K, m ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hconst k]
      _ = (K : ℝ) * m ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hKm : √(K : ℝ) * m = √(K : ℝ) * c₂ := by
    calc
      √(K : ℝ) * m = √(K : ℝ) * √(m ^ 2) := by rw [Real.sqrt_sq hm_nn]
      _ = √((K : ℝ) * m ^ 2) := (Real.sqrt_mul hKnn (m ^ 2)).symm
      _ = r := by rw [← hsum_m]
      _ = rStar := hr_eq
      _ = √(K : ℝ) * c₂ := hrStar_eq
  have hm_eq : m = c₂ := mul_left_cancel₀ (Real.sqrt_pos.mpr hK).ne' hKm
  funext k
  rw [hconst k, hm_eq]
  rfl

private lemma isMinOn_hdQuad_iff {K : ℕ} [NeZero K] {μ σ lam ε : ℝ} (hlam : 0 < lam)
    (hε_lt : ε < μ / 2) {w : (Fin K → ℝ) × (Fin K → ℝ)}
    (hw : w ∈ Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
      Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) :
    IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
        (-μ + 2 * ε) * (∑ k : Fin K, p.1 k) + (-μ + 2 * ε) * (∑ k : Fin K, p.2 k) +
          (σ / √π) * √(∑ k : Fin K, p.2 k ^ 2) +
          (lam / 2) * (∑ k : Fin K, p.1 k ^ 2 + ∑ k : Fin K, p.2 k ^ 2))
        (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
          Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) w ↔
      w = (hdOptW1 K μ lam ε, hdOptW2 K μ σ lam ε) := by
  set c₁ : ℝ := max ((μ - 2 * ε) / lam) 0
  have hw₁_opt : ∀ u : Fin K → ℝ, (∀ k, 0 ≤ u k) →
      (∑ k : Fin K, ((-μ + 2 * ε) * c₁ + (lam / 2) * c₁ ^ 2)) ≤
        ∑ k : Fin K, ((-μ + 2 * ε) * u k + (lam / 2) * u k ^ 2) := by
    intro u hu
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hc₁ : c₁ = max (-(-μ + 2 * ε) / lam) 0 := by
      dsimp only [c₁]
      congr 1
      ring
    rw [hc₁]
    exact quad1d_opt_le (-μ + 2 * ε) hlam (hu k)
  have hw₁_opt_eq :
      ∑ k : Fin K, ((-μ + 2 * ε) * hdOptW1 K μ lam ε k + (lam / 2) * hdOptW1 K μ lam ε k ^ 2) =
        ∑ k : Fin K, ((-μ + 2 * ε) * c₁ + (lam / 2) * c₁ ^ 2) :=
    rfl
  have hrew : ∀ u : Fin K → ℝ,
      (-μ + 2 * ε) * (∑ k : Fin K, u k) + (lam / 2) * (∑ k : Fin K, u k ^ 2) =
        ∑ k : Fin K, ((-μ + 2 * ε) * u k + (lam / 2) * u k ^ 2) := by
    intro u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hoptVal := hd_quad2_opt_val (K := K) μ σ hlam ε
  have hmin_opt : IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
        (-μ + 2 * ε) * (∑ k : Fin K, p.1 k) + (-μ + 2 * ε) * (∑ k : Fin K, p.2 k) +
          (σ / √π) * √(∑ k : Fin K, p.2 k ^ 2) +
          (lam / 2) * (∑ k : Fin K, p.1 k ^ 2 + ∑ k : Fin K, p.2 k ^ 2))
      (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
        Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)))
      (hdOptW1 K μ lam ε, hdOptW2 K μ σ lam ε) := by
    refine isMinOn_iff.mpr fun p hp ↦ ?_
    obtain ⟨hp₁, _⟩ := Set.mem_prod.mp hp
    have hp₁' : ∀ k, 0 ≤ p.1 k := fun k ↦ Set.mem_Ici.mp (hp₁ k (Set.mem_univ k))
    have hpart1 :
        (-μ + 2 * ε) * (∑ k : Fin K, hdOptW1 K μ lam ε k) +
            (lam / 2) * (∑ k : Fin K, hdOptW1 K μ lam ε k ^ 2) ≤
          (-μ + 2 * ε) * (∑ k : Fin K, p.1 k) + (lam / 2) * (∑ k : Fin K, p.1 k ^ 2) := by
      rw [hrew, hrew, hw₁_opt_eq]
      exact hw₁_opt p.1 hp₁'
    have hpart2 := hd_quad2_lower μ σ hlam hε_lt p.2
    dsimp only
    linarith
  rcases w with ⟨w₁, w₂⟩
  obtain ⟨hw₁m, hw₂m⟩ := Set.mem_prod.mp hw
  have hw₁' : ∀ k, 0 ≤ w₁ k := fun k ↦ Set.mem_Ici.mp (hw₁m k (Set.mem_univ k))
  have hw₂' : ∀ k, 0 ≤ w₂ k := fun k ↦ Set.mem_Ici.mp (hw₂m k (Set.mem_univ k))
  constructor
  · intro hmin
    have hoptMem : (hdOptW1 K μ lam ε, hdOptW2 K μ σ lam ε) ∈
        Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
          Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) :=
      Set.mem_prod.mpr ⟨fun _ _ ↦ Set.mem_Ici.mpr (le_max_right _ 0),
        fun _ _ ↦ Set.mem_Ici.mpr (le_max_right _ 0)⟩
    have hle := isMinOn_iff.mp hmin (hdOptW1 K μ lam ε, hdOptW2 K μ σ lam ε) hoptMem
    dsimp only at hle
    have h1_le : ∑ k : Fin K, ((-μ + 2 * ε) * c₁ + (lam / 2) * c₁ ^ 2) ≤
        ∑ k : Fin K, ((-μ + 2 * ε) * w₁ k + (lam / 2) * w₁ k ^ 2) := hw₁_opt w₁ hw₁'
    have h2_le := hd_quad2_lower μ σ hlam hε_lt w₂
    have h1_eq : ∑ k : Fin K, ((-μ + 2 * ε) * w₁ k + (lam / 2) * w₁ k ^ 2) =
        ∑ k : Fin K, ((-μ + 2 * ε) * c₁ + (lam / 2) * c₁ ^ 2) := by
      have h1_ge : ∑ k : Fin K, ((-μ + 2 * ε) * w₁ k + (lam / 2) * w₁ k ^ 2) ≤
          ∑ k : Fin K, ((-μ + 2 * ε) * c₁ + (lam / 2) * c₁ ^ 2) := by
        rw [← hw₁_opt_eq, ← hrew, ← hrew]
        linarith
      exact le_antisymm h1_ge h1_le
    have hw₁_eq : w₁ = hdOptW1 K μ lam ε := by
      funext k
      by_contra hne
      rw [hdOptW1_def] at hne
      have hc₁ : c₁ = max (-(-μ + 2 * ε) / lam) 0 := by
        dsimp only [c₁]
        congr 1
        ring
      have hne' : w₁ k ≠ max (-(-μ + 2 * ε) / lam) 0 := by
        rwa [show -(-μ + 2 * ε) / lam = (μ - 2 * ε) / lam by ring]
      have hlt : (-μ + 2 * ε) * c₁ + (lam / 2) * c₁ ^ 2 <
          (-μ + 2 * ε) * w₁ k + (lam / 2) * w₁ k ^ 2 :=
        hc₁ ▸ quad1d_opt_lt_of_ne (-μ + 2 * ε) hlam (hw₁' k) hne'
      have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hc₁ ▸ quad1d_opt_le (-μ + 2 * ε) hlam (hw₁' j))
        ⟨k, Finset.mem_univ k, hlt⟩
      exact hsum_lt.ne h1_eq.symm
    have h2_eq :
        (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) + (σ / √π) * √(∑ k : Fin K, w₂ k ^ 2) +
            (lam / 2) * (∑ k : Fin K, w₂ k ^ 2) =
          (-(μ - 2 * ε) * √(K : ℝ) + σ / √π) *
              max (-(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam) 0 +
            (lam / 2) * max (-(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam) 0 ^ 2 := by
      have h2_ge :
          (-μ + 2 * ε) * (∑ k : Fin K, w₂ k) + (σ / √π) * √(∑ k : Fin K, w₂ k ^ 2) +
              (lam / 2) * (∑ k : Fin K, w₂ k ^ 2) ≤
            (-(μ - 2 * ε) * √(K : ℝ) + σ / √π) *
                max (-(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam) 0 +
               (lam / 2) * max (-(-(μ - 2 * ε) * √(K : ℝ) + σ / √π) / lam) 0 ^ 2 := by
        rw [← hoptVal]
        linarith [h1_le, hrew w₁, hrew (hdOptW1 K μ lam ε), hw₁_opt_eq]
      exact le_antisymm h2_ge h2_le
    exact Prod.ext hw₁_eq (hd_quad2_eq_opt_of_val_eq hlam hε_lt hw₂' h2_eq)
  · intro heq
    rw [heq]
    exact hmin_opt

/-- Exact global minimizer characterization for `hdRobustRisk` on the nonnegative orthant when
`K ≥ 1`, `0 ≤ σ`, `0 < lam`, and `0 ≤ ε < μ / 2`. -/
theorem isMinOn_hdRobustRisk_iff {K : ℕ} [NeZero K] {μ σ lam ε : ℝ} (hσ : 0 ≤ σ)
    (hlam : 0 < lam) (hε₀ : 0 ≤ ε) (hε_lt : ε < μ / 2)
    {w : (Fin K → ℝ) × (Fin K → ℝ)}
    (hw : w ∈ Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
      Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) :
    IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
        hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
          Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) w ↔
      w = (hdOptW1 K μ lam ε, hdOptW2 K μ σ lam ε) := by
  let S := Set.pi Set.univ (fun _ : Fin K ↦ Set.Ici (0 : ℝ)) ×ˢ
    Set.pi Set.univ (fun _ : Fin K ↦ Set.Ici (0 : ℝ))
  let f : (Fin K → ℝ) × (Fin K → ℝ) → ℝ := fun p ↦
    hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2
  let q : (Fin K → ℝ) × (Fin K → ℝ) → ℝ := fun p ↦
    (-μ + 2 * ε) * (∑ k : Fin K, p.1 k) + (-μ + 2 * ε) * (∑ k : Fin K, p.2 k) +
      (σ / √π) * √(∑ k : Fin K, p.2 k ^ 2) +
      (lam / 2) * (∑ k : Fin K, p.1 k ^ 2 + ∑ k : Fin K, p.2 k ^ 2)
  have heqOn : Set.EqOn f q S := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Set.mem_prod.mp hp
    exact hdRobustRisk_eq_std μ hσ lam (fun k ↦ Set.mem_Ici.mp (hp₁ k (Set.mem_univ k)))
      (fun k ↦ Set.mem_Ici.mp (hp₂ k (Set.mem_univ k))) hε₀
  have hmin_iff : IsMinOn f S w ↔ IsMinOn q S w :=
    ⟨fun h ↦ isMinOn_iff.mpr fun p hp ↦
        (heqOn hw).symm.trans_le ((isMinOn_iff.mp h p hp).trans_eq (heqOn hp)),
     fun h ↦ isMinOn_iff.mpr fun p hp ↦
        (heqOn hw).trans_le ((isMinOn_iff.mp h p hp).trans_eq (heqOn hp).symm)⟩
  rw [hmin_iff]
  exact isMinOn_hdQuad_iff hlam hε_lt hw

/-- Higher-dimensional threshold elimination of cross-class features: for any `K ≥ 1`,
`0 < σ < √(K * π) * μ`, and `0 < lam`, there exists `ε₀ ∈ (0, μ / 2)` (`hdThreshold K μ σ`)
such that optimizing `hdRobustRisk` on the nonnegative orthant yields `∀ k, 0 < w₂ k` for
`ε ∈ (0, ε₀)`, `∀ k, w₂ k = 0` for `ε ∈ (ε₀, μ / 2)`, and `∀ k, 0 < w₁ k` for all
`ε ∈ (0, μ / 2)`. -/
theorem hd_train_robust_threshold {K : ℕ} [NeZero K] {μ σ lam : ℝ} (hσ_pos : 0 < σ)
    (hσ_lt : σ < √((K : ℝ) * π) * μ) (hlam : 0 < lam) :
    ∃ ε₀ ∈ Set.Ioo 0 (μ / 2),
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ w₁ w₂ : Fin K → ℝ, (∀ k, 0 ≤ w₁ k) → (∀ k, 0 ≤ w₂ k) →
        IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
            hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
          (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
            Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) (w₁, w₂) → ∀ k, 0 < w₂ k) ∧
      (∀ ε ∈ Set.Ioo ε₀ (μ / 2), ∀ w₁ w₂ : Fin K → ℝ, (∀ k, 0 ≤ w₁ k) → (∀ k, 0 ≤ w₂ k) →
        IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
            hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
          (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
            Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) (w₁, w₂) → ∀ k, w₂ k = 0) ∧
      (∀ ε ∈ Set.Ioo 0 (μ / 2), ∀ w₁ w₂ : Fin K → ℝ, (∀ k, 0 ≤ w₁ k) → (∀ k, 0 ≤ w₂ k) →
        IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
            hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
          (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
            Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) (w₁, w₂) → ∀ k, 0 < w₁ k) := by
  have hmem := hdThreshold_mem_Ioo (K := K) hσ_pos hσ_lt
  refine ⟨hdThreshold K μ σ, hmem, ?_, ?_, ?_⟩
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin k
    have hw := (isMinOn_hdRobustRisk_iff hσ_pos.le hlam hε.1.le (hε.2.trans hmem.2)
      (Set.mem_prod.mpr ⟨fun j _ ↦ Set.mem_Ici.mpr (hw₁ j),
        fun j _ ↦ Set.mem_Ici.mpr (hw₂ j)⟩)).mp hmin
    obtain ⟨_, hw2⟩ := Prod.ext_iff.mp hw
    dsimp only at hw2
    have hlt := hε.2
    rw [hdThreshold_def] at hlt
    rw [hw2, hdOptW2_def]
    exact lt_max_of_lt_left (div_pos (by linarith) hlam)
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin k
    have hε0 : 0 ≤ ε := hmem.1.le.trans hε.1.le
    have hw := (isMinOn_hdRobustRisk_iff hσ_pos.le hlam hε0 hε.2
      (Set.mem_prod.mpr ⟨fun j _ ↦ Set.mem_Ici.mpr (hw₁ j),
        fun j _ ↦ Set.mem_Ici.mpr (hw₂ j)⟩)).mp hmin
    obtain ⟨_, hw2⟩ := Prod.ext_iff.mp hw
    dsimp only at hw2
    have hle := hε.1.le
    rw [hdThreshold_def] at hle
    rw [hw2, hdOptW2_def]
    exact max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le)
  · intro ε hε w₁ w₂ hw₁ hw₂ hmin k
    have hw := (isMinOn_hdRobustRisk_iff hσ_pos.le hlam hε.1.le hε.2
      (Set.mem_prod.mpr ⟨fun j _ ↦ Set.mem_Ici.mpr (hw₁ j),
        fun j _ ↦ Set.mem_Ici.mpr (hw₂ j)⟩)).mp hmin
    obtain ⟨hw1, _⟩ := Prod.ext_iff.mp hw
    dsimp only at hw1
    rw [hw1, hdOptW1_def]
    exact lt_max_of_lt_left (div_pos (by linarith [hε.2]) hlam)

private lemma hd_robustCorrect_event_eq {K : ℕ} {w₁ w₂ : Fin K → ℝ} {ε : ℝ}
    (hw₁ : ∀ k, 0 ≤ w₁ k) (hw₂ : ∀ k, 0 ≤ w₂ k) (hε : 0 ≤ ε) {y y' : Fin 3} (hy : y' ≠ y) :
    {x : HDSample K | ∀ δ ∈ Metric.closedBall (0 : HDSample K) ε,
        hdLogit w₁ w₂ (x + δ) y' < hdLogit w₁ w₂ (x + δ) y} =
      {x : HDSample K | hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε y) y' <
        hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε y) y} := by
  ext x
  constructor
  · intro h
    exact h (hdWorstCasePerturb K ε y) (hdWorstCasePerturb_mem_closedBall K hε y)
  · intro h δ hδ
    rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hδ
    have hdiff_le :
        hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε y) y -
            hdLogit w₁ w₂ (x + hdWorstCasePerturb K ε y) y' ≤
          hdLogit w₁ w₂ (x + δ) y - hdLogit w₁ w₂ (x + δ) y' := by
      rw [hdLogit_sub_eq w₁ w₂ (x + hdWorstCasePerturb K ε y) hy.symm,
        hdLogit_sub_eq w₁ w₂ (x + δ) hy.symm]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_le : ∀ s : FeatureIdx, |δ (k, s)| ≤ ε := fun s ↦ by
        simpa [Real.dist_eq] using hδ (k, s)
      have hE : (x (k, Sum.inl y) + hdWorstCasePerturb K ε y (k, Sum.inl y)) -
            (x (k, Sum.inl y') + hdWorstCasePerturb K ε y (k, Sum.inl y')) ≤
          (x (k, Sum.inl y) + δ (k, Sum.inl y)) - (x (k, Sum.inl y') + δ (k, Sum.inl y')) := by
        have h1 := (abs_le.mp (hk_le (Sum.inl y))).1
        have h2 := (abs_le.mp (hk_le (Sum.inl y'))).2
        simp only [hdWorstCasePerturb_apply, worstCasePerturb_inl, ↓reduceIte, hy]
        linarith
      have hC : (x (k, Sum.inr y') + hdWorstCasePerturb K ε y (k, Sum.inr y')) -
            (x (k, Sum.inr y) + hdWorstCasePerturb K ε y (k, Sum.inr y)) ≤
          (x (k, Sum.inr y') + δ (k, Sum.inr y')) - (x (k, Sum.inr y) + δ (k, Sum.inr y)) := by
        have h1 := (abs_le.mp (hk_le (Sum.inr y'))).1
        have h2 := (abs_le.mp (hk_le (Sum.inr y))).2
        simp only [hdWorstCasePerturb_apply, worstCasePerturb_inr, ↓reduceIte, hy]
        linarith
      exact add_le_add (mul_le_mul_of_nonneg_left hE (hw₁ k))
        (mul_le_mul_of_nonneg_left hC (hw₂ k))
    exact sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr h) hdiff_le)

private lemma hdAdvDist_ray_indepFun {K : ℕ} (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (w₁ : Fin K → ℝ)
    (y y' : Fin 3) :
    IndepFun
      (fun x : HDSample K ↦ ∑ k : Fin K, w₁ k * (x (k, Sum.inl y) - x (k, Sum.inl y')))
      (fun x : HDSample K ↦ ∑ k : Fin K, w₁ k * (x (k, Sum.inr y') - x (k, Sum.inr y)))
      (hdAdvDist K μ v ε y) := by
  let S : Finset (HDFeatureIdx K) :=
    Finset.univ.image (fun k : Fin K ↦ (k, Sum.inl y)) ∪
      Finset.univ.image (fun k : Fin K ↦ (k, Sum.inl y'))
  let T : Finset (HDFeatureIdx K) :=
    Finset.univ.image (fun k : Fin K ↦ (k, Sum.inr y')) ∪
      Finset.univ.image (fun k : Fin K ↦ (k, Sum.inr y))
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hpS hpT
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpS
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpT
    rcases hpS with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hpT with ⟨k₂, h⟩ | ⟨k₂, h⟩ <;>
      cases (Prod.ext_iff.mp h).2
  have hind := (iIndepFun_eval_hdAdvDist K μ v ε y).indepFun_finset S T hdisj
    fun p ↦ measurable_pi_apply p
  let φ : (S → ℝ) → ℝ := fun f ↦ ∑ k : Fin K,
    w₁ k * (f ⟨(k, Sum.inl y), by simp [S]⟩ - f ⟨(k, Sum.inl y'), by simp [S]⟩)
  let ψ : (T → ℝ) → ℝ := fun f ↦ ∑ k : Fin K,
    w₁ k * (f ⟨(k, Sum.inr y'), by simp [T]⟩ - f ⟨(k, Sum.inr y), by simp [T]⟩)
  have hφ : Measurable φ :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_const (a := w₁ k)).mul
        ((measurable_pi_apply (⟨(k, Sum.inl y), by simp [S]⟩ : S)).sub
          (measurable_pi_apply (⟨(k, Sum.inl y'), by simp [S]⟩ : S)))
  have hψ : Measurable ψ :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_const (a := w₁ k)).mul
        ((measurable_pi_apply (⟨(k, Sum.inr y'), by simp [T]⟩ : T)).sub
          (measurable_pi_apply (⟨(k, Sum.inr y), by simp [T]⟩ : T)))
  exact hind.comp hφ hψ

private def nnSqThm (x : ℝ) : ℝ≥0 :=
  ⟨x ^ 2, sq_nonneg x⟩

private lemma hdAdvDist_pair_diff_sum_hasLaw {K : ℕ} (μ : ℝ) (v : ℝ≥0) (ε : ℝ)
    (w₁ : Fin K → ℝ) (y : Fin 3) {s₁ s₂ : FeatureIdx} (hs : s₁ ≠ s₂)
    (hs₁ : advCoordLaw μ v ε y s₁ = gaussianReal (μ - ε) v)
    (hs₂ : advCoordLaw μ v ε y s₂ = gaussianReal ε 0) :
    HasLaw (fun x : HDSample K ↦ ∑ k : Fin K, w₁ k * (x (k, s₁) - x (k, s₂)))
      (gaussianReal ((∑ k : Fin K, w₁ k) * (μ - 2 * ε)) ((∑ k : Fin K, nnSqThm (w₁ k)) * v))
      (hdAdvDist K μ v ε y) := by
  classical
  let S₁ : Finset (HDFeatureIdx K) := Finset.univ.image fun k : Fin K ↦ (k, s₁)
  let S₂ : Finset (HDFeatureIdx K) := Finset.univ.image fun k : Fin K ↦ (k, s₂)
  have hinj₁ : Function.Injective (fun k : Fin K ↦ ((k, s₁) : HDFeatureIdx K)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hinj₂ : Function.Injective (fun k : Fin K ↦ ((k, s₂) : HDFeatureIdx K)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hp₁
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hp₂
    rcases hp₁ with ⟨k₁, rfl⟩
    rcases hp₂ with ⟨k₂, hk₂⟩
    exact hs (Prod.ext_iff.mp hk₂).2.symm
  let a : HDFeatureIdx K → ℝ := fun p ↦
    if p.2 = s₁ then w₁ p.1 else if p.2 = s₂ then -w₁ p.1 else 0
  let m : HDFeatureIdx K → ℝ := fun p ↦ if p.2 = s₁ then μ - ε else ε
  let vs : HDFeatureIdx K → ℝ≥0 := fun p ↦ if p.2 = s₁ then v else 0
  have hlaw : ∀ p ∈ S₁ ∪ S₂,
      HasLaw (fun x : HDSample K ↦ x p) (gaussianReal (m p) (vs p)) (hdAdvDist K μ v ε y) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp₁
      have hl := hasLaw_eval_hdAdvDist K μ v ε y (k, s₁)
      simpa [m, vs, hdAdvCoordLaw_def, hs₁] using hl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp₂
      have hl := hasLaw_eval_hdAdvDist K μ v ε y (k, s₂)
      simpa [m, vs, hdAdvCoordLaw_def, hs₂, hs.symm] using hl
  have hres :
      HasLaw (fun x : HDSample K ↦ ∑ p ∈ S₁ ∪ S₂, a p * x p)
        (gaussianReal (∑ p ∈ S₁ ∪ S₂, a p * m p) (∑ p ∈ S₁ ∪ S₂, nnSqThm (a p) * vs p))
        (hdAdvDist K μ v ε y) :=
    (iIndepFun_eval_hdAdvDist K μ v ε y).hasLaw_finset_sum_mul_gaussianReal (S₁ ∪ S₂) a hlaw
  have hfun : (fun x : HDSample K ↦ ∑ p ∈ S₁ ∪ S₂, a p * x p) =
      fun x : HDSample K ↦ ∑ k : Fin K, w₁ k * (x (k, s₁) - x (k, s₂)) := by
    funext x
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj₂ h)]
    have ha₁ : ∀ k : Fin K, a (k, s₁) = w₁ k := fun k ↦ by simp [a]
    have ha₂ : ∀ k : Fin K, a (k, s₂) = -w₁ k := fun k ↦ by simp [a, hs.symm]
    simp only [ha₁, ha₂, neg_mul, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hmean : ∑ p ∈ S₁ ∪ S₂, a p * m p = (∑ k : Fin K, w₁ k) * (μ - 2 * ε) := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj₂ h)]
    simp only [a, m, ↓reduceIte, hs.symm, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  have hvar : ∑ p ∈ S₁ ∪ S₂, nnSqThm (a p) * vs p = (∑ k : Fin K, nnSqThm (w₁ k)) * v := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj₁ h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj₂ h)]
    have hzero : ∑ k : Fin K, nnSqThm (a (k, s₂)) * vs (k, s₂) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [vs, hs.symm]
    rw [hzero, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [a, vs]
  rwa [hfun, hmean, hvar] at hres

private lemma hdAdvDist_exclusive_sum_hasLaw {K : ℕ} (μ : ℝ) (v : ℝ≥0) (ε : ℝ) (w₁ : Fin K → ℝ)
    {y y' : Fin 3} (hy : y' ≠ y) :
    HasLaw (fun x : HDSample K ↦ ∑ k : Fin K, w₁ k * (x (k, Sum.inl y) - x (k, Sum.inl y')))
      (gaussianReal ((∑ k : Fin K, w₁ k) * (μ - 2 * ε)) ((∑ k : Fin K, nnSqThm (w₁ k)) * v))
      (hdAdvDist K μ v ε y) :=
  hdAdvDist_pair_diff_sum_hasLaw μ v ε w₁ y
    (fun h ↦ hy (Sum.inl.inj h).symm)
    (by simp [advCoordLaw_def])
    (by simp [advCoordLaw_def, hy])

private lemma hdAdvDist_crossClass_sum_hasLaw {K : ℕ} (μ : ℝ) (v : ℝ≥0) (ε : ℝ)
    (w₁ : Fin K → ℝ) {y y' : Fin 3} (hy : y' ≠ y) :
    HasLaw (fun x : HDSample K ↦ ∑ k : Fin K, w₁ k * (x (k, Sum.inr y') - x (k, Sum.inr y)))
      (gaussianReal ((∑ k : Fin K, w₁ k) * (μ - 2 * ε)) ((∑ k : Fin K, nnSqThm (w₁ k)) * v))
      (hdAdvDist K μ v ε y) :=
  hdAdvDist_pair_diff_sum_hasLaw μ v ε w₁ y
    (fun h ↦ hy (Sum.inr.inj h))
    (by simp [advCoordLaw_def, hy])
    (by simp [advCoordLaw_def])

/-- General-variance higher-dimensional pairwise adversarial accuracy monotonicity along any
nonnegative ray `w₂ = t • w₁` (`w₁ ≠ 0`): for `0 < v` and `0 ≤ ε < μ / 2`, pairwise adversarial
accuracy is strictly increasing in `t ∈ Set.Icc 0 1`. -/
theorem hd_robust_acc_ray_strictMonoOn_of_var_pos {K : ℕ} {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    {w₁ : Fin K → ℝ} (hw₁_nn : ∀ k, 0 ≤ w₁ k) (hw₁_pos : ∃ k, 0 < w₁ k) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε_lt : ε < μ / 2) {y y' : Fin 3} (hy : y' ≠ y) :
    StrictMonoOn
      (fun t : ℝ ↦ (hdClassDist K μ v y).real
        {x : HDSample K | ∀ δ ∈ Metric.closedBall (0 : HDSample K) ε,
          hdLogit w₁ (t • w₁) (x + δ) y' < hdLogit w₁ (t • w₁) (x + δ) y})
      (Set.Icc 0 1) := by
  let X : HDSample K → ℝ := fun x ↦
    ∑ k : Fin K, w₁ k * (x (k, Sum.inl y) - x (k, Sum.inl y'))
  let Y : HDSample K → ℝ := fun x ↦
    ∑ k : Fin K, w₁ k * (x (k, Sum.inr y') - x (k, Sum.inr y))
  have hind : IndepFun X Y (hdAdvDist K μ v ε y) := hdAdvDist_ray_indepFun μ v ε w₁ y y'
  have hX : HasLaw X
      (gaussianReal ((∑ k : Fin K, w₁ k) * (μ - 2 * ε)) ((∑ k : Fin K, nnSqThm (w₁ k)) * v))
      (hdAdvDist K μ v ε y) :=
    hdAdvDist_exclusive_sum_hasLaw μ v ε w₁ hy
  have hY : HasLaw Y
      (gaussianReal ((∑ k : Fin K, w₁ k) * (μ - 2 * ε)) ((∑ k : Fin K, nnSqThm (w₁ k)) * v))
      (hdAdvDist K μ v ε y) :=
    hdAdvDist_crossClass_sum_hasLaw μ v ε w₁ hy
  obtain ⟨k₀, hk₀⟩ := hw₁_pos
  have hsum_pos : 0 < ∑ k : Fin K, w₁ k :=
    Finset.sum_pos' (fun k _ ↦ hw₁_nn k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  have hsq_pos : (0 : ℝ≥0) < ∑ k : Fin K, nnSqThm (w₁ k) := by
    rw [← NNReal.coe_pos, NNReal.coe_sum]
    exact Finset.sum_pos' (fun k _ ↦ NNReal.coe_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos hk₀⟩
  have hm : 0 < (∑ k : Fin K, w₁ k) * (μ - 2 * ε) := mul_pos hsum_pos (by linarith)
  have hvar : 0 < (∑ k : Fin K, nnSqThm (w₁ k)) * v := mul_pos hsq_pos hv
  have hmono := hind.strictMonoOn_measureReal_pos_add_smul_gaussianReal hm hvar hX hY
  have hrewrite : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (hdClassDist K μ v y).real
          {x : HDSample K | ∀ δ ∈ Metric.closedBall (0 : HDSample K) ε,
            hdLogit w₁ (t • w₁) (x + δ) y' < hdLogit w₁ (t • w₁) (x + δ) y} =
        (hdAdvDist K μ v ε y).real {x' : HDSample K | 0 < X x' + t * Y x'} := by
    intro t ht
    have htw : ∀ k : Fin K, 0 ≤ (t • w₁) k := fun k ↦ mul_nonneg ht.1 (hw₁_nn k)
    rw [hd_robustCorrect_event_eq hw₁_nn htw hε₀ hy]
    let S : Set (HDSample K) := {x' : HDSample K | 0 < X x' + t * Y x'}
    have hXmeas : Measurable X :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_const (a := w₁ k)).mul
          ((measurable_pi_apply (k, Sum.inl y)).sub (measurable_pi_apply (k, Sum.inl y')))
    have hYmeas : Measurable Y :=
      Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_const (a := w₁ k)).mul
          ((measurable_pi_apply (k, Sum.inr y')).sub (measurable_pi_apply (k, Sum.inr y)))
    have hSmeas : MeasurableSet S :=
      measurableSet_lt measurable_const (hXmeas.add (hYmeas.const_mul t))
    have hpre :
        {x : HDSample K | hdLogit w₁ (t • w₁) (x + hdWorstCasePerturb K ε y) y' <
            hdLogit w₁ (t • w₁) (x + hdWorstCasePerturb K ε y) y} =
          (fun x : HDSample K ↦ x + hdWorstCasePerturb K ε y) ⁻¹' S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, X, Y]
      rw [← sub_pos, hdLogit_sub_eq w₁ (t • w₁) (x + hdWorstCasePerturb K ε y) hy.symm]
      have hsum_split :
          (∑ k : Fin K,
              (w₁ k * ((x + hdWorstCasePerturb K ε y) (k, Sum.inl y) -
                  (x + hdWorstCasePerturb K ε y) (k, Sum.inl y')) +
                (t • w₁) k * ((x + hdWorstCasePerturb K ε y) (k, Sum.inr y') -
                  (x + hdWorstCasePerturb K ε y) (k, Sum.inr y)))) =
            (∑ k : Fin K,
                w₁ k * ((x + hdWorstCasePerturb K ε y) (k, Sum.inl y) -
                  (x + hdWorstCasePerturb K ε y) (k, Sum.inl y'))) +
              t * (∑ k : Fin K,
                w₁ k * ((x + hdWorstCasePerturb K ε y) (k, Sum.inr y') -
                  (x + hdWorstCasePerturb K ε y) (k, Sum.inr y))) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum_split]
    have hshift : Measurable (fun x : HDSample K ↦ x + hdWorstCasePerturb K ε y) :=
      measurable_id.add_const (hdWorstCasePerturb K ε y)
    rw [hpre, ← map_measureReal_apply hshift hSmeas,
      hdAdvDist_eq_map_add_worstCasePerturb K μ v ε y]
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [hrewrite t₁ ht₁, hrewrite t₂ ht₂]
  exact hmono ht₁ ht₂ hlt

/-- Higher-dimensional pairwise adversarial accuracy monotonicity along rays: for `0 < σ`,
nonnegative nonzero `w₁`, and `0 ≤ ε < μ / 2`, pairwise adversarial accuracy is strictly increasing
in `t ∈ Set.Icc 0 1` along `w₂ = t • w₁`. -/
theorem hd_robust_acc_ray_strictMonoOn {K : ℕ} {μ σ : ℝ} (hσ : 0 < σ) {w₁ : Fin K → ℝ}
    (hw₁_nn : ∀ k, 0 ≤ w₁ k) (hw₁_pos : ∃ k, 0 < w₁ k) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε_lt : ε < μ / 2) {y y' : Fin 3} (hy : y' ≠ y) :
    StrictMonoOn
      (fun t : ℝ ↦ (hdClassDist K μ ⟨σ ^ 2, sq_nonneg σ⟩ y).real
        {x : HDSample K | ∀ δ ∈ Metric.closedBall (0 : HDSample K) ε,
          hdLogit w₁ (t • w₁) (x + δ) y' < hdLogit w₁ (t • w₁) (x + δ) y})
      (Set.Icc 0 1) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : 0 < v := NNReal.coe_pos.mp (sq_pos_of_pos hσ)
  exact hd_robust_acc_ray_strictMonoOn_of_var_pos hv hw₁_nn hw₁_pos hε₀ hε_lt hy

/-- Uniform-weight specialization of higher-dimensional pairwise adversarial accuracy monotonicity:
for `K ≥ 1`, `0 < σ`, `0 < c₁`, and `0 ≤ ε < μ / 2`, pairwise adversarial accuracy for uniform
weights `(fun _ ↦ c₁, fun _ ↦ c₂)` is strictly increasing in `c₂ ∈ Set.Icc 0 c₁`. -/
theorem hd_robust_acc_uniform_strictMonoOn {K : ℕ} [NeZero K] {μ σ c₁ ε : ℝ} (hσ : 0 < σ)
    (hc₁ : 0 < c₁) (hε₀ : 0 ≤ ε) (hε_lt : ε < μ / 2) {y y' : Fin 3} (hy : y' ≠ y) :
    StrictMonoOn
      (fun c₂ : ℝ ↦ (hdClassDist K μ ⟨σ ^ 2, sq_nonneg σ⟩ y).real
        {x : HDSample K | ∀ δ ∈ Metric.closedBall (0 : HDSample K) ε,
          hdLogit (fun _ ↦ c₁) (fun _ ↦ c₂) (x + δ) y' <
            hdLogit (fun _ ↦ c₁) (fun _ ↦ c₂) (x + δ) y})
      (Set.Icc 0 c₁) := by
  have hmono := hd_robust_acc_ray_strictMonoOn (K := K) hσ
    (w₁ := fun _ : Fin K ↦ c₁) (fun _ ↦ hc₁.le) ⟨0, hc₁⟩ hε₀ hε_lt hy
  intro c₂ hc₂ c₂' hc₂' hlt
  dsimp only
  have h1 : (fun _ : Fin K ↦ c₂) = (c₂ / c₁) • (fun _ : Fin K ↦ c₁) := by
    funext _
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hc₁.ne']
  have h2 : (fun _ : Fin K ↦ c₂') = (c₂' / c₁) • (fun _ : Fin K ↦ c₁) := by
    funext _
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hc₁.ne']
  rw [h1, h2]
  exact hmono ⟨div_nonneg hc₂.1 hc₁.le, (div_le_one hc₁).mpr hc₂.2⟩
    ⟨div_nonneg hc₂'.1 hc₁.le, (div_le_one hc₁).mpr hc₂'.2⟩
    (div_lt_div_of_pos_right hlt hc₁)

end HighDimTheorems

end Papers.arxiv_2506_05032
