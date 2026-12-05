module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Benjamin Boucher, "From
   Data to Uncertainty Sets: a Machine Learning Approach", arXiv:2503.02173 (v1),
   https://arxiv.org/abs/2503.02173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02173.JensenGap
public import Papers.arxiv_2503_02173.LossUncertainty
public import TauCeti.Analysis.Convex.Conjugate
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Kernel.Condexp

/-!
# Tailored Sub-Gaussian Violation Guarantees for Ellipsoidal Uncertainty Sets (Section 3.2)

Formalization of Section 3.2 (`\label{strong_guarantees}`, Theorem 3.2, `main.tex:460-568`) of
Bertsimas and Boucher (`arXiv:2503.02173v1`), proving out-of-sample probabilistic violation
guarantees for covariate-dependent solutions satisfying a concave robust constraint over an
ML-predicted heteroscedastic ellipsoidal uncertainty set when the conditional response components
are independent sub-Gaussian random variables.

## Main declarations

* `Papers.arxiv_2503_02173.scaledEllipsoidSet`, `exists_dual_vector_of_robust_ellipsoid`:
  heteroscedastic ellipsoidal uncertainty set and dual certificate via geometric Hahn–Banach
  separation and `TauCeti.fenchelConjugate` (`main.tex:464, 494-497`).
* `Papers.arxiv_2503_02173.cond_violation_prob_le_exp`: conditional sub-Gaussian Chernoff
  violation bound (`main.tex:502, 525`), with the repaired strict sub-Gaussianity hypothesis
  $\sigma_i^2 \le \mathrm{Var}(y_i)$ (which together with `HasSubgaussianMGF` enforces
  $\sigma_i^2 = \mathrm{Var}(y_i)$).
* `Papers.arxiv_2503_02173.strong_violation_guarantee_full`,
  `strong_violation_guarantee_lln`: Theorem 3.2 for covariate-dependent
  $\mathcal{F}_X$-measurable decisions
  $x : \Omega \to E$ in both the general finite-$m$ regime and the end-to-end weak law of large
  numbers regime, with the repaired $2\tilde{t}_m$ denominator inside $\varepsilon$
  (`main.tex:469-478, 528-553`).
* `Papers.arxiv_2503_02173.counterexample_unscaled_jensen_gap`: explicit counterexample on `Bool`
  showing the unscaled $\varepsilon(\rho^2 / \tilde{t}_m)$ formula fails while the repaired
  $\varepsilon(\rho^2 / (2\tilde{t}_m))$ bound holds.
* `Papers.arxiv_2503_02173.counterexample_cond_bound_asymmetric_bernoulli`: explicit
  counterexample on `Bool` showing that without strict sub-Gaussianity ($\sigma_i^2 =
  \mathrm{Var}(y_i)$), the conditional bound `main.tex:525` fails for an asymmetric Bernoulli
  response.
* `Papers.arxiv_2503_02173.counterexample_regression_conjugate_table_and_inequality0`: explicit
  counterexamples for the multiplicative $\rho u$ scaling in `(\ref{inequality0})` (`main.tex:316`)
  and the omitted linear shifts in Table 2 (`main.tex:336-342`).

## Axioms

All declarations in this file depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2503_02173

public section

open scoped MeasureTheory ProbabilityTheory ENNReal Matrix
open MeasureTheory ProbabilityTheory Set

/-! ### Concave robust counterpart & conditional sub-Gaussian Chernoff bound (`main.tex:493-526`) -/

/-- Heteroscedastic ML-predicted ellipsoidal uncertainty set (`main.tex:464`):
$\mathcal{U} = \{\hat{y} + \mathrm{diag}(\hat{\sigma}) \zeta : \|\zeta\|_2 \le \rho\}$. -/
@[expose] def scaledEllipsoidSet {m : ℕ} (ŷ σhat : Fin m → ℝ) (ρ : ℝ) : Set (Fin m → ℝ) :=
  (fun ζ ↦ fun i ↦ ŷ i + σhat i * ζ i) '' {ζ : Fin m → ℝ | ∑ i, ζ i ^ 2 ≤ ρ ^ 2}

/-- Definitional unfolding of `scaledEllipsoidSet`. -/
theorem scaledEllipsoidSet_def {m : ℕ} (ŷ σhat : Fin m → ℝ) (ρ : ℝ) :
    scaledEllipsoidSet ŷ σhat ρ =
      (fun ζ ↦ fun i ↦ ŷ i + σhat i * ζ i) '' {ζ : Fin m → ℝ | ∑ i, ζ i ^ 2 ≤ ρ ^ 2} := rfl

private lemma convex_ball_sq_le {m : ℕ} (ρ : ℝ) :
    Convex ℝ {ζ : Fin m → ℝ | ∑ i, ζ i ^ 2 ≤ ρ ^ 2} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc ∑ i, (a * x i + b * y i) ^ 2
      ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiff : 0 ≤ a * b * (x i - y i) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        have hid : (a * x i + b * y i) ^ 2 =
            (a + b) * (a * x i ^ 2 + b * y i ^ 2) - a * b * (x i - y i) ^ 2 := by ring
        rw [hid, hab, one_mul]; linarith
    _ = a * (∑ i, x i ^ 2) + b * (∑ i, y i ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * ρ ^ 2 + b * ρ ^ 2 := by gcongr
    _ = ρ ^ 2 := by linear_combination ρ ^ 2 * hab

private lemma convex_scaledEllipsoidSet {m : ℕ} (ŷ σhat : Fin m → ℝ) (ρ : ℝ) :
    Convex ℝ (scaledEllipsoidSet ŷ σhat ρ) := by
  rintro _ ⟨ζ₁, hζ₁, rfl⟩ _ ⟨ζ₂, hζ₂, rfl⟩ a b ha hb hab
  refine ⟨a • ζ₁ + b • ζ₂, convex_ball_sq_le ρ hζ₁ hζ₂ ha hb hab, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -ŷ i * hab

private lemma exists_ball_subset_scaledEllipsoidSet {m : ℕ} (ŷ σhat : Fin m → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (hσ : ∀ i, 0 < σhat i) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball ŷ δ ⊆ scaledEllipsoidSet ŷ σhat ρ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
    exact ⟨0, by simp [sq_nonneg], funext fun i ↦ Fin.elim0 i⟩
  · have hm : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let σmin := Finset.univ.inf' hm σhat
    have hσmin_pos : 0 < σmin := by
      rw [Finset.lt_inf'_iff]
      exact fun i _ ↦ hσ i
    let δ := ρ * σmin / ((m : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos] at hx
    let ζ : Fin m → ℝ := fun i ↦ (x i - ŷ i) / σhat i
    refine ⟨ζ, ?_, funext fun i ↦ ?_⟩
    · simp only [mem_ofPred_eq]
      have hterm (i : Fin m) : ζ i ^ 2 ≤ (ρ / ((m : ℝ) + 1)) ^ 2 := by
        have habs : |ζ i| ≤ ρ / ((m : ℝ) + 1) := by
          dsimp only [ζ]
          rw [abs_div, abs_of_pos (hσ i), div_le_iff₀ (hσ i)]
          calc |x i - ŷ i| = dist (x i) (ŷ i) := Real.dist_eq _ _
            _ ≤ δ := le_of_lt (hx i)
            _ = ρ / ((m : ℝ) + 1) * σmin := by dsimp [δ]; ring
            _ ≤ ρ / ((m : ℝ) + 1) * σhat i :=
                mul_le_mul_of_nonneg_left (Finset.inf'_le σhat (Finset.mem_univ i))
                  (by positivity)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ i, ζ i ^ 2 ≤ ∑ _i : Fin m, (ρ / ((m : ℝ) + 1)) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (m : ℝ) * (ρ / ((m : ℝ) + 1)) ^ 2 := by simp
        _ ≤ 1 * ρ ^ 2 := by
            rw [div_pow, ← mul_div_assoc]
            have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have hdiv : (m : ℝ) * ρ ^ 2 / ((m : ℝ) + 1) ^ 2 ≤ ρ ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg ρ]
            linarith
        _ = ρ ^ 2 := one_mul _
    · dsimp only [ζ]
      rw [mul_div_cancel₀ _ (hσ i).ne', add_sub_cancel]

private lemma combo_mem_interior_of_ball {m : ℕ} {U : Set (Fin m → ℝ)} (hU : Convex ℝ U)
    {ŷ y : Fin m → ℝ} {δ : ℝ} (hδ : 0 < δ) (hball : Metric.ball ŷ δ ⊆ U) (hy : y ∈ U)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) • ŷ + θ • y ∈ interior U := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  refine mem_interior_iff_mem_nhds.2
    (Filter.mem_of_superset (Metric.ball_mem_nhds _ (mul_pos h1θ hδ)) fun z hz ↦ ?_)
  let w : Fin m → ℝ := ŷ + (1 - θ)⁻¹ • (z - ((1 - θ) • ŷ + θ • y))
  have hw_ball : w ∈ Metric.ball ŷ δ := by
    rw [Metric.mem_ball] at hz ⊢
    rw [dist_eq_norm, show w - ŷ = (1 - θ)⁻¹ • (z - ((1 - θ) • ŷ + θ • y)) by
      dsimp only [w]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1θ),
      ← dist_eq_norm]
    calc (1 - θ)⁻¹ * dist z ((1 - θ) • ŷ + θ • y)
        < (1 - θ)⁻¹ * ((1 - θ) * δ) := mul_lt_mul_of_pos_left hz (inv_pos.2 h1θ)
      _ = δ := inv_mul_cancel_left₀ h1θ.ne' δ
  have hz_eq : (1 - θ) • w + θ • y = z := by
    ext i
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1θ.ne']
    ring
  rw [← hz_eq]
  exact hU (hball hw_ball) hy h1θ.le hθ0 (by ring)

/-- Dual vector certificate for a concave robust constraint over `scaledEllipsoidSet` via
geometric Hahn–Banach separation and `TauCeti.fenchelConjugate` (`main.tex:494-497`). -/
theorem exists_dual_vector_of_robust_ellipsoid {m : ℕ}
    {g_x : (Fin m → ℝ) → ℝ} {domA : Set (Fin m → ℝ)} {ŷ σhat : Fin m → ℝ} {ρ : ℝ}
    (hdom_sub : scaledEllipsoidSet ŷ σhat ρ ⊆ domA)
    (hg : ConcaveOn ℝ domA g_x)
    (hri : ŷ ∈ intrinsicInterior ℝ domA)
    (hρ : 0 < ρ) (hσ : ∀ i, 0 < σhat i)
    (hrob : ∀ y ∈ scaledEllipsoidSet ŷ σhat ρ, g_x y ≤ 0) :
    ∃ v : Fin m → ℝ,
      let c_conj : ℝ := (-TauCeti.fenchelConjugate
        (dotProductBilin ℝ ℝ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ)
        (fun y ↦ by classical exact if y ∈ domA then ((-g_x y : ℝ) : EReal) else ⊤) (-v)).toReal
      ((∑ i, ŷ i * v i) + ρ * Real.sqrt (∑ i, (σhat i * v i) ^ 2) - c_conj ≤ 0) ∧
      (∀ y ∈ domA, g_x y ≤ (∑ i, y i * v i) - c_conj) := by
  classical
  let U := scaledEllipsoidSet ŷ σhat ρ
  have hU_conv : Convex ℝ U := convex_scaledEllipsoidSet ŷ σhat ρ
  obtain ⟨δ, hδ_pos, hball⟩ := exists_ball_subset_scaledEllipsoidSet ŷ σhat hρ hσ
  have hŷ_int : ŷ ∈ interior U :=
    mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds ŷ hδ_pos) hball)
  let S : Set ((Fin m → ℝ) × ℝ) := interior U ×ˢ Ioi 0
  let T : Set ((Fin m → ℝ) × ℝ) := {p | p.1 ∈ domA ∧ p.2 ≤ g_x p.1}
  have hS_conv : Convex ℝ S := hU_conv.interior.prod (convex_Ioi 0)
  have hS_open : IsOpen S := isOpen_interior.prod isOpen_Ioi
  have hT_conv : Convex ℝ T := by
    rintro ⟨x₁, t₁⟩ ⟨hx₁, ht₁⟩ ⟨x₂, t₂⟩ ⟨hx₂, ht₂⟩ a b ha hb hab
    refine ⟨hg.1 hx₁ hx₂ ha hb hab, ?_⟩
    calc a * t₁ + b * t₂ ≤ a * g_x x₁ + b * g_x x₂ := by gcongr
      _ ≤ g_x (a • x₁ + b • x₂) := hg.2 hx₁ hx₂ ha hb hab
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro ⟨y, t⟩ ⟨hy_int, ht_pos⟩ ⟨_, ht_le⟩
    have hgy : g_x y ≤ 0 := hrob y (interior_subset hy_int)
    exact not_lt.2 (ht_le.trans hgy) ht_pos
  obtain ⟨φ, u, hS_lt, hT_ge⟩ := geometric_hahn_banach_open hS_conv hS_open hT_conv hdisj
  let w : Fin m → ℝ := fun i ↦ φ (Pi.single i 1, 0)
  let α : ℝ := φ (0, 1)
  have hφ_apply (y : Fin m → ℝ) (t : ℝ) : φ (y, t) = (∑ i, y i * w i) + α * t := by
    have hdecomp : (y, t) = (∑ i : Fin m, y i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
        t • ((0 : Fin m → ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · ext i
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm t α]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hα_neg : α < 0 := by
    have hα_le : α ≤ 0 := by
      by_contra hα_pos
      push Not at hα_pos
      let t : ℝ := (|u - ∑ i, ŷ i * w i| + 1) / α
      have ht_pos : 0 < t := by positivity
      have hlt := hS_lt (ŷ, t) ⟨hŷ_int, ht_pos⟩
      rw [hφ_apply] at hlt
      have hαt : α * t = |u - ∑ i, ŷ i * w i| + 1 := mul_div_cancel₀ _ hα_pos.ne'
      linarith [le_abs_self (u - ∑ i, ŷ i * w i)]
    refine lt_of_le_of_ne hα_le fun hα0 ↦ ?_
    have hlt := hS_lt (ŷ, 1) ⟨hŷ_int, zero_lt_one⟩
    have hge := hT_ge (ŷ, g_x ŷ) ⟨hdom_sub (interior_subset hŷ_int), le_rfl⟩
    rw [hφ_apply, hα0, zero_mul, add_zero] at hlt hge
    linarith
  let β : ℝ := -α
  have hβ_pos : 0 < β := neg_pos.2 hα_neg
  let v : Fin m → ℝ := fun i ↦ w i / β
  let c : ℝ := u / β
  have hv_dom (y : Fin m → ℝ) (hy : y ∈ domA) : g_x y ≤ (∑ i, y i * v i) - c := by
    have hge := hT_ge (y, g_x y) ⟨hy, le_rfl⟩
    rw [hφ_apply] at hge
    have hsum : ∑ i, y i * w i = β * ∑ i, y i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v]
      field_simp [hβ_pos.ne']
    have hdiv : u / β ≤ (∑ i, y i * v i) - g_x y := by
      rw [div_le_iff₀ hβ_pos]
      have : α = -β := by dsimp [β]; ring
      rw [hsum, this] at hge
      linarith
    dsimp only [c]
    linarith
  have hv_int (y : Fin m → ℝ) (hy : y ∈ interior U) : ∑ i, y i * v i ≤ c := by
    by_contra hgt
    push Not at hgt
    let t : ℝ := ((∑ i, y i * v i) - c) / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have hlt := hS_lt (y, t) ⟨hy, ht_pos⟩
    rw [hφ_apply] at hlt
    have hsum : ∑ i, y i * w i = β * ∑ i, y i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [v]
      field_simp [hβ_pos.ne']
    have hu_eq : u = β * c := by dsimp only [c]; field_simp [hβ_pos.ne']
    have hα_eq : α = -β := by dsimp [β]; ring
    rw [hsum, hα_eq, hu_eq] at hlt
    have hlt' : β * ((∑ i, y i * v i) - t - c) < 0 := by linarith
    have hpos' : 0 < β * ((∑ i, y i * v i) - t - c) := by
      apply mul_pos hβ_pos
      dsimp only [t]
      linarith
    linarith
  have hv_U (y : Fin m → ℝ) (hy : y ∈ U) : ∑ i, y i * v i ≤ c := by
    by_contra hgt
    push Not at hgt
    let A := ∑ i, ŷ i * v i
    let B := ∑ i, y i * v i
    have hA_le : A ≤ c := hv_int ŷ hŷ_int
    have hBA_pos : 0 < B - A := by linarith
    let ε : ℝ := min (1 / 2) ((B - c) / (2 * (B - A)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_ratio : ε ≤ (B - c) / (2 * (B - A)) := min_le_right _ _
    let θ : ℝ := 1 - ε
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ1 : θ < 1 := by dsimp only [θ]; linarith
    have hmem := combo_mem_interior_of_ball hU_conv hδ_pos hball hy hθ0 hθ1
    have hle := hv_int _ hmem
    have hlin : ∑ i, ((1 - θ) • ŷ + θ • y) i * v i = ε * A + (1 - ε) * B := by
      have h1 : 1 - θ = ε := by dsimp [θ]; ring
      rw [h1]
      calc ∑ i, (ε * ŷ i + (1 - ε) * y i) * v i
          = ∑ i, (ε * (ŷ i * v i) + (1 - ε) * (y i * v i)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i, ε * (ŷ i * v i)) + ∑ i, (1 - ε) * (y i * v i) := Finset.sum_add_distrib
        _ = ε * A + (1 - ε) * B := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlin] at hle
    have hmul : ε * (B - A) ≤ (B - c) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hε_le_ratio hBA_pos.le
      have h2 : (B - c) / (2 * (B - A)) * (B - A) = (B - c) / 2 := by
        field_simp [hBA_pos.ne']
      linarith
    linarith
  have hsupport : (∑ i, ŷ i * v i) + ρ * Real.sqrt (∑ i, (σhat i * v i) ^ 2) ≤ c := by
    set S_v := Real.sqrt (∑ i, (σhat i * v i) ^ 2)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i, (σhat i * v i) ^ 2)) with hS0 | hS_pos
    · have hŷ_U : ŷ ∈ U := interior_subset hŷ_int
      have hle := hv_U ŷ hŷ_U
      rw [show S_v = 0 from hS0.symm, mul_zero, add_zero]
      exact hle
    · let ζ : Fin m → ℝ := fun i ↦ (ρ / S_v) * (σhat i * v i)
      have hS_sq : S_v ^ 2 = ∑ i, (σhat i * v i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hζ_mem : ∑ i, ζ i ^ 2 ≤ ρ ^ 2 := by
        dsimp only [ζ]
        refine le_of_eq ?_
        calc ∑ i, ((ρ / S_v) * (σhat i * v i)) ^ 2
            = (ρ / S_v) ^ 2 * ∑ i, (σhat i * v i) ^ 2 := by
              simp_rw [mul_pow]; rw [← Finset.mul_sum]
          _ = (ρ / S_v) ^ 2 * S_v ^ 2 := by rw [hS_sq]
          _ = ρ ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hS_pos.ne')]
      have hy_mem : (fun i ↦ ŷ i + σhat i * ζ i) ∈ U := ⟨ζ, hζ_mem, rfl⟩
      have hle := hv_U _ hy_mem
      have heval : ∑ i, (ŷ i + σhat i * ζ i) * v i = (∑ i, ŷ i * v i) + ρ * S_v := by
        calc ∑ i, (ŷ i + σhat i * ζ i) * v i
            = (∑ i, ŷ i * v i) + ∑ i, (ρ / S_v) * (σhat i * v i) ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [ζ]; ring
          _ = (∑ i, ŷ i * v i) + (ρ / S_v) * ∑ i, (σhat i * v i) ^ 2 := by
              rw [← Finset.mul_sum]
          _ = (∑ i, ŷ i * v i) + (ρ / S_v) * S_v ^ 2 := by rw [hS_sq]
          _ = (∑ i, ŷ i * v i) + ρ * S_v := by
              rw [sq, ← mul_assoc, div_mul_cancel₀ _ hS_pos.ne']
      linarith
  let B : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ
  let f : (Fin m → ℝ) → EReal :=
    fun y ↦ by classical exact if y ∈ domA then ((-g_x y : ℝ) : EReal) else ⊤
  let F : EReal := TauCeti.fenchelConjugate B f (-v)
  have hB_apply (y : Fin m → ℝ) : B y (-v) = -(∑ i, y i * v i) := by
    change dotProduct y (-v) = -(∑ i, y i * v i)
    simp [dotProduct, Finset.sum_neg_distrib]
  have hF_le : F ≤ ((-c : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le B fun y ↦ ?_
    by_cases hy : y ∈ domA
    · simp only [f, hy, ↓reduceIte, hB_apply]
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hv_dom y hy]
    · simp [f, hy]
  have hF_ne_bot : F ≠ ⊥ := by
    refine TauCeti.fenchelConjugate_ne_bot B (x := ŷ) ?_ (-v)
    simp [f, intrinsicInterior_subset hri]
  have hF_ne_top : F ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hF_le
  have hF_coe : ((F.toReal : ℝ) : EReal) = F := EReal.coe_toReal hF_ne_top hF_ne_bot
  have hF_toReal_le : F.toReal ≤ -c := by
    rw [← EReal.coe_le_coe_iff, hF_coe]
    exact hF_le
  have hc_conj_eq : (-F).toReal = -F.toReal := by
    conv_lhs => rw [← hF_coe]
    rw [← EReal.coe_neg, EReal.toReal_coe]
  refine ⟨v, ?_, fun y hy ↦ ?_⟩
  · change (∑ i, ŷ i * v i) + ρ * Real.sqrt (∑ i, (σhat i * v i) ^ 2) - (-F).toReal ≤ 0
    rw [hc_conj_eq]
    linarith
  · change g_x y ≤ (∑ i, y i * v i) - (-F).toReal
    have hsub : ((B y (-v) : ℝ) : EReal) - f y ≤ F :=
      TauCeti.sub_le_fenchelConjugate B f y (-v)
    simp only [f, hy, ↓reduceIte, hB_apply] at hsub
    rw [← EReal.coe_sub, ← hF_coe, EReal.coe_le_coe_iff] at hsub
    rw [hc_conj_eq]
    linarith

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} (h : A ≤ᵐ[P] B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (MeasureTheory.measure_mono_ae h)

/-- Conditional sub-Gaussian violation bound (`main.tex:502, 525`): for independent
sub-Gaussian response components with conditional means $\bar{y}_i$, variance proxies $\sigma_i^2$
satisfying `hvar` ($\sigma_i^2 \le \mathrm{Var}(y_i)$, which combined with `HasSubgaussianMGF`
enforces strict sub-Gaussianity $\sigma_i^2 = \mathrm{Var}(y_i)$, repairing the unstated
$\mathrm{Var}(y_i) = \sigma_i^2$ assumption in `main.tex:512, 525`; see
`counterexample_cond_bound_asymmetric_bernoulli`), and conditional normalized MSE
$L_{\mathrm{cond}, i} = \mathbb{E}[((y_i - \hat{y}_i)/\hat{\sigma}_i)^2]$,
$$\mathbb{P}(g_x(y) > 0) \le
\exp\left(-\frac{1}{2}
\frac{\rho^2 - \sum_i L_{\mathrm{cond}, i}}{\max_j L_{\mathrm{cond}, j}}\right).$$ -/
theorem cond_violation_prob_le_exp {m : ℕ} (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g_x : (Fin m → ℝ) → ℝ} {domA : Set (Fin m → ℝ)}
    {y : Fin m → Ω → ℝ} {ŷ σhat ybar σ : Fin m → ℝ} {ρ : ℝ}
    (hdom_sub : scaledEllipsoidSet ŷ σhat ρ ⊆ domA)
    (hg : ConcaveOn ℝ domA g_x)
    (hri : ŷ ∈ intrinsicInterior ℝ domA)
    (hρ : 0 < ρ) (hσhat : ∀ i, 0 < σhat i) (hσ : ∀ i, 0 < σ i)
    (hrob : ∀ y' ∈ scaledEllipsoidSet ŷ σhat ρ, g_x y' ≤ 0)
    (hy_dom : ∀ᵐ ω ∂P, (fun i ↦ y i ω) ∈ domA)
    (hindep : iIndepFun y P)
    (hsubG : ∀ i, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ y i ω - ybar i)
      ⟨σ i ^ 2, sq_nonneg (σ i)⟩ P)
    (hybar : ∀ i, ybar i = ∫ ω, y i ω ∂P)
    (hvar : ∀ i, σ i ^ 2 ≤ ∫ ω, (y i ω - ybar i) ^ 2 ∂P)
    (hL_pos : ∀ i, 0 < ∫ ω, ((y i ω - ŷ i) / σhat i) ^ 2 ∂P)
    (hL_sum : ∑ i, (∫ ω, ((y i ω - ŷ i) / σhat i) ^ 2 ∂P) ≤ ρ ^ 2) :
    P.real {ω | 0 < g_x (fun i ↦ y i ω)} ≤
      Real.exp (-1 / 2 * ((ρ ^ 2 - ∑ i, ∫ ω, ((y i ω - ŷ i) / σhat i) ^ 2 ∂P) /
        Finset.univ.sup' hm (fun i ↦ ∫ ω, ((y i ω - ŷ i) / σhat i) ^ 2 ∂P))) := by
  let Lc : Fin m → ℝ := fun i ↦ ∫ ω, ((y i ω - ŷ i) / σhat i) ^ 2 ∂P
  obtain ⟨v, hv_dual, hv_lin⟩ :=
    exists_dual_vector_of_robust_ellipsoid hdom_sub hg hri hρ hσhat hrob
  have hy_memLp2 (i : Fin m) : MemLp (fun ω ↦ y i ω - ybar i) 2 P :=
    (hsubG i).memLp 2
  have hbias_identity (i : Fin m) :
      ((ŷ i - ybar i) / σ i) ^ 2 ≤ (σhat i / σ i) ^ 2 * Lc i - 1 := by
    have hint1 : Integrable (fun ω ↦ (y i ω - ybar i) ^ 2) P :=
      (hy_memLp2 i).integrable_sq
    have hint2 : Integrable (fun ω ↦ 2 * (ybar i - ŷ i) * (y i ω - ybar i)) P :=
      ((hy_memLp2 i).integrable one_le_two).const_mul _
    have hint3 : Integrable (fun _ : Ω ↦ (ybar i - ŷ i) ^ 2) P := integrable_const _
    have hmean0 : ∫ ω, (y i ω - ybar i) ∂P = 0 := by
      have hy_int : Integrable (y i) P := by
        convert ((hy_memLp2 i).integrable one_le_two).add (integrable_const (ybar i) (μ := P))
          using 1
        ext ω; dsimp only [Pi.add_apply]; ring
      have hsub := integral_sub hy_int (integrable_const (ybar i) (μ := P))
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul, ← hybar i, sub_self] at hsub
      exact hsub
    have hdecomp : ∫ ω, (y i ω - ŷ i) ^ 2 ∂P =
        (∫ ω, (y i ω - ybar i) ^ 2 ∂P) + (ybar i - ŷ i) ^ 2 := by
      have hfn : (fun ω ↦ (y i ω - ŷ i) ^ 2) =
          fun ω ↦ ((y i ω - ybar i) ^ 2 + 2 * (ybar i - ŷ i) * (y i ω - ybar i)) +
            (ybar i - ŷ i) ^ 2 := by
        ext ω; ring
      have hint12 : Integrable
          (fun ω ↦ (y i ω - ybar i) ^ 2 + 2 * (ybar i - ŷ i) * (y i ω - ybar i)) P :=
        hint1.add hint2
      rw [hfn, integral_add hint12 hint3, integral_add hint1 hint2,
        integral_const_mul, hmean0, mul_zero, add_zero, integral_const, smul_eq_mul,
        probReal_univ, one_mul]
    have hLc_eq : Lc i = ((∫ ω, (y i ω - ybar i) ^ 2 ∂P) + (ybar i - ŷ i) ^ 2) / σhat i ^ 2 := by
      dsimp only [Lc]
      simp_rw [div_pow]
      rw [integral_div, hdecomp]
    rw [hLc_eq, div_pow, div_pow]
    have hσhat_ne : σhat i ≠ 0 := (hσhat i).ne'
    have hσ_ne : σ i ≠ 0 := (hσ i).ne'
    have hmul : (σhat i ^ 2 / σ i ^ 2) *
        (((∫ ω, (y i ω - ybar i) ^ 2 ∂P) + (ybar i - ŷ i) ^ 2) / σhat i ^ 2) =
        ((∫ ω, (y i ω - ybar i) ^ 2 ∂P) + (ybar i - ŷ i) ^ 2) / σ i ^ 2 := by
      field_simp [hσhat_ne, hσ_ne]
    rw [hmul, le_sub_iff_add_le, add_comm, one_add_div (pow_ne_zero 2 hσ_ne),
      div_le_div_iff_of_pos_right (pow_pos (hσ i) 2)]
    linarith [hvar i, show (ŷ i - ybar i) ^ 2 = (ybar i - ŷ i) ^ 2 by ring]
  have huc_ge (i : Fin m) : 1 ≤ (σhat i / σ i) ^ 2 * Lc i := by
    linarith [hbias_identity i, sq_nonneg ((ŷ i - ybar i) / σ i)]
  have hbias_sqrt (i : Fin m) :
      |ŷ i - ybar i| / σ i ≤ Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) := by
    calc |ŷ i - ybar i| / σ i = |ŷ i - ybar i| / |σ i| := by rw [abs_of_pos (hσ i)]
      _ = |(ŷ i - ybar i) / σ i| := (abs_div _ _).symm
      _ = Real.sqrt (((ŷ i - ybar i) / σ i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) := Real.sqrt_le_sqrt (hbias_identity i)
  let ε := ρ * Real.sqrt (∑ i, (σhat i * v i) ^ 2) + ∑ i, (ŷ i - ybar i) * v i
  have hevent_sub : {ω | 0 < g_x (fun i ↦ y i ω)} ≤ᵐ[P]
      {ω | ε ≤ ∑ i, v i * (y i ω - ybar i)} := by
    filter_upwards [hy_dom] with ω hω hg_pos
    change 0 < g_x (fun i ↦ y i ω) at hg_pos
    have h1 := hv_lin (fun i ↦ y i ω) hω
    have hsum_id : (∑ i, y i ω * v i) =
        (∑ i, ŷ i * v i) + (∑ i, (ybar i - ŷ i) * v i) + ∑ i, v i * (y i ω - ybar i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_neg : ∑ i, (ŷ i - ybar i) * v i = -(∑ i, (ybar i - ŷ i) * v i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [ε]
    linarith
  by_cases hv0 : v = 0
  · have hnonpos : ∀ᵐ ω ∂P, g_x (fun i ↦ y i ω) ≤ 0 := by
      filter_upwards [hy_dom] with ω hω
      have h1 := hv_lin (fun i ↦ y i ω) hω
      simp only [hv0, Pi.zero_apply, mul_zero, sq, Finset.sum_const_zero, zero_add,
        Real.sqrt_zero] at hv_dual h1
      linarith
    have hevent_empty : {ω | 0 < g_x (fun i ↦ y i ω)} ≤ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hnonpos] with ω hω hg_pos
      exact absurd hg_pos (not_lt.2 hω)
    have hnull : P.real {ω | 0 < g_x (fun i ↦ y i ω)} = 0 := by
      have hle := measureReal_mono_ae hevent_empty
      rw [measureReal_empty] at hle
      exact le_antisymm hle measureReal_nonneg
    rw [hnull]
    exact Real.exp_nonneg _
  · have hv_ex : ∃ i₀, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    let Sσv := Real.sqrt (∑ i, (σ i * v i) ^ 2)
    have hSσv_pos : 0 < Sσv := by
      obtain ⟨i₀, hi₀⟩ := hv_ex
      rw [Real.sqrt_pos]
      have hterm : 0 < (σ i₀ * v i₀) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (hσ i₀).ne' hi₀)
      exact lt_of_lt_of_le hterm
        (Finset.single_le_sum (f := fun i ↦ (σ i * v i) ^ 2) (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀))
    let α : Fin m → ℝ := fun i ↦ |σ i * v i| / Sσv
    have hα_nonneg (i : Fin m) : 0 ≤ α i := by dsimp [α]; positivity
    have hα_sum : ∑ i, α i ^ 2 = 1 := by
      dsimp only [α]
      simp_rw [div_pow, sq_abs]
      rw [← Finset.sum_div, div_eq_one_iff_eq (pow_ne_zero 2 hSσv_pos.ne')]
      exact (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
    have hε_factor :
        Sσv * (ρ * Real.sqrt (∑ i, (σhat i / σ i) ^ 2 * α i ^ 2) -
          ∑ i, α i * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1)) ≤ ε := by
      have hterm1 : Sσv * Real.sqrt (∑ i, (σhat i / σ i) ^ 2 * α i ^ 2) =
          Real.sqrt (∑ i, (σhat i * v i) ^ 2) := by
        have hsum_eq : ∑ i, (σhat i / σ i) ^ 2 * α i ^ 2 =
            (∑ i, (σhat i * v i) ^ 2) / Sσv ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [α]
          rw [div_pow, div_pow, sq_abs]
          field_simp [(hσ i).ne', hSσv_pos.ne']
        rw [hsum_eq, Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Real.sqrt_sq (le_of_lt hSσv_pos), mul_div_cancel₀ _ hSσv_pos.ne']
      have hterm2 : Sσv * ∑ i, α i * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) =
          ∑ i, |σ i * v i| * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [α]
        rw [← mul_assoc, mul_div_cancel₀ _ hSσv_pos.ne']
      have hbias_sum : ∑ i, (ŷ i - ybar i) * v i ≥
          -(∑ i, |σ i * v i| * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1)) := by
        have hle1 : ∑ i, -((ŷ i - ybar i) * v i) ≤
            ∑ i, |σ i * v i| * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc -((ŷ i - ybar i) * v i) = (ybar i - ŷ i) * v i := by ring
            _ ≤ |(ybar i - ŷ i) * v i| := le_abs_self _
            _ = |σ i * v i| * (|ŷ i - ybar i| / σ i) := by
                rw [abs_mul, abs_sub_comm, abs_mul, abs_of_pos (hσ i)]
                field_simp [(hσ i).ne']
            _ ≤ |σ i * v i| * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) :=
                mul_le_mul_of_nonneg_left (hbias_sqrt i) (abs_nonneg _)
        rw [Finset.sum_neg_distrib] at hle1
        linarith
      dsimp only [ε]
      calc Sσv * (ρ * Real.sqrt (∑ i, (σhat i / σ i) ^ 2 * α i ^ 2) -
              ∑ i, α i * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1))
          = ρ * (Sσv * Real.sqrt (∑ i, (σhat i / σ i) ^ 2 * α i ^ 2)) -
              Sσv * ∑ i, α i * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) := by ring
        _ = ρ * Real.sqrt (∑ i, (σhat i * v i) ^ 2) -
              ∑ i, |σ i * v i| * Real.sqrt ((σhat i / σ i) ^ 2 * Lc i - 1) := by
            rw [hterm1, hterm2]
        _ ≤ ρ * Real.sqrt (∑ i, (σhat i * v i) ^ 2) + ∑ i, (ŷ i - ybar i) * v i := by
            linarith
    have hcs_bound := weighted_norm_sub_sqrt_ge hm (le_of_lt hρ) hα_sum
      (fun i ↦ pow_pos (div_pos (hσhat i) (hσ i)) 2) hL_pos huc_ge hL_sum
    have hε_lower :
        Sσv * Real.sqrt ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc) ≤ ε :=
      le_trans (mul_le_mul_of_nonneg_left hcs_bound (le_of_lt hSσv_pos)) hε_factor
    have hε_nonneg : 0 ≤ ε :=
      le_trans (mul_nonneg (le_of_lt hSσv_pos) (Real.sqrt_nonneg _)) hε_lower
    have hindep_shifted : iIndepFun (fun i ω ↦ v i * (y i ω - ybar i)) P :=
      hindep.comp (fun i x ↦ v i * (x - ybar i)) (fun i ↦ by fun_prop)
    let c : Fin m → NNReal := fun i ↦ ⟨(σ i * v i) ^ 2, sq_nonneg _⟩
    have hsubG_scaled (i : Fin m) :
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ v i * (y i ω - ybar i)) (c i) P := by
      have h1 := (hsubG i).const_mul (v i)
      have hparam : (⟨v i ^ 2, sq_nonneg (v i)⟩ : NNReal) * ⟨σ i ^ 2, sq_nonneg (σ i)⟩ = c i := by
        ext; dsimp [c]; ring
      exact hparam ▸ h1
    have hchernoff := (ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep_shifted
      (s := Finset.univ) (fun i _ ↦ hsubG_scaled i)).measure_ge_le hε_nonneg
    have hexp_bound : -ε ^ 2 / (2 * ∑ i, (σ i * v i) ^ 2) ≤
        -1 / 2 * ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc) := by
      have hSσv_sq : Sσv ^ 2 = ∑ i, (σ i * v i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hden_pos : 0 < 2 * ∑ i, (σ i * v i) ^ 2 := by
        rw [← hSσv_sq]; positivity
      have hε_sq : Sσv ^ 2 * ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc) ≤ ε ^ 2 := by
        calc Sσv ^ 2 * ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc)
            = (Sσv * Real.sqrt ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.2 hL_sum)
                (by obtain ⟨i₀, hi₀⟩ := hm
                    exact le_trans (le_of_lt (hL_pos i₀)) (Finset.le_sup' Lc hi₀)))]
          _ ≤ ε ^ 2 := pow_le_pow_left₀ (mul_nonneg (le_of_lt hSσv_pos) (Real.sqrt_nonneg _))
              hε_lower 2
      rw [div_le_iff₀ hden_pos, ← hSσv_sq]
      linarith
    calc P.real {ω | 0 < g_x (fun i ↦ y i ω)}
        ≤ P.real {ω | ε ≤ ∑ i, v i * (y i ω - ybar i)} := measureReal_mono_ae hevent_sub
      _ ≤ Real.exp (-ε ^ 2 / (2 * ∑ i, (σ i * v i) ^ 2)) := by
          have hsum_coe : ((∑ i : Fin m, c i : NNReal) : ℝ) = ∑ i, (σ i * v i) ^ 2 := by
            rw [NNReal.coe_sum]; rfl
          rwa [← hsum_coe]
      _ ≤ Real.exp (-1 / 2 * ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc)) :=
          Real.exp_le_exp.2 hexp_bound

/-! ### Theorem 3.2: Tailored violation guarantees (`\label{strong_guarantees}`,
`main.tex:460-481`) -/

private lemma ae_condExpKernel_eq_of_measurable {Ω α : Type*} {mX m₀ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hmX : mX ≤ m₀)
    [MeasurableSpace α] [MeasurableEq α] {f : Ω → α} (hf : Measurable[mX] f) :
    ∀ᵐ ω ∂(P.trim hmX), ∀ᵐ ω' ∂(condExpKernel P mX ω), f ω' = f ω := by
  let S : Set (Ω × Ω) := {p : Ω × Ω | f p.1 ≠ f p.2}
  have hpair : @Measurable (Ω × Ω) (α × α) (mX.prod m₀) _ (fun p : Ω × Ω ↦ (f p.1, f p.2)) :=
    (hf.comp (@measurable_fst Ω Ω mX m₀)).prodMk
      ((hf.mono hmX le_rfl).comp (@measurable_snd Ω Ω mX m₀))
  have hS : MeasurableSet[mX.prod m₀] S :=
    hpair (MeasurableEq.measurableSet_diagonal.compl)
  have hdiag : @Measurable Ω (Ω × Ω) m₀ (mX.prod m₀) Function.diag :=
    (measurable_id.mono le_rfl hmX).prodMk measurable_id
  have hzero : ((P.trim hmX) ⊗ₘ condExpKernel P mX) S = 0 := by
    rw [ProbabilityTheory.compProd_trim_condExpKernel hmX,
      @Measure.map_apply Ω (Ω × Ω) m₀ (mX.prod m₀) P _ hdiag S hS]
    have hempty : Function.diag ⁻¹' S = ∅ := by
      ext ω; simp [S]
    rw [hempty, measure_empty]
  have hlint : ∫⁻ ω, condExpKernel P mX ω (Prod.mk ω ⁻¹' S) ∂(P.trim hmX) = 0 := by
    rw [← @Measure.compProd_apply Ω Ω mX m₀ (P.trim hmX) (condExpKernel P mX) _ _ S hS]
    exact hzero
  have hmeas_sec : Measurable[mX] (fun ω ↦ condExpKernel P mX ω (Prod.mk ω ⁻¹' S)) :=
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := condExpKernel P mX) hS
  have hae0 : ∀ᵐ ω ∂(P.trim hmX), condExpKernel P mX ω (Prod.mk ω ⁻¹' S) = 0 :=
    (lintegral_eq_zero_iff hmeas_sec).1 hlint
  filter_upwards [hae0] with ω hω
  rw [ae_iff]
  have hset : {ω' | ¬ f ω' = f ω} = Prod.mk ω ⁻¹' S := by
    ext ω'; simp [S, eq_comm]
  rw [hset]
  exact hω

private lemma strong_violation_guarantee_of_cond {Ω : Type*} {mX m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmX : mX ≤ m₀) [SigmaFinite (P.trim hmX)]
    {YDom E : Type*} {g : YDom → E → ℝ} {Y : Ω → YDom} (x : Ω → E)
    {t_m : Ω → ℝ} {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hmeas_event : MeasurableSet {ω' | 0 < g (Y ω') (x ω')})
    (ht_int : Integrable t_m P)
    (ht_pos : ∀ᵐ ω ∂P, 0 < t_m ω)
    (ht_cond_pos : ∀ᵐ ω ∂P, 0 < P[t_m | mX] ω)
    (hcond : ∀ᵐ ω ∂P, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ≤
      Real.exp (-1 / 2 * (ρ ^ 2 / P[t_m | mX] ω - (m : ℝ)))) :
    P.real {ω | 0 < g (Y ω) (x ω)} ≤
      (∫ ω, Real.exp (-1 / 2 * (ρ ^ 2 / t_m ω - (m : ℝ))) ∂P) +
        Real.exp ((m : ℝ) / 2) * jensenGap auxQ (fun ω ↦ ρ ^ 2 / (2 * t_m ω)) P := by
  let V : Ω → ℝ := fun ω ↦ (2 / ρ ^ 2) * t_m ω
  have hV_int : Integrable V P := ht_int.const_mul (2 / ρ ^ 2)
  have hV_pos : ∀ᵐ ω ∂P, 0 < V ω := by
    filter_upwards [ht_pos] with ω hω
    dsimp only [V]; positivity
  have hV_cond : P[V | mX] =ᵐ[P] fun ω ↦ (2 / ρ ^ 2) * P[t_m | mX] ω :=
    condExp_smul (2 / ρ ^ 2) t_m mX
  have hV_cond_pos : ∀ᵐ ω ∂P, 0 < P[V | mX] ω := by
    filter_upwards [ht_cond_pos, hV_cond] with ω hω heq
    rw [heq]; positivity
  have hinv_V : (fun ω ↦ 1 / V ω) = fun ω ↦ ρ ^ 2 / (2 * t_m ω) := by
    ext ω; dsimp only [V]; field_simp [pow_ne_zero 2 hρ.ne']
  have hexp_id (z : ℝ) (hz : z ≠ 0) :
      Real.exp (-1 / 2 * (ρ ^ 2 / z - (m : ℝ))) =
        Real.exp ((m : ℝ) / 2) * auxP1 ((2 / ρ ^ 2) * z) := by
    rw [auxP1_apply, ← Real.exp_add]
    congr 1
    field_simp [hz, pow_ne_zero 2 hρ.ne']
    ring
  have hP1_cond_eq : ∀ᵐ ω ∂P,
      Real.exp (-1 / 2 * (ρ ^ 2 / P[t_m | mX] ω - (m : ℝ))) =
        Real.exp ((m : ℝ) / 2) * auxP1 (P[V | mX] ω) := by
    filter_upwards [ht_cond_pos, hV_cond] with ω hω heq
    rw [hexp_id _ hω.ne', heq]
  have hP1_eq : ∀ᵐ ω ∂P,
      Real.exp (-1 / 2 * (ρ ^ 2 / t_m ω - (m : ℝ))) =
        Real.exp ((m : ℝ) / 2) * auxP1 (V ω) := by
    filter_upwards [ht_pos] with ω hω
    exact hexp_id _ hω.ne'
  have hcont_auxP1 : ContinuousOn auxP1 (Ioi (0 : ℝ)) := by
    refine ContinuousOn.congr ?_ (fun t _ ↦ auxP1_apply t)
    exact Real.continuous_exp.continuousOn.comp
      (continuousOn_const.div continuousOn_id fun _ hx ↦ (mem_Ioi.1 hx).ne') (mapsTo_univ _ _)
  have hP1_cV_int : Integrable (fun ω ↦ auxP1 (P[V | mX] ω)) P := by
    refine integrable_of_Ioi_linear_bound (C₀ := 1) (C₁ := 0) hcont_auxP1 ?_
      integrable_condExp hV_cond_pos
    intro t ht
    obtain ⟨h0, h1⟩ := auxP1_nonneg_le_one ht
    rw [abs_of_nonneg h0]; linarith
  have hprob_eq : P.real {ω | 0 < g (Y ω) (x ω)} =
      ∫ ω, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ∂P := by
    rw [integral_condExp hmX, integral_indicator_one hmeas_event]
  have hint_mono : (∫ ω, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ∂P) ≤
      Real.exp ((m : ℝ) / 2) * ∫ ω, auxP1 (P[V | mX] ω) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae integrable_condExp (hP1_cV_int.const_mul _) ?_
    filter_upwards [hcond, hP1_cond_eq] with ω hc heq
    exact hc.trans_eq heq
  have hjensen := integral_auxP1_condExp_le hmX hV_int hV_pos hV_cond_pos
  rw [hinv_V] at hjensen
  have hrhs_eq : Real.exp ((m : ℝ) / 2) * ∫ ω, auxP1 (V ω) ∂P =
      ∫ ω, Real.exp (-1 / 2 * (ρ ^ 2 / t_m ω - (m : ℝ))) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hP1_eq.mono fun _ h ↦ h.symm)
  calc P.real {ω | 0 < g (Y ω) (x ω)}
      = ∫ ω, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ∂P := hprob_eq
    _ ≤ Real.exp ((m : ℝ) / 2) * ∫ ω, auxP1 (P[V | mX] ω) ∂P := hint_mono
    _ ≤ Real.exp ((m : ℝ) / 2) *
          ((∫ ω, auxP1 (V ω) ∂P) + jensenGap auxQ (fun ω ↦ ρ ^ 2 / (2 * t_m ω)) P) :=
        mul_le_mul_of_nonneg_left hjensen (Real.exp_nonneg _)
    _ = (∫ ω, Real.exp (-1 / 2 * (ρ ^ 2 / t_m ω - (m : ℝ))) ∂P) +
          Real.exp ((m : ℝ) / 2) * jensenGap auxQ (fun ω ↦ ρ ^ 2 / (2 * t_m ω)) P := by
        rw [mul_add, hrhs_eq]

private lemma ae_trim_of_ae_of_measurableSet {Ω : Type*} {mX m₀ : MeasurableSpace Ω}
    {P : Measure Ω} (hmX : mX ≤ m₀) {Q : Ω → Prop}
    (hmeas : MeasurableSet[mX] {ω | ¬ Q ω}) (hQ : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ ω ∂(P.trim hmX), Q ω := by
  rw [ae_iff, trim_measurableSet_eq hmX hmeas]
  exact ae_iff.mp hQ

/-- Maximum normalized squared error $\tilde{t}_m(\omega) = \max_{1 \le i \le m}
((Y_i(\omega) - \hat{y}_i(\omega)) / \hat{\sigma}_i(\omega))^2$ (`main.tex:473`). -/
@[expose] noncomputable def normalizedMaxSqError {m : ℕ}
    (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    {Ω : Type*} (Y ŷ σhat : Ω → Fin m → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' hm (fun i ↦ ((Y ω i - ŷ ω i) / σhat ω i) ^ 2)

/-- Definitional unfolding of `normalizedMaxSqError`. -/
theorem normalizedMaxSqError_apply {m : ℕ} (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    {Ω : Type*} (Y ŷ σhat : Ω → Fin m → ℝ) (ω : Ω) :
    normalizedMaxSqError hm Y ŷ σhat ω =
      Finset.univ.sup' hm (fun i ↦ ((Y ω i - ŷ ω i) / σhat ω i) ^ 2) := rfl

/-- **Theorem 3.2 (complete conditional-to-unconditional theorem, `main.tex:460-471`).**
For any covariate-dependent $\mathcal{F}_X$-measurable decision $x : \Omega \to E$ and
$\mathcal{F}_X$-measurable predictors $\hat{y}, \hat{\sigma}$, combines the concave robust
counterpart certificate (`exists_dual_vector_of_robust_ellipsoid`), the conditional sub-Gaussian
Chernoff bound (`cond_violation_prob_le_exp`) via the regular conditional probability kernel
`condExpKernel P mX`, and the Jensen gap inequality (`integral_auxP1_condExp_le`) to establish
(\ref{strong_guarantees_equation}) end-to-end. -/
theorem strong_violation_guarantee_full {m : ℕ} (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    {Ω : Type*} {mX m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hmX : mX ≤ m₀) [SigmaFinite (P.trim hmX)]
    {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {g : (Fin m → ℝ) → E → ℝ} {domA : E → Set (Fin m → ℝ)}
    {Y : Ω → Fin m → ℝ} {ŷ σhat ybar σ : Ω → Fin m → ℝ} (x : Ω → E) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hx_meas : Measurable[mX] x)
    (hŷ_meas : Measurable[mX] ŷ)
    (hσhat_meas : Measurable[mX] σhat)
    (hmeas_event : MeasurableSet {ω' | 0 < g (Y ω') (x ω')})
    (hdom_sub : ∀ᵐ ω ∂(P.trim hmX), scaledEllipsoidSet (ŷ ω) (σhat ω) ρ ⊆ domA (x ω))
    (hg : ∀ᵐ ω ∂(P.trim hmX), ConcaveOn ℝ (domA (x ω)) (fun y ↦ g y (x ω)))
    (hri : ∀ᵐ ω ∂(P.trim hmX), ŷ ω ∈ intrinsicInterior ℝ (domA (x ω)))
    (hσhat : ∀ᵐ ω ∂(P.trim hmX), ∀ i, 0 < σhat ω i)
    (hσ : ∀ᵐ ω ∂(P.trim hmX), ∀ i, 0 < σ ω i)
    (hrob : ∀ᵐ ω ∂(P.trim hmX), ∀ y' ∈ scaledEllipsoidSet (ŷ ω) (σhat ω) ρ, g y' (x ω) ≤ 0)
    (hy_dom : ∀ᵐ ω ∂(P.trim hmX), ∀ᵐ ω' ∂(condExpKernel P mX ω), Y ω' ∈ domA (x ω))
    (hindep : ∀ᵐ ω ∂(P.trim hmX), iIndepFun (fun i ω' ↦ Y ω' i) (condExpKernel P mX ω))
    (hsubG : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      ProbabilityTheory.HasSubgaussianMGF (fun ω' ↦ Y ω' i - ybar ω i)
        ⟨σ ω i ^ 2, sq_nonneg (σ ω i)⟩ (condExpKernel P mX ω))
    (hybar : ∀ᵐ ω ∂(P.trim hmX), ∀ i, ybar ω i = ∫ ω', Y ω' i ∂(condExpKernel P mX ω))
    (hvar : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      σ ω i ^ 2 ≤ ∫ ω', (Y ω' i - ybar ω i) ^ 2 ∂(condExpKernel P mX ω))
    (hL_int : ∀ i, Integrable (fun ω' ↦ ((Y ω' i - ŷ ω' i) / σhat ω' i) ^ 2) P)
    (hL_pos : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      0 < ∫ ω', ((Y ω' i - ŷ ω i) / σhat ω i) ^ 2 ∂(condExpKernel P mX ω))
    (ht_int : Integrable (normalizedMaxSqError hm Y ŷ σhat) P)
    (ht_pos : ∀ᵐ ω' ∂P, 0 < normalizedMaxSqError hm Y ŷ σhat ω')
    (ht_cond_pos : ∀ᵐ ω' ∂P, 0 < P[normalizedMaxSqError hm Y ŷ σhat | mX] ω') :
    let t_m : Ω → ℝ := normalizedMaxSqError hm Y ŷ σhat
    P.real {ω | 0 < g (Y ω) (x ω)} ≤
      (∫ ω, Real.exp (-1 / 2 * (ρ ^ 2 / t_m ω - (m : ℝ))) ∂P) +
        Real.exp ((m : ℝ) / 2) * jensenGap auxQ (fun ω ↦ ρ ^ 2 / (2 * t_m ω)) P := by
  dsimp only
  let t_m : Ω → ℝ := normalizedMaxSqError hm Y ŷ σhat
  let L : Fin m → Ω → ℝ := fun i ω' ↦ ((Y ω' i - ŷ ω' i) / σhat ω' i) ^ 2
  have hind_int : Integrable (Set.indicator {ω' | 0 < g (Y ω') (x ω')} (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hmeas_event
  have hcond_ind := condExp_ae_eq_trim_integral_condExpKernel hmX hind_int
  have hcond_L (i : Fin m) := condExp_ae_eq_trim_integral_condExpKernel hmX (hL_int i)
  have hx_ae := ae_condExpKernel_eq_of_measurable (P := P) hmX hx_meas
  have hŷ_ae := ae_condExpKernel_eq_of_measurable (P := P) hmX hŷ_meas
  have hσhat_ae := ae_condExpKernel_eq_of_measurable (P := P) hmX hσhat_meas
  have hL_le_tm (i : Fin m) : ∀ᵐ ω ∂(P.trim hmX),
      (P[L i | mX]) ω ≤ (P[t_m | mX]) ω := by
    have hae : L i ≤ᵐ[P] t_m :=
      Filter.Eventually.of_forall fun ω' ↦ by
        change L i ω' ≤ normalizedMaxSqError hm Y ŷ σhat ω'
        rw [normalizedMaxSqError_apply]
        exact Finset.le_sup' (fun j ↦ L j ω') (Finset.mem_univ i)
    have hmeas_lt : MeasurableSet[mX] {ω | ¬ (P[L i | mX]) ω ≤ (P[t_m | mX]) ω} := by
      simpa only [not_le] using measurableSet_lt
        (stronglyMeasurable_condExp (μ := P) (m := mX) (f := t_m)).measurable
        (stronglyMeasurable_condExp (μ := P) (m := mX) (f := L i)).measurable
    exact ae_trim_of_ae_of_measurableSet hmX hmeas_lt (condExp_mono (hL_int i) ht_int hae)
  have hall_L_le : ∀ᵐ ω ∂(P.trim hmX), ∀ i, (P[L i | mX]) ω ≤ (P[t_m | mX]) ω :=
    ae_all_iff.2 hL_le_tm
  have hall_cond_L : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      (P[L i | mX]) ω = ∫ ω', L i ω' ∂(condExpKernel P mX ω) :=
    ae_all_iff.2 hcond_L
  have htm_cond_trim : ∀ᵐ ω ∂(P.trim hmX), 0 < P[t_m | mX] ω := by
    have hmeas_le : MeasurableSet[mX] {ω | ¬ (0 < P[t_m | mX] ω)} := by
      simpa only [not_lt] using measurableSet_le
        (stronglyMeasurable_condExp (μ := P) (m := mX) (f := t_m)).measurable measurable_const
    exact ae_trim_of_ae_of_measurableSet hmX hmeas_le ht_cond_pos
  have hcond_trim : ∀ᵐ ω ∂(P.trim hmX),
      (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ≤
        Real.exp (-1 / 2 * (ρ ^ 2 / P[t_m | mX] ω - (m : ℝ))) := by
    filter_upwards [hcond_ind, hall_cond_L, hall_L_le, hx_ae, hŷ_ae, hσhat_ae, hdom_sub, hg,
      hri, hσhat, hσ, hrob, hy_dom, hindep, hsubG, hybar, hvar, hL_pos,
      htm_cond_trim] with ω hci hcL hLtm hxω hŷω hσhatω hdom hgω hriω hσhω hσω hrobω
      hydω hindω hsubω hybω hvarω hLpω htm_pos
    rw [hci, integral_indicator_one hmeas_event]
    have hprob_congr : (condExpKernel P mX ω).real {ω' | 0 < g (Y ω') (x ω')} =
        (condExpKernel P mX ω).real {ω' | 0 < g (Y ω') (x ω)} := by
      refine measureReal_congr ?_
      filter_upwards [hxω] with ω' hω'
      simp [hω']
    rw [hprob_congr]
    let Lc : Fin m → ℝ := fun i ↦ ∫ ω', ((Y ω' i - ŷ ω i) / σhat ω i) ^ 2 ∂(condExpKernel P mX ω)
    have hLc_eq (i : Fin m) : Lc i = (P[L i | mX]) ω := by
      rw [hcL i]
      refine integral_congr_ae ?_
      filter_upwards [hŷω, hσhatω] with ω' h1 h2
      simp [L, h1, h2]
    have hLc_max_pos : 0 < Finset.univ.sup' hm Lc := by
      obtain ⟨i₀, hi₀⟩ := hm
      exact lt_of_lt_of_le (hLpω i₀) (Finset.le_sup' Lc hi₀)
    have hLc_max_le : Finset.univ.sup' hm Lc ≤ P[t_m | mX] ω := by
      rw [Finset.sup'_le_iff]
      intro i _
      rw [hLc_eq i]
      exact hLtm i
    have hLc_sum_le : ∑ i, Lc i ≤ (m : ℝ) * P[t_m | mX] ω := by
      calc ∑ i, Lc i ≤ ∑ _i : Fin m, Finset.univ.sup' hm Lc :=
            Finset.sum_le_sum fun i _ ↦ Finset.le_sup' Lc (Finset.mem_univ i)
        _ = (m : ℝ) * Finset.univ.sup' hm Lc := by simp
        _ ≤ (m : ℝ) * P[t_m | mX] ω :=
            mul_le_mul_of_nonneg_left hLc_max_le (Nat.cast_nonneg m)
    by_cases hsum_ρ : ∑ i, Lc i ≤ ρ ^ 2
    · have hchern := cond_violation_prob_le_exp hm (P := condExpKernel P mX ω)
        hdom hgω hriω hρ hσhω hσω hrobω hydω hindω hsubω hybω hvarω hLpω hsum_ρ
      have hexp_le : -1 / 2 * ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc) ≤
          -1 / 2 * (ρ ^ 2 / P[t_m | mX] ω - (m : ℝ)) := by
        have h1 : (ρ ^ 2 - ∑ i, Lc i) / P[t_m | mX] ω ≤
            (ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc :=
          div_le_div_of_nonneg_left (sub_nonneg.2 hsum_ρ) hLc_max_pos hLc_max_le
        have h2 : ρ ^ 2 / P[t_m | mX] ω - (m : ℝ) ≤
            (ρ ^ 2 - ∑ i, Lc i) / P[t_m | mX] ω := by
          rw [sub_div, sub_le_sub_iff_left, div_le_iff₀ htm_pos]
          exact hLc_sum_le
        linarith
      exact hchern.trans (Real.exp_le_exp.2 hexp_le)
    · push Not at hsum_ρ
      have hexp_neg : -1 / 2 * (ρ ^ 2 / P[t_m | mX] ω - (m : ℝ)) ≥ 0 := by
        have h1 : ρ ^ 2 / P[t_m | mX] ω < (m : ℝ) := by
          rw [div_lt_iff₀ htm_pos]
          linarith
        linarith
      calc (condExpKernel P mX ω).real {ω' | 0 < g (Y ω') (x ω)} ≤ 1 :=
            (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        _ = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-1 / 2 * (ρ ^ 2 / P[t_m | mX] ω - (m : ℝ))) := Real.exp_le_exp.2 hexp_neg
  exact strong_violation_guarantee_of_cond (t_m := t_m) hmX x hρ hmeas_event ht_int ht_pos
    ht_cond_pos (ae_of_ae_trim hmX hcond_trim)

private lemma strong_violation_guarantee_lln_of_cond {Ω : Type*} {mX m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmX : mX ≤ m₀) [SigmaFinite (P.trim hmX)]
    {YDom E : Type*} {g : YDom → E → ℝ} {Y : Ω → YDom} (x : Ω → E)
    {t_m : Ω → ℝ} {L ρ : ℝ} (hLρ : L ≤ ρ ^ 2)
    (hmeas_event : MeasurableSet {ω' | 0 < g (Y ω') (x ω')})
    (ht_int : Integrable t_m P)
    (ht_pos : ∀ᵐ ω ∂P, 0 < t_m ω)
    (ht_cond_pos : ∀ᵐ ω ∂P, 0 < P[t_m | mX] ω)
    (hcond : ∀ᵐ ω ∂P, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ≤
      Real.exp (-1 / 2 * ((ρ ^ 2 - L) / P[t_m | mX] ω))) :
    P.real {ω | 0 < g (Y ω) (x ω)} ≤
      (∫ ω, Real.exp (-1 / 2 * ((ρ ^ 2 - L) / t_m ω)) ∂P) +
        jensenGap auxQ (fun ω ↦ (ρ ^ 2 - L) / (2 * t_m ω)) P := by
  rcases eq_or_lt_of_le hLρ with rfl | hlt
  · simp only [sub_self, zero_div, mul_zero, Real.exp_zero, integral_const, probReal_univ,
      smul_eq_mul, one_mul, jensenGap_def, auxQ_apply, add_zero]
    norm_num
  · have hdiff_pos : 0 < ρ ^ 2 - L := sub_pos.2 hlt
    let V : Ω → ℝ := fun ω ↦ (2 / (ρ ^ 2 - L)) * t_m ω
    have hV_int : Integrable V P := ht_int.const_mul (2 / (ρ ^ 2 - L))
    have hV_pos : ∀ᵐ ω ∂P, 0 < V ω := by
      filter_upwards [ht_pos] with ω hω
      dsimp only [V]; positivity
    have hV_cond : P[V | mX] =ᵐ[P] fun ω ↦ (2 / (ρ ^ 2 - L)) * P[t_m | mX] ω :=
      condExp_smul (2 / (ρ ^ 2 - L)) t_m mX
    have hV_cond_pos : ∀ᵐ ω ∂P, 0 < P[V | mX] ω := by
      filter_upwards [ht_cond_pos, hV_cond] with ω hω heq
      rw [heq]; positivity
    have hinv_V : (fun ω ↦ 1 / V ω) = fun ω ↦ (ρ ^ 2 - L) / (2 * t_m ω) := by
      ext ω; dsimp only [V]; field_simp [hdiff_pos.ne']
    have hexp_id (z : ℝ) (hz : z ≠ 0) :
        Real.exp (-1 / 2 * ((ρ ^ 2 - L) / z)) = auxP1 ((2 / (ρ ^ 2 - L)) * z) := by
      rw [auxP1_apply]
      congr 1
      field_simp [hz, hdiff_pos.ne']
    have hP1_cond_eq : ∀ᵐ ω ∂P,
        Real.exp (-1 / 2 * ((ρ ^ 2 - L) / P[t_m | mX] ω)) = auxP1 (P[V | mX] ω) := by
      filter_upwards [ht_cond_pos, hV_cond] with ω hω heq
      rw [hexp_id _ hω.ne', heq]
    have hP1_eq : ∀ᵐ ω ∂P,
        Real.exp (-1 / 2 * ((ρ ^ 2 - L) / t_m ω)) = auxP1 (V ω) := by
      filter_upwards [ht_pos] with ω hω
      exact hexp_id _ hω.ne'
    have hcont_auxP1 : ContinuousOn auxP1 (Ioi (0 : ℝ)) := by
      refine ContinuousOn.congr ?_ (fun t _ ↦ auxP1_apply t)
      exact Real.continuous_exp.continuousOn.comp
        (continuousOn_const.div continuousOn_id fun _ hx ↦ (mem_Ioi.1 hx).ne') (mapsTo_univ _ _)
    have hP1_cV_int : Integrable (fun ω ↦ auxP1 (P[V | mX] ω)) P := by
      refine integrable_of_Ioi_linear_bound (C₀ := 1) (C₁ := 0) hcont_auxP1 ?_
        integrable_condExp hV_cond_pos
      intro t ht
      obtain ⟨h0, h1⟩ := auxP1_nonneg_le_one ht
      rw [abs_of_nonneg h0]; linarith
    have hprob_eq : P.real {ω | 0 < g (Y ω) (x ω)} =
        ∫ ω, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ∂P := by
      rw [integral_condExp hmX, integral_indicator_one hmeas_event]
    have hint_mono : (∫ ω, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ∂P) ≤
        ∫ ω, auxP1 (P[V | mX] ω) ∂P := by
      refine integral_mono_ae integrable_condExp hP1_cV_int ?_
      filter_upwards [hcond, hP1_cond_eq] with ω hc heq
      exact hc.trans_eq heq
    have hjensen := integral_auxP1_condExp_le hmX hV_int hV_pos hV_cond_pos
    rw [hinv_V] at hjensen
    have hrhs_eq : ∫ ω, auxP1 (V ω) ∂P =
        ∫ ω, Real.exp (-1 / 2 * ((ρ ^ 2 - L) / t_m ω)) ∂P :=
      integral_congr_ae (hP1_eq.mono fun _ h ↦ h.symm)
    calc P.real {ω | 0 < g (Y ω) (x ω)}
        = ∫ ω, (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ∂P := hprob_eq
      _ ≤ ∫ ω, auxP1 (P[V | mX] ω) ∂P := hint_mono
      _ ≤ (∫ ω, auxP1 (V ω) ∂P) + jensenGap auxQ (fun ω ↦ (ρ ^ 2 - L) / (2 * t_m ω)) P := hjensen
      _ = (∫ ω, Real.exp (-1 / 2 * ((ρ ^ 2 - L) / t_m ω)) ∂P) +
            jensenGap auxQ (fun ω ↦ (ρ ^ 2 - L) / (2 * t_m ω)) P := by rw [hrhs_eq]

/-- **Theorem 3.2 (end-to-end LLN regime, `main.tex:475-480, 528-533`).**
For any covariate-dependent $\mathcal{F}_X$-measurable decision $x : \Omega \to E$ and
$\mathcal{F}_X$-measurable predictors $\hat{y}, \hat{\sigma}$, when
$\sum_{i=1}^m \mathbb{E}[\tilde{L}_i \mid \mathcal{F}_X] \le L \le \rho^2$ a.s., combining the
concave robust counterpart dual certificate, conditional sub-Gaussian Chernoff bound via
`condExpKernel P mX`, and the Jensen gap inequality establishes the repaired LLN-regime bound
end-to-end:
$$\mathbb{P}(g(Y, x) > 0) \le
\mathbb{E}\left[\exp\left(-\frac{1}{2}\frac{\rho^2 - L}{\tilde{t}_m}\right)\right]
+ \varepsilon\!\left(\frac{\rho^2 - L}{2\tilde{t}_m}\right).$$ -/
theorem strong_violation_guarantee_lln {m : ℕ} (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    {Ω : Type*} {mX m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hmX : mX ≤ m₀) [SigmaFinite (P.trim hmX)]
    {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {g : (Fin m → ℝ) → E → ℝ} {domA : E → Set (Fin m → ℝ)}
    {Y : Ω → Fin m → ℝ} {ŷ σhat ybar σ : Ω → Fin m → ℝ} (x : Ω → E) {L ρ : ℝ}
    (hρ : 0 < ρ)
    (hLρ : L ≤ ρ ^ 2)
    (hx_meas : Measurable[mX] x)
    (hŷ_meas : Measurable[mX] ŷ)
    (hσhat_meas : Measurable[mX] σhat)
    (hmeas_event : MeasurableSet {ω' | 0 < g (Y ω') (x ω')})
    (hdom_sub : ∀ᵐ ω ∂(P.trim hmX), scaledEllipsoidSet (ŷ ω) (σhat ω) ρ ⊆ domA (x ω))
    (hg : ∀ᵐ ω ∂(P.trim hmX), ConcaveOn ℝ (domA (x ω)) (fun y ↦ g y (x ω)))
    (hri : ∀ᵐ ω ∂(P.trim hmX), ŷ ω ∈ intrinsicInterior ℝ (domA (x ω)))
    (hσhat : ∀ᵐ ω ∂(P.trim hmX), ∀ i, 0 < σhat ω i)
    (hσ : ∀ᵐ ω ∂(P.trim hmX), ∀ i, 0 < σ ω i)
    (hrob : ∀ᵐ ω ∂(P.trim hmX), ∀ y' ∈ scaledEllipsoidSet (ŷ ω) (σhat ω) ρ, g y' (x ω) ≤ 0)
    (hy_dom : ∀ᵐ ω ∂(P.trim hmX), ∀ᵐ ω' ∂(condExpKernel P mX ω), Y ω' ∈ domA (x ω))
    (hindep : ∀ᵐ ω ∂(P.trim hmX), iIndepFun (fun i ω' ↦ Y ω' i) (condExpKernel P mX ω))
    (hsubG : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      ProbabilityTheory.HasSubgaussianMGF (fun ω' ↦ Y ω' i - ybar ω i)
        ⟨σ ω i ^ 2, sq_nonneg (σ ω i)⟩ (condExpKernel P mX ω))
    (hybar : ∀ᵐ ω ∂(P.trim hmX), ∀ i, ybar ω i = ∫ ω', Y ω' i ∂(condExpKernel P mX ω))
    (hvar : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      σ ω i ^ 2 ≤ ∫ ω', (Y ω' i - ybar ω i) ^ 2 ∂(condExpKernel P mX ω))
    (hL_int : ∀ i, Integrable (fun ω' ↦ ((Y ω' i - ŷ ω' i) / σhat ω' i) ^ 2) P)
    (hL_pos : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      0 < ∫ ω', ((Y ω' i - ŷ ω i) / σhat ω i) ^ 2 ∂(condExpKernel P mX ω))
    (hL_sum_le : ∀ᵐ ω ∂P,
      ∑ i, (P[fun ω' ↦ ((Y ω' i - ŷ ω' i) / σhat ω' i) ^ 2 | mX]) ω ≤ L)
    (ht_int : Integrable (normalizedMaxSqError hm Y ŷ σhat) P)
    (ht_pos : ∀ᵐ ω' ∂P, 0 < normalizedMaxSqError hm Y ŷ σhat ω')
    (ht_cond_pos : ∀ᵐ ω' ∂P, 0 < P[normalizedMaxSqError hm Y ŷ σhat | mX] ω') :
    let t_m : Ω → ℝ := normalizedMaxSqError hm Y ŷ σhat
    P.real {ω | 0 < g (Y ω) (x ω)} ≤
      (∫ ω, Real.exp (-1 / 2 * ((ρ ^ 2 - L) / t_m ω)) ∂P) +
        jensenGap auxQ (fun ω ↦ (ρ ^ 2 - L) / (2 * t_m ω)) P := by
  dsimp only
  let t_m : Ω → ℝ := normalizedMaxSqError hm Y ŷ σhat
  let Lf : Fin m → Ω → ℝ := fun i ω' ↦ ((Y ω' i - ŷ ω' i) / σhat ω' i) ^ 2
  have hind_int : Integrable (Set.indicator {ω' | 0 < g (Y ω') (x ω')} (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hmeas_event
  have hcond_ind := condExp_ae_eq_trim_integral_condExpKernel hmX hind_int
  have hcond_L (i : Fin m) := condExp_ae_eq_trim_integral_condExpKernel hmX (hL_int i)
  have hx_ae := ae_condExpKernel_eq_of_measurable (P := P) hmX hx_meas
  have hŷ_ae := ae_condExpKernel_eq_of_measurable (P := P) hmX hŷ_meas
  have hσhat_ae := ae_condExpKernel_eq_of_measurable (P := P) hmX hσhat_meas
  have hL_le_tm (i : Fin m) : ∀ᵐ ω ∂(P.trim hmX),
      (P[Lf i | mX]) ω ≤ (P[t_m | mX]) ω := by
    have hae : Lf i ≤ᵐ[P] t_m :=
      Filter.Eventually.of_forall fun ω' ↦ by
        change Lf i ω' ≤ normalizedMaxSqError hm Y ŷ σhat ω'
        rw [normalizedMaxSqError_apply]
        exact Finset.le_sup' (fun j ↦ Lf j ω') (Finset.mem_univ i)
    have hmeas_lt : MeasurableSet[mX] {ω | ¬ (P[Lf i | mX]) ω ≤ (P[t_m | mX]) ω} := by
      simpa only [not_le] using measurableSet_lt
        (stronglyMeasurable_condExp (μ := P) (m := mX) (f := t_m)).measurable
        (stronglyMeasurable_condExp (μ := P) (m := mX) (f := Lf i)).measurable
    exact ae_trim_of_ae_of_measurableSet hmX hmeas_lt (condExp_mono (hL_int i) ht_int hae)
  have hall_L_le : ∀ᵐ ω ∂(P.trim hmX), ∀ i, (P[Lf i | mX]) ω ≤ (P[t_m | mX]) ω :=
    ae_all_iff.2 hL_le_tm
  have hall_cond_L : ∀ᵐ ω ∂(P.trim hmX), ∀ i,
      (P[Lf i | mX]) ω = ∫ ω', Lf i ω' ∂(condExpKernel P mX ω) :=
    ae_all_iff.2 hcond_L
  have hL_sum_trim : ∀ᵐ ω ∂(P.trim hmX), ∑ i, (P[Lf i | mX]) ω ≤ L := by
    have hmeas_sum : Measurable[mX] (fun ω ↦ ∑ i, (P[Lf i | mX]) ω) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (stronglyMeasurable_condExp (μ := P) (m := mX) (f := Lf i)).measurable
    have hmeas_gt : MeasurableSet[mX] {ω | ¬ ∑ i, (P[Lf i | mX]) ω ≤ L} := by
      simpa only [not_le] using measurableSet_lt measurable_const hmeas_sum
    exact ae_trim_of_ae_of_measurableSet hmX hmeas_gt hL_sum_le
  have hcond_trim : ∀ᵐ ω ∂(P.trim hmX),
      (P[Set.indicator {ω' | 0 < g (Y ω') (x ω')} 1 | mX]) ω ≤
        Real.exp (-1 / 2 * ((ρ ^ 2 - L) / P[t_m | mX] ω)) := by
    filter_upwards [hcond_ind, hall_cond_L, hall_L_le, hL_sum_trim, hx_ae, hŷ_ae, hσhat_ae,
      hdom_sub, hg, hri, hσhat, hσ, hrob, hy_dom, hindep, hsubG, hybar, hvar, hL_pos]
      with ω hci hcL hLtm hLsumω hxω hŷω hσhatω hdom hgω hriω hσhω hσω hrobω
        hydω hindω hsubω hybω hvarω hLpω
    rw [hci, integral_indicator_one hmeas_event]
    have hprob_congr : (condExpKernel P mX ω).real {ω' | 0 < g (Y ω') (x ω')} =
        (condExpKernel P mX ω).real {ω' | 0 < g (Y ω') (x ω)} := by
      refine measureReal_congr ?_
      filter_upwards [hxω] with ω' hω'
      simp [hω']
    rw [hprob_congr]
    let Lc : Fin m → ℝ := fun i ↦ ∫ ω', ((Y ω' i - ŷ ω i) / σhat ω i) ^ 2 ∂(condExpKernel P mX ω)
    have hLc_eq (i : Fin m) : Lc i = (P[Lf i | mX]) ω := by
      rw [hcL i]
      refine integral_congr_ae ?_
      filter_upwards [hŷω, hσhatω] with ω' h1 h2
      simp [Lf, h1, h2]
    have hLc_sum_le_L : ∑ i, Lc i ≤ L := by
      simpa only [hLc_eq] using hLsumω
    have hLc_sum_le_ρ : ∑ i, Lc i ≤ ρ ^ 2 := hLc_sum_le_L.trans hLρ
    have hLc_max_pos : 0 < Finset.univ.sup' hm Lc := by
      obtain ⟨i₀, hi₀⟩ := hm
      exact lt_of_lt_of_le (hLpω i₀) (Finset.le_sup' Lc hi₀)
    have hLc_max_le : Finset.univ.sup' hm Lc ≤ P[t_m | mX] ω := by
      rw [Finset.sup'_le_iff]
      intro i _
      rw [hLc_eq i]
      exact hLtm i
    have hchern := cond_violation_prob_le_exp hm (P := condExpKernel P mX ω)
      hdom hgω hriω hρ hσhω hσω hrobω hydω hindω hsubω hybω hvarω hLpω hLc_sum_le_ρ
    have hexp_le : -1 / 2 * ((ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc) ≤
        -1 / 2 * ((ρ ^ 2 - L) / P[t_m | mX] ω) := by
      have h1 : (ρ ^ 2 - L) / P[t_m | mX] ω ≤ (ρ ^ 2 - L) / Finset.univ.sup' hm Lc :=
        div_le_div_of_nonneg_left (sub_nonneg.2 hLρ) hLc_max_pos hLc_max_le
      have h2 : (ρ ^ 2 - L) / Finset.univ.sup' hm Lc ≤
          (ρ ^ 2 - ∑ i, Lc i) / Finset.univ.sup' hm Lc :=
        div_le_div_of_nonneg_right (by linarith) hLc_max_pos.le
      linarith
    exact hchern.trans (Real.exp_le_exp.2 hexp_le)
  exact strong_violation_guarantee_lln_of_cond (t_m := t_m) hmX x hLρ hmeas_event ht_int ht_pos
    ht_cond_pos (ae_of_ae_trim hmX hcond_trim)

/-! ### Explicit counterexamples for source discrepancies (`main.tex:316, 336-342, 470, 525`) -/

/-- Fair-coin probability measure on `Bool` used in finite counterexamples and witnesses. -/
@[expose] noncomputable def boolUniformMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

/-- `boolUniformMeasure` is a probability measure. -/
theorem isProbabilityMeasure_boolUniform : IsProbabilityMeasure boolUniformMeasure :=
  ⟨by simp [boolUniformMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Expectation of any function under `boolUniformMeasure`. -/
theorem integral_boolUniform (f : Bool → ℝ) :
    ∫ b, f b ∂boolUniformMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (true : Bool)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (false : Bool)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [boolUniformMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- Explicit counterexample on `Bool` with fair coin `boolUniformMeasure`,
$m = 1$, $\rho = \sqrt{6}$, and $\tilde{t}_m(b) = \text{if } b \text{ then } 1 \text{ else } 3$:
1. The unscaled Jensen gap $\varepsilon(q(\rho^2 / \tilde{t}_m))$ vanishes because
   $\rho^2 / \tilde{t}_m \in \{6, 2\} \subseteq [2, \infty)$, so the unscaled RHS of
   (\ref{strong_guarantees_equation}) is strictly smaller than
   $\exp(-\frac{1}{2}(\rho^2 / \mathbb{E}[\tilde{t}_m] - 1)) = e^{-1}$.
2. With the repaired argument $\rho^2 / (2\tilde{t}_m) \in \{3, 1\}$, the repaired RHS exceeds
   $e^{-1}$ and the bound holds. -/
theorem counterexample_unscaled_jensen_gap :
    let μ : Measure Bool := boolUniformMeasure
    let ρ : ℝ := Real.sqrt 6
    let t_m : Bool → ℝ := fun b ↦ if b then 1 else 3
    jensenGap auxQ (fun b ↦ ρ ^ 2 / t_m b) μ = 0 ∧
      (∫ b, Real.exp (-1 / 2 * (ρ ^ 2 / t_m b - 1)) ∂μ) +
        Real.exp (1 / 2) * jensenGap auxQ (fun b ↦ ρ ^ 2 / t_m b) μ <
        Real.exp (-1 / 2 * (ρ ^ 2 / (∫ b, t_m b ∂μ) - 1)) ∧
      Real.exp (-1 / 2 * (ρ ^ 2 / (∫ b, t_m b ∂μ) - 1)) ≤
        (∫ b, Real.exp (-1 / 2 * (ρ ^ 2 / t_m b - 1)) ∂μ) +
        Real.exp (1 / 2) * jensenGap auxQ (fun b ↦ ρ ^ 2 / (2 * t_m b)) μ := by
  intro μ ρ t_m
  have hρ2 : ρ ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hmean_tm : ∫ b, t_m b ∂μ = 2 := by
    rw [integral_boolUniform]; dsimp [t_m]; norm_num
  have hunscaled_gap : jensenGap auxQ (fun b ↦ ρ ^ 2 / t_m b) μ = 0 := by
    rw [jensenGap_def, integral_boolUniform, integral_boolUniform]
    dsimp [t_m]
    rw [hρ2]
    norm_num [auxQ_apply]
  have hint_lhs : ∫ b, Real.exp (-1 / 2 * (ρ ^ 2 / t_m b - 1)) ∂μ =
      (1 / 2 : ℝ) * Real.exp (-5 / 2) + (1 / 2 : ℝ) * Real.exp (-1 / 2) := by
    rw [integral_boolUniform]; dsimp [t_m]; rw [hρ2]; norm_num
  have hrhs_cond : Real.exp (-1 / 2 * (ρ ^ 2 / (∫ b, t_m b ∂μ) - 1)) = Real.exp (-1) := by
    rw [hmean_tm, hρ2]; norm_num
  have hstrict :
      (∫ b, Real.exp (-1 / 2 * (ρ ^ 2 / t_m b - 1)) ∂μ) +
        Real.exp (1 / 2) * jensenGap auxQ (fun b ↦ ρ ^ 2 / t_m b) μ <
        Real.exp (-1 / 2 * (ρ ^ 2 / (∫ b, t_m b ∂μ) - 1)) := by
    rw [hint_lhs, hunscaled_gap, mul_zero, add_zero, hrhs_cond]
    have hexp1_lt : Real.exp 1 < 272 / 100 := by
      linarith [Real.exp_one_lt_d9]
    have hexp2_lt : Real.exp 2 < (272 / 100 : ℝ) ^ 2 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [h2]
      exact pow_lt_pow_left₀ hexp1_lt (Real.exp_nonneg 1) (by norm_num)
    have hsum32 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum32
    have hscale_pos : 0 < Real.exp (-5 / 2) / 2 := by positivity
    have h1 : (1 / 2 : ℝ) * Real.exp (-5 / 2) + (1 / 2 : ℝ) * Real.exp (-1 / 2) =
        (Real.exp (-5 / 2) / 2) * (1 + Real.exp 2) := by
      have hhalf : Real.exp (-5 / 2) * Real.exp 2 = Real.exp (-1 / 2) := by
        rw [← Real.exp_add]; norm_num
      linarith
    have h2 : Real.exp (-1) = (Real.exp (-5 / 2) / 2) * (2 * Real.exp (3 / 2)) := by
      have h32 : Real.exp (-5 / 2) * Real.exp (3 / 2) = Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      linarith
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left (by linarith) hscale_pos
  have hrepaired :
      Real.exp (-1 / 2 * (ρ ^ 2 / (∫ b, t_m b ∂μ) - 1)) ≤
        (∫ b, Real.exp (-1 / 2 * (ρ ^ 2 / t_m b - 1)) ∂μ) +
        Real.exp (1 / 2) * jensenGap auxQ (fun b ↦ ρ ^ 2 / (2 * t_m b)) μ := by
    have hgap2 : jensenGap auxQ (fun b ↦ ρ ^ 2 / (2 * t_m b)) μ =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-1 / 2) + Real.exp (-2) - Real.exp (-1)) := by
      rw [jensenGap_def, integral_boolUniform, integral_boolUniform]
      dsimp [t_m]
      rw [hρ2]
      norm_num [auxQ_apply]
      ring
    rw [hrhs_cond, hint_lhs, hgap2]
    have hsimpl : (1 / 2 : ℝ) * Real.exp (-5 / 2) + (1 / 2 : ℝ) * Real.exp (-1 / 2) +
        Real.exp (1 / 2) * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-1 / 2) +
          Real.exp (-2) - Real.exp (-1))) =
        (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.exp (-3 / 2) + (1 / 2 : ℝ) * Real.exp (-5 / 2) := by
      have e1 : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have e2 : Real.exp (1 / 2) * Real.exp (-2) = Real.exp (-3 / 2) := by
        rw [← Real.exp_add]; norm_num
      have e3 : Real.exp (1 / 2) * Real.exp (-1) = Real.exp (-1 / 2) := by
        rw [← Real.exp_add]; norm_num
      linear_combination (1 / 4 : ℝ) * e1 + (1 / 2 : ℝ) * e2 - (1 / 2 : ℝ) * e3
    rw [hsimpl]
    have hexp_neg1_lt : Real.exp (-1) < 37 / 100 := by
      have hexp1_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hexp1_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have hhalf_lt : Real.exp (1 / 2) < 165 / 100 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hexp_32_gt : (22 / 100 : ℝ) ≤ Real.exp (-3 / 2) := by
      have h32_lt : Real.exp (3 / 2) < 45 / 10 := by
        have hprod : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        rw [hprod]; nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]
      rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.exp_neg,
        le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith
    have hexp_52_gt : (8 / 100 : ℝ) ≤ Real.exp (-5 / 2) := by
      have h52_lt : Real.exp (5 / 2) < 125 / 10 := by
        have hprod : Real.exp (5 / 2) = Real.exp 1 ^ 2 * Real.exp (1 / 2) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
        rw [hprod]; nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2), sq_nonneg (Real.exp 1)]
      rw [show (-5 / 2 : ℝ) = -(5 / 2) by ring, Real.exp_neg,
        le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith
    linarith
  exact ⟨hunscaled_gap, hstrict, hrepaired⟩

/-- Explicit counterexamples for the regression Fenchel conjugate table
(`\label{solution_regression}`, `main.tex:336-342`) and the multiplicative $\rho u$ scaling in
`(\ref{inequality0})` (`main.tex:316`):
1. For `absErrorLoss` at $\hat{y} = 1, v = 1$, the true conjugate is $\hat{y} v = 1 \ne 0$.
2. For `huberLoss` with $\delta = 1$ at $\hat{y} = 2$, the true conjugate is $0$ at $v = 0$
   (whereas Table 2's $\frac{1}{2}(v - \hat{y})^2$ yields $2$) and $\top$ at $v = 2$ (whereas
   Table 2 yields $0$).
3. For 1D `squaredErrorLoss` with $\hat{y} = 0$, $\rho = 2$, uncertainty set
   $U = \{y : (y - \hat{y})^2 \le \rho\}$, and constraint $g(y) = y - 1 \le 0$, the robust
   constraint fails ($g(\sqrt{2}) = \sqrt{2} - 1 > 0$ with $\sqrt{2} \in U$), yet
   `(\ref{inequality0})` holds at $v = 1, u = 1/2$ because
   $\rho u \ell^*(v/u, \hat{y}) - g_*(v) = 2 \cdot \frac{1}{2} \cdot 1 - 1 = 0$. -/
theorem counterexample_regression_conjugate_table_and_inequality0 :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun y ↦ ((absErrorLoss y 1 : ℝ) : EReal)) 1 = ((1 : ℝ) : EReal) ∧
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun y ↦ ((huberLoss 1 y 2 : ℝ) : EReal)) 0 = ((0 : ℝ) : EReal) ∧
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun y ↦ ((huberLoss 1 y 2 : ℝ) : EReal)) 2 = ⊤ ∧
      (Real.sqrt 2 ∈
          lossUncertaintySet (fun y ŷ ↦ squaredErrorLoss y ŷ) Set.univ 0 2 ∧
        0 < Real.sqrt 2 - 1) ∧
      (2 : ℝ) * (1 / 2) *
          (0 * ((1 : ℝ) / (1 / 2)) + ((1 : ℝ) / (1 / 2)) ^ 2 / 4) - 1 ≤ 0 := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [absError_fenchelConjugate]; norm_num
  · rw [huberLoss_fenchelConjugate zero_lt_one]; norm_num
  · rw [huberLoss_fenchelConjugate zero_lt_one]; norm_num
  · rw [lossUncertaintySet_def, mem_ofPred_eq, squaredErrorLoss_def]
    refine ⟨mem_univ _, ?_⟩
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · norm_num

/-- Explicit counterexample on `Bool` showing that without strict sub-Gaussianity
(`hvar : σ_i ^ 2 ≤ Var(y_i)`), the conditional bound `main.tex:525` fails for an asymmetric
$\mathrm{Bernoulli}(1/100)$ response ($m = 1$, $\hat{y} = 0$, $\hat{\sigma} = 1$,
$\bar{y} = 1/100$, $\sigma = 1/2$, $\rho = 1/2$, $g_x(u) = u_0 - 1/2$): all other hypotheses of
`cond_violation_prob_le_exp` hold, yet $e^{-12} < 1/100 = \mathbb{P}(g_x(y) > 0)$. -/
theorem counterexample_cond_bound_asymmetric_bernoulli :
    let P : Measure Bool :=
      (100 : ℝ≥0∞)⁻¹ • Measure.dirac true + ((99 : ℝ≥0∞) / 100) • Measure.dirac false
    let y : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    let ŷ : Fin 1 → ℝ := fun _ ↦ (0 : ℝ)
    let σhat : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let ybar : Fin 1 → ℝ := fun _ ↦ (1 / 100 : ℝ)
    let σ : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let ρ : ℝ := (1 / 2 : ℝ)
    let g_x : (Fin 1 → ℝ) → ℝ := fun u ↦ u 0 - 1 / 2
    IsProbabilityMeasure P ∧
      ConcaveOn ℝ Set.univ g_x ∧
      (∀ y' ∈ scaledEllipsoidSet ŷ σhat ρ, g_x y' ≤ 0) ∧
      iIndepFun y P ∧
      (∀ i, ProbabilityTheory.HasSubgaussianMGF (fun b ↦ y i b - ybar i)
        ⟨σ i ^ 2, sq_nonneg (σ i)⟩ P) ∧
      (∀ i, ybar i = ∫ b, y i b ∂P) ∧
      (∀ i, 0 < ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P) ∧
      (∑ i, (∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P) ≤ ρ ^ 2) ∧
      Real.exp (-1 / 2 * ((ρ ^ 2 - ∑ i, ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P) /
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P))) <
        P.real {b | 0 < g_x (fun i ↦ y i b)} := by
  intro P y ŷ σhat ybar σ ρ g_x
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hsum : (100 : ℝ≥0∞)⁻¹ + (99 : ℝ≥0∞) / 100 = 1 := by
      rw [← one_div, ← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    simpa [P] using hsum
  have hint_P (f : Bool → ℝ) :
      ∫ b, f b ∂P = (1 / 100 : ℝ) * f true + (99 / 100 : ℝ) * f false := by
    have h1 : Integrable f ((100 : ℝ≥0∞)⁻¹ • Measure.dirac (true : Bool)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable f (((99 : ℝ≥0∞) / 100) • Measure.dirac (false : Bool)) :=
      (integrable_dirac (by simp)).smul_measure (by simp [ENNReal.div_eq_top])
    rw [show P = (100 : ℝ≥0∞)⁻¹ • Measure.dirac true +
        ((99 : ℝ≥0∞) / 100) • Measure.dirac false from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]
  have hconc : ConcaveOn ℝ Set.univ g_x := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b _ _ hab ↦ ?_⟩
    simp only [g_x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-1 / 2 : ℝ) * hab
  have hrob : ∀ y' ∈ scaledEllipsoidSet ŷ σhat ρ, g_x y' ≤ 0 := by
    rintro _ ⟨ζ, hζ, rfl⟩
    simp only [mem_ofPred_eq, Fin.sum_univ_one] at hζ
    have hζ0 : ζ 0 ≤ 1 / 2 := by
      dsimp only [ρ] at hζ
      nlinarith [sq_nonneg (ζ 0 - 1 / 2)]
    simp only [g_x, ŷ, σhat, zero_add, one_mul]
    linarith
  have hindep : iIndepFun y P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by ext i; fin_cases i; simp [h0]
      subst hS; simp
    · have hS : S = ∅ := by ext i; fin_cases i; simp [h0]
      subst hS
      simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, Finset.prod_empty]
      exact hP_prob.measure_univ
  have hsubG : ∀ i, ProbabilityTheory.HasSubgaussianMGF (fun b ↦ y i b - ybar i)
      ⟨σ i ^ 2, sq_nonneg (σ i)⟩ P := by
    intro i
    have hbound : ∀ᵐ b ∂P, (y i b - ybar i) ∈ Set.Icc (-1 / 100 : ℝ) (99 / 100) :=
      Filter.Eventually.of_forall fun b ↦ by
        cases b <;> simp only [y, ybar, Set.mem_Icc] <;> norm_num
    have hmean : ∫ b, (y i b - ybar i) ∂P = 0 := by
      rw [hint_P]; simp only [y, ybar]; norm_num
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_of_finite _).aemeasurable hbound hmean
    have hparam : (‖(99 / 100 : ℝ) - (-1 / 100)‖₊ / 2) ^ 2 = ⟨σ i ^ 2, sq_nonneg (σ i)⟩ :=
      Subtype.ext (by simp [σ]; norm_num)
    exact hparam ▸ hsg
  have hybar : ∀ i, ybar i = ∫ b, y i b ∂P := by
    intro i; rw [hint_P]; simp only [y, ybar]; norm_num
  have hLc_val (i : Fin 1) : ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P = 1 / 100 := by
    rw [hint_P]; simp only [y, ŷ, σhat]; norm_num
  have hL_pos : ∀ i, 0 < ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P := fun i ↦ by
    rw [hLc_val i]; norm_num
  have hL_sum : ∑ i, (∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P) ≤ ρ ^ 2 := by
    simp only [Fin.sum_univ_one, hLc_val, ρ]; norm_num
  have hfail :
      Real.exp (-1 / 2 * ((ρ ^ 2 - ∑ i, ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P) /
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P))) <
        P.real {b | 0 < g_x (fun i ↦ y i b)} := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 1 ↦ ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P) = 1 / 100 := by
      simp [hLc_val]
    have hlhs : Real.exp (-1 / 2 * ((ρ ^ 2 - ∑ i, ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P) /
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ∫ b, ((y i b - ŷ i) / σhat i) ^ 2 ∂P))) = Real.exp (-12) := by
      rw [hsup, Fin.sum_univ_one, hLc_val 0]
      dsimp only [ρ]
      norm_num
    have hset : {b : Bool | 0 < g_x (fun i ↦ y i b)} = {true} := by
      ext b; cases b <;> simp [g_x, y]; norm_num
    have hrhs : P.real {b | 0 < g_x (fun i ↦ y i b)} = 1 / 100 := by
      rw [hset, Measure.real_def]
      simp [P, ENNReal.toReal_inv]
    rw [hlhs, hrhs, Real.exp_neg, one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have h12 : Real.exp 12 = Real.exp 4 ^ 3 := by
      rw [pow_three, ← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h12]
    have hcube : (125 : ℝ) ≤ Real.exp 4 ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h4 3
      norm_num at this
      exact this
    linarith
  exact ⟨hP_prob, hconc, hrob, hindep, hsubG, hybar, hL_pos, hL_sum, hfail⟩

end

end Papers.arxiv_2503_02173
