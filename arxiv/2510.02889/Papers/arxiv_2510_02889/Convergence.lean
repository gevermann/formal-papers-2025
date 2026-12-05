module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02889.StepBounds

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Linear Convergence of DTAC-ADDOPT and Two-Agent Heterogeneous-Delay Instantiation

Main linear convergence theorem for Delay-Tolerant Augmented-Consensus-based Distributed Directed
Optimization (DTAC-ADDOPT) and an end-to-end concrete instantiation:

1. **Perturbed `3 × 3` small-gain geometric decay (`exists_linear_decay_of_perturbed_gain_rec`)**:
   Perron-weight Lyapunov reduction showing that any nonnegative `3`-vector recursion
   `t_{k+1} ≤ G t_k + C_pert γ₁^k (t_{k,0} + t_{k,1} + 1)` with `Matrix.perronRoot G < 1` and
   `γ₁ ∈ (0, 1)` decays geometrically.
2. **Main linear convergence theorem (`dtacAddOpt_linear_convergence`)**: existence of an
   admissible step-size interval `(0, α_max)` on which every agent's primal iterate
   `dtacAugZ ... k (0, i)` converges linearly to the unique global minimizer `zStar` and the
   global objective residual decays at twice the geometric exponent.
3. **Concrete two-agent heterogeneous-delay instantiation
   (`exists_nontrivial_dtacAddOpt_linear_convergence`)**: full intended-domain verification on
   `n = 2`, `τbar = 1`, `m = 1` with an asymmetric irreducible column-stochastic weight matrix,
   heterogeneous self/neighbor delays, and strongly convex quadratic local costs.
-/

namespace Papers.arxiv_2510_02889

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped InnerProductSpace Matrix NNReal

/-! ### 1. Perturbed `3 × 3` small-gain geometric decay -/

section PerturbedSmallGain

private lemma nat_mul_pow_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (m : ℝ) * r ^ m ≤ ((1 - r) / 2)⁻¹ := by
  have hδ : 0 < (1 - r) / 2 := half_pos (sub_pos.mpr hr1)
  have hbern : 1 + (m : ℝ) * ((1 - r) / 2) ≤ (1 + (1 - r) / 2) ^ m :=
    one_add_mul_le_pow (by linarith) m
  have hm_le : (m : ℝ) ≤ ((1 - r) / 2)⁻¹ * (1 + (1 - r) / 2) ^ m := by
    calc (m : ℝ) = ((1 - r) / 2)⁻¹ * ((m : ℝ) * ((1 - r) / 2)) := by field_simp [hδ.ne']
      _ ≤ ((1 - r) / 2)⁻¹ * (1 + (1 - r) / 2) ^ m :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hδ.le)
  have hprod_nonneg : 0 ≤ (1 + (1 - r) / 2) * r := mul_nonneg (by linarith) hr0
  have hprod_le_one : (1 + (1 - r) / 2) * r ≤ 1 := by nlinarith
  calc (m : ℝ) * r ^ m
      ≤ (((1 - r) / 2)⁻¹ * (1 + (1 - r) / 2) ^ m) * r ^ m :=
        mul_le_mul_of_nonneg_right hm_le (pow_nonneg hr0 m)
    _ = ((1 - r) / 2)⁻¹ * ((1 + (1 - r) / 2) * r) ^ m := by rw [mul_assoc, ← mul_pow]
    _ ≤ ((1 - r) / 2)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hprod_nonneg hprod_le_one) (inv_nonneg.mpr hδ.le)
    _ = ((1 - r) / 2)⁻¹ := mul_one _

private lemma scalar_perturbed_recursion_bound {V : ℕ → ℝ} {K₀ : ℕ} {ρ₀ C₁ : ℝ}
    (hρ₀ : ρ₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hrec : ∀ k ≥ K₀, V (k + 1) ≤ ρ₀ * V k + C₁ * ρ₀ ^ k) (m : ℕ) :
    V (K₀ + m) ≤ ρ₀ ^ m * V K₀ + (m : ℝ) * (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * ρ₀ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hrec (K₀ + m) (Nat.le_add_right K₀ m)
    have hrew : K₀ + (m + 1) = (K₀ + m) + 1 := by omega
    rw [hrew]
    have htail : C₁ * ρ₀ ^ (K₀ + m) = (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * ρ₀ ^ (m + 1) := by
      rw [pow_add, pow_succ]
      have hne : ρ₀ ≠ 0 := hρ₀.1.ne'
      calc C₁ * (ρ₀ ^ K₀ * ρ₀ ^ m)
          = (C₁ * ρ₀ ^ K₀ * (ρ₀⁻¹ * ρ₀)) * ρ₀ ^ m := by rw [inv_mul_cancel₀ hne]; ring
        _ = (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * (ρ₀ ^ m * ρ₀) := by ring
    have hlin : ρ₀ * (ρ₀ ^ m * V K₀ + (m : ℝ) * (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * ρ₀ ^ m) +
        C₁ * ρ₀ ^ (K₀ + m) =
        ρ₀ ^ (m + 1) * V K₀ + ((m + 1 : ℕ) : ℝ) * (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * ρ₀ ^ (m + 1) := by
      rw [htail, pow_succ, Nat.cast_succ]
      ring
    linarith [mul_le_mul_of_nonneg_left ih hρ₀.1.le]

/-- **Perturbed `3 × 3` small-gain geometric decay:** if `t : ℕ → Fin 3 → ℝ` is entrywise
nonnegative and satisfies
`t (k + 1) idx ≤ (G *ᵥ t k) idx + C_pert * γ₁ ^ k * (t k 0 + t k 1 + 1)`
for an entrywise nonnegative matrix `G` with `Matrix.perronRoot G < 1` and `γ₁ ∈ (0, 1)`, then
every coordinate `t k idx` decays geometrically as `M * ρ ^ k` for some `M > 0` and
`ρ ∈ (0, 1)`. -/
theorem exists_linear_decay_of_perturbed_gain_rec (t : ℕ → Fin 3 → ℝ)
    (ht_nn : ∀ k idx, 0 ≤ t k idx) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hG_nn : G.IsEntrywiseNonneg) (hG_ρ : Matrix.perronRoot G < 1)
    {γ₁ C_pert : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hC_pert : 0 < C_pert)
    (hstep : ∀ (k : ℕ) (idx : Fin 3),
      t (k + 1) idx ≤ (G *ᵥ t k) idx + C_pert * γ₁ ^ k * (t k 0 + t k 1 + 1)) :
    ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (idx : Fin 3), t k idx ≤ M * ρ ^ k := by
  let γ_G : ℝ := max (1 / 2) ((Matrix.perronRoot G + 1) / 2)
  have hγ_G_pos : 0 < γ_G := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγ_G_gt : Matrix.perronRoot G < γ_G := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hγ_G_lt : γ_G < 1 := max_lt (by norm_num) (by linarith)
  let w : Fin 3 → ℝ := Matrix.perronWeight G γ_G
  have hw_pos : ∀ idx : Fin 3, 0 < w idx := fun idx ↦ Matrix.perronWeight_pos hG_nn hγ_G_gt idx
  have hGw_lt : ∀ idx : Fin 3, (G *ᵥ w) idx < γ_G * w idx :=
    fun idx ↦ Matrix.mulVec_perronWeight_lt hγ_G_gt idx
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let w_max : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  let ε_w : ℝ := Finset.univ.inf' Finset.univ_nonempty fun idx : Fin 3 ↦ γ_G * w idx - (G *ᵥ w) idx
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr fun idx _ ↦ hw_pos idx
  have hw_min_le : ∀ idx : Fin 3, w_min ≤ w idx :=
    fun idx ↦ Finset.inf'_le w (Finset.mem_univ idx)
  have hw_le_max : ∀ idx : Fin 3, w idx ≤ w_max :=
    fun idx ↦ Finset.le_sup' w (Finset.mem_univ idx)
  have hw_max_pos : 0 < w_max := lt_of_lt_of_le (hw_pos 0) (hw_le_max 0)
  have hε_pos : 0 < ε_w :=
    (Finset.lt_inf'_iff _).mpr fun idx _ ↦ sub_pos.mpr (hGw_lt idx)
  have hε_le : ∀ idx : Fin 3, (G *ᵥ w) idx + ε_w ≤ γ_G * w idx := by
    intro idx
    have h := Finset.inf'_le (f := fun j : Fin 3 ↦ γ_G * w j - (G *ᵥ w) j) (Finset.mem_univ idx)
    dsimp only [ε_w] at h ⊢
    linarith
  let V : ℕ → ℝ := fun k ↦ Finset.univ.sup' Finset.univ_nonempty fun idx : Fin 3 ↦ t k idx / w idx
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦
    (div_nonneg (ht_nn k 0) (hw_pos 0).le).trans
      (Finset.le_sup' (f := fun idx : Fin 3 ↦ t k idx / w idx) (Finset.mem_univ 0))
  have ht_le_Vw : ∀ (k : ℕ) (idx : Fin 3), t k idx ≤ V k * w idx := fun k idx ↦
    (div_le_iff₀ (hw_pos idx)).mp
      (Finset.le_sup' (f := fun j : Fin 3 ↦ t k j / w j) (Finset.mem_univ idx))
  have htend : Tendsto (fun k : ℕ ↦ C_pert * γ₁ ^ k * (2 * w_max)) atTop (nhds 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ₁.1.le hγ₁.2).const_mul C_pert).mul_const
        (2 * w_max)
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend ε_w hε_pos
  have hK₀_le : ∀ k ≥ K₀, C_pert * γ₁ ^ k * (2 * w_max) ≤ ε_w := by
    intro k hk
    have hd := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hγ₁.1; positivity)] at hd
    exact hd.le
  let C₁ : ℝ := C_pert / w_min
  have hC₁_pos : 0 < C₁ := div_pos hC_pert hw_min_pos
  have hV_step : ∀ k ≥ K₀, V (k + 1) ≤ γ_G * V k + C₁ * γ₁ ^ k := by
    intro k hk
    refine (Finset.sup'_le_iff _ _).mpr fun idx _ ↦ (div_le_iff₀ (hw_pos idx)).mpr ?_
    have hGw_k : (G *ᵥ t k) idx ≤ V k * (G *ᵥ w) idx := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (ht_le_Vw k j) (hG_nn idx j)
      linarith
    have h01 : t k 0 + t k 1 ≤ (2 * w_max) * V k := by
      have h0 := (ht_le_Vw k 0).trans (mul_le_mul_of_nonneg_left (hw_le_max 0) (hV_nn k))
      have h1 := (ht_le_Vw k 1).trans (mul_le_mul_of_nonneg_left (hw_le_max 1) (hV_nn k))
      linarith
    have hpert : C_pert * γ₁ ^ k * (t k 0 + t k 1 + 1) ≤
        ε_w * V k + (C₁ * γ₁ ^ k) * w idx := by
      have h1 : C_pert * γ₁ ^ k * (t k 0 + t k 1 + 1) ≤
          (C_pert * γ₁ ^ k * (2 * w_max)) * V k + C_pert * γ₁ ^ k := by
        have hmul := mul_le_mul_of_nonneg_left (add_le_add_right h01 1)
          (by have := hγ₁.1; positivity : 0 ≤ C_pert * γ₁ ^ k)
        linarith
      have h2 : (C_pert * γ₁ ^ k * (2 * w_max)) * V k ≤ ε_w * V k :=
        mul_le_mul_of_nonneg_right (hK₀_le k hk) (hV_nn k)
      have h3 : C_pert * γ₁ ^ k ≤ (C₁ * γ₁ ^ k) * w idx := by
        have hw1 : 1 ≤ w idx / w_min := (one_le_div hw_min_pos).mpr (hw_min_le idx)
        have hmul := mul_le_mul_of_nonneg_left hw1
          (by have := hγ₁.1; positivity : 0 ≤ C_pert * γ₁ ^ k)
        calc C_pert * γ₁ ^ k = (C_pert * γ₁ ^ k) * 1 := (mul_one _).symm
          _ ≤ (C_pert * γ₁ ^ k) * (w idx / w_min) := hmul
          _ = (C₁ * γ₁ ^ k) * w idx := by dsimp only [C₁]; ring
      linarith
    have hmain : V k * (G *ᵥ w) idx + ε_w * V k ≤ (γ_G * V k) * w idx := by
      have hmul := mul_le_mul_of_nonneg_left (hε_le idx) (hV_nn k)
      linarith
    linarith [hstep k idx]
  let ρ₀ : ℝ := max γ_G γ₁
  have hρ₀_mem : ρ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hγ_G_pos (le_max_left _ _), max_lt hγ_G_lt hγ₁.2⟩
  have hV_step₀ : ∀ k ≥ K₀, V (k + 1) ≤ ρ₀ * V k + C₁ * ρ₀ ^ k := by
    intro k hk
    have h1 : γ_G * V k ≤ ρ₀ * V k :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hV_nn k)
    have h2 : C₁ * γ₁ ^ k ≤ C₁ * ρ₀ ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ₁.1.le (le_max_right _ _) k) hC₁_pos.le
    linarith [hV_step k hk]
  let ρ_star : ℝ := (ρ₀ + 1) / 2
  have hρ_star_mem : ρ_star ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [ρ_star]
    exact ⟨by linarith [hρ₀_mem.1], by linarith [hρ₀_mem.2]⟩
  have hρ₀_lt_star : ρ₀ < ρ_star := by dsimp only [ρ_star]; linarith [hρ₀_mem.2]
  let r : ℝ := ρ₀ / ρ_star
  have hr0 : 0 ≤ r := div_nonneg hρ₀_mem.1.le hρ_star_mem.1.le
  have hr1 : r < 1 := (div_lt_one hρ_star_mem.1).mpr hρ₀_lt_star
  let B_lin : ℝ := ((1 - r) / 2)⁻¹
  have hB_lin_pos : 0 < B_lin := inv_pos.mpr (half_pos (sub_pos.mpr hr1))
  let A_tail : ℝ := V K₀ + (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * B_lin + 1
  have hA_tail_pos : 0 < A_tail := by
    have : 0 ≤ V K₀ := hV_nn K₀
    have : 0 ≤ C₁ * ρ₀ ^ K₀ * ρ₀⁻¹ * B_lin := by have := hρ₀_mem.1; positivity
    dsimp only [A_tail]; linarith
  have hV_tail : ∀ m : ℕ, V (K₀ + m) ≤ A_tail * ρ_star ^ m := by
    intro m
    have hrec_m := scalar_perturbed_recursion_bound hρ₀_mem hV_step₀ m
    have hpow_le : ρ₀ ^ m ≤ ρ_star ^ m := pow_le_pow_left₀ hρ₀_mem.1.le hρ₀_lt_star.le m
    have hmul_pow : (m : ℝ) * ρ₀ ^ m ≤ B_lin * ρ_star ^ m := by
      have h1 := mul_le_mul_of_nonneg_right (nat_mul_pow_le_of_lt_one hr0 hr1 m)
        (pow_nonneg hρ_star_mem.1.le m)
      have h2 : ((m : ℝ) * r ^ m) * ρ_star ^ m = (m : ℝ) * ρ₀ ^ m := by
        dsimp only [r]
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m hρ_star_mem.1.ne')]
      linarith
    have h1 : ρ₀ ^ m * V K₀ ≤ V K₀ * ρ_star ^ m := by
      nlinarith [hV_nn K₀]
    have h2 : (m : ℝ) * (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * ρ₀ ^ m ≤
        ((C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * B_lin) * ρ_star ^ m := by
      have hc : 0 ≤ C₁ * ρ₀ ^ K₀ * ρ₀⁻¹ := by have := hρ₀_mem.1; positivity
      calc (m : ℝ) * (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * ρ₀ ^ m
          = (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * ((m : ℝ) * ρ₀ ^ m) := by ring
        _ ≤ (C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * (B_lin * ρ_star ^ m) := mul_le_mul_of_nonneg_left hmul_pow hc
        _ = ((C₁ * ρ₀ ^ K₀ * ρ₀⁻¹) * B_lin) * ρ_star ^ m := by ring
    have h3 : 0 ≤ ρ_star ^ m := pow_nonneg hρ_star_mem.1.le m
    dsimp only [A_tail]; linarith
  let S_init : Finset ℕ := Finset.range (K₀ + 1)
  have hS_ne : S_init.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K₀)⟩
  let M_init : ℝ := S_init.sup' hS_ne fun j ↦ V j * (ρ_star ^ j)⁻¹
  let M_V : ℝ := max (A_tail * (ρ_star ^ K₀)⁻¹) M_init
  have hMV_pos : 0 < M_V :=
    lt_of_lt_of_le (mul_pos hA_tail_pos (inv_pos.mpr (pow_pos hρ_star_mem.1 K₀))) (le_max_left _ _)
  have hV_all : ∀ k : ℕ, V k ≤ M_V * ρ_star ^ k := by
    intro k
    by_cases hk : k ≤ K₀
    · have hmem : k ∈ S_init := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hsup : V k * (ρ_star ^ k)⁻¹ ≤ M_V :=
        (Finset.le_sup' (f := fun j ↦ V j * (ρ_star ^ j)⁻¹) hmem).trans (le_max_right _ _)
      calc V k = (V k * (ρ_star ^ k)⁻¹) * ρ_star ^ k := by
            rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hρ_star_mem.1.ne'), mul_one]
        _ ≤ M_V * ρ_star ^ k := mul_le_mul_of_nonneg_right hsup (pow_nonneg hρ_star_mem.1.le k)
    · have hk_ge : K₀ ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
      have htail := hV_tail m
      have hpow_split : ρ_star ^ m = (ρ_star ^ K₀)⁻¹ * ρ_star ^ (K₀ + m) := by
        rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero K₀ hρ_star_mem.1.ne'), one_mul]
      have hle : A_tail * ρ_star ^ m ≤ M_V * ρ_star ^ (K₀ + m) := by
        rw [hpow_split, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (pow_nonneg hρ_star_mem.1.le (K₀ + m))
      exact htail.trans hle
  refine ⟨M_V * w_max, mul_pos hMV_pos hw_max_pos, ρ_star, hρ_star_mem, fun k idx ↦ ?_⟩
  calc t k idx ≤ V k * w idx := ht_le_Vw k idx
    _ ≤ (M_V * ρ_star ^ k) * w_max :=
        mul_le_mul (hV_all k) (hw_le_max idx) (hw_pos idx).le
          (mul_nonneg hMV_pos.le (pow_nonneg hρ_star_mem.1.le k))
    _ = (M_V * w_max) * ρ_star ^ k := by ring

end PerturbedSmallGain

/-! ### 2. Main linear convergence theorem for DTAC-ADDOPT -/

section MainConvergence

private lemma norm_augSumAvg_le_univ {n τbar m : ℕ}
    (w : Fin (τbar + 1) × Fin n → EuclideanSpace ℝ (Fin m)) :
    ‖augSumAvg w‖ ≤ (n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1)) * augEuclidNorm w := by
  have hcard : (Fintype.card (Fin (τbar + 1) × Fin n) : ℝ) = (n : ℝ) * ((τbar : ℝ) + 1) := by
    simp [Fintype.card_prod]; ring
  rw [augSumAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (τbar + 1) × Fin n))
    (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖w a‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← augEuclidNorm_sq, hcard] at hcs
  have hsum_le : ∑ a : Fin (τbar + 1) × Fin n, ‖w a‖ ≤
      √((n : ℝ) * ((τbar : ℝ) + 1)) * augEuclidNorm w := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (augEuclidNorm_nonneg w))
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hcs
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum_le)
    (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by ring)

private lemma norm_dtacAugZ_sub_augSumAvg_le' {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    (g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m)) (α : ℝ) (zStar : EuclideanSpace ℝ (Fin m))
    {y_ γ₁ T : ℝ} (hy'_nn : 0 ≤ y_) (hT_nn : 0 ≤ T) (hγ₁_nn : 0 ≤ γ₁) (k : ℕ) (i : Fin n)
    (hy_inv : (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_)
    (hy_err : |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ₁ ^ k) :
    ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) -
      augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)‖ ≤
      y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 +
        y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k *
          augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) := by
  obtain ⟨_, _, hbds⟩ := steinBlockNorm_augEuclidNorm_bounds hC hC_irr hτ hdiag
  let xk := dtacAugX (τbar := τbar) C τ g x₀ α k
  let yk := dtacAugY (τbar := τbar) C τ g x₀ α k
  let yinf := dtacAugYInf C τ τbar
  let xbar := augSumAvg xk
  let wx := xk - fun a ↦ yinf a • xbar
  have hyk_nn : 0 ≤ (yk (0, i))⁻¹ := inv_nonneg.mpr (dtacAugY_nonneg hC τ g x₀ α k (0, i))
  have hdecomp : dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - xbar =
      (yk (0, i))⁻¹ • wx (0, i) + ((yk (0, i))⁻¹ * yinf (0, i) - 1) • xbar := by
    change (yk (0, i))⁻¹ • xk (0, i) - xbar =
      (yk (0, i))⁻¹ • wx (0, i) + ((yk (0, i))⁻¹ * yinf (0, i) - 1) • xbar
    dsimp only [wx]
    rw [Pi.sub_apply, smul_sub, sub_smul, mul_smul, one_smul]; abel
  have h1 : ‖(yk (0, i))⁻¹ • wx (0, i)‖ ≤ y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 := by
    rw [norm_smul, Real.norm_of_nonneg hyk_nn]
    exact (mul_le_mul hy_inv (norm_apply_le_augEuclidNorm wx (0, i)) (norm_nonneg _) hy'_nn).trans
      (mul_le_mul_of_nonneg_left (hbds wx).1 hy'_nn)
  have h2 : ‖((yk (0, i))⁻¹ * yinf (0, i) - 1) • xbar‖ ≤
      y_ * T * ((n : ℝ)⁻¹ * √((n : ℝ) * ((τbar : ℝ) + 1))) * γ₁ ^ k * augEuclidNorm xk := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hy_err (norm_augSumAvg_le_univ xk) (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Main linear convergence theorem for DTAC-ADDOPT:** under irreducible column-stochastic
network weights `C`, bounded delays `τ i j ≤ τbar`, positive self-weights
`0 < delayBlock C τ 0 i i`, and `s`-strongly convex, `l`-smooth local objectives `f i` with
gradients `g i` and global minimizer `zStar`, there exists `α_max > 0` such that for every step
size `α ∈ (0, α_max)`, every agent's primal estimate `dtacAugZ ... k (0, i) - zStar` and the
global objective residual `globalObj f (dtacAugZ ... k (0, i)) - globalObj f zStar` decay
geometrically to `0`. -/
theorem dtacAddOpt_linear_convergence {n τbar m : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    (hself : ∀ i : Fin n, 0 < delayBlock C τ 0 i i)
    {f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l)
    (hconv : ∀ i, StrongConvexOn Set.univ s (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad l (f i) (g i))
    (x₀ : Fin n → EuclideanSpace ℝ (Fin m))
    {zStar : EuclideanSpace ℝ (Fin m)} (hmin : IsMinOn (globalObj f) Set.univ zStar) :
    ∃ α_max > 0, ∀ α ∈ Set.Ioo 0 α_max,
      ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (k : ℕ) (i : Fin n),
          ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ≤ M * ρ ^ k ∧
          globalObj f (dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i)) - globalObj f zStar ≤
            ((n : ℝ) * l / 2) * M ^ 2 * ρ ^ (2 * k) := by
  have hl : 0 < l := lt_of_lt_of_le hs hsl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  let i₀ : Fin n := ⟨0, Nat.pos_of_neZero n⟩
  have hdiag : ∃ i : Fin n, 0 < delayBlock C τ 0 i i := ⟨i₀, hself i₀⟩
  obtain ⟨α_max, hα_max, γ₁, hγ₁, C_pert, hC_pert, hgain⟩ :=
    exists_dtacError_gain_step hC hC_irr hτ hself hs hsl hconv hsmooth x₀ hmin
  obtain ⟨y₀, hy₀_pos, y_, hy'_pos, γ_y, hγ_y, T, hT_pos, hy_rates⟩ :=
    exists_dtacAugY_bounds_and_rates hC hC_irr hτ hself g x₀ 0
  refine ⟨α_max, hα_max, fun α hα ↦ ?_⟩
  obtain ⟨G, hG_nn, hG_ρ, hrec⟩ := hgain α hα
  obtain ⟨M_err, hM_err_pos, ρ_err, hρ_err, herr_decay⟩ :=
    exists_linear_decay_of_perturbed_gain_rec (dtacErrorVec C τ τbar g x₀ α zStar)
      (dtacErrorVec_nonneg C τ τbar g x₀ α zStar) G hG_nn hG_ρ hγ₁ hC_pert hrec
  let c_aug : ℝ := √((n : ℝ) * ((τbar : ℝ) + 1))
  let r_norm : ℝ := (n : ℝ)⁻¹ * c_aug
  let B_x : ℝ := M_err + (y₀ * c_aug) * M_err + (y₀ * c_aug) * ‖zStar‖
  have hBx_nn : 0 ≤ B_x := by dsimp only [B_x, c_aug]; positivity
  have hx_unif : ∀ k : ℕ, augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) ≤ B_x := by
    intro k
    have hx0 := augEuclidNorm_dtacAugX_le hC hC_irr hτ hdiag
      (fun a ↦ (hy_rates k).2.1 a) g x₀ α zStar k
    have he0 : dtacErrorVec C τ τbar g x₀ α zStar k 0 ≤ M_err :=
      (herr_decay k 0).trans (mul_le_of_le_one_right hM_err_pos.le
        (pow_le_one₀ hρ_err.1.le hρ_err.2.le))
    have he1 : dtacErrorVec C τ τbar g x₀ α zStar k 1 ≤ M_err :=
      (herr_decay k 1).trans (mul_le_of_le_one_right hM_err_pos.le
        (pow_le_one₀ hρ_err.1.le hρ_err.2.le))
    have hmul : (y₀ * c_aug) * dtacErrorVec C τ τbar g x₀ α zStar k 1 ≤ (y₀ * c_aug) * M_err :=
      mul_le_mul_of_nonneg_left he1 (by dsimp only [c_aug]; positivity)
    dsimp only [B_x, c_aug] at hmul ⊢
    linarith
  have hy_eq : ∀ k : ℕ, dtacAugY (τbar := τbar) C τ g x₀ α k =
      dtacAugY (τbar := τbar) C τ g x₀ 0 k :=
    fun k ↦ by rw [dtacAugY_eq_pow_mulVec, dtacAugY_eq_pow_mulVec]
  let ρ_star : ℝ := max ρ_err γ_y
  have hρ_star_mem : ρ_star ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hρ_err.1 (le_max_left _ _), max_lt hρ_err.2 hγ_y.2⟩
  let M : ℝ := y_ * M_err + y_ * T * r_norm * B_x + M_err
  have hM_pos : 0 < M := by
    have : 0 ≤ y_ * T * r_norm * B_x := by dsimp only [r_norm, c_aug]; positivity
    have : 0 < y_ * M_err := mul_pos hy'_pos hM_err_pos
    dsimp only [M]; linarith
  refine ⟨M, hM_pos, ρ_star, hρ_star_mem, fun k i ↦ ?_⟩
  have hpow_err : ρ_err ^ k ≤ ρ_star ^ k :=
    pow_le_pow_left₀ hρ_err.1.le (le_max_left _ _) k
  have hpow_y : γ_y ^ k ≤ ρ_star ^ k :=
    pow_le_pow_left₀ hγ_y.1.le (le_max_right _ _) k
  have he0_k : dtacErrorVec C τ τbar g x₀ α zStar k 0 ≤ M_err * ρ_star ^ k :=
    (herr_decay k 0).trans (mul_le_mul_of_nonneg_left hpow_err hM_err_pos.le)
  have he1_k : dtacErrorVec C τ τbar g x₀ α zStar k 1 ≤ M_err * ρ_star ^ k :=
    (herr_decay k 1).trans (mul_le_mul_of_nonneg_left hpow_err hM_err_pos.le)
  have hy_inv_k : (dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ ≤ y_ := by
    rw [hy_eq k]; exact (hy_rates k).2.2.1 i
  have hy_err_k : |(dtacAugY (τbar := τbar) C τ g x₀ α k (0, i))⁻¹ *
      dtacAugYInf C τ τbar (0, i) - 1| ≤ y_ * T * γ_y ^ k := by
    rw [hy_eq k]; exact (hy_rates k).2.2.2.2.1 i
  have hz_avg := norm_dtacAugZ_sub_augSumAvg_le' hC hC_irr hτ hdiag g x₀ α zStar
    hy'_pos.le hT_pos.le hγ_y.1.le k i hy_inv_k hy_err_k
  have hz_avg_decay : ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) -
      augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)‖ ≤
      (y_ * M_err + y_ * T * r_norm * B_x) * ρ_star ^ k := by
    have hterm1 : y_ * dtacErrorVec C τ τbar g x₀ α zStar k 0 ≤ (y_ * M_err) * ρ_star ^ k :=
      (mul_le_mul_of_nonneg_left he0_k hy'_pos.le).trans_eq (by ring)
    have hterm2 : y_ * T * r_norm * γ_y ^ k *
        augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k) ≤
        (y_ * T * r_norm * B_x) * ρ_star ^ k := by
      have hc_nn : 0 ≤ y_ * T * r_norm := by dsimp only [r_norm, c_aug]; positivity
      calc y_ * T * r_norm * γ_y ^ k * augEuclidNorm (dtacAugX (τbar := τbar) C τ g x₀ α k)
          ≤ y_ * T * r_norm * ρ_star ^ k * B_x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_y hc_nn) (hx_unif k)
              (augEuclidNorm_nonneg _) (mul_nonneg hc_nn (pow_nonneg hρ_star_mem.1.le k))
        _ = (y_ * T * r_norm * B_x) * ρ_star ^ k := by ring
    dsimp only [r_norm, c_aug] at hterm2 ⊢
    linarith
  have hz_star : ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ≤ M * ρ_star ^ k := by
    have htri : ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ≤
        ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) -
          augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)‖ +
        dtacErrorVec C τ τbar g x₀ α zStar k 1 := by
      rw [dtacErrorVec_one]
      simpa using norm_sub_le_norm_sub_add_norm_sub
        (dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i))
        (augSumAvg (dtacAugX (τbar := τbar) C τ g x₀ α k)) zStar
    dsimp only [M]; linarith
  refine ⟨hz_star, ?_⟩
  have hquad := (hasLipschitzGrad_globalObj hsmooth).sub_le_half_mul_norm_sub_sq_of_isMin hmin
    (dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i))
  have hsq : ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ^ 2 ≤
      M ^ 2 * ρ_star ^ (2 * k) := by
    calc ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ^ 2
        ≤ (M * ρ_star ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_star 2
      _ = M ^ 2 * (ρ_star ^ k) ^ 2 := mul_pow M (ρ_star ^ k) 2
      _ = M ^ 2 * ρ_star ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
  have hnl_nn : 0 ≤ (n : ℝ) * l / 2 := by positivity
  calc globalObj f (dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i)) - globalObj f zStar
      ≤ ((n : ℝ) * l / 2) * ‖dtacAugZ (τbar := τbar) C τ g x₀ α k (0, i) - zStar‖ ^ 2 := hquad
    _ ≤ ((n : ℝ) * l / 2) * (M ^ 2 * ρ_star ^ (2 * k)) := mul_le_mul_of_nonneg_left hsq hnl_nn
    _ = ((n : ℝ) * l / 2) * M ^ 2 * ρ_star ^ (2 * k) := by ring

end MainConvergence

/-! ### 3. Concrete two-agent heterogeneous-delay instantiation -/

section ConcreteInstantiation

private lemma strongConvexOn_two_norm_sub_sq {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    StrongConvexOn Set.univ (2 : ℝ) (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z - c‖ ^ 2 - 2 / 2 * ‖z‖ ^ 2) =
      fun z ↦ (-2 : ℝ) * ⟪c, z⟫_ℝ + ‖c‖ ^ 2 := by
    ext z
    rw [norm_sub_sq_real, real_inner_comm z c]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_right, inner_smul_right]
  nlinarith [sq_nonneg ‖c‖]

private lemma hasLipschitzGrad_two_norm_sub_sq {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) :
    TauCeti.HasLipschitzGrad (2 : ℝ) (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z - c‖ ^ 2)
      (fun z ↦ (2 : ℝ) • (z - c)) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hd := ((hasStrictFDerivAt_norm_sq (z - c)).hasFDerivAt).comp z
      ((hasFDerivAt_id z).sub_const c)
    refine hd.congr_fderiv ?_
    ext v
    simp [nsmul_eq_mul, smul_eq_mul]
  · have hsub : (2 : ℝ) • (x - c) - (2 : ℝ) • (y - c) = (2 : ℝ) • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- **Concrete two-agent heterogeneous-delay instantiation:** on `n = 2` agents in dimension
`m = 1` with maximum delay `τbar = 1`, asymmetric irreducible column-stochastic weight matrix
`C = [[1/2, 1/3], [1/2, 2/3]]`, heterogeneous link delays (`0` on self-loops and `1` on
off-diagonal edges), and strongly convex quadratic local costs `f₀(z) = ‖z‖²`,
`f₁(z) = ‖z - 2‖²` with unique global minimizer `zStar = 1`, `dtacAddOpt_linear_convergence`
yields an explicit step size `α > 0`, constant `M > 0`, and geometric rate `ρ ∈ (0, 1)`
certifying linear convergence for every initial profile `x₀`. -/
theorem exists_nontrivial_dtacAddOpt_linear_convergence
    (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : ℝ) / 2 else 1 / 3)
        else (if j = 0 then 1 / 2 else 2 / 3)
    let τ : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
    let target : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun i ↦ if i = 0 then 0 else WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i z ↦ ‖z - target i‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i z ↦ (2 : ℝ) • (z - target i)
    let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    ∃ α > 0, ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (k : ℕ) (i : Fin 2),
        ‖dtacAugZ (τbar := 1) C τ g x₀ α k (0, i) - zStar‖ ≤ M * ρ ^ k ∧
        globalObj f (dtacAugZ (τbar := 1) C τ g x₀ α k (0, i)) - globalObj f zStar ≤
          2 * M ^ 2 * ρ ^ (2 * k) := by
  intro C τ target f g zStar
  have hC : C ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [C]; norm_num
    · fin_cases j <;> simp [C, Fin.sum_univ_two]; norm_num
  have hC_irr : C.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hC.1]
    intro i j
    refine ⟨1, zero_lt_one, ?_⟩
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [C]
  have hτ : ∀ i j : Fin 2, τ i j ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [τ]
  have hself : ∀ i : Fin 2, 0 < delayBlock C τ 0 i i := by
    intro i
    fin_cases i <;> simp [delayBlock_apply, C, τ]
  have hconv : ∀ i : Fin 2, StrongConvexOn Set.univ (2 : ℝ) (f i) :=
    fun i ↦ strongConvexOn_two_norm_sub_sq (target i)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (2 : ℝ) (f i) (g i) :=
    fun i ↦ hasLipschitzGrad_two_norm_sub_sq (target i)
  have hmin : IsMinOn (globalObj f) Set.univ zStar := by
    intro z _
    have ht0 : target 0 = 0 := rfl
    have ht1 : target 1 = (2 : ℝ) • zStar := by
      ext j
      simp [target, zStar]
    have hval_star : globalObj f zStar = 2 * ‖zStar‖ ^ 2 := by
      rw [globalObj_apply, Fin.sum_univ_two]
      dsimp only [f]
      rw [ht0, ht1, sub_zero, show zStar - (2 : ℝ) • zStar = -zStar by module, norm_neg]
      ring
    have hval_z : globalObj f z = 2 * ‖z - zStar‖ ^ 2 + 2 * ‖zStar‖ ^ 2 := by
      rw [globalObj_apply, Fin.sum_univ_two]
      dsimp only [f]
      rw [ht0, ht1, sub_zero, norm_sub_sq_real, norm_sub_sq_real, inner_smul_right,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    change globalObj f zStar ≤ globalObj f z
    rw [hval_star, hval_z]
    linarith [sq_nonneg ‖z - zStar‖]
  obtain ⟨α_max, hα_max, hconv_main⟩ :=
    dtacAddOpt_linear_convergence (τbar := 1) hC hC_irr hτ hself (by norm_num) le_rfl
      hconv hsmooth x₀ hmin
  obtain ⟨M, hM, ρ_star, hρ_star, hbound⟩ :=
    hconv_main (α_max / 2) ⟨half_pos hα_max, half_lt_self hα_max⟩
  refine ⟨α_max / 2, half_pos hα_max, M, hM, ρ_star, hρ_star, fun k i ↦ ?_⟩
  obtain ⟨hz, hf⟩ := hbound k i
  refine ⟨hz, ?_⟩
  convert hf using 1
  norm_num

end ConcreteInstantiation

end

end

end Papers.arxiv_2510_02889
