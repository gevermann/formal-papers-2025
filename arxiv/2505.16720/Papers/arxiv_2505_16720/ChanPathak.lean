module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnús M. Halldórsson, Nicolaos Matsakis,
   Pavel Veselý, "Streaming Diameter of High-Dimensional Points", arXiv:2505.16720,
   https://arxiv.org/abs/2505.16720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16720.MinEnclosingBall
import Papers.arxiv_2505_16720.ChanPathakBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Chan–Pathak MEB Union Theorem (Theorem 7 / `th:chanPathak` of arXiv:2505.16720)

This module gives an unconditional proof under standard Lean axioms of **Theorem 7**
(`th:chanPathak`, originally Theorem 1 in Chan–Pathak, WADS 2011 / Comp. Geom. 2014):

If `K₁, ..., Kᵤ ⊆ S` are nonempty compact subsets of a proper real inner product space `E`,
with `Bᵢ = MEB(Kᵢ) = B(cᵢ, rᵢ)` satisfying:
1. `r₁ ≤ r₂ ≤ ... ≤ rᵤ` (`Monotone rs`), and
2. `Kᵢ ⊆ (1 + ε) Bⱼ` for all `i < j`,

then `B = MEB(⋃ᵢ Bᵢ)` satisfies `r(B) ≤ (1.22 + ε) · r(MEB(S))`.

## Proof overview

1. By translation and scaling, normalize `MEB(S) = B(0, 1)`. Lemma 1 (`lm:halfspace`) implies
   `‖cᵢ‖² + rᵢ² ≤ 1` for all `i` and `‖cᵢ - cⱼ‖² + rᵢ² ≤ (1 + ε)² rⱼ²` for all `i < j`.
2. For `ε ≥ 1 / 5`, centering at `0` already gives `r(B) ≤ √2 < 1.22 + 1 / 5 ≤ 1.22 + ε`.
3. For `0 ≤ ε < 1 / 5`, assume `R₀ := 1.22 + ε < r(B)`. The barycentric characterization of
   `MEB(⋃ᵢ Bᵢ)` (`exists_barycentric_weights_of_meb_iUnion_closedBall`) yields convex weights `μᵢ`
   with `∑ μᵢ cᵢ = c` and `‖cᵢ - c‖ = r(B) - rᵢ > R₀ - rᵢ` on the support of `μ`.
4. Splitting at `τ := 1 - 4 / 5 · ε`, combining the exact variance identity on `{rᵢ > τ}` with
   the pairwise bound on `rᵢ ≤ τ`, and applying finite Abel summation with the piecewise
   antiderivatives from `ChanPathakBounds.lean` yields a strictly positive lower bound across all
   three regimes of the tail mass `q = ∑_{rᵢ > τ} μᵢ`, contradicting `r(B) > R₀`.
-/

public section

namespace Papers.arxiv_2505_16720

open scoped RealInnerProductSpace BigOperators

/-! ### 1. Inner Product Variance Identities -/

/-- Exact variance identity in a real inner product space: if `∑ μᵢ = 1` and `∑ μᵢ cᵢ = c`,
then `2 * ∑ μᵢ ‖cᵢ - c‖² = ∑ᵢ ∑ⱼ μᵢ μⱼ ‖cᵢ - cⱼ‖²`. -/
private theorem variance_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ} (cs : Fin u → E) (μ : Fin u → ℝ) (c : E)
    (hsum : ∑ i, μ i = 1) (hbary : ∑ i, μ i • cs i = c) :
    2 * ∑ i, μ i * ‖cs i - c‖ ^ 2 = ∑ i, ∑ j, μ i * μ j * ‖cs i - cs j‖ ^ 2 := by
  have hzero : ∑ i, μ i • (cs i - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hbary, hsum, one_smul, sub_self]
  have hpair : ∀ i j : Fin u,
      ‖cs i - cs j‖ ^ 2 =
        ‖cs i - c‖ ^ 2 + ‖cs j - c‖ ^ 2 - 2 * ⟪cs i - c, cs j - c⟫ := by
    intro i j
    have hrew : cs i - cs j = (cs i - c) - (cs j - c) := by abel
    rw [hrew, norm_sub_sq_real]
    ring
  simp_rw [hpair, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hT1 : ∑ i : Fin u, ∑ j : Fin u, μ i * μ j * ‖cs i - c‖ ^ 2 =
      ∑ i : Fin u, μ i * ‖cs i - c‖ ^ 2 := by
    calc ∑ i : Fin u, ∑ j : Fin u, μ i * μ j * ‖cs i - c‖ ^ 2
        = ∑ i : Fin u, (μ i * ‖cs i - c‖ ^ 2) * ∑ j : Fin u, μ j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin u, μ i * ‖cs i - c‖ ^ 2 := by simp [hsum]
  have hT2 : ∑ i : Fin u, ∑ j : Fin u, μ i * μ j * ‖cs j - c‖ ^ 2 =
      ∑ j : Fin u, μ j * ‖cs j - c‖ ^ 2 := by
    calc ∑ i : Fin u, ∑ j : Fin u, μ i * μ j * ‖cs j - c‖ ^ 2
        = (∑ i : Fin u, μ i) * ∑ j : Fin u, μ j * ‖cs j - c‖ ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin u, μ j * ‖cs j - c‖ ^ 2 := by simp [hsum]
  have hT3 : ∑ i : Fin u, ∑ j : Fin u, μ i * μ j * (2 * ⟪cs i - c, cs j - c⟫) = 0 := by
    have hinner : ⟪∑ i, μ i • (cs i - c), ∑ j, μ j • (cs j - c)⟫ = 0 := by
      rw [hzero, inner_zero_left]
    have hexp : ∑ i : Fin u, ∑ j : Fin u, μ i * μ j * (2 * ⟪cs i - c, cs j - c⟫) =
        2 * ⟪∑ i, μ i • (cs i - c), ∑ j, μ j • (cs j - c)⟫ := by
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hexp, hinner, mul_zero]
  rw [hT1, hT2, hT3]
  ring

/-- Sub-cluster variance upper bound: for any subset `I` with total weight `q = ∑_{i ∈ I} μ i`,
`∑_{i ∈ I} ∑_{j ∈ I} μ i * μ j * ‖c i - c j‖ ^ 2 ≤ 2 * q * ∑_{i ∈ I} μ i * ‖c i‖ ^ 2`. -/
private theorem subcluster_variance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ} (I : Finset (Fin u)) (cs : Fin u → E) (μ : Fin u → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * ‖cs i - cs j‖ ^ 2 ≤
      2 * (∑ i ∈ I, μ i) * ∑ i ∈ I, μ i * ‖cs i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ I, μ i • cs i‖ ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * ⟪cs i, cs j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hexp : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * ‖cs i - cs j‖ ^ 2 =
      2 * (∑ i ∈ I, μ i) * (∑ i ∈ I, μ i * ‖cs i‖ ^ 2) - 2 * ‖∑ i ∈ I, μ i • cs i‖ ^ 2 := by
    have hpair : ∀ i j : Fin u,
        μ i * μ j * ‖cs i - cs j‖ ^ 2 =
          μ i * μ j * ‖cs i‖ ^ 2 + μ i * μ j * ‖cs j‖ ^ 2 - 2 * (μ i * μ j * ⟪cs i, cs j⟫) := by
      intro i j
      rw [norm_sub_sq_real]
      ring
    simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hT1 : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * ‖cs i‖ ^ 2 =
        (∑ j ∈ I, μ j) * (∑ i ∈ I, μ i * ‖cs i‖ ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hT2 : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * ‖cs j‖ ^ 2 =
        (∑ i ∈ I, μ i) * (∑ j ∈ I, μ j * ‖cs j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hT3 : ∑ i ∈ I, ∑ j ∈ I, 2 * (μ i * μ j * ⟪cs i, cs j⟫) =
        2 * ‖∑ i ∈ I, μ i • cs i‖ ^ 2 := by
      rw [hnorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hT1, hT2, hT3]
    ring
  rw [hexp]
  nlinarith [sq_nonneg ‖∑ i ∈ I, μ i • cs i‖]

/-! ### 2. Telescoping Abel-Summation Lower Bounds on `I₁` and `I₂` -/

/-- Abel-summation lower bound on `I₁ = {i | rs i ≤ τ}` via `phiLower`. -/
private theorem chan_pathak_I1_lower_bound {u : ℕ}
    (rs μ : Fin u → ℝ) (hrs_nn : ∀ i, 0 ≤ rs i) (hmono : Monotone rs)
    (hμ_nn : ∀ i, 0 ≤ μ i) (I₁ : Finset (Fin u)) (τ : ℝ) (hτ_pos : 0 < τ)
    (hI₁_le : ∀ i ∈ I₁, rs i ≤ τ)
    {A₁ B₁ R₀ t₀ t₁ : ℝ} (hA₁_pos : 0 < A₁) (hR₀_pos : 0 < R₀)
    (ht₀ : t₀ = R₀ / 2) (ht₀_le_t₁ : t₀ ≤ t₁)
    (ht₁_cond : ∀ t, t₁ < t → t ≤ τ → 2 * R₀ ≤ B₁ * t)
    (h2ApB : 2 * A₁ * (∑ i ∈ I₁, μ i) + B₁ = 4) :
    phiLower A₁ B₁ R₀ (∑ i ∈ I₁, μ i) t₀ t₁ τ ≤
      A₁ / 2 * (∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * min (rs i) (rs j) ^ 2) +
        B₁ / 2 * (∑ i ∈ I₁, μ i * rs i ^ 2) - 2 * R₀ * (∑ i ∈ I₁, μ i * rs i) := by
  set p := ∑ i ∈ I₁, μ i
  have hp_nn : 0 ≤ p := Finset.sum_nonneg (fun i _ ↦ hμ_nn i)
  have hphi0 : phiLower A₁ B₁ R₀ p t₀ t₁ 0 = 0 :=
    phiLower_zero (by rw [ht₀]; linarith)
  by_cases hI₁_empty : I₁ = ∅
  · simp only [hI₁_empty, Finset.sum_empty, mul_zero, add_zero, sub_zero]
    have h0le := phiLower_antitone hA₁_pos hp_nn h2ApB ht₀ hR₀_pos ht₀_le_t₁ ht₁_cond
      le_rfl hτ_pos.le le_rfl
    linarith
  · let e₁ : Fin I₁.card ≃o ↥I₁ := I₁.orderIsoOfFin rfl
    let a₁ : Fin I₁.card → ℝ := fun k ↦ rs (e₁ k).1
    let w₁ : Fin I₁.card → ℝ := fun k ↦ μ (e₁ k).1
    have ha₁_mono : Monotone a₁ := fun i j hij ↦ hmono (e₁.monotone hij)
    have hcard1_pos : 0 < I₁.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI₁_empty)
    have hsum_r : ∑ i ∈ I₁, μ i * rs i = ∑ k : Fin I₁.card, w₁ k * (a₁ k - 0) := by
      simp only [sub_zero, w₁, a₁]
      rw [← Finset.sum_coe_sort I₁]
      exact (Equiv.sum_comp e₁.toEquiv (fun x : ↥I₁ ↦ μ x.1 * rs x.1)).symm
    have hsum_r2 : ∑ i ∈ I₁, μ i * rs i ^ 2 = ∑ k : Fin I₁.card, w₁ k * (a₁ k ^ 2 - 0 ^ 2) := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, w₁, a₁]
      rw [← Finset.sum_coe_sort I₁]
      exact (Equiv.sum_comp e₁.toEquiv (fun x : ↥I₁ ↦ μ x.1 * rs x.1 ^ 2)).symm
    have hsum_min : ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * min (rs i) (rs j) ^ 2 =
        ∑ k : Fin I₁.card, ∑ l : Fin I₁.card,
          w₁ k * w₁ l * (min (a₁ k) (a₁ l) ^ 2 - 0 ^ 2) := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, w₁, a₁]
      rw [← Finset.sum_coe_sort I₁, ← Equiv.sum_comp e₁.toEquiv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_coe_sort I₁]
      exact (Equiv.sum_comp e₁.toEquiv
        (fun y : ↥I₁ ↦ μ (e₁ k).1 * μ y.1 * min (rs (e₁ k).1) (rs y.1) ^ 2)).symm
    obtain ⟨hA1, hA2, hA3⟩ := abel_sum_identities 0 a₁ w₁ ha₁_mono
    rw [hsum_r, hsum_r2, hsum_min, hA1, hA2, hA3]
    let prev : Fin I₁.card → ℝ :=
      fun k ↦ if h : 0 < k.val then a₁ ⟨k.val - 1, by omega⟩ else 0
    let S : Fin I₁.card → ℝ := fun k ↦ ∑ l : Fin I₁.card, if k ≤ l then w₁ l else 0
    have hcomb_eq :
        A₁ / 2 * (∑ k : Fin I₁.card, S k ^ 2 * (a₁ k ^ 2 - prev k ^ 2)) +
        B₁ / 2 * (∑ k : Fin I₁.card, S k * (a₁ k ^ 2 - prev k ^ 2)) -
        2 * R₀ * (∑ k : Fin I₁.card, S k * (a₁ k - prev k)) =
        ∑ k : Fin I₁.card,
          ((A₁ / 2 * S k ^ 2 + B₁ / 2 * S k) * (a₁ k ^ 2 - prev k ^ 2) -
            2 * R₀ * S k * (a₁ k - prev k)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb_eq]
    have hstep_k : ∀ k : Fin I₁.card,
        phiLower A₁ B₁ R₀ p t₀ t₁ (a₁ k) - phiLower A₁ B₁ R₀ p t₀ t₁ (prev k) ≤
          (A₁ / 2 * S k ^ 2 + B₁ / 2 * S k) * (a₁ k ^ 2 - prev k ^ 2) -
            2 * R₀ * S k * (a₁ k - prev k) := by
      intro k
      have hS0 : 0 ≤ S k := Finset.sum_nonneg fun l _ ↦ by
        split_ifs
        · exact hμ_nn (e₁ l).1
        · exact le_rfl
      have hSp : S k ≤ p := by
        have hp_eq : p = ∑ l : Fin I₁.card, w₁ l := by
          simp only [p, w₁]
          rw [← Finset.sum_coe_sort I₁]
          exact (Equiv.sum_comp e₁.toEquiv (fun x : ↥I₁ ↦ μ x.1)).symm
        rw [hp_eq]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact hμ_nn (e₁ l).1
      have hprev_nn : 0 ≤ prev k := by
        simp only [prev]
        split_ifs with hk
        · exact hrs_nn _
        · exact le_rfl
      have hprev_le : prev k ≤ a₁ k := by
        simp only [prev]
        split_ifs with hk
        · exact ha₁_mono (by simp [Fin.le_iff_val_le_val])
        · exact hrs_nn _
      exact phiLower_step hA₁_pos hS0 hSp h2ApB ht₀ hR₀_pos
        ht₀_le_t₁ ht₁_cond hprev_nn hprev_le (hI₁_le _ (e₁ k).2)
    have htel : ∑ k : Fin I₁.card,
        (phiLower A₁ B₁ R₀ p t₀ t₁ (a₁ k) - phiLower A₁ B₁ R₀ p t₀ t₁ (prev k)) =
        phiLower A₁ B₁ R₀ p t₀ t₁ (a₁ ⟨I₁.card - 1, by omega⟩) -
          phiLower A₁ B₁ R₀ p t₀ t₁ 0 := by
      have hlast := fin_telescoping_le (phiLower A₁ B₁ R₀ p t₀ t₁) 0 a₁ ⟨I₁.card - 1, by omega⟩
      have hall : ∀ k : Fin I₁.card, k ≤ ⟨I₁.card - 1, by omega⟩ := fun k ↦ by
        rw [Fin.le_iff_val_le_val]; dsimp; omega
      simpa [hall, prev] using hlast
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstep_k k
    rw [htel, hphi0, sub_zero] at hsum_le
    have hlast_le_τ : a₁ ⟨I₁.card - 1, by omega⟩ ≤ τ := hI₁_le _ (e₁ ⟨I₁.card - 1, by omega⟩).2
    have hanti := phiLower_antitone hA₁_pos hp_nn h2ApB ht₀ hR₀_pos ht₀_le_t₁ ht₁_cond
      (hrs_nn _) hlast_le_τ le_rfl
    exact hanti.trans hsum_le

/-- Abel-summation lower bound on `I₂ = {i | τ < rs i}` via `psiLower`. -/
private theorem chan_pathak_I2_lower_bound {u : ℕ}
    (rs μ : Fin u → ℝ) (hrs_le : ∀ i, rs i ≤ 1) (hmono : Monotone rs)
    (hμ_nn : ∀ i, 0 ≤ μ i) (I₂ : Finset (Fin u)) (τ : ℝ) (hτ_le1 : τ ≤ 1)
    (hI₂_ge : ∀ i ∈ I₂, τ ≤ rs i)
    {B₁ R₀ t₂ : ℝ} (ht₂_ge_τ : τ ≤ t₂)
    (ht₂_neg : ∀ t, τ ≤ t → t < t₂ → B₁ * t ≤ 2 * R₀)
    (ht₂_pos : ∀ t, t₂ < t → t ≤ 1 → 2 * R₀ ≤ B₁ * t) :
    psiLower B₁ R₀ (∑ i ∈ I₂, μ i) τ t₂ 1 ≤
      B₁ / 2 * (∑ i ∈ I₂, μ i * (rs i ^ 2 - τ ^ 2)) -
        2 * R₀ * (∑ i ∈ I₂, μ i * (rs i - τ)) := by
  set q := ∑ i ∈ I₂, μ i
  have hq_nn : 0 ≤ q := Finset.sum_nonneg (fun i _ ↦ hμ_nn i)
  have hpsiτ : psiLower B₁ R₀ q τ t₂ τ = 0 := psiLower_self ht₂_ge_τ
  by_cases hI₂_empty : I₂ = ∅
  · simp only [hI₂_empty, Finset.sum_empty, mul_zero, sub_zero]
    have h0le := psiLower_antitone hq_nn ht₂_neg ht₂_pos le_rfl hτ_le1 le_rfl
    linarith
  · let e₂ : Fin I₂.card ≃o ↥I₂ := I₂.orderIsoOfFin rfl
    let a₂ : Fin I₂.card → ℝ := fun k ↦ rs (e₂ k).1
    let w₂ : Fin I₂.card → ℝ := fun k ↦ μ (e₂ k).1
    have ha₂_mono : Monotone a₂ := fun i j hij ↦ hmono (e₂.monotone hij)
    have hcard2_pos : 0 < I₂.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI₂_empty)
    have hsum_r : ∑ i ∈ I₂, μ i * (rs i - τ) = ∑ k : Fin I₂.card, w₂ k * (a₂ k - τ) := by
      simp only [w₂, a₂]
      rw [← Finset.sum_coe_sort I₂]
      exact (Equiv.sum_comp e₂.toEquiv (fun x : ↥I₂ ↦ μ x.1 * (rs x.1 - τ))).symm
    have hsum_r2 : ∑ i ∈ I₂, μ i * (rs i ^ 2 - τ ^ 2) =
        ∑ k : Fin I₂.card, w₂ k * (a₂ k ^ 2 - τ ^ 2) := by
      simp only [w₂, a₂]
      rw [← Finset.sum_coe_sort I₂]
      exact (Equiv.sum_comp e₂.toEquiv (fun x : ↥I₂ ↦ μ x.1 * (rs x.1 ^ 2 - τ ^ 2))).symm
    obtain ⟨hB1, hB2, _⟩ := abel_sum_identities τ a₂ w₂ ha₂_mono
    rw [hsum_r, hsum_r2, hB1, hB2]
    let prev : Fin I₂.card → ℝ :=
      fun k ↦ if h : 0 < k.val then a₂ ⟨k.val - 1, by omega⟩ else τ
    let S : Fin I₂.card → ℝ := fun k ↦ ∑ l : Fin I₂.card, if k ≤ l then w₂ l else 0
    have hcomb_eq :
        B₁ / 2 * (∑ k : Fin I₂.card, S k * (a₂ k ^ 2 - prev k ^ 2)) -
        2 * R₀ * (∑ k : Fin I₂.card, S k * (a₂ k - prev k)) =
        ∑ k : Fin I₂.card,
          (B₁ / 2 * S k * (a₂ k ^ 2 - prev k ^ 2) - 2 * R₀ * S k * (a₂ k - prev k)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb_eq]
    have hstep_k : ∀ k : Fin I₂.card,
        psiLower B₁ R₀ q τ t₂ (a₂ k) - psiLower B₁ R₀ q τ t₂ (prev k) ≤
          B₁ / 2 * S k * (a₂ k ^ 2 - prev k ^ 2) - 2 * R₀ * S k * (a₂ k - prev k) := by
      intro k
      have hS0 : 0 ≤ S k := Finset.sum_nonneg fun l _ ↦ by
        split_ifs
        · exact hμ_nn (e₂ l).1
        · exact le_rfl
      have hSq : S k ≤ q := by
        have hq_eq : q = ∑ l : Fin I₂.card, w₂ l := by
          simp only [q, w₂]
          rw [← Finset.sum_coe_sort I₂]
          exact (Equiv.sum_comp e₂.toEquiv (fun x : ↥I₂ ↦ μ x.1)).symm
        rw [hq_eq]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact hμ_nn (e₂ l).1
      have hprev_ge : τ ≤ prev k := by
        simp only [prev]
        split_ifs with hk
        · exact hI₂_ge _ (e₂ ⟨k.val - 1, by omega⟩).2
        · exact le_rfl
      have hprev_le : prev k ≤ a₂ k := by
        simp only [prev]
        split_ifs with hk
        · exact ha₂_mono (by simp [Fin.le_iff_val_le_val])
        · exact hI₂_ge _ (e₂ k).2
      exact psiLower_step hS0 hSq ht₂_neg ht₂_pos hprev_ge hprev_le (hrs_le _)
    have htel : ∑ k : Fin I₂.card,
        (psiLower B₁ R₀ q τ t₂ (a₂ k) - psiLower B₁ R₀ q τ t₂ (prev k)) =
        psiLower B₁ R₀ q τ t₂ (a₂ ⟨I₂.card - 1, by omega⟩) - psiLower B₁ R₀ q τ t₂ τ := by
      have hlast := fin_telescoping_le (psiLower B₁ R₀ q τ t₂) τ a₂ ⟨I₂.card - 1, by omega⟩
      have hall : ∀ k : Fin I₂.card, k ≤ ⟨I₂.card - 1, by omega⟩ := fun k ↦ by
        rw [Fin.le_iff_val_le_val]; dsimp; omega
      simpa [hall, prev] using hlast
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstep_k k
    rw [htel, hpsiτ, sub_zero] at hsum_le
    have hanti := psiLower_antitone hq_nn ht₂_neg ht₂_pos
      (hI₂_ge _ (e₂ ⟨I₂.card - 1, by omega⟩).2) (hrs_le _) le_rfl
    exact hanti.trans hsum_le

/-! ### 3. Core Normalized Theorem and Full Chan–Pathak Theorem (`th:chanPathak`) -/

/-- Three-regime contradiction once `C + phiLower ... τ + psiLower ... 1 ≤ 0`. -/
private theorem chan_pathak_three_regimes_absurd {ε p q : ℝ}
    (hε : 0 ≤ ε) (hε_big : ε < 1 / 5) (hp_nn : 0 ≤ p) (hpq : p + q = 1)
    (htotal_le0 :
      let R₀ := 61 / 50 + ε
      let τ := 1 - 4 / 5 * ε
      let β := (1 + ε) ^ 2
      let A₁ := β + 1
      let B₁ := 2 * (1 - β * p + q)
      let C := (R₀ ^ 2 - 2 * R₀ * q * τ + q * τ ^ 2) - p * β * q * τ ^ 2 - q ^ 2 * (1 - τ ^ 2)
      let t₀ := R₀ / 2
      let t₁ := if 0 < B₁ then min τ (2 * R₀ / B₁) else τ
      let t₂ := if 0 < B₁ then max τ (min 1 (2 * R₀ / B₁)) else 1
      C + phiLower A₁ B₁ R₀ p t₀ t₁ τ + psiLower B₁ R₀ q τ t₂ 1 ≤ 0) :
    False := by
  dsimp only at htotal_le0
  set R₀ : ℝ := 61 / 50 + ε
  set τ : ℝ := 1 - 4 / 5 * ε
  set β : ℝ := (1 + ε) ^ 2
  set A₁ : ℝ := β + 1
  set B₁ : ℝ := 2 * (1 - β * p + q)
  set C : ℝ := (R₀ ^ 2 - 2 * R₀ * q * τ + q * τ ^ 2) - p * β * q * τ ^ 2 - q ^ 2 * (1 - τ ^ 2)
  set t₀ : ℝ := R₀ / 2
  set t₁ : ℝ := if 0 < B₁ then min τ (2 * R₀ / B₁) else τ
  set t₂ : ℝ := if 0 < B₁ then max τ (min 1 (2 * R₀ / B₁)) else 1
  have hτ_pos : 0 < τ := by simp only [τ]; linarith
  have hτ_le1 : τ ≤ 1 := by simp only [τ]; linarith
  have hA₁_pos : 0 < A₁ := by simp only [A₁, β]; positivity
  have hR₀_pos : 0 < R₀ := by simp only [R₀]; linarith
  have ht₀_lt_τ : t₀ < τ := by simp only [t₀, R₀, τ]; linarith
  have h2ApB : 2 * A₁ * p + B₁ = 4 := by simp only [A₁, B₁]; linarith
  have hlog_tau : Real.log (τ / t₀) ≤ 989 / 2000 - 323 / 200 * ε := by
    have hrew : τ / t₀ = (2 - (8 / 5 : ℝ) * ε) / ((61 / 50 : ℝ) + ε) := by
      simp only [τ, t₀, R₀]; field_simp; ring
    rw [hrew]
    exact log_ratio_le_linear hε hε_big.le
  by_cases hreg1 : B₁ ≤ 2 * R₀
  · -- Regime 1: `B₁ ≤ 2 * R₀` (`t₁ = τ`, `t₂ = 1`).
    have ht1_eq : t₁ = τ := by
      simp only [t₁]
      split_ifs with hB1
      · exact min_eq_left (hτ_le1.trans ((le_div_iff₀ hB1).mpr (by linarith)))
      · rfl
    have ht2_eq : t₂ = 1 := by
      simp only [t₂]
      split_ifs with hB1
      · have h1 : (1 : ℝ) ≤ 2 * R₀ / B₁ := (le_div_iff₀ hB1).mpr (by linarith)
        rw [min_eq_left h1, max_eq_right hτ_le1]
      · rfl
    have hphi_eq : phiLower A₁ B₁ R₀ p t₀ t₁ τ =
        ((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) -
          (1 / (4 * A₁)) *
            (4 * R₀ ^ 2 * Real.log (τ / t₀) - 4 * R₀ * B₁ * (τ - t₀) +
              B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2)) := by
      rw [ht1_eq]
      exact phiLower_eq_mid ht₀_lt_τ le_rfl
    have hpsi_eq : psiLower B₁ R₀ q τ t₂ 1 = q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ)) := by
      rw [ht2_eq]
      simpa using psiLower_eq_of_le (B := B₁) (R := R₀) (q := q) (τ := τ) (t₂ := 1) (t := 1) le_rfl
    have h4A_le0 : regime1Poly ε q ≤ 0 := by
      have hmul : 4 * A₁ * (C + phiLower A₁ B₁ R₀ p t₀ t₁ τ + psiLower B₁ R₀ q τ t₂ 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) htotal_le0
      rw [hphi_eq, hpsi_eq] at hmul
      have hlog_step : 4 * R₀ ^ 2 * Real.log (τ / t₀) ≤
          4 * R₀ ^ 2 * (989 / 2000 - 323 / 200 * ε) :=
        mul_le_mul_of_nonneg_left hlog_tau (by positivity)
      have hclear : 4 * A₁ * (C + (((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) -
            1 / (4 * A₁) * (4 * R₀ ^ 2 * Real.log (τ / t₀) - 4 * R₀ * B₁ * (τ - t₀) +
              B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2))) +
            q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ))) =
          4 * A₁ * (C + ((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) +
            q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ))) -
          (4 * R₀ ^ 2 * Real.log (τ / t₀) - 4 * R₀ * B₁ * (τ - t₀) +
            B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2)) := by
        field_simp [hA₁_pos.ne']
        ring
      rw [hclear] at hmul
      have hpoly_eq : regime1Poly ε q =
          4 * A₁ * (C + ((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) +
            q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ))) -
          (4 * R₀ ^ 2 * (989 / 2000 - 323 / 200 * ε) - 4 * R₀ * B₁ * (τ - t₀) +
            B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2)) :=
        regime1Poly_eq_params hpq
      linarith
    linarith [regime1Poly_pos hε hε_big.le q]
  · push Not at hreg1
    have hB1_pos : 0 < B₁ := by linarith
    by_cases hreg2 : B₁ ≤ 2 * R₀ / τ
    · -- Regime 2: `2 * R₀ < B₁ ≤ 2 * R₀ / τ` (`t₁ = τ`, `t₂ = 2 * R₀ / B₁ ∈ [τ, 1)`).
      have hτ_le_div : τ ≤ 2 * R₀ / B₁ := (le_div_iff₀ hB1_pos).mpr
        (by have := (le_div_iff₀ hτ_pos).mp hreg2; linarith)
      have hdiv_lt1 : 2 * R₀ / B₁ < 1 := (div_lt_one hB1_pos).mpr hreg1
      have ht1_eq : t₁ = τ := by simp [t₁, hB1_pos, min_eq_left hτ_le_div]
      have ht2_eq : t₂ = 2 * R₀ / B₁ := by
        simp [t₂, hB1_pos, min_eq_right hdiv_lt1.le, max_eq_right hτ_le_div]
      have hphi_eq : phiLower A₁ B₁ R₀ p t₀ t₁ τ =
          ((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) -
            (1 / (4 * A₁)) *
              (4 * R₀ ^ 2 * Real.log (τ / t₀) - 4 * R₀ * B₁ * (τ - t₀) +
                B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2)) := by
        rw [ht1_eq]
        exact phiLower_eq_mid ht₀_lt_τ le_rfl
      have hpsi_eq : psiLower B₁ R₀ q τ t₂ 1 =
          q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ)) -
            q * (B₁ - 2 * R₀) ^ 2 / (2 * B₁) := by
        rw [ht2_eq, psiLower_eq_of_gt hdiv_lt1]
        field_simp [hB1_pos.ne']
        ring
      have hdiff_bound : q * (B₁ - 2 * R₀) ^ 2 / (2 * B₁) ≤ R₀ * (4 / 5 * ε / τ) ^ 2 := by
        have hq_le1 : q ≤ 1 := by linarith only [hp_nn, hpq]
        have hB1_diff : B₁ - 2 * R₀ ≤ 2 * R₀ * (4 / 5 * ε / τ) := by
          have hrew : 2 * R₀ / τ - 2 * R₀ = 2 * R₀ * (4 / 5 * ε / τ) := by
            rw [show (4 / 5 * ε : ℝ) = 1 - τ by simp only [τ]; ring]
            field_simp [hτ_pos.ne']
          linarith only [hreg2, hrew]
        have hsq : (B₁ - 2 * R₀) ^ 2 ≤ (2 * R₀ * (4 / 5 * ε / τ)) ^ 2 := by
          rw [sq, sq]
          exact mul_self_le_mul_self (by linarith only [hreg1]) hB1_diff
        have h1 : q * (B₁ - 2 * R₀) ^ 2 / (2 * B₁) ≤ (B₁ - 2 * R₀) ^ 2 / (4 * R₀) := by
          have hnum : q * (B₁ - 2 * R₀) ^ 2 ≤ (B₁ - 2 * R₀) ^ 2 :=
            mul_le_of_le_one_left (sq_nonneg _) hq_le1
          calc q * (B₁ - 2 * R₀) ^ 2 / (2 * B₁)
              ≤ (B₁ - 2 * R₀) ^ 2 / (2 * B₁) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ ≤ (B₁ - 2 * R₀) ^ 2 / (4 * R₀) :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hreg1])
        have h2 : (B₁ - 2 * R₀) ^ 2 / (4 * R₀) ≤ R₀ * (4 / 5 * ε / τ) ^ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hrew : R₀ * (4 / 5 * ε / τ) ^ 2 * (4 * R₀) = (2 * R₀ * (4 / 5 * ε / τ)) ^ 2 := by
            ring
          linarith only [hsq, hrew]
        exact h1.trans h2
      have hq_lb : 61 / 100 + 3 / 4 * ε ≤ q := by
        have hp_eq : p = 1 - q := by linarith only [hpq]
        have hB1_eq : B₁ = 2 * (1 - β + (β + 1) * q) := by simp only [B₁, hp_eq]; ring
        have hq_ineq : R₀ + β - 1 < (β + 1) * q := by linarith only [hreg1, hB1_eq]
        have hstep : (61 / 100 + 3 / 4 * ε) * (β + 1) ≤ R₀ + β - 1 := by
          simp only [R₀, β]
          have hpol : (61 / 50 + ε + (1 + ε) ^ 2 - 1) -
              (61 / 100 + 3 / 4 * ε) * ((1 + ε) ^ 2 + 1) =
              ε * (7 / 25 - 111 / 100 * ε - 3 / 4 * ε ^ 2) := by ring
          have he2 : ε ^ 2 ≤ 1 / 5 * ε := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hε_big.le hε
          have hnn : 0 ≤ ε * (7 / 25 - 111 / 100 * ε - 3 / 4 * ε ^ 2) :=
            mul_nonneg hε (by linarith only [hε, hε_big, he2])
          linarith only [hpol, hnn]
        exact le_of_mul_le_mul_right (hstep.trans (by rw [mul_comm]; exact hq_ineq.le))
          (by simp only [β]; positivity)
      have hreg2_le0 : regime1Poly ε q - 4 * A₁ * R₀ * (4 / 5 * ε / τ) ^ 2 ≤ 0 := by
        have hmul : 4 * A₁ * (C + phiLower A₁ B₁ R₀ p t₀ t₁ τ + psiLower B₁ R₀ q τ t₂ 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) htotal_le0
        rw [hphi_eq, hpsi_eq] at hmul
        have hlog_step : 4 * R₀ ^ 2 * Real.log (τ / t₀) ≤
            4 * R₀ ^ 2 * (989 / 2000 - 323 / 200 * ε) :=
          mul_le_mul_of_nonneg_left hlog_tau (by positivity)
        have hclear : 4 * A₁ * (C + (((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) -
              1 / (4 * A₁) * (4 * R₀ ^ 2 * Real.log (τ / t₀) - 4 * R₀ * B₁ * (τ - t₀) +
                B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2))) +
              (q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ)) -
                q * (B₁ - 2 * R₀) ^ 2 / (2 * B₁))) =
            4 * A₁ * (C + ((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) +
              q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ))) -
            (4 * R₀ ^ 2 * Real.log (τ / t₀) - 4 * R₀ * B₁ * (τ - t₀) +
              B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2)) -
            4 * A₁ * (q * (B₁ - 2 * R₀) ^ 2 / (2 * B₁)) := by
          field_simp [hA₁_pos.ne']
          ring
        rw [hclear] at hmul
        have hpoly_eq : regime1Poly ε q =
            4 * A₁ * (C + ((A₁ / 2 * p ^ 2 + B₁ / 2 * p) * t₀ ^ 2 - 2 * R₀ * p * t₀) +
              q * (B₁ / 2 * (1 - τ ^ 2) - 2 * R₀ * (1 - τ))) -
            (4 * R₀ ^ 2 * (989 / 2000 - 323 / 200 * ε) - 4 * R₀ * B₁ * (τ - t₀) +
              B₁ ^ 2 / 2 * (τ ^ 2 - t₀ ^ 2)) :=
          regime1Poly_eq_params hpq
        have h4A_diff : 4 * A₁ * (q * (B₁ - 2 * R₀) ^ 2 / (2 * B₁)) ≤
            4 * A₁ * R₀ * (4 / 5 * ε / τ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdiff_bound (by positivity : 0 ≤ 4 * A₁)
          linarith only [this, show 4 * A₁ * (R₀ * (4 / 5 * ε / τ) ^ 2) =
            4 * A₁ * R₀ * (4 / 5 * ε / τ) ^ 2 by ring]
        linarith only [hmul, hlog_step, hpoly_eq, h4A_diff]
      have hpos := regime2_pos hε hε_big.le hq_lb
      change 0 < regime1Poly ε q - 4 * A₁ * R₀ * (4 / 5 * ε / τ) ^ 2 at hpos
      linarith only [hreg2_le0, hpos]
    · -- Regime 3: `2 * R₀ / τ < B₁` (`t₁ = 2 * R₀ / B₁ < τ`, `t₂ = τ`, `psi = 0`).
      push Not at hreg2
      have hdiv_lt_τ : 2 * R₀ / B₁ < τ := (div_lt_iff₀ hB1_pos).mpr
        (by have := (div_lt_iff₀ hτ_pos).mp hreg2; linarith)
      have hdiv_lt1 : 2 * R₀ / B₁ < 1 := hdiv_lt_τ.trans_le hτ_le1
      have ht1_eq : t₁ = 2 * R₀ / B₁ := by simp [t₁, hB1_pos, min_eq_right hdiv_lt_τ.le]
      have ht2_eq : t₂ = τ := by
        simp [t₂, hB1_pos, min_eq_right hdiv_lt1.le, max_eq_left hdiv_lt_τ.le]
      have hpsi_eq : psiLower B₁ R₀ q τ t₂ 1 = 0 := by
        rw [ht2_eq]
        exact psiLower_at_anchor hτ_le1
      have hphi_eq : phiLower A₁ B₁ R₀ p t₀ t₁ τ = -(R₀ ^ 2 / A₁) * Real.log (4 / B₁) := by
        rw [phiLower_eq_flat ht₀_lt_τ (by rw [ht1_eq]; exact hdiv_lt_τ), ht1_eq]
        have hratio : 2 * R₀ / B₁ / t₀ = 4 / B₁ := by
          simp only [t₀]; field_simp [hB1_pos.ne', hR₀_pos.ne']; norm_num
        rw [hratio]
        have hp_B1 : p = (4 - B₁) / (2 * A₁) := by
          rw [eq_div_iff (by positivity)]
          linarith
        rw [hp_B1]
        simp only [t₀]
        field_simp [hA₁_pos.ne', hB1_pos.ne']
        ring
      let z : ℝ := A₁ * p / 2
      have h1z : 1 - z = B₁ / 4 := by simp only [z]; linarith
      have hz0 : 0 ≤ z := by simp only [z]; positivity
      have hp_ub : p ≤ 39 / 100 - 13 / 10 * ε := by
        have h1 : 2 * A₁ * p < 4 - 2 * R₀ / τ := by linarith
        have h2 : 4 - 2 * R₀ / τ ≤ 2 * A₁ * (39 / 100 - 13 / 10 * ε) := by
          rw [sub_le_iff_le_add]
          have hmul : 4 * τ ≤ 2 * R₀ + 2 * A₁ * (39 / 100 - 13 / 10 * ε) * τ := by
            simp only [R₀, A₁, β, τ]
            have hpol : 2 * (61 / 50 + ε) + 2 * ((1 + ε) ^ 2 + 1) *
                (39 / 100 - 13 / 10 * ε) * (1 - 4 / 5 * ε) - 4 * (1 - 4 / 5 * ε) =
                ε * (39 / 125 - 377 / 250 * ε + 117 / 125 * ε ^ 2 + 52 / 25 * ε ^ 3) := by
              ring
            have hnn : 0 ≤ ε * (39 / 125 - 377 / 250 * ε + 117 / 125 * ε ^ 2 +
                52 / 25 * ε ^ 3) := by
              refine mul_nonneg hε ?_
              have h1 : 0 ≤ 39 / 125 - 377 / 250 * ε := by linarith
              have h2 : 0 ≤ 117 / 125 * ε ^ 2 + 52 / 25 * ε ^ 3 := by positivity
              linarith
            linarith
          have hdiv : 4 - 2 * A₁ * (39 / 100 - 13 / 10 * ε) ≤ 2 * R₀ / τ :=
            (le_div_iff₀ hτ_pos).mpr (by
              have hrew : (4 - 2 * A₁ * (39 / 100 - 13 / 10 * ε)) * τ =
                  4 * τ - 2 * A₁ * (39 / 100 - 13 / 10 * ε) * τ := by ring
              linarith only [hmul, hrew])
          linarith only [hdiv]
        exact le_of_mul_le_mul_left (by linarith only [h1, h2]) (by positivity : 0 < 2 * A₁)
      have hz1 : z ≤ 1 / 2 := by
        have hA : (1 + ε) ^ 2 + 1 ≤ 61 / 25 := by
          have hsq : (1 + ε) * (1 + ε) ≤ (6 / 5) * (6 / 5) :=
            mul_self_le_mul_self (by linarith only [hε]) (by linarith only [hε_big])
          linarith only [hsq, show (1 + ε) * (1 + ε) = (1 + ε) ^ 2 by ring]
        have hp39 : p ≤ 39 / 100 := by linarith only [hp_ub, hε]
        have hmul := mul_le_mul hA hp39 hp_nn (by norm_num)
        simp only [z, A₁, β]
        linarith only [hmul]
      have hlog4 : Real.log (4 / B₁) ≤ z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 2 := by
        have hrew : 4 / B₁ = (1 - z)⁻¹ := by rw [h1z, inv_div]
        rw [hrew, Real.log_inv]
        exact neg_log_one_sub_le_poly hz0 hz1
      have hr3_le0 : C - (R₀ ^ 2 / A₁) * (z + z ^ 2 / 2 + z ^ 3 / 3 + z ^ 4 / 2) ≤ 0 := by
        rw [hphi_eq, hpsi_eq, add_zero] at htotal_le0
        have hmul := mul_le_mul_of_nonneg_left hlog4 (by positivity : 0 ≤ R₀ ^ 2 / A₁)
        linarith
      have hq_eq : q = 1 - p := by linarith
      have hr3_pos := regime3_poly_pos hε hε_big.le hp_nn hp_ub
      simp only [R₀, τ, β, A₁, C, z, hq_eq] at hr3_le0
      linarith

/-- Core normalized Chan–Pathak bound (with optimal MEB normalized to `Metric.closedBall 0 1`). -/
private theorem chan_pathak_normalized {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {u : ℕ} (hu : 0 < u) {ε : ℝ} (hε : 0 ≤ ε)
    (cs : Fin u → E) (rs : Fin u → ℝ)
    (hrs_nn : ∀ i, 0 ≤ rs i) (hrs_le : ∀ i, rs i ≤ 1) (hmono : Monotone rs)
    (hA : ∀ i, ‖cs i‖ ^ 2 + rs i ^ 2 ≤ 1)
    (hB : ∀ i j : Fin u, i < j → ‖cs i - cs j‖ ^ 2 + rs i ^ 2 ≤ (1 + ε) ^ 2 * rs j ^ 2)
    {cB : E} {R : ℝ}
    (hU_meb : IsMinEnclosingBall (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) cB R) :
    R ≤ 61 / 50 + ε := by
  have hR_le_sqrt2 : R ≤ Real.sqrt 2 := by
    apply hU_meb.le_radius (c' := (0 : E))
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    refine closedBall_subset_closedBall_of_dist_add_le ?_ hxi
    rw [dist_zero_right]
    have hsq : (‖cs i‖ + rs i) ^ 2 ≤ 2 := by
      have hi := hA i
      nlinarith [sq_nonneg (‖cs i‖ - rs i)]
    exact Real.le_sqrt_of_sq_le hsq
  by_cases hε_big : 1 / 5 ≤ ε
  · have hsqrt2_lt : Real.sqrt 2 ≤ 71 / 50 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  push Not at hε_big
  set R₀ : ℝ := 61 / 50 + ε
  by_contra hgt
  push Not at hgt
  have hR₀_gt1 : 1 < R₀ := by simp only [R₀]; linarith
  have hR₀_pos : 0 < R₀ := by linarith
  have hR_gt : ∀ i, rs i < R := fun i ↦ lt_of_le_of_lt (hrs_le i) (hR₀_gt1.trans hgt)
  obtain ⟨μ, hμ_nn, hμ_sum, hμ_bary, hμ_act⟩ :=
    exists_barycentric_weights_of_meb_iUnion_closedBall hu cs rs hrs_nn hR_gt hU_meb
  have hstep_R0 : 2 * ∑ i, μ i * (R₀ - rs i) ^ 2 ≤ ∑ i, ∑ j, μ i * μ j * ‖cs i - cs j‖ ^ 2 := by
    rw [← variance_identity cs μ cB hμ_sum hμ_bary]
    have hterm : ∀ i, μ i * (R₀ - rs i) ^ 2 ≤ μ i * ‖cs i - cB‖ ^ 2 := by
      intro i
      by_cases hμ0 : μ i = 0
      · simp [hμ0]
      · have hpos : 0 < μ i := lt_of_le_of_ne (hμ_nn i) (Ne.symm hμ0)
        have hdist : ‖cs i - cB‖ = R - rs i := by
          rw [← dist_eq_norm]
          exact hμ_act i hpos
        rw [hdist]
        have h1 : 0 ≤ R₀ - rs i := by linarith [hrs_le i]
        have h2 : R₀ - rs i ≤ R - rs i := by linarith
        have hsq : (R₀ - rs i) ^ 2 ≤ (R - rs i) ^ 2 := by
          rw [sq, sq]
          exact mul_self_le_mul_self h1 h2
        exact mul_le_mul_of_nonneg_left hsq hpos.le
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hterm i)
    linarith
  set τ : ℝ := 1 - 4 / 5 * ε
  set β : ℝ := (1 + ε) ^ 2
  have hτ_pos : 0 < τ := by simp only [τ]; linarith
  have hτ_le1 : τ ≤ 1 := by simp only [τ]; linarith
  classical
  let I₁ : Finset (Fin u) := Finset.univ.filter (fun i ↦ rs i ≤ τ)
  let I₂ : Finset (Fin u) := Finset.univ.filter (fun i ↦ τ < rs i)
  have hI_disj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; linarith
  have hI_union : I₁ ∪ I₂ = Finset.univ := by
    ext i
    simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt (rs i) τ
  set p : ℝ := ∑ i ∈ I₁, μ i
  set q : ℝ := ∑ i ∈ I₂, μ i
  have hp_nn : 0 ≤ p := Finset.sum_nonneg (fun i _ ↦ hμ_nn i)
  have hq_nn : 0 ≤ q := Finset.sum_nonneg (fun i _ ↦ hμ_nn i)
  have hpq : p + q = 1 := by
    simp only [p, q]
    rw [← Finset.sum_union hI_disj, hI_union, hμ_sum]
  have hdouble_split :
      ∑ i : Fin u, ∑ j : Fin u, μ i * μ j * ‖cs i - cs j‖ ^ 2 =
        (∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * ‖cs i - cs j‖ ^ 2) +
        2 * (∑ i ∈ I₁, ∑ j ∈ I₂, μ i * μ j * ‖cs i - cs j‖ ^ 2) +
        (∑ i ∈ I₂, ∑ j ∈ I₂, μ i * μ j * ‖cs i - cs j‖ ^ 2) := by
    have hrow : ∀ f : Fin u → ℝ, ∑ i : Fin u, f i = (∑ i ∈ I₁, f i) + (∑ i ∈ I₂, f i) := by
      intro f
      rw [← hI_union, Finset.sum_union hI_disj]
    rw [hrow]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsym : ∑ i ∈ I₂, ∑ j ∈ I₁, μ i * μ j * ‖cs i - cs j‖ ^ 2 =
        ∑ i ∈ I₁, ∑ j ∈ I₂, μ i * μ j * ‖cs i - cs j‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sub_rev]
      ring
    rw [hsym]
    ring
  have hblock11 : ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * ‖cs i - cs j‖ ^ 2 ≤
      2 * β * p * (∑ i ∈ I₁, μ i * rs i ^ 2) -
        (β + 1) * (∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * min (rs i) (rs j) ^ 2) := by
    have hpair11 : ∀ i ∈ I₁, ∀ j ∈ I₁,
        μ i * μ j * ‖cs i - cs j‖ ^ 2 ≤
          μ i * μ j * (β * (rs i ^ 2 + rs j ^ 2) - (β + 1) * min (rs i) (rs j) ^ 2) := by
      intro i _ j _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hμ_nn i) (hμ_nn j))
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [min_eq_left (hmono hij.le)]
        linarith [hB i j hij]
      · rw [sub_self, norm_zero, zero_pow (by norm_num), min_self]
        have hβ1 : 1 ≤ β := by simp only [β]; nlinarith
        nlinarith [sq_nonneg (rs i)]
      · rw [min_eq_right (hmono hji.le), norm_sub_rev]
        linarith [hB j i hji]
    refine (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair11 i hi j hj).trans_eq ?_
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * (β * rs i ^ 2) =
        β * p * ∑ i ∈ I₁, μ i * rs i ^ 2 := by
      calc ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * (β * rs i ^ 2)
          = ∑ i ∈ I₁, (β * (μ i * rs i ^ 2)) * ∑ j ∈ I₁, μ j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = β * p * ∑ i ∈ I₁, μ i * rs i ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              simp only [p]; ring
    have h2 : ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * (β * rs j ^ 2) =
        β * p * ∑ i ∈ I₁, μ i * rs i ^ 2 := by
      calc ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * (β * rs j ^ 2)
          = (∑ i ∈ I₁, μ i) * ∑ j ∈ I₁, β * (μ j * rs j ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = β * p * ∑ i ∈ I₁, μ i * rs i ^ 2 := by
              rw [← Finset.mul_sum]
              simp only [p]; ring
    have h3 : ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * ((β + 1) * min (rs i) (rs j) ^ 2) =
        (β + 1) * ∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * min (rs i) (rs j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, h3]
    ring
  have hblock12 : ∑ i ∈ I₁, ∑ j ∈ I₂, μ i * μ j * ‖cs i - cs j‖ ^ 2 ≤
      p * β * (∑ j ∈ I₂, μ j * rs j ^ 2) - q * (∑ i ∈ I₁, μ i * rs i ^ 2) := by
    have hpair12 : ∀ i ∈ I₁, ∀ j ∈ I₂,
        μ i * μ j * ‖cs i - cs j‖ ^ 2 ≤ μ i * μ j * (β * rs j ^ 2 - rs i ^ 2) := by
      intro i hi j hj
      have hri : rs i ≤ τ := (Finset.mem_filter.mp hi).2
      have hrj : τ < rs j := (Finset.mem_filter.mp hj).2
      have hij : i < j := by
        by_contra hge
        push Not at hge
        linarith [hmono hge]
      exact mul_le_mul_of_nonneg_left (by linarith [hB i j hij]) (mul_nonneg (hμ_nn i) (hμ_nn j))
    refine (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair12 i hi j hj).trans_eq ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ I₁, ∑ j ∈ I₂, μ i * μ j * (β * rs j ^ 2) =
        p * β * ∑ j ∈ I₂, μ j * rs j ^ 2 := by
      calc ∑ i ∈ I₁, ∑ j ∈ I₂, μ i * μ j * (β * rs j ^ 2)
          = (∑ i ∈ I₁, μ i) * ∑ j ∈ I₂, β * (μ j * rs j ^ 2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = p * β * ∑ j ∈ I₂, μ j * rs j ^ 2 := by
              rw [← Finset.mul_sum]; simp only [p]; ring
    have h2 : ∑ i ∈ I₁, ∑ j ∈ I₂, μ i * μ j * rs i ^ 2 =
        q * ∑ i ∈ I₁, μ i * rs i ^ 2 := by
      calc ∑ i ∈ I₁, ∑ j ∈ I₂, μ i * μ j * rs i ^ 2
          = ∑ i ∈ I₁, (μ i * rs i ^ 2) * ∑ j ∈ I₂, μ j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = q * ∑ i ∈ I₁, μ i * rs i ^ 2 := by
              rw [← Finset.sum_mul]; simp only [q]; ring
    rw [h1, h2]
  have hblock22 : ∑ i ∈ I₂, ∑ j ∈ I₂, μ i * μ j * ‖cs i - cs j‖ ^ 2 ≤
      2 * q ^ 2 - 2 * q * ∑ i ∈ I₂, μ i * rs i ^ 2 := by
    have h1 := subcluster_variance_le I₂ cs μ
    have h2 : ∑ i ∈ I₂, μ i * ‖cs i‖ ^ 2 ≤ q - ∑ i ∈ I₂, μ i * rs i ^ 2 := by
      have hterm : ∀ i ∈ I₂, μ i * ‖cs i‖ ^ 2 ≤ μ i * (1 - rs i ^ 2) := fun i _ ↦
        mul_le_mul_of_nonneg_left (by linarith [hA i]) (hμ_nn i)
      calc ∑ i ∈ I₂, μ i * ‖cs i‖ ^ 2
          ≤ ∑ i ∈ I₂, μ i * (1 - rs i ^ 2) := Finset.sum_le_sum hterm
        _ = q - ∑ i ∈ I₂, μ i * rs i ^ 2 := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib, q]
    have h3 : 2 * q * ∑ i ∈ I₂, μ i * ‖cs i‖ ^ 2 ≤ 2 * q * (q - ∑ i ∈ I₂, μ i * rs i ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  set A₁ : ℝ := β + 1
  set B₁ : ℝ := 2 * (1 - β * p + q)
  have h2ApB : 2 * A₁ * p + B₁ = 4 := by simp only [A₁, B₁]; linarith
  have hA₁_pos : 0 < A₁ := by simp only [A₁, β]; positivity
  have hlhs_split : ∑ i : Fin u, μ i * (R₀ - rs i) ^ 2 =
      R₀ ^ 2 - 2 * R₀ * ((∑ i ∈ I₁, μ i * rs i) + (∑ i ∈ I₂, μ i * rs i)) +
        ((∑ i ∈ I₁, μ i * rs i ^ 2) + (∑ i ∈ I₂, μ i * rs i ^ 2)) := by
    have h1 : ∀ i, μ i * (R₀ - rs i) ^ 2 = μ i * R₀ ^ 2 - 2 * R₀ * (μ i * rs i) + μ i * rs i ^ 2 :=
      fun i ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul,
      ← Finset.mul_sum]
    have hsp1 : ∑ i : Fin u, μ i * rs i = (∑ i ∈ I₁, μ i * rs i) + (∑ i ∈ I₂, μ i * rs i) := by
      rw [← hI_union, Finset.sum_union hI_disj]
    have hsp2 : ∑ i : Fin u, μ i * rs i ^ 2 =
        (∑ i ∈ I₁, μ i * rs i ^ 2) + (∑ i ∈ I₂, μ i * rs i ^ 2) := by
      rw [← hI_union, Finset.sum_union hI_disj]
    rw [hsp1, hsp2]
  set C : ℝ := (R₀ ^ 2 - 2 * R₀ * q * τ + q * τ ^ 2) - p * β * q * τ ^ 2 - q ^ 2 * (1 - τ ^ 2)
  have hcomb_le0 :
      C +
      (A₁ / 2 * (∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * min (rs i) (rs j) ^ 2) +
        B₁ / 2 * (∑ i ∈ I₁, μ i * rs i ^ 2) - 2 * R₀ * (∑ i ∈ I₁, μ i * rs i)) +
      (B₁ / 2 * (∑ i ∈ I₂, μ i * (rs i ^ 2 - τ ^ 2)) -
        2 * R₀ * (∑ i ∈ I₂, μ i * (rs i - τ))) ≤ 0 := by
    have hI2_r : ∑ i ∈ I₂, μ i * (rs i - τ) = (∑ i ∈ I₂, μ i * rs i) - q * τ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q]
    have hI2_r2 : ∑ i ∈ I₂, μ i * (rs i ^ 2 - τ ^ 2) = (∑ i ∈ I₂, μ i * rs i ^ 2) - q * τ ^ 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q]
    rw [hI2_r, hI2_r2]
    have hkey : 2 * ∑ i : Fin u, μ i * (R₀ - rs i) ^ 2 ≤
        (2 * β * p * (∑ i ∈ I₁, μ i * rs i ^ 2) -
          (β + 1) * (∑ i ∈ I₁, ∑ j ∈ I₁, μ i * μ j * min (rs i) (rs j) ^ 2)) +
        2 * (p * β * (∑ j ∈ I₂, μ j * rs j ^ 2) - q * (∑ i ∈ I₁, μ i * rs i ^ 2)) +
        (2 * q ^ 2 - 2 * q * ∑ i ∈ I₂, μ i * rs i ^ 2) := by
      linarith [hstep_R0, hdouble_split, hblock11, hblock12, hblock22]
    rw [hlhs_split] at hkey
    simp only [C, A₁, B₁]
    linarith
  set t₀ : ℝ := R₀ / 2
  set t₁ : ℝ := if 0 < B₁ then min τ (2 * R₀ / B₁) else τ
  set t₂ : ℝ := if 0 < B₁ then max τ (min 1 (2 * R₀ / B₁)) else 1
  have ht₀_le_τ : t₀ ≤ τ := by simp only [t₀, R₀, τ]; linarith
  have ht₀_le_t₁ : t₀ ≤ t₁ := by
    simp only [t₁]
    split_ifs with hB1
    · refine le_min ht₀_le_τ ?_
      rw [le_div_iff₀ hB1]
      have hB1_le4 : B₁ ≤ 4 := by
        have h1 : 0 ≤ 2 * A₁ * p := by positivity
        linarith
      have hmul : R₀ / 2 * B₁ ≤ R₀ / 2 * 4 := mul_le_mul_of_nonneg_left hB1_le4 (by linarith)
      simp only [t₀]; linarith
    · exact ht₀_le_τ
  have ht₁_cond : ∀ t, t₁ < t → t ≤ τ → 2 * R₀ ≤ B₁ * t := by
    intro t ht ht_τ
    simp only [t₁] at ht
    split_ifs at ht with hB1
    · by_cases hmin : τ ≤ 2 * R₀ / B₁
      · rw [min_eq_left hmin] at ht; linarith
      · push Not at hmin
        rw [min_eq_right hmin.le] at ht
        have := mul_le_mul_of_nonneg_left ht.le hB1.le
        rwa [mul_div_cancel₀ _ hB1.ne'] at this
    · linarith
  have ht₂_ge_τ : τ ≤ t₂ := by
    simp only [t₂]
    split_ifs with hB1
    · exact le_max_left _ _
    · exact hτ_le1
  have ht₂_neg : ∀ t, τ ≤ t → t < t₂ → B₁ * t ≤ 2 * R₀ := by
    intro t ht_τ ht
    simp only [t₂] at ht
    split_ifs at ht with hB1
    · have ht_lt : t < min 1 (2 * R₀ / B₁) := by
        rcases lt_max_iff.mp ht with h1 | h2
        · linarith
        · exact h2
      have ht_div : t ≤ 2 * R₀ / B₁ := (lt_of_lt_of_le ht_lt (min_le_right _ _)).le
      have := mul_le_mul_of_nonneg_left ht_div hB1.le
      rwa [mul_div_cancel₀ _ hB1.ne'] at this
    · push Not at hB1
      exact (mul_nonpos_of_nonpos_of_nonneg hB1 (hτ_pos.le.trans ht_τ)).trans (by linarith)
  have ht₂_pos : ∀ t, t₂ < t → t ≤ 1 → 2 * R₀ ≤ B₁ * t := by
    intro t ht ht1
    simp only [t₂] at ht
    split_ifs at ht with hB1
    · have ht_gt : min 1 (2 * R₀ / B₁) < t := lt_of_le_of_lt (le_max_right _ _) ht
      by_cases h1 : 1 ≤ 2 * R₀ / B₁
      · rw [min_eq_left h1] at ht_gt; linarith
      · push Not at h1
        rw [min_eq_right h1.le] at ht_gt
        have := mul_le_mul_of_nonneg_left ht_gt.le hB1.le
        rwa [mul_div_cancel₀ _ hB1.ne'] at this
    · linarith
  have hI1_lb := chan_pathak_I1_lower_bound rs μ hrs_nn hmono hμ_nn I₁ τ hτ_pos
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) hA₁_pos hR₀_pos rfl ht₀_le_t₁ ht₁_cond h2ApB
  have hI2_lb := chan_pathak_I2_lower_bound rs μ hrs_le hmono hμ_nn I₂ τ hτ_le1
    (fun i hi ↦ (Finset.mem_filter.mp hi).2.le) ht₂_ge_τ ht₂_neg ht₂_pos
  have htotal_le0 : C + phiLower A₁ B₁ R₀ p t₀ t₁ τ + psiLower B₁ R₀ q τ t₂ 1 ≤ 0 := by
    linarith [hcomb_le0, hI1_lb, hI2_lb]
  exact chan_pathak_three_regimes_absurd hε hε_big hp_nn hpq htotal_le0

/-- **Theorem 7** (`th:chanPathak` in `arXiv:2505.16720`; Theorem 1 in Chan–Pathak, WADS 2011):
Let `K₁, ..., Kᵤ` be nonempty compact subsets of a point set `S` in a real inner product space `E`,
with `Bᵢ = MEB(Kᵢ) = Metric.closedBall (cs i) (rs i)` such that:
1. `rs` is monotone increasing (`Monotone rs`), and
2. `Kᵢ ⊆ Metric.closedBall (cs j) ((1 + ε) * rs j)` for each `i < j`.

Then the minimum enclosing ball `B = MEB(⋃ᵢ Bᵢ)` satisfies
`rB ≤ (1.22 + ε) * rS`, where `rS` is the radius of `MEB(S)`. -/
theorem chan_pathak_meb_union_radius_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ} (hu : 0 < u) {ε : ℝ} (hε : 0 ≤ ε)
    {S : Set E} {cS : E} {rS : ℝ} (hS_meb : IsMinEnclosingBall S cS rS)
    {K : Fin u → Set E} (hK_ne : ∀ i, (K i).Nonempty) (hK_comp : ∀ i, IsCompact (K i))
    (hK_sub : ∀ i, K i ⊆ S)
    {cs : Fin u → E} {rs : Fin u → ℝ}
    (hB_meb : ∀ i, IsMinEnclosingBall (K i) (cs i) (rs i))
    (hmono : Monotone rs)
    (hinc : ∀ i j : Fin u, i < j → K i ⊆ Metric.closedBall (cs j) ((1 + ε) * rs j))
    {cB : E} {rB : ℝ}
    (hU_meb : IsMinEnclosingBall (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) cB rB) :
    rB ≤ (61 / 50 + ε) * rS := by
  by_cases hnt : Nontrivial E
  · by_cases hrS0 : rS = 0
    · have hrs0 : ∀ i, rs i = 0 := fun i ↦
        le_antisymm (hrS0 ▸ (hB_meb i).radius_mono hS_meb (hK_sub i)) (hB_meb i).radius_nonneg
      have hcs_eq : ∀ i, cs i = cS := by
        intro i
        obtain ⟨x, hx⟩ := hK_ne i
        have h1 : dist x cS = 0 :=
          le_antisymm (hrS0 ▸ hS_meb.dist_le (hK_sub i hx)) dist_nonneg
        have h2 : dist x (cs i) = 0 :=
          le_antisymm (hrs0 i ▸ (hB_meb i).dist_le hx) dist_nonneg
        rw [← dist_eq_zero.mp h2, dist_eq_zero.mp h1]
      have hsub : (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) ⊆ Metric.closedBall cS 0 := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
        rw [hcs_eq i, hrs0 i] at hxi
        exact hxi
      have hrB0 : rB ≤ 0 := hU_meb.le_radius hsub
      rw [hrS0, mul_zero]
      exact hrB0
    · have hrS_pos : 0 < rS := lt_of_le_of_ne hS_meb.radius_nonneg (Ne.symm hrS0)
      let cs' : Fin u → E := fun i ↦ rS⁻¹ • (cs i - cS)
      let rs' : Fin u → ℝ := fun i ↦ rs i / rS
      let cB' : E := rS⁻¹ • (cB - cS)
      let R' : ℝ := rB / rS
      have hdist_scale : ∀ x y : E,
          dist (rS⁻¹ • (x - cS)) (rS⁻¹ • (y - cS)) = dist x y / rS := by
        intro x y
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrS_pos.le), inv_mul_eq_div]
      have hrs'_nn : ∀ i, 0 ≤ rs' i := fun i ↦
        div_nonneg (hB_meb i).radius_nonneg hrS_pos.le
      have hrs'_le : ∀ i, rs' i ≤ 1 := fun i ↦
        (div_le_one hrS_pos).mpr ((hB_meb i).radius_mono hS_meb (hK_sub i))
      have hmono' : Monotone rs' := fun i j hij ↦
        div_le_div_of_nonneg_right (hmono hij) hrS_pos.le
      have hA' : ∀ i, ‖cs' i‖ ^ 2 + rs' i ^ 2 ≤ 1 := by
        intro i
        obtain ⟨q, hqK, _, hpyth⟩ :=
          exists_boundary_dist_sq_ge_of_isMinEnclosingBall (hK_ne i) (hK_comp i) (hB_meb i) cS
        have hqS : dist cS q ≤ rS := by
          rw [dist_comm]
          exact hS_meb.dist_le (hK_sub i hqK)
        have hsq : dist cS (cs i) ^ 2 + rs i ^ 2 ≤ rS ^ 2 := by
          nlinarith [dist_nonneg (x := cS) (y := q)]
        have hnorm_c : ‖cs' i‖ = dist cS (cs i) / rS := by
          simp only [cs', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrS_pos.le),
            ← dist_eq_norm, dist_comm (cs i) cS, inv_mul_eq_div]
        rw [hnorm_c]
        simp only [rs']
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hrS_pos)]
        exact hsq
      have hB' : ∀ i j : Fin u, i < j →
          ‖cs' i - cs' j‖ ^ 2 + rs' i ^ 2 ≤ (1 + ε) ^ 2 * rs' j ^ 2 := by
        intro i j hij
        obtain ⟨q, hqK, _, hpyth⟩ :=
          exists_boundary_dist_sq_ge_of_isMinEnclosingBall (hK_ne i) (hK_comp i) (hB_meb i) (cs j)
        have hqBj : dist (cs j) q ≤ (1 + ε) * rs j := by
          rw [dist_comm]
          exact Metric.mem_closedBall.mp (hinc i j hij hqK)
        have hsq : dist (cs j) (cs i) ^ 2 + rs i ^ 2 ≤ ((1 + ε) * rs j) ^ 2 := by
          have hnn : 0 ≤ (1 + ε) * rs j := mul_nonneg (by linarith) (hB_meb j).radius_nonneg
          nlinarith [dist_nonneg (x := cs j) (y := q)]
        have hnorm_diff : ‖cs' i - cs' j‖ = dist (cs j) (cs i) / rS := by
          rw [← dist_eq_norm, hdist_scale, dist_comm]
        rw [hnorm_diff]
        simp only [rs']
        have hrew : (1 + ε) ^ 2 * (rs j / rS) ^ 2 = ((1 + ε) * rs j) ^ 2 / rS ^ 2 := by ring
        rw [div_pow, div_pow, ← add_div, hrew]
        exact div_le_div_of_nonneg_right hsq (sq_nonneg rS)
      have hU_meb' :
          IsMinEnclosingBall (⋃ i : Fin u, Metric.closedBall (cs' i) (rs' i)) cB' R' := by
        rw [isMinEnclosingBall_iff]
        refine ⟨div_nonneg hU_meb.radius_nonneg hrS_pos.le, ?_, ?_⟩
        · intro x hx
          rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
          let y : E := cS + rS • x
          have hy_scale : rS⁻¹ • (y - cS) = x := by
            simp only [y, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrS_pos.ne', one_smul]
          have hy_ball : y ∈ Metric.closedBall (cs i) (rs i) := by
            rw [Metric.mem_closedBall] at hxi ⊢
            rw [← hy_scale] at hxi
            have hsc := hdist_scale y (cs i)
            rw [hsc, div_le_div_iff_of_pos_right hrS_pos] at hxi
            exact hxi
          have hy_U : dist y cB ≤ rB := hU_meb.dist_le (Set.mem_iUnion.mpr ⟨i, hy_ball⟩)
          rw [Metric.mem_closedBall, ← hy_scale, hdist_scale]
          exact div_le_div_of_nonneg_right hy_U hrS_pos.le
        · intro c' r' hsub'
          let c_orig : E := cS + rS • c'
          have hc'_eq : rS⁻¹ • (c_orig - cS) = c' := by
            simp only [c_orig, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrS_pos.ne',
              one_smul]
          have hsub_orig : (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) ⊆
              Metric.closedBall c_orig (r' * rS) := by
            intro y hy
            rcases Set.mem_iUnion.mp hy with ⟨i, hyi⟩
            let x : E := rS⁻¹ • (y - cS)
            have hx_ball : x ∈ Metric.closedBall (cs' i) (rs' i) := by
              rw [Metric.mem_closedBall, hdist_scale]
              exact div_le_div_of_nonneg_right (Metric.mem_closedBall.mp hyi) hrS_pos.le
            have hx_c' : dist x c' ≤ r' :=
              Metric.mem_closedBall.mp (hsub' (Set.mem_iUnion.mpr ⟨i, hx_ball⟩))
            rw [← hc'_eq, hdist_scale] at hx_c'
            exact Metric.mem_closedBall.mpr ((div_le_iff₀ hrS_pos).mp hx_c')
          have hrB_le : rB ≤ r' * rS := hU_meb.le_radius hsub_orig
          exact (div_le_iff₀ hrS_pos).mpr hrB_le
      have hres := chan_pathak_normalized hu hε cs' rs' hrs'_nn hrs'_le hmono' hA' hB' hU_meb'
      exact (div_le_iff₀ hrS_pos).mp hres
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hrB0 : rB ≤ 0 := by
      apply hU_meb.le_radius (c' := cB)
      intro x _
      rw [Metric.mem_closedBall, Subsingleton.elim x cB, dist_self]
    have hrhs_nn : 0 ≤ (61 / 50 + ε) * rS :=
      mul_nonneg (by linarith) hS_meb.radius_nonneg
    exact hrB0.trans hrhs_nn

end Papers.arxiv_2505_16720
