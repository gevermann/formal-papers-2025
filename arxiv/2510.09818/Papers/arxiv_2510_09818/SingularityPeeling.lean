module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import Papers.arxiv_2510_09818.SimplexIndices
public import Papers.arxiv_2510_09818.SingularityIntegral

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Singularity Integral Peeling and Uniform Upper Bound (`uIntegral_le`)

This module completes the uniform singularity integral upper bound (`\eqref{U:UB}`) in the rough
regime `0 < H < 1 / 2` (`arXiv:2510.09818v1`, `fourier-dim-4.tex`) by composing the one-step
peeling estimates of `SingularityIntegral`:

1. Uniform constants `largeBaseC` and `uBoundConst`.
2. Top-coordinate exponential-damping peel `uLIntegral_peel_top` (Step 4).
3. Two-step parity peel `uLIntegral_peel_add_two` for `1 ≤ T` (Steps 6–7).
4. Base-step bound `uLIntegral_one_le`, inductive large-`T` bound `uLIntegral_le_largeT`, and the
   combined uniform upper bound `uIntegral_le` for all `0 < T` (Step 8).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2510_09818

open scoped Papers.arxiv_2510_09818

/-! ### 1. Uniform Constants -/

section PeelingConstants

/-- Auxiliary base constant dominating all 1D singularity and exponential peeling factors. -/
noncomputable def largeBaseC (H K : ℝ) : ℝ :=
  max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹) *
    max 1 (expIntegralConst H) *
    max 1 (K ^ (-(1 / (2 * H)))) *
    max 1 K⁻¹

theorem largeBaseC_def (H K : ℝ) :
    largeBaseC H K =
      max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹) *
        max 1 (expIntegralConst H) *
        max 1 (K ^ (-(1 / (2 * H)))) *
        max 1 K⁻¹ := by rfl

theorem one_le_largeBaseC (H K : ℝ) : 1 ≤ largeBaseC H K := by
  rw [largeBaseC_def]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _))
    (le_max_left _ _)

theorem smallTC1_le_largeBaseC (H K : ℝ) : smallTC1 H ≤ largeBaseC H K := by
  rw [largeBaseC_def, smallTC1_def]
  have h1 : max (2 * H)⁻¹ (1 - 2 * H)⁻¹ ≤ max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹) := le_max_right _ _
  have hA : 0 ≤ max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹) := zero_le_one.trans (le_max_left _ _)
  have hprod : 1 ≤ max 1 (expIntegralConst H) * max 1 (K ^ (-(1 / (2 * H)))) * max 1 K⁻¹ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  calc max (2 * H)⁻¹ (1 - 2 * H)⁻¹
      ≤ max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹) := h1
    _ = max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹) * 1 := (mul_one _).symm
    _ ≤ max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹) *
        (max 1 (expIntegralConst H) * max 1 (K ^ (-(1 / (2 * H)))) * max 1 K⁻¹) :=
        mul_le_mul_of_nonneg_left hprod hA
    _ = _ := by ring

theorem inv_two_mul_H_le_largeBaseC (H K : ℝ) : (2 * H)⁻¹ ≤ largeBaseC H K := by
  have h : (2 * H)⁻¹ ≤ smallTC1 H := by rw [smallTC1_def]; exact le_max_left _ _
  exact h.trans (smallTC1_le_largeBaseC H K)

theorem inv_one_sub_two_mul_H_le_largeBaseC (H K : ℝ) : (1 - 2 * H)⁻¹ ≤ largeBaseC H K := by
  have h : (1 - 2 * H)⁻¹ ≤ smallTC1 H := by rw [smallTC1_def]; exact le_max_right _ _
  exact h.trans (smallTC1_le_largeBaseC H K)

theorem inv_mul_pow_le_largeBaseC_pow {H K : ℝ} (hK0 : 0 < K)
    {q : ℕ} (hq : 1 ≤ q) : (2 * H * K ^ q)⁻¹ ≤ largeBaseC H K ^ q := by
  let A : ℝ := max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹)
  let B : ℝ := max 1 (expIntegralConst H)
  let C : ℝ := max 1 (K ^ (-(1 / (2 * H))))
  let D : ℝ := max 1 K⁻¹
  have hA1 : 1 ≤ A := le_max_left _ _
  have hB1 : 1 ≤ B := le_max_left _ _
  have hC1 : 1 ≤ C := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have h2H_le : (2 * H)⁻¹ ≤ A ^ q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_self_pow₀ hA1 (by omega))
  have hK_le : (K⁻¹) ^ q ≤ D ^ q :=
    pow_le_pow_left₀ (inv_nonneg.mpr hK0.le) (le_max_right _ _) q
  have hBC1 : 1 ≤ B ^ q * C ^ q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (one_le_pow₀ hC1)
  calc (2 * H * K ^ q)⁻¹
      = (2 * H)⁻¹ * (K⁻¹) ^ q := by rw [mul_inv, inv_pow]
    _ ≤ A ^ q * D ^ q := mul_le_mul h2H_le hK_le (pow_nonneg (inv_nonneg.mpr hK0.le) q)
        (pow_nonneg (zero_le_one.trans hA1) q)
    _ ≤ (A ^ q * D ^ q) * (B ^ q * C ^ q) :=
        le_mul_of_one_le_right (mul_nonneg (pow_nonneg (zero_le_one.trans hA1) q)
          (pow_nonneg (zero_le_one.trans hD1) q)) hBC1
    _ = (A * B * C * D) ^ q := by simp only [mul_pow]; ring
    _ = largeBaseC H K ^ q := by rw [← largeBaseC_def]

theorem expIntegralConst_mul_rpow_le_largeBaseC_pow {H K : ℝ} (hK0 : 0 < K)
    {q : ℕ} (hq : 1 ≤ q) :
    expIntegralConst H * (K ^ q) ^ (-(1 / (2 * H))) ≤ largeBaseC H K ^ q := by
  let A : ℝ := max 1 (max (2 * H)⁻¹ (1 - 2 * H)⁻¹)
  let B : ℝ := max 1 (expIntegralConst H)
  let C : ℝ := max 1 (K ^ (-(1 / (2 * H))))
  let D : ℝ := max 1 K⁻¹
  have hA1 : 1 ≤ A := le_max_left _ _
  have hB1 : 1 ≤ B := le_max_left _ _
  have hC1 : 1 ≤ C := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hrpow_eq : (K ^ q) ^ (-(1 / (2 * H))) = (K ^ (-(1 / (2 * H)))) ^ q := by
    rw [← Real.rpow_natCast K q, ← Real.rpow_mul hK0.le, mul_comm,
      Real.rpow_mul hK0.le, Real.rpow_natCast]
  have hE_le : expIntegralConst H ≤ B ^ q :=
    (le_max_right _ _).trans (le_self_pow₀ hB1 (by omega))
  have hC_le : (K ^ (-(1 / (2 * H)))) ^ q ≤ C ^ q :=
    pow_le_pow_left₀ (Real.rpow_nonneg hK0.le _) (le_max_right _ _) q
  have hAD1 : 1 ≤ A ^ q * D ^ q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ hD1)
  rw [hrpow_eq]
  calc expIntegralConst H * (K ^ (-(1 / (2 * H)))) ^ q
      ≤ B ^ q * C ^ q := mul_le_mul hE_le hC_le
        (pow_nonneg (Real.rpow_nonneg hK0.le _) q) (pow_nonneg (zero_le_one.trans hB1) q)
    _ ≤ (B ^ q * C ^ q) * (A ^ q * D ^ q) :=
        le_mul_of_one_le_right (mul_nonneg (pow_nonneg (zero_le_one.trans hB1) q)
          (pow_nonneg (zero_le_one.trans hC1) q)) hAD1
    _ = (A * B * C * D) ^ q := by simp only [mul_pow]; ring
    _ = largeBaseC H K ^ q := by rw [← largeBaseC_def]

/-- Uniform constant `C(H, K)` appearing as `C(H, K) ^ (q ^ 2)` in the singularity integral
upper bound. -/
noncomputable def uBoundConst (H K : ℝ) : ℝ :=
  largeBaseC H K ^ 2

theorem uBoundConst_def (H K : ℝ) : uBoundConst H K = largeBaseC H K ^ 2 := by rfl

theorem one_le_uBoundConst (H K : ℝ) : 1 ≤ uBoundConst H K := by
  rw [uBoundConst_def]; exact one_le_pow₀ (one_le_largeBaseC H K)

theorem largeBaseC_le_uBoundConst (H K : ℝ) : largeBaseC H K ≤ uBoundConst H K := by
  rw [uBoundConst_def, sq]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_largeBaseC H K)) (one_le_largeBaseC H K)

theorem smallTC1_le_uBoundConst (H K : ℝ) : smallTC1 H ≤ uBoundConst H K :=
  (smallTC1_le_largeBaseC H K).trans (largeBaseC_le_uBoundConst H K)

end PeelingConstants

/-! ### 2. Single-Step and Two-Step Peeling for `1 ≤ T` -/

section LargeTPeeling

private lemma noTwoBlock_of_notMem_S {I : ℕ} {S : Finset (Fin I)}
    {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S) {m : ℕ} (hm1 : m + 1 ≤ I)
    (hmS : (⟨m, hm1⟩ : Fin I) ∉ S) :
    ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < m + 1) → ∀ x ∈ B, x.1 < m := by
  intro B hB _ hBlt x hx
  by_contra hlt
  have hxm : x = ⟨m, hm1⟩ := Fin.ext (by have := hBlt x hx; dsimp only; omega)
  exact hmS (mem_S_of_mem_block hP hB (hxm ▸ hx))

private lemma uLIntegral_peel_succ_jstar {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K)
    {q I : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I)
    (hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n)
    (hjstar : (⟨n, hn1⟩ : Fin I) ∈ Jstar) :
    uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) ≤
      ENNReal.ofReal (largeBaseC H K ^ q) *
        uLIntegral H K q I T P Jstar n (Nat.le_of_succ_le hn1)
          (peelTheta P θ_init n (Nat.le_of_succ_le hn1)) := by
  have hC_nn : 0 ≤ largeBaseC H K ^ q := pow_nonneg (zero_le_one.trans (one_le_largeBaseC H K)) q
  refine uLIntegral_peel_succ_noTwoBlock_of q I hT hC_nn hP Jstar hθ hsep hn1 hnone
    fun a _ haT ↦ ?_
  simp only [hjstar, ↓reduceIte]
  by_cases hp : hasPendingLast n (peelTheta P θ_init (n + 1) hn1)
  · simp only [hp, ↓reduceIte]
    have hcongr : (∫⁻ t in Set.Ioo a T,
        ENNReal.ofReal (Real.exp (-K ^ q * (t - a) ^ (2 * H)) * (t - a) ^ (2 * H - 1))) =
        ∫⁻ t in Set.Ioo a T,
          ENNReal.ofReal ((t - a) ^ (2 * H - 1) * Real.exp (-K ^ q * (t - a) ^ (2 * H))) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [mul_comm]
    rw [hcongr]
    exact (lintegral_Ioo_sub_rpow_mul_exp_le haT hH0 (pow_pos hK0 q)).trans
      (ENNReal.ofReal_le_ofReal (inv_mul_pow_le_largeBaseC_pow hK0 hq))
  · simp only [hp, ↓reduceIte, mul_one]
    exact (lintegral_Ioo_exp_sub_rpow_le haT hH0 (pow_pos hK0 q)).trans
      (ENNReal.ofReal_le_ofReal (expIntegralConst_mul_rpow_le_largeBaseC_pow hK0 hq))

private lemma uLIntegral_peel_succ_noTwoBlock_largeT {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hK0 : 0 < K) {q I : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT1 : 1 ≤ T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I)
    (hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < n + 1) → ∀ x ∈ B, x.1 < n) :
    uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) ≤
      ENNReal.ofReal (largeBaseC H K ^ q * T) *
        uLIntegral H K q I T P Jstar n (Nat.le_of_succ_le hn1)
          (peelTheta P θ_init n (Nat.le_of_succ_le hn1)) := by
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hC_le : largeBaseC H K ≤ largeBaseC H K ^ q :=
    le_self_pow₀ (one_le_largeBaseC H K) (by omega)
  refine (uLIntegral_peel_succ_noTwoBlock hH0 hK0 q I hT hP Jstar hθ hsep hn1 hnone).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  by_cases hp : hasPendingLast n (peelTheta P θ_init (n + 1) hn1)
  · simp only [hp, ↓reduceIte]
    have hTpow : T ^ (2 * H) ≤ T := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : 2 * H ≤ 1)
    exact mul_le_mul ((inv_two_mul_H_le_largeBaseC H K).trans hC_le) hTpow
      (Real.rpow_nonneg hT.le _) (pow_nonneg (zero_le_one.trans (one_le_largeBaseC H K)) q)
  · simp only [hp, ↓reduceIte]
    exact le_mul_of_one_le_left hT.le ((one_le_largeBaseC H K).trans hC_le)

private lemma uLIntegral_peel_succ_twoBlock_largeC {H K : ℝ} (hH1 : H < 1 / 2)
    (hK0 : 0 < K) {q I : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    {n : ℕ} (hn1 : n + 1 ≤ I) (B₀ : Finset (Fin I)) (hB₀ : B₀ ∈ P) (hB₀c : B₀.card = 2)
    (j : Fin I) (hjne : j < ⟨n, hn1⟩) (hB₀_eq : B₀ = {j, ⟨n, hn1⟩}) :
    uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) ≤
      ENNReal.ofReal (largeBaseC H K ^ q) *
        uLIntegral H K q I T P Jstar n (Nat.le_of_succ_le hn1)
          (peelTheta P θ_init n (Nat.le_of_succ_le hn1)) := by
  have hC_le : (1 - 2 * H)⁻¹ ≤ largeBaseC H K ^ q :=
    (inv_one_sub_two_mul_H_le_largeBaseC H K).trans
      (le_self_pow₀ (one_le_largeBaseC H K) (by omega))
  exact (uLIntegral_peel_succ_twoBlock hH1 hK0 q I hT hP Jstar hθ hsep hn1 B₀ hB₀ hB₀c j hjne
    hB₀_eq).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC_le) le_rfl)

/-- Top-coordinate exponential-damping peel from `I` to `I - 1` using `I - 1 ∈ Jstar` and
`I - 1 ∉ S`. -/
theorem uLIntegral_peel_top {H K : ℝ} (hH0 : 0 < H) (_hH1 : H < 1 / 2) (hK0 : 0 < K)
    (_hK1 : K ≤ 1) {q I : ℕ} (hq : 1 ≤ q) (hI : 0 < I) {T : ℝ} (hT : 0 < T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hlast : ∀ i ∈ S, i.1 + 1 < I)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    (hJstar_last : (⟨I - 1, Nat.sub_lt hI zero_lt_one⟩ : Fin I) ∈ Jstar) :
    uLIntegral H K q I T P Jstar I le_rfl (peelTheta P θ_init I le_rfl) ≤
      ENNReal.ofReal (uBoundConst H K ^ q) *
        uLIntegral H K q I T P Jstar (I - 1) (Nat.sub_le I 1)
          (peelTheta P θ_init (I - 1) (Nat.sub_le I 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hI.ne'
  have hmS : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉ S := fun hm ↦ by
    have := hlast _ hm; dsimp at this; omega
  have hnone := noTwoBlock_of_notMem_S hP le_rfl hmS
  have hC_le : largeBaseC H K ^ q ≤ uBoundConst H K ^ q :=
    pow_le_pow_left₀ (zero_le_one.trans (one_le_largeBaseC H K)) (largeBaseC_le_uBoundConst H K) q
  exact (uLIntegral_peel_succ_jstar hH0 hK0 hq hT hP Jstar hθ hsep le_rfl hnone
    hJstar_last).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC_le) le_rfl)

/-- Two-coordinate peeling step from `n + 2` to `n` for `1 ≤ T`, yielding at least one
exponential or `2`-block factor and `T ^ (2 - ℓ)` where `ℓ = #{x ∈ S | n ≤ x < n + 2}`. -/
theorem uLIntegral_peel_add_two {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (hK0 : 0 < K)
    (_hK1 : K ≤ 1) {q I n : ℕ} (hq : 1 ≤ q) (hn2 : n + 2 ≤ I) {T : ℝ} (hT1 : 1 ≤ T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    (hJstar_adj : (⟨n, by omega⟩ : Fin I) ∈ Jstar ∨ (⟨n + 1, by omega⟩ : Fin I) ∈ Jstar) :
    let ℓ := (S.filter (fun x ↦ n ≤ x.1 ∧ x.1 < n + 2)).card
    uLIntegral H K q I T P Jstar (n + 2) hn2 (peelTheta P θ_init (n + 2) hn2) ≤
      ENNReal.ofReal (uBoundConst H K ^ q * T ^ (2 - ℓ)) *
        uLIntegral H K q I T P Jstar n (by omega) (peelTheta P θ_init n (by omega)) := by
  intro ℓ
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hC_nn : 0 ≤ largeBaseC H K ^ q := pow_nonneg (zero_le_one.trans (one_le_largeBaseC H K)) q
  have hn1 : n + 1 ≤ I := by omega
  have hC_sq : largeBaseC H K ^ q * largeBaseC H K ^ q = uBoundConst H K ^ q := by
    rw [uBoundConst_def, ← pow_mul, two_mul, pow_add]
  have hmul1 : (largeBaseC H K ^ q) * (largeBaseC H K ^ q * T) = uBoundConst H K ^ q * T := by
    rw [← mul_assoc, hC_sq]
  have hmul2 : (largeBaseC H K ^ q * T) * (largeBaseC H K ^ q) = uBoundConst H K ^ q * T := by
    rw [mul_right_comm, hC_sq]
  have hmulT2 : (largeBaseC H K ^ q * T) * (largeBaseC H K ^ q * T) =
      uBoundConst H K ^ q * T ^ 2 := by
    calc (largeBaseC H K ^ q * T) * (largeBaseC H K ^ q * T)
        = (largeBaseC H K ^ q * largeBaseC H K ^ q) * (T * T) := by ring
      _ = uBoundConst H K ^ q * T ^ 2 := by rw [hC_sq, sq]
  have hcomp : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      uLIntegral H K q I T P Jstar (n + 2) hn2 (peelTheta P θ_init (n + 2) hn2) ≤
        ENNReal.ofReal a *
          uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) →
      uLIntegral H K q I T P Jstar (n + 1) hn1 (peelTheta P θ_init (n + 1) hn1) ≤
        ENNReal.ofReal b *
          uLIntegral H K q I T P Jstar n (by omega) (peelTheta P θ_init n (by omega)) →
      uLIntegral H K q I T P Jstar (n + 2) hn2 (peelTheta P θ_init (n + 2) hn2) ≤
        ENNReal.ofReal (a * b) *
          uLIntegral H K q I T P Jstar n (by omega) (peelTheta P θ_init n (by omega)) :=
    fun ha hb h1 h2 ↦ (h1.trans (mul_le_mul' le_rfl h2)).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul ha])
  by_cases h1S : (⟨n + 1, by omega⟩ : Fin I) ∈ S
  · have h0S : (⟨n, by omega⟩ : Fin I) ∉ S := fun h0 ↦ by
      have := hsep _ _ h0 h1S (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n)); dsimp at this; omega
    have hℓ : ℓ = 1 := by
      have hfilt : S.filter (fun x ↦ n ≤ x.1 ∧ x.1 < n + 2) = {⟨n + 1, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hxS, hlo, hhi⟩ ↦ Fin.ext (by
          dsimp only
          by_contra hne; have hxn : x = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact h0S (hxn ▸ hxS)), fun hx ↦ ⟨hx ▸ h1S, by simp [hx]⟩⟩
      simp [ℓ, hfilt]
    rw [hℓ, show 2 - 1 = 1 by rfl, pow_one]
    have hnone_n1 := noTwoBlock_of_notMem_S hP hn1 h0S
    rcases twoBlock_at_cases P hn2 with hnone_n2 | ⟨B₀, hB₀, hB₀c, j, hjne, hB₀_eq⟩
    · rcases hJstar_adj with hj0 | hj1
      · exact (hcomp (mul_nonneg hC_nn hT.le) hC_nn
          (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn2
            hnone_n2)
          (uLIntegral_peel_succ_jstar hH0 hK0 hq hT hP Jstar hθ hsep hn1 hnone_n1 hj0)).trans_eq
          (by rw [hmul2])
      · exact (hcomp hC_nn (mul_nonneg hC_nn hT.le)
          (uLIntegral_peel_succ_jstar hH0 hK0 hq hT hP Jstar hθ hsep hn2 hnone_n2 hj1)
          (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn1
            hnone_n1)).trans_eq (by rw [hmul1])
    · exact (hcomp hC_nn (mul_nonneg hC_nn hT.le)
        (uLIntegral_peel_succ_twoBlock_largeC hH1 hK0 hq hT hP Jstar hθ hsep hn2 B₀ hB₀ hB₀c j
          hjne hB₀_eq)
        (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn1
          hnone_n1)).trans_eq (by rw [hmul1])
  · by_cases h0S : (⟨n, by omega⟩ : Fin I) ∈ S
    · have hℓ : ℓ = 1 := by
        have hfilt : S.filter (fun x ↦ n ≤ x.1 ∧ x.1 < n + 2) = {⟨n, by omega⟩} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hxS, hlo, hhi⟩ ↦ Fin.ext (by
            dsimp only
            by_contra hne; have hx1 : x = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact h1S (hx1 ▸ hxS)), fun hx ↦ ⟨hx ▸ h0S, by simp [hx]⟩⟩
        simp [ℓ, hfilt]
      rw [hℓ, show 2 - 1 = 1 by rfl, pow_one]
      have hnone_n2 := noTwoBlock_of_notMem_S hP hn2 h1S
      rcases twoBlock_at_cases P hn1 with hnone_n1 | ⟨B₀, hB₀, hB₀c, j, hjne, hB₀_eq⟩
      · rcases hJstar_adj with hj0 | hj1
        · exact (hcomp (mul_nonneg hC_nn hT.le) hC_nn
            (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn2
              hnone_n2)
            (uLIntegral_peel_succ_jstar hH0 hK0 hq hT hP Jstar hθ hsep hn1 hnone_n1 hj0)).trans_eq
            (by rw [hmul2])
        · exact (hcomp hC_nn (mul_nonneg hC_nn hT.le)
            (uLIntegral_peel_succ_jstar hH0 hK0 hq hT hP Jstar hθ hsep hn2 hnone_n2 hj1)
            (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn1
              hnone_n1)).trans_eq (by rw [hmul1])
      · exact (hcomp (mul_nonneg hC_nn hT.le) hC_nn
          (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn2
            hnone_n2)
          (uLIntegral_peel_succ_twoBlock_largeC hH1 hK0 hq hT hP Jstar hθ hsep hn1 B₀ hB₀ hB₀c j
            hjne hB₀_eq)).trans_eq (by rw [hmul2])
    · have hℓ : ℓ = 0 := by
        have hfilt : S.filter (fun x ↦ n ≤ x.1 ∧ x.1 < n + 2) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hxS hlo hhi
          have hcase : x.1 = n ∨ x.1 = n + 1 := by omega
          rcases hcase with h | h
          · exact h0S ((Fin.ext h : x = ⟨n, by omega⟩) ▸ hxS)
          · exact h1S ((Fin.ext h : x = ⟨n + 1, by omega⟩) ▸ hxS)
        simp [ℓ, hfilt]
      rw [hℓ, Nat.sub_zero]
      have hnone_n2 := noTwoBlock_of_notMem_S hP hn2 h1S
      have hnone_n1 := noTwoBlock_of_notMem_S hP hn1 h0S
      exact (hcomp (mul_nonneg hC_nn hT.le) (mul_nonneg hC_nn hT.le)
        (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn2 hnone_n2)
        (uLIntegral_peel_succ_noTwoBlock_largeT hH0 hH1 hK0 hq hT1 hP Jstar hθ hsep hn1
          hnone_n1)).trans_eq (by rw [hmulT2])

end LargeTPeeling

/-! ### 3. Base Case `n = 1`, Parity Induction, and Combined `uIntegral_le` -/

section UniformBound

/-- Single-coordinate base bound at stage `1`: no `2`-block or pending `1`-block reaches `0`,
yielding the bound `≤ T`. -/
theorem uLIntegral_one_le {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) (q I : ℕ) (hn1 : 1 ≤ I)
    {T : ℝ} (hT : 0 < T) {S : Finset (Fin I)} {P : Finset (Finset (Fin I))}
    (hP : P ∈ twoPartitions S) (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ}
    (hθ : θ_init ∈ thetaSet P) (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1) :
    uLIntegral H K q I T P Jstar 1 hn1 (peelTheta P θ_init 1 hn1) ≤ ENNReal.ofReal T := by
  have hnone : ∀ B ∈ P, B.card = 2 → (∀ x ∈ B, x.1 < 1) → ∀ x ∈ B, x.1 < 0 := by
    intro B _ hBc hBlt x hx
    obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hBc
    have ha0 : a.1 = 0 := Nat.lt_one_iff.mp (hBlt a (by rw [hEq]; simp))
    have hb0 : b.1 = 0 := Nat.lt_one_iff.mp (hBlt b (by rw [hEq]; simp))
    exact absurd (Fin.ext (ha0.trans hb0.symm)) hab
  have hnot_pending : ¬ hasPendingLast 0 (peelTheta P θ_init 1 hn1) := by
    rw [hasPendingLast_def]
    rintro (hneg | ⟨h0, _⟩)
    · exact absurd (peelTheta_neg P hθ hn1 (Fin.last 0) hneg) (by simp)
    · exact lt_irrefl 0 h0
  have hpeel := uLIntegral_peel_succ_noTwoBlock hH0 hK0 q I hT hP Jstar hθ hsep hn1 hnone
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_pending), uLIntegral_zero, mul_one] at hpeel
  exact hpeel

/-- Inductive parity-step bound on `uLIntegral` at every stage `n ≤ I - 1` when `1 ≤ T`. -/
theorem uLIntegral_le_largeT {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (hK0 : 0 < K)
    (hK1 : K ≤ 1) {q I : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT1 : 1 ≤ T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ_init : Fin I → ℤ} (hθ : θ_init ∈ thetaSet P)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    (hJstar_adj : ∀ i : ℕ, ∀ hi : i + 1 < I,
      (⟨i, by omega⟩ : Fin I) ∈ Jstar ∨ (⟨i + 1, hi⟩ : Fin I) ∈ Jstar) :
    ∀ n : ℕ, ∀ hn : n ≤ I - 1,
      uLIntegral H K q I T P Jstar n (by omega) (peelTheta P θ_init n (by omega)) ≤
        ENNReal.ofReal (uBoundConst H K ^ (q * (n / 2)) *
          T ^ (n - (S.filter (·.1 < n)).card +
            if n % 2 = 1 then (S.filter (·.1 < 1)).card else 0)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hT : 0 < T := zero_lt_one.trans_le hT1
    have hC1 : 1 ≤ uBoundConst H K := one_le_uBoundConst H K
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := by omega
      have h0 : S.filter (·.1 < 0) = ∅ := by ext x; simp
      rw [h0]
      simp [uLIntegral_zero]
    · have h1I : 1 ≤ I := by omega
      have hR1 : (S.filter (·.1 < 1)).card ≤ 1 := by
        have hsub : S.filter (·.1 < 1) ⊆ ({⟨0, h1I⟩} : Finset (Fin I)) := fun x hx ↦ by
          rw [Finset.mem_filter] at hx
          exact Finset.mem_singleton.mpr (Fin.ext (Nat.lt_one_iff.mp hx.2))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      have hexp : 1 - (S.filter (·.1 < 1)).card + (S.filter (·.1 < 1)).card = 1 := by omega
      simp only [show 1 / 2 = 0 by rfl, mul_zero, pow_zero, one_mul,
        show 1 % 2 = 1 by rfl, ↓reduceIte, hexp, pow_one]
      exact uLIntegral_one_le hH0 hK0 q I h1I hT hP Jstar hθ hsep
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm_lt : m < m + 2 := by omega
      have hm_le : m ≤ I - 1 := by omega
      have hm2_I : m + 2 ≤ I := by omega
      have hI_pos : 0 < I := by omega
      have hstep := uLIntegral_peel_add_two hH0 hH1 hK0 hK1 hq hm2_I hT1 hP Jstar hθ hsep
        (hJstar_adj m (by omega))
      have hih := ih m hm_lt hm_le
      let ℓ : ℕ := (S.filter (fun x ↦ m ≤ x.1 ∧ x.1 < m + 2)).card
      have hRm_le : (S.filter (·.1 < m)).card ≤ m :=
        (Finset.card_le_card_of_injOn Fin.val
          (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          fun _ _ _ _ ↦ Fin.ext).trans_eq (Finset.card_range m)
      have hℓ_le : ℓ ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        rw [Finset.mem_filter] at ha hb
        by_contra hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have := hsep a b ha.1 hb.1 hlt; omega
        · have := hsep b a hb.1 ha.1 hgt; omega
      have hR_add : (S.filter (·.1 < m + 2)).card = (S.filter (·.1 < m)).card + ℓ := by
        have hdisj : Disjoint (S.filter (·.1 < m))
            (S.filter (fun x ↦ m ≤ x.1 ∧ x.1 < m + 2)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            rw [Finset.mem_filter] at hx1 hx2; omega
        have hunion : S.filter (·.1 < m + 2) =
            S.filter (·.1 < m) ∪ S.filter (fun x ↦ m ≤ x.1 ∧ x.1 < m + 2) := by
          ext x; by_cases hx : x ∈ S <;> simp [hx]; omega
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hexp_C : q + q * (m / 2) = q * ((m + 2) / 2) := by
        rw [show (m + 2) / 2 = 1 + m / 2 by omega, mul_add, mul_one]
      have hexp_T : (2 - ℓ) + (m - (S.filter (·.1 < m)).card +
            if m % 2 = 1 then (S.filter (·.1 < 1)).card else 0) =
          (m + 2) - (S.filter (·.1 < m + 2)).card +
            if (m + 2) % 2 = 1 then (S.filter (·.1 < 1)).card else 0 := by
        rw [hR_add, show (m + 2) % 2 = m % 2 by omega]; omega
      have ha_nn : 0 ≤ uBoundConst H K ^ q * T ^ (2 - ℓ) :=
        mul_nonneg (pow_nonneg (zero_le_one.trans hC1) q) (pow_nonneg hT.le _)
      have hcomb : (uBoundConst H K ^ q * T ^ (2 - ℓ)) *
          (uBoundConst H K ^ (q * (m / 2)) * T ^ (m - (S.filter (·.1 < m)).card +
            if m % 2 = 1 then (S.filter (·.1 < 1)).card else 0)) =
          uBoundConst H K ^ (q * ((m + 2) / 2)) *
            T ^ ((m + 2) - (S.filter (·.1 < m + 2)).card +
              if (m + 2) % 2 = 1 then (S.filter (·.1 < 1)).card else 0) := by
        calc (uBoundConst H K ^ q * T ^ (2 - ℓ)) *
              (uBoundConst H K ^ (q * (m / 2)) * T ^ (m - (S.filter (·.1 < m)).card +
                if m % 2 = 1 then (S.filter (·.1 < 1)).card else 0))
            = (uBoundConst H K ^ q * uBoundConst H K ^ (q * (m / 2))) *
                (T ^ (2 - ℓ) * T ^ (m - (S.filter (·.1 < m)).card +
                  if m % 2 = 1 then (S.filter (·.1 < 1)).card else 0)) := by ring
          _ = uBoundConst H K ^ (q + q * (m / 2)) *
                T ^ ((2 - ℓ) + (m - (S.filter (·.1 < m)).card +
                  if m % 2 = 1 then (S.filter (·.1 < 1)).card else 0)) := by
              rw [← pow_add, ← pow_add]
          _ = _ := by rw [hexp_C, hexp_T]
      exact (hstep.trans (mul_le_mul' le_rfl hih)).trans_eq
        (by rw [← ENNReal.ofReal_mul ha_nn, hcomb])

private lemma card_S_two_mul_le {I : ℕ} {S : Finset (Fin I)}
    (hlast : ∀ i ∈ S, i.1 + 1 < I)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1) : 2 * S.card ≤ I := by
  let S0 : Finset ℕ := S.image Fin.val
  let S1 : Finset ℕ := S.image (fun i : Fin I ↦ i.1 + 1)
  have hS0_card : S0.card = S.card :=
    Finset.card_image_of_injective S Fin.val_injective
  have hS1_card : S1.card = S.card :=
    Finset.card_image_of_injective S fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun k hk0 hk1 ↦ by
    rcases Finset.mem_image.mp hk0 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hk1 with ⟨b, hb, hab⟩
    have hlt : b < a := Fin.mk_lt_mk.mpr (by omega)
    have := hsep b a hb ha hlt
    omega
  have hsub : S0 ∪ S1 ⊆ Finset.range I := by
    intro k hk
    rw [Finset.mem_union] at hk
    rcases hk with hk0 | hk1
    · rcases Finset.mem_image.mp hk0 with ⟨a, _, rfl⟩
      exact Finset.mem_range.mpr a.2
    · rcases Finset.mem_image.mp hk1 with ⟨a, ha, rfl⟩
      exact Finset.mem_range.mpr (hlast a ha)
  have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_range I)
  rw [Finset.card_union_of_disjoint hdisj, hS0_card, hS1_card] at hle
  omega

/-- Uniform singularity integral upper bound: for `0 < H < 1 / 2`, `0 < K ≤ 1`, `1 ≤ q`,
`I ≤ 2 * q`, and any `0 < T`, under the separation and `Jstar` admissibility conditions,
`uIntegral H K q I T P Jstar θ ≤ uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card)`. -/
theorem uIntegral_le {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (hK0 : 0 < K) (hK1 : K ≤ 1)
    {q I : ℕ} (hq : 1 ≤ q) (hIq : I ≤ 2 * q) {T : ℝ} (hT : 0 < T)
    {S : Finset (Fin I)} {P : Finset (Finset (Fin I))} (hP : P ∈ twoPartitions S)
    (Jstar : Finset (Fin I)) {θ : Fin I → ℤ} (hθ : θ ∈ thetaSet P)
    (hlast : ∀ i ∈ S, i.1 + 1 < I)
    (hsep : ∀ i j : Fin I, i ∈ S → j ∈ S → i < j → i.1 + 1 < j.1)
    (hJstar_last : ∀ hI : 0 < I, (⟨I - 1, Nat.sub_lt hI zero_lt_one⟩ : Fin I) ∈ Jstar)
    (hJstar_adj : ∀ i : ℕ, ∀ hi : i + 1 < I,
      (⟨i, by omega⟩ : Fin I) ∈ Jstar ∨ (⟨i + 1, hi⟩ : Fin I) ∈ Jstar) :
    uIntegral H K q I T P Jstar θ ≤ (uBoundConst H K) ^ (q ^ 2) * T ^ (I - S.card) := by
  have hC1 : 1 ≤ uBoundConst H K := one_le_uBoundConst H K
  have hRHS_nn : 0 ≤ uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hC1) _) (pow_nonneg hT.le _)
  rcases Nat.eq_zero_or_pos I with rfl | hI
  · have h1 : (uLIntegral H K q 0 T P Jstar 0 le_rfl θ).toReal = 1 := by
      rw [uLIntegral_zero, ENNReal.toReal_one]
    have hpow : 1 ≤ uBoundConst H K ^ (q ^ 2) := one_le_pow₀ hC1
    calc uIntegral H K q 0 T P Jstar θ
        ≤ (uLIntegral H K q 0 T P Jstar 0 le_rfl θ).toReal := uIntegral_le_uLIntegral_toReal ..
      _ = 1 := h1
      _ ≤ uBoundConst H K ^ (q ^ 2) * T ^ (0 - S.card) := by simp [hpow]
  · have hS_le_q : S.card ≤ q := by have := card_S_two_mul_le hlast hsep; omega
    have hq_sq : q ≤ q ^ 2 := by rw [sq]; exact Nat.le_mul_self q
    have htheta_eq : peelTheta P θ I le_rfl = θ := peelTheta_top hP hθ hlast
    suffices hL : uLIntegral H K q I T P Jstar I le_rfl (peelTheta P θ I le_rfl) ≤
        ENNReal.ofReal (uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card)) by
      rw [htheta_eq] at hL
      exact (uIntegral_le_uLIntegral_toReal H K q I T P Jstar θ).trans
        (ENNReal.toReal_le_of_le_ofReal hRHS_nn hL)
    by_cases hT1 : T ≤ 1
    · let R := smallTReserved S P hlast θ
      have hsmall := uLIntegral_le_smallT hH0 hH1 hK0 q I hT hT1 hP Jstar hθ hsep hlast I le_rfl
      have hRI : R.filter (·.1 < I) = R := by ext x; simp
      have hR_le_S : R.card ≤ S.card := card_smallTReserved_le S P hlast θ
      have hR_le_q2 : R.card ≤ q ^ 2 := hR_le_S.trans (hS_le_q.trans hq_sq)
      have hC_pow : smallTC1 H ^ R.card ≤ uBoundConst H K ^ (q ^ 2) :=
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_smallTC1 hH0 hH1))
          (smallTC1_le_uBoundConst H K) R.card).trans (pow_le_pow_right₀ hC1 hR_le_q2)
      have hT_pow : T ^ (I - R.card) ≤ T ^ (I - S.card) :=
        pow_le_pow_of_le_one hT.le hT1 (Nat.sub_le_sub_left hR_le_S I)
      rw [hRI] at hsmall
      exact hsmall.trans (ENNReal.ofReal_le_ofReal (mul_le_mul hC_pow hT_pow
        (pow_nonneg hT.le _) (pow_nonneg (zero_le_one.trans hC1) _)))
    · push Not at hT1
      have hT1' : 1 ≤ T := hT1.le
      have htop := uLIntegral_peel_top hH0 hH1 hK0 hK1 hq hI hT hP Jstar hθ hlast hsep
        (hJstar_last hI)
      have hbot := uLIntegral_le_largeT hH0 hH1 hK0 hK1 hq hT1' hP Jstar hθ hsep hJstar_adj
        (I - 1) le_rfl
      have hC_nn : 0 ≤ uBoundConst H K ^ q := pow_nonneg (zero_le_one.trans hC1) q
      have hR_full : S.filter (·.1 < I - 1) = S := by
        ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx; have := hlast x hx; omega
      have hS_le_I1 : S.card ≤ I - 1 := by
        rw [← hR_full]
        exact (Finset.card_le_card_of_injOn Fin.val
          (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          fun _ _ _ _ ↦ Fin.ext).trans_eq (Finset.card_range (I - 1))
      have hR1_le : (S.filter (·.1 < 1)).card ≤ 1 := by
        have hsub : S.filter (·.1 < 1) ⊆ ({⟨0, hI⟩} : Finset (Fin I)) := fun x hx ↦ by
          rw [Finset.mem_filter] at hx
          exact Finset.mem_singleton.mpr (Fin.ext (Nat.lt_one_iff.mp hx.2))
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      have hC_exp : q + q * ((I - 1) / 2) ≤ q ^ 2 := by
        have h1 : 1 + (I - 1) / 2 ≤ q := by omega
        calc q + q * ((I - 1) / 2) = q * (1 + (I - 1) / 2) := by ring
          _ ≤ q * q := Nat.mul_le_mul_left q h1
          _ = q ^ 2 := (sq q).symm
      have hT_exp : (I - 1) - (S.filter (·.1 < I - 1)).card +
            (if (I - 1) % 2 = 1 then (S.filter (·.1 < 1)).card else 0) ≤ I - S.card := by
        rw [hR_full]; split_ifs <;> omega
      have hprod_le : uBoundConst H K ^ q * (uBoundConst H K ^ (q * ((I - 1) / 2)) *
            T ^ ((I - 1) - (S.filter (·.1 < I - 1)).card +
              if (I - 1) % 2 = 1 then (S.filter (·.1 < 1)).card else 0)) ≤
          uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card) := by
        calc uBoundConst H K ^ q * (uBoundConst H K ^ (q * ((I - 1) / 2)) *
                T ^ ((I - 1) - (S.filter (·.1 < I - 1)).card +
                  if (I - 1) % 2 = 1 then (S.filter (·.1 < 1)).card else 0))
            = uBoundConst H K ^ (q + q * ((I - 1) / 2)) *
                T ^ ((I - 1) - (S.filter (·.1 < I - 1)).card +
                  if (I - 1) % 2 = 1 then (S.filter (·.1 < 1)).card else 0) := by
              rw [← mul_assoc, ← pow_add]
          _ ≤ uBoundConst H K ^ (q ^ 2) * T ^ (I - S.card) :=
              mul_le_mul (pow_le_pow_right₀ hC1 hC_exp) (pow_le_pow_right₀ hT1' hT_exp)
                (pow_nonneg hT.le _) (pow_nonneg (zero_le_one.trans hC1) _)
      exact (htop.trans (mul_le_mul' le_rfl hbot)).trans
        (by rw [← ENNReal.ofReal_mul hC_nn]; exact ENNReal.ofReal_le_ofReal hprod_le)

end UniformBound

end Papers.arxiv_2510_09818
