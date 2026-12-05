module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia, "From
   Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing",
   arXiv:2511.00611, https://arxiv.org/abs/2511.00611. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00611.Defs
public import Papers.arxiv_2511_00611.SingleHOT

/-!
# Single-Reference Specificity of HOT (Theorem 3 and Remarks 5–6)

This module formalizes the single-reference sparsity metric bounds, Theorem 3
(`\\label{specificity}`), Remark 5 (strict specificity inequalities), and Remark 6 (boundary values
of numerical sparsity `odd`) from `arXiv:2511.00611`.

## Main declarations

* `energyConc_bounds`, `priorSparsityOdd_bounds`, `l1Norm_le_sqrt_card_mul_norm`: range bounds
  for $\\gamma(\\mathbf{a})$ and `odd`, and $\\ell_1/\\ell_2$ Cauchy–Schwarz on a support.
* `quadratic_sparsity_ineq`, `quadratic_sparsity_ineq_strict`: general $K$-reference quadratic
  threshold inequalities (non-strict and strict).
* `theorem_specificity_a`, `theorem_specificity_b`, `theorem_specificity_c_i`,
  `theorem_specificity_c_ii`: Theorem 3 parts (a), (b), and (c)(i)–(ii).
* `remark5_specificity_a_strict`, `remark5_specificity_c_strict`, `remark6_odd_eq_one`,
  `remark6_odd_eq_sqrt_N`: Remarks 5 and 6.
-/

namespace Papers.arxiv_2511_00611

open scoped Matrix ComplexOrder
open Matrix

public section

variable {𝕜 : Type*} [RCLike 𝕜] {N K : ℕ}

/-! ### Private Householder helpers -/

private lemma inner_stdBasis_right (u : EuclideanSpace 𝕜 (Fin N)) (j : Fin N) :
    @inner 𝕜 _ _ (stdBasis j) u = u.ofLp j := by
  rw [stdBasis_eq_single, PiLp.inner_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma mul_toEuclideanLin (A B : Matrix (Fin N) (Fin N) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin N)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_conjTranspose_left (A : Matrix (Fin N) (Fin N) 𝕜)
    (u v : EuclideanSpace 𝕜 (Fin N)) :
    @inner 𝕜 _ _ (Aᴴ.toEuclideanLin u) v = @inner 𝕜 _ _ u (A.toEuclideanLin v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, RCLike.inner_apply, RCLike.star_def, map_sum, map_mul,
    starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_right (A : Matrix (Fin N) (Fin N) 𝕜)
    (u v : EuclideanSpace 𝕜 (Fin N)) :
    @inner 𝕜 _ _ u (A.toEuclideanLin v) = @inner 𝕜 _ _ (Aᴴ.toEuclideanLin u) v :=
  (inner_toEuclideanLin_conjTranspose_left A u v).symm

private lemma householder_toEuclideanLin_sub {u v : EuclideanSpace 𝕜 (Fin N)} (hu : u ≠ 0) :
    (Matrix.householder u).toEuclideanLin v =
      v - (((2 / ‖u‖ ^ 2 : ℝ) : 𝕜) * @inner 𝕜 _ _ u v) • u := by
  ext i
  rw [Matrix.householder_of_ne_zero hu, toLpLin_apply, WithLp.ofLp_toLp, sub_mulVec, one_mulVec,
    smul_mulVec]
  simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.real_smul_eq_coe_mul, vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  have hdot : star u.ofLp ⬝ᵥ v.ofLp = @inner 𝕜 _ _ u v := by
    rw [PiLp.inner_apply]; simp [dotProduct, RCLike.inner_apply, RCLike.star_def, mul_comm]
  rw [hdot]; ring

/-! ### Metric Range Properties and Quadratic Sparsity Inequalities -/

/-- Range bounds for energy concentration: `1 / N ≤ energyConc a ≤ 1` for `0 < N` and `a ≠ 0`. -/
theorem energyConc_bounds {a : EuclideanSpace 𝕜 (Fin N)} (hN : 0 < N) (ha : a ≠ 0) :
    1 / (N : ℝ) ≤ energyConc a ∧ energyConc a ≤ 1 := by
  rw [energyConc_eq hN]
  set hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  set M := Finset.univ.sup' hne fun i : Fin N ↦ ‖a.ofLp i‖ ^ 2
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have ha_sq_eq : ‖a‖ ^ 2 = ∑ i : Fin N, ‖a.ofLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq a
  constructor
  · have hsum_le : ‖a‖ ^ 2 ≤ (N : ℝ) * M := by
      rw [ha_sq_eq]
      calc ∑ i : Fin N, ‖a.ofLp i‖ ^ 2 ≤ ∑ _i : Fin N, M :=
            Finset.sum_le_sum fun i hi ↦ Finset.le_sup' (fun j : Fin N ↦ ‖a.ofLp j‖ ^ 2) hi
        _ = (N : ℝ) * M := by simp [nsmul_eq_mul]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hN) ha_sq_pos]; linarith
  · rw [div_le_one ha_sq_pos]
    exact Finset.sup'_le hne _ fun i hi ↦ ha_sq_eq ▸
      Finset.single_le_sum (f := fun j : Fin N ↦ ‖a.ofLp j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hi

/-- Support Cauchy–Schwarz inequality: if `vecSupp a ⊆ S`, then
`l1Norm a ≤ Real.sqrt S.card * ‖a‖`. -/
theorem l1Norm_le_sqrt_card_mul_norm {S : Finset (Fin N)}
    {a : EuclideanSpace 𝕜 (Fin N)} (hsupp : vecSupp a ⊆ S) :
    l1Norm a ≤ Real.sqrt S.card * ‖a‖ := by
  rw [l1Norm_def]
  have hsum_eq : ∑ i : Fin N, ‖a.ofLp i‖ = ∑ i ∈ S, ‖a.ofLp i‖ := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm
    have hi_zero : a.ofLp i = 0 := by by_contra hne; exact hiS (hsupp (mem_vecSupp.mpr hne))
    simp [hi_zero]
  rw [hsum_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖a.ofLp i‖)
  have hnorm_le : ∑ i ∈ S, ‖a.ofLp i‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  have hsq : (∑ i ∈ S, ‖a.ofLp i‖) ^ 2 ≤ (Real.sqrt S.card * ‖a‖) ^ 2 := by
    calc (∑ i ∈ S, ‖a.ofLp i‖) ^ 2 = (∑ i ∈ S, 1 * ‖a.ofLp i‖) ^ 2 := by simp
      _ ≤ (∑ _i ∈ S, (1 : ℝ) ^ 2) * ∑ i ∈ S, ‖a.ofLp i‖ ^ 2 := hcs
      _ = (S.card : ℝ) * ∑ i ∈ S, ‖a.ofLp i‖ ^ 2 := by simp
      _ ≤ (S.card : ℝ) * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
      _ = (Real.sqrt S.card * ‖a‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq

/-- Range bounds for numerical sparsity `odd`: `1 ≤ priorSparsityOdd a ≤ Real.sqrt N`
whenever `a ≠ 0`. -/
theorem priorSparsityOdd_bounds {a : EuclideanSpace 𝕜 (Fin N)} (ha : a ≠ 0) :
    1 ≤ priorSparsityOdd a ∧ priorSparsityOdd a ≤ Real.sqrt N := by
  rw [priorSparsityOdd_def]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨?_, (div_le_iff₀ ha_pos).mpr (by
    simpa using l1Norm_le_sqrt_card_mul_norm (S := Finset.univ) (a := a) (Finset.subset_univ _))⟩
  rw [one_le_div ha_pos]
  have hsq : ‖a‖ ^ 2 ≤ (l1Norm a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, l1Norm_def]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  exact le_of_pow_le_pow_left₀ (by norm_num) (l1Norm_nonneg a) hsq

private lemma quadratic_poly_factor {N K : ℕ} {odd ρ : ℝ}
    (hK : K ≤ N) (hodd_nonneg : 0 ≤ odd) (hodd_hi : odd ≤ Real.sqrt N) :
    (N : ℝ) * ((odd - Real.sqrt K * ρ) ^ 2 - (1 - ρ ^ 2) * ((N - K : ℕ) : ℝ)) =
      ((N : ℝ) * ρ - Real.sqrt K * odd -
        Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))) *
      ((N : ℝ) * ρ - Real.sqrt K * odd +
        Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))) := by
  have hNodd_nonneg : 0 ≤ (N : ℝ) - odd ^ 2 := by
    have hsq := pow_le_pow_left₀ hodd_nonneg hodd_hi 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at hsq; linarith
  have hΔ_sq := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg (N - K)) hNodd_nonneg)
  have hK_sq : (Real.sqrt K) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
  have hcast : ((N - K : ℕ) : ℝ) = (N : ℝ) - (K : ℝ) := Nat.cast_sub hK
  calc (N : ℝ) * ((odd - Real.sqrt K * ρ) ^ 2 - (1 - ρ ^ 2) * ((N - K : ℕ) : ℝ))
      = (N : ℝ) * odd ^ 2 - 2 * (N : ℝ) * Real.sqrt K * odd * ρ +
          (N : ℝ) * (Real.sqrt K) ^ 2 * ρ ^ 2 - (N : ℝ) * (1 - ρ ^ 2) * ((N - K : ℕ) : ℝ) := by
        ring
    _ = ((N : ℝ) * ρ) ^ 2 - 2 * (N : ℝ) * (Real.sqrt K * odd) * ρ +
          (Real.sqrt K) ^ 2 * odd ^ 2 -
          (Real.sqrt (((N - K : ℕ) : ℝ) * ((N : ℝ) - odd ^ 2))) ^ 2 := by
        rw [hK_sq, hΔ_sq, hcast]; ring
    _ = _ := by ring

/-- General $K$-reference quadratic sparsity inequality (non-strict): under `0 < N`, `K ≤ N`,
`ρ ≤ 1`, and `√K ≤ odd ≤ √N`, if `ρ` lies outside the open root interval `(ρ_-, ρ_+)`, then
`√K * ρ + √((1 - ρ²) * (N - K)) ≤ odd`. -/
theorem quadratic_sparsity_ineq {N K : ℕ} {odd ρ : ℝ}
    (hN : 0 < N) (hK : K ≤ N) (hρ1 : ρ ≤ 1)
    (hodd_lo : Real.sqrt K ≤ odd) (hodd_hi : odd ≤ Real.sqrt N)
    (hρ : (Real.sqrt K * odd + Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))) / N ≤ ρ ∨
      ρ ≤ (Real.sqrt K * odd - Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))) / N) :
    Real.sqrt K * ρ + Real.sqrt ((1 - ρ ^ 2) * ((N - K : ℕ) : ℝ)) ≤ odd := by
  set Δ := Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
  have hprod_nonneg :
      0 ≤ ((N : ℝ) * ρ - Real.sqrt K * odd - Δ) * ((N : ℝ) * ρ - Real.sqrt K * odd + Δ) := by
    rcases hρ with hhi | hlo
    · rw [div_le_iff₀ hN_pos] at hhi; exact mul_nonneg (by linarith) (by linarith)
    · rw [le_div_iff₀ hN_pos] at hlo
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hfac := quadratic_poly_factor (N := N) (K := K) (odd := odd) (ρ := ρ)
    hK (le_trans (Real.sqrt_nonneg _) hodd_lo) hodd_hi
  have hdiff_nonneg : 0 ≤ (odd - Real.sqrt K * ρ) ^ 2 - (1 - ρ ^ 2) * ((N - K : ℕ) : ℝ) := by
    nlinarith [hfac, hprod_nonneg, hN_pos]
  have hrhs_nonneg : 0 ≤ odd - Real.sqrt K * ρ := by
    have h1 := mul_le_of_le_one_right (Real.sqrt_nonneg K) hρ1; linarith
  have hsqrt_le : Real.sqrt ((1 - ρ ^ 2) * ((N - K : ℕ) : ℝ)) ≤ odd - Real.sqrt K * ρ :=
    Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, by linarith⟩
  linarith

/-- Strict $K$-reference quadratic sparsity inequality: under `0 < N`, `K ≤ N`, `0 ≤ ρ ≤ 1`,
and `√K ≤ odd ≤ √N`, strict inequality outside `[ρ_-, ρ_+]` gives
`√K * ρ + √((1 - ρ²) * (N - K)) < odd`. -/
theorem quadratic_sparsity_ineq_strict {N K : ℕ} {odd ρ : ℝ}
    (hN : 0 < N) (hK : K ≤ N) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hodd_lo : Real.sqrt K ≤ odd) (hodd_hi : odd ≤ Real.sqrt N)
    (hρ : (Real.sqrt K * odd + Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))) / N < ρ ∨
      ρ < (Real.sqrt K * odd - Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))) / N) :
    Real.sqrt K * ρ + Real.sqrt ((1 - ρ ^ 2) * ((N - K : ℕ) : ℝ)) < odd := by
  set Δ := Real.sqrt (((N - K : ℕ) : ℝ) * (N - odd ^ 2))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
  have hprod_pos :
      0 < ((N : ℝ) * ρ - Real.sqrt K * odd - Δ) * ((N : ℝ) * ρ - Real.sqrt K * odd + Δ) := by
    rcases hρ with hhi | hlo
    · rw [div_lt_iff₀ hN_pos] at hhi; exact mul_pos (by linarith) (by linarith)
    · rw [lt_div_iff₀ hN_pos] at hlo; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hfac := quadratic_poly_factor (N := N) (K := K) (odd := odd) (ρ := ρ)
    hK (le_trans (Real.sqrt_nonneg _) hodd_lo) hodd_hi
  have hdiff_pos : 0 < (odd - Real.sqrt K * ρ) ^ 2 - (1 - ρ ^ 2) * ((N - K : ℕ) : ℝ) := by
    nlinarith [hfac, hprod_pos, hN_pos]
  have hrhs_nonneg : 0 ≤ odd - Real.sqrt K * ρ := by
    have h1 := mul_le_of_le_one_right (Real.sqrt_nonneg K) hρ1; linarith
  have hrad_nonneg : 0 ≤ (1 - ρ ^ 2) * ((N - K : ℕ) : ℝ) :=
    mul_nonneg (by nlinarith) (Nat.cast_nonneg _)
  have hrhs_pos : 0 < odd - Real.sqrt K * ρ :=
    lt_of_le_of_ne hrhs_nonneg fun h ↦ by rw [← h] at hdiff_pos; linarith
  have hsqrt_lt : Real.sqrt ((1 - ρ ^ 2) * ((N - K : ℕ) : ℝ)) < odd - Real.sqrt K * ρ :=
    (Real.sqrt_lt' hrhs_pos).mpr (by linarith)
  linarith

/-! ### Theorem 3 and Remarks 5–6 -/

private lemma signalCorrelation_sq_le_energyConc
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hN : 0 < N) (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost) :
    (signalCorrelation r x) ^ 2 ≤ energyConc wPost := by
  have hDpost := hotMatrix_mem_unitaryGroup hD r j α
  have hnorm_post : ‖wPost‖ = ‖x‖ := by
    rw [hPost]; exact (norm_toEuclideanLin_of_mem_unitaryGroup hDpost wPost).symm
  have hinner_eq : @inner 𝕜 _ _ r x = star α * wPost.ofLp j := by
    rw [hPost, inner_toEuclideanLin_right, hotMatrix_conjTranspose_toEuclideanLin hD hα,
      inner_smul_left, inner_stdBasis_right, starRingEnd_apply]
  have hnorm_inner : ‖@inner 𝕜 _ _ r x‖ = ‖r‖ * ‖wPost.ofLp j‖ := by
    rw [hinner_eq, norm_mul, norm_star, (validHotAlpha_iff).mp hα |>.1]
  have hρ_eq : signalCorrelation r x = ‖wPost.ofLp j‖ / ‖wPost‖ := by
    rw [signalCorrelation_def, hnorm_inner, hnorm_post]
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    field_simp
  rw [hρ_eq, div_pow, energyConc_eq hN]
  exact div_le_div_of_nonneg_right
    (Finset.le_sup' (fun i : Fin N ↦ ‖wPost.ofLp i‖ ^ 2) (Finset.mem_univ j)) (sq_nonneg _)

private lemma energyConc_nonneg {a : EuclideanSpace 𝕜 (Fin N)} (hN : 0 < N) :
    0 ≤ energyConc a := by
  rw [energyConc_eq hN]
  exact div_nonneg (Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hN⟩) (sq_nonneg _)) (sq_nonneg _)

/-- Energy-concentration specificity bound for single-reference HOT: if
`√(γ(wPrior)) ≤ signalCorrelation r x`, then `γ(wPrior) ≤ γ(wPost)`. -/
theorem theorem_specificity_a
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hN : 0 < N) (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hρ : Real.sqrt (energyConc wPrior) ≤ signalCorrelation r x) :
    energyConc wPost ≥ energyConc wPrior := by
  have hwPrior_ne : wPrior ≠ 0 := fun h0 ↦ hx (by rw [hPrior, h0, map_zero])
  have h1 : energyConc wPrior ≤ (signalCorrelation r x) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ 2
    rwa [Real.sq_sqrt (energyConc_nonneg (a := wPrior) hN)] at hsq
  exact le_trans h1 (signalCorrelation_sq_le_energyConc hN hD hr hx hα hPost)

/-- Strict energy-concentration specificity bound: if `√(γ(wPrior)) < signalCorrelation r x`,
then `γ(wPrior) < γ(wPost)`. -/
theorem remark5_specificity_a_strict
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hN : 0 < N) (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hρ : Real.sqrt (energyConc wPrior) < signalCorrelation r x) :
    energyConc wPrior < energyConc wPost := by
  have hwPrior_ne : wPrior ≠ 0 := fun h0 ↦ hx (by rw [hPrior, h0, map_zero])
  have h1 : energyConc wPrior < (signalCorrelation r x) ^ 2 := by
    nlinarith [Real.sq_sqrt (energyConc_nonneg (a := wPrior) hN),
      Real.sqrt_nonneg (energyConc wPrior)]
  exact lt_of_lt_of_le h1 (signalCorrelation_sq_le_energyConc hN hD hr hx hα hPost)

private lemma wPost_eq_householder_wPrior
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜} (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost) :
    wPost = (Matrix.householder (Dpriorᴴ.toEuclideanLin r - α • stdBasis j)).toEuclideanLin
      wPrior := by
  set H := Matrix.householder (Dpriorᴴ.toEuclideanLin r - α • stdBasis j)
  have h2 : wPrior = H.toEuclideanLin wPost := by
    rw [← conjTranspose_toEuclideanLin_toEuclideanLin_of_mem_unitaryGroup hD wPrior, ← hPrior,
      hPost, hotMatrix_eq_mul_householder hD, mul_toEuclideanLin,
      conjTranspose_toEuclideanLin_toEuclideanLin_of_mem_unitaryGroup hD]
  rw [h2, ← mul_toEuclideanLin, Matrix.householder_mul_self]
  ext i; simp

/-- Support / $\ell_0$-norm specificity bound for single-reference HOT: if
`supp(Dpriorᴴ r) ⊆ supp(wPrior)` and `⟪r, Dprior_j⟫ ≠ 0`, then `‖wPost‖₀ ≤ ‖wPrior‖₀`. -/
theorem theorem_specificity_b
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hsupp : vecSupp (Dpriorᴴ.toEuclideanLin r) ⊆ vecSupp wPrior)
    (hinner : @inner 𝕜 _ _ r (colVec Dprior j) ≠ 0) :
    l0Norm wPost ≤ l0Norm wPrior := by
  set w := Dpriorᴴ.toEuclideanLin r; set u := w - α • stdBasis j
  have hwPost_eq := wPost_eq_householder_wPrior hD hPrior hPost
  by_cases hu : u = 0
  · rw [hwPost_eq]; change l0Norm ((Matrix.householder u).toEuclideanLin wPrior) ≤ _
    rw [hu, Matrix.householder_zero, show (1 : Matrix (Fin N) (Fin N) 𝕜).toEuclideanLin wPrior =
      wPrior by ext i; simp]
  · have hj_w : j ∈ vecSupp w := by
      rw [mem_vecSupp]
      intro h0; apply hinner; rw [inner_vec_colVec_eq, h0, star_zero]
    have hj_prior : j ∈ vecSupp wPrior := hsupp hj_w
    have hw_sub : vecSupp wPost ⊆ vecSupp wPrior := by
      rw [hwPost_eq]; change vecSupp ((Matrix.householder u).toEuclideanLin wPrior) ⊆ vecSupp wPrior
      rw [householder_toEuclideanLin_sub hu]
      intro i hi; rw [mem_vecSupp] at hi ⊢; by_contra hi_zero
      have hi_w : w.ofLp i = 0 := by
        by_contra hne; exact (mem_vecSupp.mp (hsupp (mem_vecSupp.mpr hne))) hi_zero
      have hij : i ≠ j := fun hEq ↦ (mem_vecSupp.mp hj_prior) (hEq ▸ hi_zero)
      have hi_u : u.ofLp i = 0 := by simp [u, hi_w, stdBasis_apply, hij]
      simp [hi_zero, hi_u] at hi
    exact l0Norm_le_of_vecSupp_subset hw_sub

private lemma l1Norm_post_le_sparsity_factor_mul_norm
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost) :
    l1Norm wPost ≤
      (signalCorrelation r x +
        Real.sqrt ((1 - (signalCorrelation r x) ^ 2) * ((N - 1 : ℕ) : ℝ))) * ‖wPrior‖ := by
  set w := Dpriorᴴ.toEuclideanLin r
  set H := Matrix.householder (w - α • stdBasis j)
  set ρ := signalCorrelation r x
  have hD_conj := conjTranspose_mem_unitaryGroup hD
  have hH_mem := Matrix.householder_mem_unitaryGroup (w - α • stdBasis j)
  have hnorm_w : ‖w‖ = ‖r‖ := norm_conjTranspose_toEuclideanLin_of_mem_unitaryGroup hD r
  have hnorm_prior : ‖wPrior‖ = ‖x‖ := by
    rw [hPrior]; exact (norm_toEuclideanLin_of_mem_unitaryGroup hD wPrior).symm
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hw_pos : 0 < ‖w‖ := by rwa [hnorm_w]
  have hHw : H.toEuclideanLin w = α • stdBasis j := by
    have h1 : (hotMatrix Dprior r j α)ᴴ.toEuclideanLin r = H.toEuclideanLin w := by
      rw [hotMatrix_eq_mul_householder hD, conjTranspose_mul, Matrix.conjTranspose_householder,
        mul_toEuclideanLin]
    rw [← h1]; exact hotMatrix_conjTranspose_toEuclideanLin hD hα
  set c : 𝕜 := @inner 𝕜 _ _ w wPrior / ((‖w‖ ^ 2 : ℝ) : 𝕜)
  set wPerp : EuclideanSpace 𝕜 (Fin N) := wPrior - c • w
  have hw_decomp : wPrior = c • w + wPerp := (add_sub_cancel _ _).symm
  have hinner_w_perp : @inner 𝕜 _ _ w wPerp = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hden : ((‖w‖ : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hw_pos.ne')
    simp only [c, RCLike.ofReal_pow]; rw [div_mul_cancel₀ _ hden, sub_self]
  have hinner_w_prior : @inner 𝕜 _ _ w wPrior = @inner 𝕜 _ _ r x := by
    dsimp only [w]; rw [hPrior, ← inner_toEuclideanLin_right]
  have hnorm_cw : ‖c • w‖ = ρ * ‖wPrior‖ := by
    rw [norm_smul, norm_div, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _),
      hinner_w_prior, hnorm_w, hnorm_prior]
    simp only [ρ, signalCorrelation_def]; field_simp
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    have hle := signalCorrelation_le_one r x; have hnn := signalCorrelation_nonneg r x; nlinarith
  have hnorm_perp : ‖wPerp‖ = Real.sqrt (1 - ρ ^ 2) * ‖wPrior‖ := by
    have hpyth : ‖wPrior‖ ^ 2 = ‖c • w‖ ^ 2 + ‖wPerp‖ ^ 2 := by
      nth_rw 1 [hw_decomp]; rw [@norm_add_sq 𝕜]; simp [inner_smul_left, hinner_w_perp]
    have hsq : ‖wPerp‖ ^ 2 = (Real.sqrt (1 - ρ ^ 2) * ‖wPrior‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ρ]; rw [hnorm_cw] at hpyth; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  have hHwPerp_j : (H.toEuclideanLin wPerp).ofLp j = 0 := by
    have h0 : @inner 𝕜 _ _ (H.toEuclideanLin w) (H.toEuclideanLin wPerp) = 0 := by
      rw [inner_toEuclideanLin_of_mem_unitaryGroup hH_mem, hinner_w_perp]
    rw [hHw, inner_smul_left, inner_stdBasis_right, starRingEnd_apply] at h0
    have hα_ne : α ≠ 0 := by
      rw [← norm_ne_zero_iff, (validHotAlpha_iff).mp hα |>.1]; exact hr_pos.ne'
    exact (mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr hα_ne)
  have hwPost_decomp : wPost = (c * α) • stdBasis j + H.toEuclideanLin wPerp := by
    rw [wPost_eq_householder_wPrior hD hPrior hPost]
    change H.toEuclideanLin wPrior = _; nth_rw 1 [hw_decomp]
    rw [map_add, map_smul, hHw, smul_smul]
  have hnorm_cα : ‖c * α‖ = ρ * ‖wPrior‖ := by
    rw [norm_mul, (validHotAlpha_iff).mp hα |>.1, ← hnorm_w, ← norm_smul, hnorm_cw]
  have hsupp_perp : vecSupp (H.toEuclideanLin wPerp) ⊆ Finset.univ.erase j := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun hij ↦ (mem_vecSupp.mp hi) (hij ▸ hHwPerp_j), Finset.mem_univ i⟩
  have hl1_perp :
      l1Norm (H.toEuclideanLin wPerp) ≤ Real.sqrt ((1 - ρ ^ 2) * ((N - 1 : ℕ) : ℝ)) * ‖wPrior‖ := by
    have hcs := l1Norm_le_sqrt_card_mul_norm hsupp_perp
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
      norm_toEuclideanLin_of_mem_unitaryGroup hH_mem, hnorm_perp, ← mul_assoc,
      mul_comm (Real.sqrt _), ← Real.sqrt_mul h1ρ] at hcs
    exact hcs
  have hl1_eq : l1Norm wPost = ρ * ‖wPrior‖ + l1Norm (H.toEuclideanLin wPerp) := by
    rw [l1Norm_def, l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hj_post : ‖wPost.ofLp j‖ = ρ * ‖wPrior‖ := by
      simp [hwPost_decomp, hHwPerp_j, hnorm_cα]
    have hsum_eq : ∑ i ∈ Finset.univ.erase j, ‖wPost.ofLp i‖ =
        ∑ i ∈ Finset.univ.erase j, ‖(H.toEuclideanLin wPerp).ofLp i‖ :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [hwPost_decomp, stdBasis_apply, (Finset.mem_erase.mp hi).1]
    rw [hj_post, hsum_eq]; simp [hHwPerp_j]
  rw [hl1_eq]; linarith

private lemma l1Norm_le_of_factor_le {x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r : EuclideanSpace 𝕜 (Fin N)} {j : Fin N} {α : 𝕜}
    (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜) (hr : r ≠ 0) (hx : x ≠ 0)
    (hα : ValidHotAlpha Dprior r j α) (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hfac : signalCorrelation r x +
      Real.sqrt ((1 - (signalCorrelation r x) ^ 2) * ((N - 1 : ℕ) : ℝ)) ≤
      priorSparsityOdd wPrior) :
    l1Norm wPost ≤ l1Norm wPrior := by
  have hw_pos : 0 < ‖wPrior‖ := norm_pos_iff.mpr fun h0 ↦ hx (by rw [hPrior, h0, map_zero])
  have hm := l1Norm_post_le_sparsity_factor_mul_norm hD hr hx hα hPrior hPost
  have hmul := mul_le_mul_of_nonneg_right hfac hw_pos.le
  rw [priorSparsityOdd_def, div_mul_cancel₀ _ hw_pos.ne'] at hmul
  linarith

/-- $\ell_1$-norm specificity bound in regime (i): when `1 ≤ odd ≤ √(N - 1)` and
`ρ ≥ (odd + √((N - 1)(N - odd²))) / N`, `‖wPost‖₁ ≤ ‖wPrior‖₁`. -/
theorem theorem_specificity_c_i
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hN : 0 < N) (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hodd_lo : 1 ≤ priorSparsityOdd wPrior)
    (hodd_hi : priorSparsityOdd wPrior ≤ Real.sqrt ((N - 1 : ℕ) : ℝ))
    (hρ : (priorSparsityOdd wPrior +
        Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤
      signalCorrelation r x) :
    l1Norm wPost ≤ l1Norm wPrior := by
  have hquad := quadratic_sparsity_ineq (K := 1) hN hN (signalCorrelation_le_one r x)
    (by simpa using hodd_lo)
    (le_trans hodd_hi (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le N 1))))
    (by simpa using Or.inl hρ)
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hquad
  exact l1Norm_le_of_factor_le hD hr hx hα hPrior hPost hquad

/-- $\ell_1$-norm specificity bound in regime (ii): when `√(N - 1) ≤ odd ≤ √N` and
`ρ ≥ ρ_+` or `ρ ≤ ρ_-`, `‖wPost‖₁ ≤ ‖wPrior‖₁`. -/
theorem theorem_specificity_c_ii
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hN : 0 < N) (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hodd_lo : Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ priorSparsityOdd wPrior)
    (hodd_hi : priorSparsityOdd wPrior ≤ Real.sqrt N)
    (hρ : (priorSparsityOdd wPrior +
          Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N ≤
        signalCorrelation r x ∨
      signalCorrelation r x ≤
        (priorSparsityOdd wPrior -
          Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N) :
    l1Norm wPost ≤ l1Norm wPrior := by
  have hodd_one : 1 ≤ priorSparsityOdd wPrior := by
    by_cases hN1 : N = 1
    · exact (priorSparsityOdd_bounds fun h0 ↦ hx (by rw [hPrior, h0, map_zero])).1
    · exact le_trans (by simpa using Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N - 1) :
        (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ))) hodd_lo
  have hquad := quadratic_sparsity_ineq (K := 1) hN hN (signalCorrelation_le_one r x)
    (by simpa using hodd_one) hodd_hi (by simpa using hρ)
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hquad
  exact l1Norm_le_of_factor_le hD hr hx hα hPrior hPost hquad

/-- Strict $\ell_1$-norm specificity bound: under strict threshold inequality in regime (i)
or (ii), `‖wPost‖₁ < ‖wPrior‖₁`. -/
theorem remark5_specificity_c_strict
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hN : 0 < N) (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hρ : (priorSparsityOdd wPrior +
          Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N <
        signalCorrelation r x ∨
      signalCorrelation r x <
        (priorSparsityOdd wPrior -
          Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2))) / N) :
    l1Norm wPost < l1Norm wPrior := by
  have hwPrior_ne : wPrior ≠ 0 := fun h0 ↦ hx (by rw [hPrior, h0, map_zero])
  have hwPrior_pos : 0 < ‖wPrior‖ := norm_pos_iff.mpr hwPrior_ne
  obtain ⟨hodd_one, hodd_sqrtN⟩ := priorSparsityOdd_bounds hwPrior_ne
  have hquad := quadratic_sparsity_ineq_strict (K := 1) hN hN (signalCorrelation_nonneg r x)
    (signalCorrelation_le_one r x) (by simpa using hodd_one) hodd_sqrtN (by simpa using hρ)
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hquad
  have hmaster := l1Norm_post_le_sparsity_factor_mul_norm hD hr hx hα hPrior hPost
  have hmul := mul_lt_mul_of_pos_right hquad hwPrior_pos
  rw [priorSparsityOdd_def, div_mul_cancel₀ _ hwPrior_pos.ne'] at hmul
  linarith

/-- Boundary `odd = 1`: for `1 < N` and `odd = 1`, the correlation threshold condition forces
`ρ = 1`. -/
theorem remark6_odd_eq_one {N : ℕ} {odd ρ : ℝ} (hN : 1 < N) (hodd : odd = 1) (hρ1 : ρ ≤ 1)
    (hcond : (odd + Real.sqrt (((N - 1 : ℕ) : ℝ) * (N - odd ^ 2))) / N ≤ ρ) :
    ρ = 1 := by
  subst hodd
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hN)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (le_of_lt hN)
  have hsqrt : Real.sqrt (((N - 1 : ℕ) : ℝ) * ((N : ℝ) - 1 ^ 2)) = (N : ℝ) - 1 := by
    rw [hcast, one_pow, ← sq,
      Real.sqrt_sq (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast le_of_lt hN])]
  rw [hsqrt] at hcond
  exact le_antisymm hρ1 (by rwa [show (1 + ((N : ℝ) - 1)) / N = 1 by field_simp; ring] at hcond)

/-- Boundary `odd = √N`: when `priorSparsityOdd wPrior = √N` and `0 < N`, `‖wPost‖₁ ≤ ‖wPrior‖₁`
holds for every nonzero reference `r` regardless of correlation `ρ`. -/
theorem remark6_odd_eq_sqrt_N
    {Dprior : Matrix (Fin N) (Fin N) 𝕜} {r x wPrior wPost : EuclideanSpace 𝕜 (Fin N)}
    {j : Fin N} {α : 𝕜}
    (hN : 0 < N) (hD : Dprior ∈ Matrix.unitaryGroup (Fin N) 𝕜)
    (hr : r ≠ 0) (hx : x ≠ 0) (hα : ValidHotAlpha Dprior r j α)
    (hPrior : x = Dprior.toEuclideanLin wPrior)
    (hPost : x = (hotMatrix Dprior r j α).toEuclideanLin wPost)
    (hodd : priorSparsityOdd wPrior = Real.sqrt N) :
    l1Norm wPost ≤ l1Norm wPrior := by
  have hodd_lo : Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ priorSparsityOdd wPrior := by
    rw [hodd]; exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le N 1))
  have hrad : ((N - 1 : ℕ) : ℝ) * (N - priorSparsityOdd wPrior ^ 2) = 0 := by
    rw [hodd, Real.sq_sqrt (Nat.cast_nonneg N), sub_self, mul_zero]
  refine theorem_specificity_c_ii hN hD hr hx hα hPrior hPost hodd_lo hodd.le ?_
  simp only [hrad, Real.sqrt_zero, add_zero, sub_zero]
  exact le_total _ _

end

end Papers.arxiv_2511_00611
