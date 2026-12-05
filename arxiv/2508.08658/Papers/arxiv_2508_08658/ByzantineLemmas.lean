module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08658.Problem

/-!
# Supporting Lemmas for Algorithm 2 (`arXiv:2508.08658`, Appendix A-A)

Formalizes Lemmas 2–5 of Runhua Wang, Qing Ling, Hoi-To Wai, and Zhi Tian, *Byzantine-Resilient
Decentralized Online Resource Allocation* (`arXiv:2508.08658`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lemma_one`, `lemma_one_dual`: uniform dual norm bound `‖λ_i^{t+1/2}‖, ‖λ_i^{t+1}‖ ≤ ψ / θ`
  (`\label{lemma2}`).
- `lemma_two`, `lemma_two_half`: one-step consensus error bound for `\lambda^{t+1/2}`
  (`\label{lemma3}`).
- `lemma_three`: geometric dual consensus error bound (`\label{lemma4}`).
- `lemma_four`: repaired dual drift inequality replacing `4 ρ² H + χ²` with `4 ρ H + χ`
  (`\label{lemma5}`).

## Source correspondence

- `main.tex`: Appendix A-A (`\label{lemma2}`, `\label{lemma3}`,
  `\label{lemma4}`, `\label{lemma5}`).

## Formalization notes

- Lemma 5 (`\label{lemma5}`, `main.tex:958-966`) prints `4 ρ² H + χ²` instead of `4 ρ H + χ`
  derived in its proof (`\label{proof-l5-14}`) and used in Theorem 2 (`\label{t2}`). See
  `Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Algebraic and Variance Helpers -/

section Helpers

private lemma norm_add_sq_le_of_mem_Ioo {E : Type*} [SeminormedAddCommGroup E] (a b : E)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ‖a + b‖ ^ 2 ≤ (1 - u)⁻¹ * ‖a‖ ^ 2 + u⁻¹ * ‖b‖ ^ 2 := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have heq : u * (1 - u) * ((1 - u)⁻¹ * ‖a‖ ^ 2 + u⁻¹ * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2) =
      (u * ‖a‖ - (1 - u) * ‖b‖) ^ 2 := by field_simp [hu0.ne', h1u.ne']; ring
  linarith [nonneg_of_mul_nonneg_right (heq ▸ sq_nonneg _) (mul_pos hu0 h1u)]

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_sq_le_of_mem_Ioo a b (u := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h; exact h

private lemma card_mul_norm_avgVec_sq_le {n : Type*} [Fintype n] {d : ℕ}
    (x : n → EuclideanSpace ℝ (Fin d)) :
    (Fintype.card n : ℝ) * ‖avgVec x‖ ^ 2 ≤ ∑ i : n, ‖x i‖ ^ 2 := by
  by_cases hn : Nonempty n
  · have hc : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [avgVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_pow, inv_pow]
    have h2 := sum_mul_sq_le_sq_mul_sq (univ : Finset n) (fun _ ↦ 1) (fun i ↦ ‖x i‖)
    simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at h2
    have hsum := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ x) 2).trans h2
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hc.ne'])
  · rw [not_nonempty_iff] at hn; simp

private lemma frobNorm_center_dualMat_sq_le {n : Type*} [Fintype n] {d : ℕ}
    (x : n → EuclideanSpace ℝ (Fin d)) :
    frobNorm (dualMat x - avgMat n * dualMat x) ^ 2 ≤ ∑ i : n, ‖x i‖ ^ 2 := by
  rw [frobNorm_center_dualMat_sq]; by_cases hn : Nonempty n
  · have hcn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ i : n, ⟪x i, avgVec x⟫_ℝ = (Fintype.card n : ℝ) * ‖avgVec x‖ ^ 2 := by
      rw [← sum_inner, show ∑ i : n, x i = (Fintype.card n : ℝ) • avgVec x by
        rw [avgVec_def, smul_smul, mul_inv_cancel₀ hcn, one_smul],
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    simp_rw [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const,
      card_univ, nsmul_eq_mul]; nlinarith [sq_nonneg ‖avgVec x‖]
  · rw [not_nonempty_iff] at hn; simp

private lemma weighted_var_le_sum_sq {n : Type*} [Fintype n] {d : ℕ}
    {p : n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : n, p j = 1)
    (x : n → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d)) :
    ∑ j : n, p j * ‖x j - ∑ k : n, p k • x k‖ ^ 2 ≤ ∑ j : n, ‖x j - m‖ ^ 2 := by
  let y : EuclideanSpace ℝ (Fin d) := ∑ k : n, p k • x k
  have hym : ∑ j : n, p j • (x j - m) = y - m := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hp1, one_smul, y]
  have hid : ∑ j : n, p j * ‖x j - y‖ ^ 2 = ∑ j : n, p j * ‖x j - m‖ ^ 2 - ‖y - m‖ ^ 2 := by
    have ht : ∀ j : n, p j * ‖x j - y‖ ^ 2 =
        p j * ‖x j - m‖ ^ 2 - 2 * ⟪p j • (x j - m), y - m⟫_ℝ + p j * ‖y - m‖ ^ 2 := fun j ↦ by
      rw [show x j - y = (x j - m) - (y - m) by abel, norm_sub_sq_real, inner_smul_left,
        RCLike.conj_to_real]; ring
    simp_rw [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp1, one_mul,
      ← sum_inner, hym, real_inner_self_eq_norm_sq]; ring
  exact (hid ▸ sub_le_self _ (sq_nonneg _)).trans (sum_le_sum fun j _ ↦ mul_le_of_le_one_left
    (sq_nonneg _) ((single_le_sum (fun k _ ↦ hp0 k) (mem_univ j)).trans_eq hp1))

private lemma avgVec_smul_add_smul {n : Type*} [Fintype n] {d : ℕ} (a b : ℝ)
    (x y : n → EuclideanSpace ℝ (Fin d)) :
    avgVec (fun i ↦ a • x i + b • y i) = a • avgVec x + b • avgVec y := by
  simp only [avgVec_def, sum_add_distrib, ← smul_sum, smul_add, smul_comm _ a, smul_comm _ b]

end Helpers

/-! ### 2. Supporting Lemmas 2–5 (`lemma_one`–`lemma_four`) -/

section Alg2Lemmas

variable {V : Type*} [Fintype V] {d : ℕ} {G : SimpleGraph V} {H : Finset V}
  {Ω : V → Set (EuclideanSpace ℝ (Fin d))} {C : V → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
  {D : ℕ → EuclideanSpace ℝ (Fin d)}
  {agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
  {byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d)}

private lemma alg2DualHalf_eq (α β θ : ℝ) (t : ℕ) (i : ↥H) :
    alg2DualHalf H Ω C D agg byzMsg α β θ t i =
      (1 - β * θ) • alg2Dual H Ω C D agg byzMsg α β θ t i +
        β • Gtilde V D t (alg2Primal H Ω C D agg byzMsg α β θ t i) := by
  rw [alg2DualHalf_def, smul_sub, sub_smul, one_smul, smul_smul]; abel

private lemma alg2Primal_mem_of_A1 {F R φ ψTilde ψ : ℝ}
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin d))
    (α β θ : ℝ) {t : ℕ} (ht : 1 ≤ t) (i : ↥H) :
    alg2Primal H Ω C D agg byzMsg α β θ t i ∈ Ω i.1 :=
  alg2Primal_mem hA1.omega_nonempty (fun j ↦ (hA1.omega_compact j).isClosed)
    hA1.omega_convex C D agg byzMsg α β θ ht i

/-- Uniform dual norm bound `‖λ_i^{t+1/2}‖ ≤ ψ / θ` and `‖λ_i^{t+1}‖ ≤ ψ / θ` under
`PropertyTwo` and Assumption 1 (`\label{lemma2}`). -/
theorem lemma_one {F R φ ψTilde ψ α β θ : ℝ}
    (hP2 : PropertyTwo G H agg) (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hH : H.Nonempty) (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1) :
    ∀ (t : ℕ) (i : ↥H), ‖alg2DualHalf H Ω C D agg byzMsg α β θ t i‖ ≤ ψ / θ ∧
      ‖alg2Dual H Ω C D agg byzMsg α β θ (t + 1) i‖ ≤ ψ / θ := by
  have hpos : 0 ≤ ψ / θ := div_nonneg hA1.ψ_pos.le hθ.le
  have hM : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
  have hHM : (H.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
    (div_le_one hM).mpr (Nat.cast_le.mpr (card_le_univ H))
  intro t; induction t with
  | zero =>
    intro i; simp [alg2DualHalf_def, Gtilde_def, hD0, alg2Dual_one Ω C hD0 hP2, hpos]
  | succ k ih =>
    have hHalf : ∀ j : ↥H, ‖alg2DualHalf H Ω C D agg byzMsg α β θ (k + 1) j‖ ≤ ψ / θ := fun j ↦ by
      rw [alg2DualHalf_eq, Gtilde_eq_smul_Gbenign hH, smul_smul]
      have hG := hA1.gbenign_bound j.1 (k + 1) _
        (alg2Primal_mem_of_A1 hA1 agg byzMsg α β θ (Nat.succ_pos k) j)
      have htri : ‖(1 - β * θ) • alg2Dual H Ω C D agg byzMsg α β θ (k + 1) j +
            (β * ((H.card : ℝ) / (Fintype.card V : ℝ))) •
              Gbenign H D (k + 1) (alg2Primal H Ω C D agg byzMsg α β θ (k + 1) j)‖ ≤
          (1 - β * θ) * ‖alg2Dual H Ω C D agg byzMsg α β θ (k + 1) j‖ +
            (β * ((H.card : ℝ) / (Fintype.card V : ℝ))) *
              ‖Gbenign H D (k + 1) (alg2Primal H Ω C D agg byzMsg α β θ (k + 1) j)‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr hβθ), Real.norm_of_nonneg (by positivity)])
      have hHM1 : β * ((H.card : ℝ) / (Fintype.card V : ℝ)) ≤ β :=
        mul_le_of_le_one_right hβ.le hHM
      exact (htri.trans (add_le_add
        (mul_le_mul_of_nonneg_left (ih j).2 (sub_nonneg.mpr hβθ))
        (mul_le_mul hHM1 hG (norm_nonneg _) hβ.le))).trans_eq
        (by field_simp [hθ.ne']; ring)
    intro i; refine ⟨hHalf i, ?_⟩; rw [alg2Dual_succ]
    exact (hP2 i _ _ (alg2Received_benign H Ω C D agg byzMsg α β θ (k + 1) i)).trans
      (sup'_le _ _ fun j _ ↦ hHalf j)

/-- Uniform dual norm bound `‖λ_i^t‖ ≤ ψ / θ` for all `t : ℕ` (`0` included). -/
theorem lemma_one_dual {F R φ ψTilde ψ α β θ : ℝ}
    (hP2 : PropertyTwo G H agg) (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hH : H.Nonempty) (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1)
    (t : ℕ) (i : ↥H) : ‖alg2Dual H Ω C D agg byzMsg α β θ t i‖ ≤ ψ / θ := by
  cases t with
  | zero => rw [alg2Dual_zero, norm_zero]; exact div_nonneg hA1.ψ_pos.le hθ.le
  | succ k => exact (lemma_one hP2 hA1 hH hD0 hβ hθ hβθ k i).2

private lemma lemma_two_step {n : Type*} [Fintype n] {d : ℕ}
    (lam g : n → EuclideanSpace ℝ (Fin d)) {c β u : ℝ}
    (hc : c ^ 2 ≤ 1) (hu0 : 0 < u) (hu1 : u < 1) :
    ∑ i : n, ‖(c • lam i + β • g i) - avgVec (fun j ↦ c • lam j + β • g j)‖ ^ 2 ≤
      (1 - u)⁻¹ * ∑ i : n, ‖lam i - avgVec lam‖ ^ 2 +
        u⁻¹ * β ^ 2 * ∑ i : n, ‖g i - avgVec g‖ ^ 2 := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have havg : avgVec (fun j ↦ c • lam j + β • g j) = c • avgVec lam + β • avgVec g :=
    avgVec_smul_add_smul c β lam g
  have hterm : ∀ i : n, ‖(c • lam i + β • g i) - avgVec (fun j ↦ c • lam j + β • g j)‖ ^ 2 ≤
      (1 - u)⁻¹ * ‖lam i - avgVec lam‖ ^ 2 + u⁻¹ * β ^ 2 * ‖g i - avgVec g‖ ^ 2 := fun i ↦ by
    rw [havg, show (c • lam i + β • g i) - (c • avgVec lam + β • avgVec g) =
      c • (lam i - avgVec lam) + β • (g i - avgVec g) by simp only [smul_sub]; abel]
    have h := norm_add_sq_le_of_mem_Ioo (c • (lam i - avgVec lam)) (β • (g i - avgVec g)) hu0 hu1
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at h
    have h1 : (1 - u)⁻¹ * (c ^ 2 * ‖lam i - avgVec lam‖ ^ 2) ≤
        (1 - u)⁻¹ * ‖lam i - avgVec lam‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (inv_nonneg.mpr h1u.le) hc)
        (sq_nonneg _)
    linarith
  exact (sum_le_sum fun i _ ↦ hterm i).trans_eq (by rw [sum_add_distrib, ← mul_sum, ← mul_sum])

/-- One-step consensus error bound for `alg2DualHalf` with parameter `u ∈ (0, 1)`
(`\label{lemma3}`). -/
theorem lemma_two {F R φ ψTilde ψ α β θ : ℝ}
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hD0 : D 0 = 0) (hβθ0 : 0 ≤ β * θ) (hβθ1 : β * θ ≤ 1)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (t : ℕ) :
    frobNorm (dualMat (alg2DualHalf H Ω C D agg byzMsg α β θ t) -
      avgMat ↥H * dualMat (alg2DualHalf H Ω C D agg byzMsg α β θ t)) ^ 2 ≤
      (1 - u)⁻¹ * frobNorm (dualMat (alg2Dual H Ω C D agg byzMsg α β θ t) -
        avgMat ↥H * dualMat (alg2Dual H Ω C D agg byzMsg α β θ t)) ^ 2 +
      4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (u * (Fintype.card V : ℝ) ^ 2) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1; have hψ := hA1.ψ_pos
  cases t with
  | zero =>
    have h0 : ∑ i : ↥H, ‖alg2DualHalf H Ω C D agg byzMsg α β θ 0 i -
        avgVec (alg2DualHalf H Ω C D agg byzMsg α β θ 0)‖ ^ 2 = 0 := by
      simp [alg2DualHalf_def, Gtilde_def, hD0, avgVec_def]
    rw [frobNorm_center_dualMat_sq, h0]; positivity
  | succ k =>
    by_cases hH : H.Nonempty
    · have hM : 0 < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
      let g : ↥H → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ Gtilde V D (k + 1) (alg2Primal H Ω C D agg byzMsg α β θ (k + 1) i)
      have hlam : alg2DualHalf H Ω C D agg byzMsg α β θ (k + 1) =
          fun j ↦ (1 - β * θ) • alg2Dual H Ω C D agg byzMsg α β θ (k + 1) j + β • g j :=
        funext (alg2DualHalf_eq α β θ (k + 1))
      have h1βθ : (1 - β * θ) ^ 2 ≤ 1 := by nlinarith [sub_nonneg.mpr hβθ1, sub_le_self 1 hβθ0]
      have hg_bound : ∀ i : ↥H, ‖g i‖ ^ 2 ≤ ((H.card : ℝ) * ψ / (Fintype.card V : ℝ)) ^ 2 := by
        intro i; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [show g i = ((H.card : ℝ) / (Fintype.card V : ℝ)) •
          Gbenign H D (k + 1) (alg2Primal H Ω C D agg byzMsg α β θ (k + 1) i) from
          Gtilde_eq_smul_Gbenign hH D (k + 1) _, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hA1.gbenign_bound i.1 (k + 1) _
          (alg2Primal_mem_of_A1 hA1 agg byzMsg α β θ (Nat.succ_pos k) i))
          (by positivity)).trans_eq (by ring)
      have hg_sum : ∑ i : ↥H, ‖g i - avgVec g‖ ^ 2 ≤
          4 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
        have h1 : ∑ i : ↥H, ‖g i - avgVec g‖ ^ 2 ≤
            (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 :=
          ((frobNorm_center_dualMat_sq g).symm ▸ frobNorm_center_dualMat_sq_le g).trans
            ((sum_le_sum fun i _ ↦ hg_bound i).trans_eq (by
              rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; ring))
        exact (h1.trans (le_mul_of_one_le_left (by positivity)
          (by norm_num : (1 : ℝ) ≤ 4))).trans_eq (by ring)
      have htail : u⁻¹ * β ^ 2 * (4 * (H.card : ℝ) ^ 3 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) =
          4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (u * (Fintype.card V : ℝ) ^ 2) := by
        field_simp [hu0.ne', hM.ne']
      have hs := lemma_two_step (alg2Dual H Ω C D agg byzMsg α β θ (k + 1)) g (β := β)
        h1βθ hu0 hu1
      have hadd := add_le_add_right
        (mul_le_mul_of_nonneg_left hg_sum (mul_nonneg (inv_pos.mpr hu0).le (sq_nonneg β)))
        ((1 - u)⁻¹ * ∑ i : ↥H, ‖alg2Dual H Ω C D agg byzMsg α β θ (k + 1) i -
          avgVec (alg2Dual H Ω C D agg byzMsg α β θ (k + 1))‖ ^ 2)
      rw [frobNorm_center_dualMat_sq, frobNorm_center_dualMat_sq, hlam]
      exact hs.trans (hadd.trans_eq (by rw [htail]))
    · have hE : IsEmpty ↥H := ⟨fun x ↦ hH ⟨x.1, x.2⟩⟩
      rw [frobNorm_center_dualMat_sq, sum_eq_zero fun i _ ↦ (hE.false i).elim]; positivity

/-- Specialized consensus error recursion at `u = 1 / 2` (`\label{l3-2}`). -/
theorem lemma_two_half {F R φ ψTilde ψ α β θ : ℝ}
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hD0 : D 0 = 0) (hβθ0 : 0 ≤ β * θ) (hβθ1 : β * θ ≤ 1) (t : ℕ) :
    frobNorm (dualMat (alg2DualHalf H Ω C D agg byzMsg α β θ t) -
      avgMat ↥H * dualMat (alg2DualHalf H Ω C D agg byzMsg α β θ t)) ^ 2 ≤
      2 * frobNorm (dualMat (alg2Dual H Ω C D agg byzMsg α β θ t) -
        avgMat ↥H * dualMat (alg2Dual H Ω C D agg byzMsg α β θ t)) ^ 2 +
      8 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
  have h := lemma_two (agg := agg) (byzMsg := byzMsg) (α := α)
    hA1 hD0 hβθ0 hβθ1 (1 / 2) (by norm_num) (by norm_num) t
  rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, div_eq_mul_inv, _root_.mul_inv_rev,
    show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h; exact h.trans_eq (by ring)

private lemma lamHalfBar_sub_lam_sq {F R φ ψTilde ψ α β θ : ℝ}
    (hP2 : PropertyTwo G H agg) (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hH : H.Nonempty) (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1)
    (t : ℕ) (lam : EuclideanSpace ℝ (Fin d)) :
    (H.card : ℝ) * ‖avgVec (alg2DualHalf H Ω C D agg byzMsg α β θ t) - lam‖ ^ 2 ≤
      (1 - β * θ) * (H.card : ℝ) * ‖avgVec (alg2Dual H Ω C D agg byzMsg α β θ t) - lam‖ ^ 2 +
        2 * β * (H.card : ℝ) / (Fintype.card V : ℝ) *
          (∑ i : ↥H, ⟪avgVec (alg2Dual H Ω C D agg byzMsg α β θ t),
              Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ -
            ∑ i : ↥H, ⟪lam, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ) +
        β * θ * (H.card : ℝ) * ‖lam‖ ^ 2 +
        2 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 +
        2 * β ^ 2 * ψ ^ 2 * (H.card : ℝ) := by
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hMpos : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
  let lamBar := avgVec (alg2Dual H Ω C D agg byzMsg α β θ t)
  let lamHalfBar := avgVec (alg2DualHalf H Ω C D agg byzMsg α β θ t)
  let gSum : EuclideanSpace ℝ (Fin d) :=
    ∑ i : ↥H, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)
  let z : ↥H → EuclideanSpace ℝ (Fin d) := fun i ↦
    Gtilde V D t (alg2Primal H Ω C D agg byzMsg α β θ t i) -
      θ • alg2Dual H Ω C D agg byzMsg α β θ t i
  have hhalf_avg : lamHalfBar - lam = (lamBar - lam) + β • avgVec z := by
    have hlam : alg2DualHalf H Ω C D agg byzMsg α β θ t =
        fun i ↦ (1 : ℝ) • alg2Dual H Ω C D agg byzMsg α β θ t i + β • z i :=
      funext fun i ↦ by rw [one_smul]; exact alg2DualHalf_def H Ω C D agg byzMsg α β θ t i
    rw [show lamHalfBar = lamBar + β • avgVec z by
      rw [show lamHalfBar = avgVec _ from congrArg avgVec hlam, avgVec_smul_add_smul, one_smul]]
    abel
  have hsum_z : (H.card : ℝ) • avgVec z =
      ((H.card : ℝ) / (Fintype.card V : ℝ)) • gSum - (θ * (H.card : ℝ)) • lamBar := by
    have hsum_lam : ∑ i : ↥H, alg2Dual H Ω C D agg byzMsg α β θ t i = (H.card : ℝ) • lamBar := by
      change _ = (H.card : ℝ) • avgVec (alg2Dual H Ω C D agg byzMsg α β θ t)
      rw [avgVec_def, Fintype.card_coe, smul_smul, mul_inv_cancel₀ hHpos.ne', one_smul]
    rw [avgVec_def, Fintype.card_coe, smul_smul, mul_inv_cancel₀ hHpos.ne', one_smul]
    simp only [z, sum_sub_distrib, ← smul_sum, Gtilde_eq_smul_Gbenign hH, hsum_lam, smul_smul, gSum]
  have hdot : (H.card : ℝ) * ⟪lamBar - lam, β • avgVec z⟫_ℝ =
      β * (H.card : ℝ) / (Fintype.card V : ℝ) * ⟪lamBar - lam, gSum⟫_ℝ -
        β * θ * (H.card : ℝ) * ⟪lamBar - lam, lamBar⟫_ℝ := by
    rw [inner_smul_right, mul_left_comm, ← inner_smul_right, hsum_z, inner_sub_right,
      inner_smul_right, inner_smul_right]; ring
  have hneg : -2 * ⟪lamBar - lam, lamBar⟫_ℝ ≤ ‖lam‖ ^ 2 - ‖lamBar - lam‖ ^ 2 := by
    have hid : ‖lam‖ ^ 2 - ‖lamBar‖ ^ 2 - ‖lamBar - lam‖ ^ 2 = -2 * ⟪lamBar - lam, lamBar⟫_ℝ := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm lam lamBar]
      ring
    linarith [sq_nonneg ‖lamBar‖]
  have hzi : ∀ i : ↥H, ‖z i‖ ^ 2 ≤
      2 * ((H.card : ℝ) ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) + 2 * ψ ^ 2 := fun i ↦ by
    cases t with
    | zero =>
      have hψ := hA1.ψ_pos
      rw [show z i = 0 by simp [z, alg2Dual_zero, alg2Primal_zero, Gtilde_def, hD0], norm_zero]
      norm_num; positivity
    | succ k =>
      have hG : ‖Gtilde V D (k + 1) (alg2Primal H Ω C D agg byzMsg α β θ (k + 1) i)‖ ≤
          (H.card : ℝ) * ψ / (Fintype.card V : ℝ) := by
        rw [Gtilde_eq_smul_Gbenign hH, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hA1.gbenign_bound i.1 (k + 1) _
          (alg2Primal_mem_of_A1 hA1 agg byzMsg α β θ (Nat.succ_pos k) i))
          (by positivity)).trans_eq (by ring)
      have hL : ‖θ • alg2Dual H Ω C D agg byzMsg α β θ (k + 1) i‖ ≤ ψ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.le]
        exact (mul_le_mul_of_nonneg_left (lemma_one_dual hP2 hA1 hH hD0 hβ hθ hβθ (k + 1) i)
          hθ.le).trans_eq (by field_simp [hθ.ne'])
      have htri := norm_add_sq_le_two_mul
        (Gtilde V D (k + 1) (alg2Primal H Ω C D agg byzMsg α β θ (k + 1) i))
        (-(θ • alg2Dual H Ω C D agg byzMsg α β θ (k + 1) i))
      rw [← sub_eq_add_neg, norm_neg] at htri
      have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans_eq (by ring :
        ((H.card : ℝ) * ψ / (Fintype.card V : ℝ)) ^ 2 =
          (H.card : ℝ) ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2)
      linarith [pow_le_pow_left₀ (norm_nonneg _) hL 2]
  have hz_norm : (H.card : ℝ) * ‖β • avgVec z‖ ^ 2 ≤
      2 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 +
        2 * β ^ 2 * ψ ^ 2 * (H.card : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hβ.le, mul_pow,
      show (H.card : ℝ) * (β ^ 2 * ‖avgVec z‖ ^ 2) = β ^ 2 * ((H.card : ℝ) * ‖avgVec z‖ ^ 2) by
        ring]
    have hz_avg : (H.card : ℝ) * ‖avgVec z‖ ^ 2 ≤ ∑ i : ↥H, ‖z i‖ ^ 2 := by
      simpa [Fintype.card_coe] using card_mul_norm_avgVec_sq_le z
    refine (mul_le_mul_of_nonneg_left (hz_avg.trans (sum_le_sum fun i _ ↦ hzi i))
      (sq_nonneg β)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have hS : ⟪lamBar - lam, gSum⟫_ℝ =
      ∑ i : ↥H, ⟪lamBar, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ -
        ∑ i : ↥H, ⟪lam, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ := by
    rw [inner_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ inner_sub_left _ _ _
  have hsplit : (H.card : ℝ) * ‖lamHalfBar - lam‖ ^ 2 = (H.card : ℝ) * ‖lamBar - lam‖ ^ 2 +
      2 * ((H.card : ℝ) * ⟪lamBar - lam, β • avgVec z⟫_ℝ) + (H.card : ℝ) * ‖β • avgVec z‖ ^ 2 := by
    rw [hhalf_avg, norm_add_sq_real]; ring
  have h2neg : -(2 * (β * θ * (H.card : ℝ) * ⟪lamBar - lam, lamBar⟫_ℝ)) ≤
      β * θ * (H.card : ℝ) * (‖lam‖ ^ 2 - ‖lamBar - lam‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hneg (by positivity)).trans_eq' (by ring)
  dsimp only [lamBar, gSum] at hS
  rw [← hS]; linarith [hsplit, hdot, h2neg, hz_norm,
    show 2 * (β * (H.card : ℝ) / (Fintype.card V : ℝ) * ⟪lamBar - lam, gSum⟫_ℝ) =
      2 * β * (H.card : ℝ) / (Fintype.card V : ℝ) * ⟪lamBar - lam, gSum⟫_ℝ by ring]

section WithDecidableEq
variable [DecidableEq V] {Etilde : Matrix V V ℝ} {E : Matrix ↥H ↥H ℝ}

private lemma dual_center_step_contraction {κtilde κ ρ α β θ : ℝ}
    (hP1 : PropertyOne G H agg ρ E) (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) (s : ℕ) :
    let eps : ℝ := 1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))
    0 < eps ∧ eps ≤ 1 ∧
      frobNorm (dualMat (alg2Dual H Ω C D agg byzMsg α β θ (s + 1)) -
        avgMat ↥H * dualMat (alg2Dual H Ω C D agg byzMsg α β θ (s + 1))) ^ 2 ≤
        (1 - eps) * frobNorm (dualMat (alg2DualHalf H Ω C D agg byzMsg α β θ s) -
          avgMat ↥H * dualMat (alg2DualHalf H Ω C D agg byzMsg α β θ s)) ^ 2 := by
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hA2.H_nonempty.card_pos
  have h1κ : 0 < 1 - κ := sub_pos.mpr hA2.κ_lt_one; have hρ_nn : 0 ≤ ρ := hP1.ρ_nonneg
  have h8_lt : 8 * Real.sqrt (ρ * (H.card : ℝ)) < 1 - κ := by
    have hsq : (8 * Real.sqrt (ρ * (H.card : ℝ))) ^ 2 < (1 - κ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ_nn hHpos.le)]
      calc 8 ^ 2 * (ρ * (H.card : ℝ)) = 64 * (H.card : ℝ) * ρ := by ring
        _ < 64 * (H.card : ℝ) * ((1 - κ) ^ 2 / (64 * (H.card : ℝ))) :=
            mul_lt_mul_of_pos_left hρ (by positivity)
        _ = (1 - κ) ^ 2 := by field_simp [hHpos.ne']
    exact (sq_lt_sq₀ (by positivity) h1κ.le).mp hsq
  refine ⟨sub_pos.mpr h8_lt, by linarith [hA2.κ_nonneg, Real.sqrt_nonneg (ρ * (H.card : ℝ))], ?_⟩
  let lamHalf := alg2DualHalf H Ω C D agg byzMsg α β θ s
  let lamNext := alg2Dual H Ω C D agg byzMsg α β θ (s + 1)
  let lamE : ↥H → EuclideanSpace ℝ (Fin d) := fun i ↦ ∑ j : ↥H, E i j • lamHalf j
  have hE_nn : ∀ i j, 0 ≤ E i j := fun i j ↦ by
    by_cases hj : j ∈ benignClosedNbrs G H i
    · exact (hP1.E_pos_of_mem i j hj).1.le
    · rw [hP1.E_zero_of_notMem i j hj]
  have hcontr : ∀ i : ↥H, ‖lamNext i - lamE i‖ ^ 2 ≤
      ρ * frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2 := fun i ↦ by
    have h1 : ‖lamNext i - lamE i‖ ^ 2 ≤ ρ * ∑ j : ↥H, E i j * ‖lamHalf j - lamE i‖ ^ 2 := by
      dsimp only [lamNext]; rw [alg2Dual_succ]
      exact hP1.contraction i lamHalf _ (alg2Received_benign H Ω C D agg byzMsg α β θ s i)
    have h2 : ∑ j : ↥H, E i j * ‖lamHalf j - lamE i‖ ^ 2 ≤
        frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2 := by
      rw [frobNorm_center_dualMat_sq]
      exact weighted_var_le_sum_sq (hE_nn i) (hP1.E_row_sum i) lamHalf (avgVec lamHalf)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hρ_nn)
  have hE_bound : frobNorm (dualMat lamE - avgMat ↥H * dualMat lamE) ^ 2 ≤
      κ * frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2 := by
    let _ : Nonempty ↥H := hA2.nonempty_H_coe
    have hEavg : E * avgMat ↥H = avgMat ↥H := mul_avgMat_of_rowStochastic hA2.E_rowStochastic
    have hid : dualMat lamE - avgMat ↥H * dualMat lamE =
        (E - avgMat ↥H * E) * (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) := by
      rw [← mul_dualMat]; symm
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        ← Matrix.mul_assoc E (avgMat ↥H) (dualMat lamHalf), hEavg,
        Matrix.mul_assoc (avgMat ↥H) E (dualMat lamHalf),
        ← Matrix.mul_assoc (avgMat ↥H * E) (avgMat ↥H) (dualMat lamHalf),
        Matrix.mul_assoc (avgMat ↥H) E (avgMat ↥H), hEavg, avgMat_mul_self,
        sub_sub_sub_cancel_right]
    rw [hid, hA2.κ_def]
    exact frobNorm_mul_sq_le (E - avgMat ↥H * E) (dualMat lamHalf - avgMat ↥H * dualMat lamHalf)
  by_cases hρ0 : ρ = 0
  · have hlam_eq : lamNext = lamE := funext fun i ↦ by
      have h0 := hcontr i; rw [hρ0, zero_mul] at h0
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
    have h1eps : 1 - (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) = κ := by
      rw [hρ0, zero_mul, Real.sqrt_zero]; ring
    rw [h1eps]; simpa only [lamNext, hlam_eq] using hE_bound
  · let w : ℝ := 4 * Real.sqrt (ρ * (H.card : ℝ))
    have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
    have hw_pos : 0 < w := by positivity
    have hw_lt : w < 1 - κ := by dsimp [w]; linarith
    have hw_lt1 : w < 1 := hw_lt.trans_le (by linarith [hA2.κ_nonneg])
    have h1w_pos : 0 < 1 - w := sub_pos.mpr hw_lt1
    let diff : ↥H → EuclideanSpace ℝ (Fin d) := fun i ↦ lamNext i - lamE i
    have hsum : frobNorm (dualMat lamNext - avgMat ↥H * dualMat lamNext) ^ 2 ≤
        (1 - w)⁻¹ * frobNorm (dualMat lamE - avgMat ↥H * dualMat lamE) ^ 2 +
          w⁻¹ * frobNorm (dualMat diff - avgMat ↥H * dualMat diff) ^ 2 := by
      rw [frobNorm_center_dualMat_sq lamNext, frobNorm_center_dualMat_sq lamE,
        frobNorm_center_dualMat_sq diff, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ ↦ ?_
      have hlam : lamNext = fun j ↦ lamE j + diff j := funext fun j ↦ by simp [diff]
      have havg : avgVec lamNext = avgVec lamE + avgVec diff := by
        rw [hlam]; simpa [one_smul] using avgVec_smul_add_smul (1 : ℝ) 1 lamE diff
      rw [show lamNext i - avgVec lamNext = (lamE i - avgVec lamE) + (diff i - avgVec diff) by
        rw [congrFun hlam i, havg]; abel]
      exact norm_add_sq_le_of_mem_Ioo _ _ hw_pos hw_lt1
    have hdiff_sum : frobNorm (dualMat diff - avgMat ↥H * dualMat diff) ^ 2 ≤
        ρ * (H.card : ℝ) * frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2 :=
      (frobNorm_center_dualMat_sq_le diff).trans ((sum_le_sum fun i _ ↦ hcontr i).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; ring))
    have hκ_step : (1 - w)⁻¹ * κ ≤ κ + w := by
      have heq : (κ + w) - (1 - w)⁻¹ * κ = w * (1 - κ - w) / (1 - w) := by
        field_simp [h1w_pos.ne']; ring
      linarith [heq ▸ div_nonneg (mul_nonneg hw_pos.le (sub_nonneg.mpr hw_lt.le)) h1w_pos.le]
    have hρ_step : w⁻¹ * (ρ * (H.card : ℝ)) ≤ w := by
      have hw_sq : w ^ 2 = 16 * (ρ * (H.card : ℝ)) := by
        dsimp [w]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ_nn hHpos.le)]; ring
      linarith [show w⁻¹ * (ρ * (H.card : ℝ)) = w / 16 by field_simp [hw_pos.ne']; linarith]
    have hcoeff : (1 - w)⁻¹ * κ + w⁻¹ * (ρ * (H.card : ℝ)) ≤
        1 - (1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))) := by dsimp [w] at hκ_step hρ_step; linarith
    refine (hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hE_bound (inv_nonneg.mpr h1w_pos.le))
      (mul_le_mul_of_nonneg_left hdiff_sum (inv_nonneg.mpr hw_pos.le)))).trans ?_
    rw [show (1 - w)⁻¹ * (κ * frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2) +
        w⁻¹ * (ρ * (H.card : ℝ) *
          frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2) =
        ((1 - w)⁻¹ * κ + w⁻¹ * (ρ * (H.card : ℝ))) *
          frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- Geometric consensus error bound for `alg2Dual` when `ρ < (1 - κ)^2 / (64 H)`
(`\label{lemma4}`). -/
theorem lemma_three {F R φ ψTilde ψ κtilde κ ρ α β θ : ℝ}
    (hP1 : PropertyOne G H agg ρ E) (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ) (hD0 : D 0 = 0)
    (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ ≤ 1)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) (t : ℕ) :
    let eps : ℝ := 1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))
    0 < eps ∧
      frobNorm (dualMat (alg2Dual H Ω C D agg byzMsg α β θ (t + 1)) -
        avgMat ↥H * dualMat (alg2Dual H Ω C D agg byzMsg α β θ (t + 1))) ^ 2 ≤
        4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (eps ^ 3 * (Fintype.card V : ℝ) ^ 2) ∧
      frobNorm (dualMat (alg2Dual H Ω C D agg byzMsg α β θ t) -
        avgMat ↥H * dualMat (alg2Dual H Ω C D agg byzMsg α β θ t)) ^ 2 ≤
        4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (eps ^ 3 * (Fintype.card V : ℝ) ^ 2) := by
  let eps : ℝ := 1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))
  have hstep0 := dual_center_step_contraction (Ω := Ω) (C := C) (D := D) (byzMsg := byzMsg)
    (α := α) (β := β) (θ := θ) hP1 hA2 hρ 0
  have heps_pos : 0 < eps := hstep0.1; have heps_le : eps ≤ 1 := hstep0.2.1; have hψ := hA1.ψ_pos
  let B : ℝ := 4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (eps ^ 3 * (Fintype.card V : ℝ) ^ 2)
  have hbound : ∀ s : ℕ,
      frobNorm (dualMat (alg2Dual H Ω C D agg byzMsg α β θ s) -
        avgMat ↥H * dualMat (alg2Dual H Ω C D agg byzMsg α β θ s)) ^ 2 ≤ B := by
    intro s; induction s with
    | zero =>
      rw [frobNorm_center_dualMat_sq, show ∑ i : ↥H, ‖alg2Dual H Ω C D agg byzMsg α β θ 0 i -
        avgVec (alg2Dual H Ω C D agg byzMsg α β θ 0)‖ ^ 2 = 0 by simp [alg2Dual_zero, avgVec_def]]
      positivity
    | succ k ih =>
      have hcontr := (dual_center_step_contraction (Ω := Ω) (C := C) (D := D) (byzMsg := byzMsg)
        (α := α) (β := β) (θ := θ) hP1 hA2 hρ k).2.2
      have htwo := lemma_two (agg := agg) (byzMsg := byzMsg) (α := α) hA1 hD0
        (mul_nonneg hβ.le hθ.le) hβθ (eps / (1 + eps)) (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith)) k
      rw [show (1 - eps / (1 + eps))⁻¹ = 1 + eps by
        field_simp [show 1 + eps ≠ 0 by positivity]; ring] at htwo
      let _ : Nonempty V := hA2.nonempty_V
      have hM : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      let Dk := frobNorm (dualMat (alg2Dual H Ω C D agg byzMsg α β θ k) -
        avgMat ↥H * dualMat (alg2Dual H Ω C D agg byzMsg α β θ k)) ^ 2
      have heq1 : (1 - eps) * ((1 + eps) * Dk +
          4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / ((eps / (1 + eps)) * (Fintype.card V : ℝ) ^ 2)) =
          (1 - eps ^ 2) * Dk + (1 - eps ^ 2) * (eps ^ 2 * B) := by
        dsimp [B]; field_simp [heps_pos.ne', hM]; ring
      have h1eps2 : 0 ≤ 1 - eps ^ 2 ∧ 1 - eps ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      refine hcontr.trans ((mul_le_mul_of_nonneg_left htwo (sub_nonneg.mpr heps_le)).trans ?_)
      rw [heq1]; nlinarith [mul_le_mul_of_nonneg_left ih h1eps2.1,
        mul_le_mul_of_nonneg_right h1eps2.2 (show 0 ≤ eps ^ 2 * B by positivity)]
  exact ⟨heps_pos, hbound (t + 1), hbound t⟩

/-- Repaired dual drift inequality (`\label{lemma5}`, `\label{proof-l5-14}`) with linear
aggregation error factor `4 * ρ * H + χ` in place of `4 * ρ² * H + χ²`. -/
theorem lemma_four {F R φ ψTilde ψ κtilde κ ρ α β θ : ℝ}
    (hP1 : PropertyOne G H agg ρ E) (hP2 : PropertyTwo G H agg)
    (hA1 : AssumptionOne Ω C D H F R φ ψTilde ψ)
    (hA2 : AssumptionTwo G H Etilde E κtilde κ)
    (hD0 : D 0 = 0) (hβ : 0 < β) (hθ : 0 < θ) (hβθ : β * θ < 1)
    (hρ : ρ < (1 - κ) ^ 2 / (64 * (H.card : ℝ))) (t : ℕ) (lam : EuclideanSpace ℝ (Fin d)) :
    let eps : ℝ := 1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))
    let lamBar : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ avgVec (alg2Dual H Ω C D agg byzMsg α β θ s)
    let delta : ℝ :=
      (H.card : ℝ) * ‖lamBar (t + 1) - lam‖ ^ 2 - (H.card : ℝ) * ‖lamBar t - lam‖ ^ 2
    (1 - β * θ) / (2 * β) * delta ≤
      ((H.card : ℝ) / (Fintype.card V : ℝ)) *
          ∑ i : ↥H, ⟪lamBar t, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ -
        ((H.card : ℝ) / (Fintype.card V : ℝ)) *
          ∑ i : ↥H, ⟪lam, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ +
        θ * (H.card : ℝ) / 2 * ‖lam‖ ^ 2 +
        (H.card : ℝ) ^ 3 * ψ ^ 2 * β / (Fintype.card V : ℝ) ^ 2 + ψ ^ 2 * (H.card : ℝ) * β +
        (1 + 1 / eps ^ 3) * (4 * ρ * (H.card : ℝ) + skewness H E) *
          (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / ((Fintype.card V : ℝ) ^ 2 * θ)) := by
  have hH := hA2.H_nonempty
  have hHpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hMpos : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hH.card_pos (card_le_univ H))
  let eps : ℝ := 1 - κ - 8 * Real.sqrt (ρ * (H.card : ℝ))
  have h3 := lemma_three (agg := agg) (byzMsg := byzMsg) (α := α) hP1 hA1 hA2 hD0 hβ hθ hβθ.le hρ t
  have h2 := lemma_two_half (agg := agg) (byzMsg := byzMsg) (α := α) hA1 hD0
    (mul_nonneg hβ.le hθ.le) hβθ.le t
  have heps : 0 < eps := h3.1
  let lamHalf := alg2DualHalf H Ω C D agg byzMsg α β θ t
  let lamNext := alg2Dual H Ω C D agg byzMsg α β θ (t + 1)
  let lamBar : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun s ↦ avgVec (alg2Dual H Ω C D agg byzMsg α β θ s)
  let lamHalfBar := avgVec lamHalf
  let lamE : ↥H → EuclideanSpace ℝ (Fin d) := fun i ↦ ∑ j : ↥H, E i j • lamHalf j
  let lamBarE := avgVec lamE
  let Fnorm := frobNorm (dualMat lamHalf - avgMat ↥H * dualMat lamHalf) ^ 2
  have hhalf : Fnorm ≤ (1 + 1 / eps ^ 3) *
      (8 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) := by
    have h3t := h3.2.2
    have heq : 2 * (4 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (eps ^ 3 * (Fintype.card V : ℝ) ^ 2)) +
        8 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 =
        (1 + 1 / eps ^ 3) * (8 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2) := by
      field_simp [heps.ne', hMpos.ne']; ring
    dsimp only [Fnorm, lamHalf]; linarith
  let u : ℝ := β * θ; have hu0 : 0 < u := mul_pos hβ hθ; have h1u : 0 < 1 - u := sub_pos.mpr hβθ
  have hsplit1 : (H.card : ℝ) * ‖lamBar (t + 1) - lam‖ ^ 2 ≤
      2 * (H.card : ℝ) / u * ‖lamBar (t + 1) - lamBarE‖ ^ 2 +
        2 * (H.card : ℝ) / u * ‖lamBarE - lamHalfBar‖ ^ 2 +
        (H.card : ℝ) / (1 - u) * ‖lamHalfBar - lam‖ ^ 2 := by
    have h1 := norm_add_sq_le_of_mem_Ioo (lamHalfBar - lam)
      ((lamBar (t + 1) - lamBarE) + (lamBarE - lamHalfBar)) hu0 hβθ
    rw [add_comm (lamHalfBar - lam)] at h1
    have h2' := norm_add_sq_le_two_mul (lamBar (t + 1) - lamBarE) (lamBarE - lamHalfBar)
    rw [show lamBar (t + 1) - lam =
      ((lamBar (t + 1) - lamBarE) + (lamBarE - lamHalfBar)) + (lamHalfBar - lam) by abel]
    have h3' : (H.card : ℝ) * ‖((lamBar (t + 1) - lamBarE) + (lamBarE - lamHalfBar)) +
        (lamHalfBar - lam)‖ ^ 2 ≤ (H.card : ℝ) * (u⁻¹ * (2 * ‖lamBar (t + 1) - lamBarE‖ ^ 2 +
        2 * ‖lamBarE - lamHalfBar‖ ^ 2) + (1 - u)⁻¹ * ‖lamHalfBar - lam‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [inv_nonneg.mpr hu0.le]) hHpos.le
    linarith [h3', show (H.card : ℝ) * (u⁻¹ * (2 * ‖lamBar (t + 1) - lamBarE‖ ^ 2 +
      2 * ‖lamBarE - lamHalfBar‖ ^ 2) + (1 - u)⁻¹ * ‖lamHalfBar - lam‖ ^ 2) =
      2 * (H.card : ℝ) / u * ‖lamBar (t + 1) - lamBarE‖ ^ 2 +
        2 * (H.card : ℝ) / u * ‖lamBarE - lamHalfBar‖ ^ 2 +
        (H.card : ℝ) / (1 - u) * ‖lamHalfBar - lam‖ ^ 2 by ring]
  have hb1 : (H.card : ℝ) * ‖lamBar (t + 1) - lamBarE‖ ^ 2 ≤ ρ * (H.card : ℝ) * Fnorm := by
    have hE_nn : ∀ i j, 0 ≤ E i j := fun i j ↦ by
      by_cases hj : j ∈ benignClosedNbrs G H i
      · exact (hP1.E_pos_of_mem i j hj).1.le
      · rw [hP1.E_zero_of_notMem i j hj]
    have hcontr : ∑ i : ↥H, ‖lamNext i - lamE i‖ ^ 2 ≤ ρ * (H.card : ℝ) * Fnorm := by
      calc ∑ i : ↥H, ‖lamNext i - lamE i‖ ^ 2
          ≤ ∑ i : ↥H, ρ * ∑ j : ↥H, E i j * ‖lamHalf j - lamE i‖ ^ 2 :=
            sum_le_sum fun i _ ↦ by
              dsimp only [lamNext]; rw [alg2Dual_succ]
              exact hP1.contraction i lamHalf _ (alg2Received_benign H Ω C D agg byzMsg α β θ t i)
        _ ≤ ∑ _i : ↥H, ρ * Fnorm := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
            dsimp only [Fnorm]; rw [frobNorm_center_dualMat_sq]
            exact weighted_var_le_sum_sq (hE_nn i) (hP1.E_row_sum i) lamHalf lamHalfBar)
            hP1.ρ_nonneg
        _ = _ := by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    refine le_trans ?_ hcontr
    rw [show lamBar (t + 1) - lamBarE = avgVec (fun i ↦ lamNext i - lamE i) by
      simp [lamBar, lamNext, lamBarE, avgVec_def, sum_sub_distrib, smul_sub]]
    simpa [Fintype.card_coe] using card_mul_norm_avgVec_sq_le (fun i ↦ lamNext i - lamE i)
  have hb2 : (H.card : ℝ) * ‖lamBarE - lamHalfBar‖ ^ 2 ≤ skewness H E * Fnorm := by
    let c : ↥H → ℝ := fun j ↦ (∑ i : ↥H, E i j) - 1
    have hcsum : ∑ j : ↥H, c j = 0 := by
      simp only [c, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [sum_comm, sum_congr rfl fun i _ ↦ hP1.E_row_sum i]; simp
    have hdiff : lamBarE - lamHalfBar =
        (H.card : ℝ)⁻¹ • ∑ j : ↥H, c j • (lamHalf j - lamHalfBar) := by
      rw [show lamBarE - lamHalfBar = avgVec (fun i ↦ lamE i - lamHalf i) by
          simp [lamBarE, lamHalfBar, avgVec_def, sum_sub_distrib, smul_sub], avgVec_def,
        Fintype.card_coe]; congr 1
      calc ∑ i : ↥H, (lamE i - lamHalf i)
          = (∑ i : ↥H, ∑ j : ↥H, E i j • lamHalf j) - ∑ i : ↥H, lamHalf i := by
            dsimp only [lamE]; rw [sum_sub_distrib]
        _ = ∑ j : ↥H, (∑ i : ↥H, E i j) • lamHalf j - ∑ j : ↥H, lamHalf j := by
            rw [sum_comm]; simp_rw [← sum_smul]
        _ = ∑ j : ↥H, c j • lamHalf j := by simp only [c, sub_smul, one_smul, sum_sub_distrib]
        _ = ∑ j : ↥H, c j • lamHalf j - ∑ j : ↥H, c j • lamHalfBar := by
            rw [← sum_smul, hcsum, zero_smul, sub_zero]
        _ = ∑ j : ↥H, c j • (lamHalf j - lamHalfBar) := by simp only [smul_sub, sum_sub_distrib]
    have htri : ‖∑ j : ↥H, c j • (lamHalf j - lamHalfBar)‖ ^ 2 ≤
        (∑ j : ↥H, c j ^ 2) * ∑ j : ↥H, ‖lamHalf j - lamHalfBar‖ ^ 2 := by
      have hle : ‖∑ j : ↥H, c j • (lamHalf j - lamHalfBar)‖ ≤
          ∑ j : ↥H, |c j| * ‖lamHalf j - lamHalfBar‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      simpa [sq_abs] using (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
        (sum_mul_sq_le_sq_mul_sq univ (fun j ↦ |c j|) (fun j ↦ ‖lamHalf j - lamHalfBar‖))
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHpos.le), mul_pow, inv_pow,
      skewness_def, show Fnorm = ∑ j : ↥H, ‖lamHalf j - lamHalfBar‖ ^ 2 from
        frobNorm_center_dualMat_sq lamHalf,
      show (H.card : ℝ) * (((H.card : ℝ) ^ 2)⁻¹ * ‖∑ j : ↥H, c j • (lamHalf j - lamHalfBar)‖ ^ 2) =
        (H.card : ℝ)⁻¹ * ‖∑ j : ↥H, c j • (lamHalf j - lamHalfBar)‖ ^ 2 by
        field_simp [hHpos.ne']]
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hHpos.le)).trans_eq (by ring)
  let C_half := (1 + 1 / eps ^ 3) *
    (8 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2)
  have hA12 : 2 * (H.card : ℝ) / u * ‖lamBar (t + 1) - lamBarE‖ ^ 2 +
      2 * (H.card : ℝ) / u * ‖lamBarE - lamHalfBar‖ ^ 2 ≤
      (8 * ρ * (H.card : ℝ) + 2 * skewness H E) / u * C_half := by
    have hFnn : 0 ≤ Fnorm := sq_nonneg _
    have hle1 : 2 * (H.card : ℝ) / u * ‖lamBar (t + 1) - lamBarE‖ ^ 2 ≤
        8 * ρ * (H.card : ℝ) / u * Fnorm := by
      have h1 := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ 2 / u by positivity)
      have h2' : 2 / u * (ρ * (H.card : ℝ) * Fnorm) ≤ 8 / u * (ρ * (H.card : ℝ) * Fnorm) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hu0.le)
          (mul_nonneg (mul_nonneg hP1.ρ_nonneg hHpos.le) hFnn)
      linarith [show 2 * (H.card : ℝ) / u * ‖lamBar (t + 1) - lamBarE‖ ^ 2 =
        2 / u * ((H.card : ℝ) * ‖lamBar (t + 1) - lamBarE‖ ^ 2) by ring,
        show 8 / u * (ρ * (H.card : ℝ) * Fnorm) = 8 * ρ * (H.card : ℝ) / u * Fnorm by ring]
    have hle2 : 2 * (H.card : ℝ) / u * ‖lamBarE - lamHalfBar‖ ^ 2 ≤
        2 * skewness H E / u * Fnorm := by
      rw [show 2 * (H.card : ℝ) / u * ‖lamBarE - lamHalfBar‖ ^ 2 =
        2 / u * ((H.card : ℝ) * ‖lamBarE - lamHalfBar‖ ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left hb2 (by positivity)).trans_eq (by ring)
    have hskew : 0 ≤ 8 * ρ * (H.card : ℝ) + 2 * skewness H E :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP1.ρ_nonneg) hHpos.le)
        (mul_nonneg (by norm_num) (skewness_nonneg H E))
    calc 2 * (H.card : ℝ) / u * ‖lamBar (t + 1) - lamBarE‖ ^ 2 +
          2 * (H.card : ℝ) / u * ‖lamBarE - lamHalfBar‖ ^ 2
        ≤ 8 * ρ * (H.card : ℝ) / u * Fnorm + 2 * skewness H E / u * Fnorm := add_le_add hle1 hle2
      _ = (8 * ρ * (H.card : ℝ) + 2 * skewness H E) / u * Fnorm := by rw [add_div, add_mul]
      _ ≤ (8 * ρ * (H.card : ℝ) + 2 * skewness H E) / u * C_half :=
          mul_le_mul_of_nonneg_left hhalf (div_nonneg hskew hu0.le)
  let S : ℝ :=
    ∑ i : ↥H, ⟪lamBar t, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ -
      ∑ i : ↥H, ⟪lam, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ
  let R3 : ℝ := (1 - u)⁻¹ * (2 * β * (H.card : ℝ) / (Fintype.card V : ℝ) * S +
    u * (H.card : ℝ) * ‖lam‖ ^ 2 +
    2 * (H.card : ℝ) ^ 3 * β ^ 2 * ψ ^ 2 / (Fintype.card V : ℝ) ^ 2 +
    2 * β ^ 2 * ψ ^ 2 * (H.card : ℝ))
  have hA3 : (H.card : ℝ) / (1 - u) * ‖lamHalfBar - lam‖ ^ 2 ≤
      (H.card : ℝ) * ‖lamBar t - lam‖ ^ 2 + R3 := by
    have hm := mul_le_mul_of_nonneg_left
      (lamHalfBar_sub_lam_sq (α := α) (byzMsg := byzMsg) hP2 hA1 hH hD0 hβ hθ hβθ.le t lam)
      (inv_nonneg.mpr h1u.le)
    have hid2 : (1 - u)⁻¹ * ((1 - u) * (H.card : ℝ) * ‖lamBar t - lam‖ ^ 2) =
        (H.card : ℝ) * ‖lamBar t - lam‖ ^ 2 := by field_simp [h1u.ne']
    dsimp only [R3]; nlinarith [show (1 - u)⁻¹ * ((H.card : ℝ) * ‖lamHalfBar - lam‖ ^ 2) =
      (H.card : ℝ) / (1 - u) * ‖lamHalfBar - lam‖ ^ 2 by ring, hid2]
  have hm := mul_le_mul_of_nonneg_left (show (H.card : ℝ) * ‖lamBar (t + 1) - lam‖ ^ 2 -
      (H.card : ℝ) * ‖lamBar t - lam‖ ^ 2 ≤
      (8 * ρ * (H.card : ℝ) + 2 * skewness H E) / u * C_half + R3 by linarith)
    (div_nonneg h1u.le (by positivity : 0 ≤ 2 * β))
  have hlast : (1 - u) / (2 * β) * ((8 * ρ * (H.card : ℝ) + 2 * skewness H E) / u * C_half) ≤
      (1 + 1 / eps ^ 3) * (4 * ρ * (H.card : ℝ) + skewness H E) *
        (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / ((Fintype.card V : ℝ) ^ 2 * θ)) := by
    have heq : (1 - u) / (2 * β) * ((8 * ρ * (H.card : ℝ) + 2 * skewness H E) / u * C_half) =
        (1 - u) * ((1 + 1 / eps ^ 3) * (4 * ρ * (H.card : ℝ) + skewness H E) *
          (8 * (H.card : ℝ) ^ 3 * ψ ^ 2 / ((Fintype.card V : ℝ) ^ 2 * θ))) := by
      dsimp [u, C_half]; field_simp [hβ.ne', hθ.ne', hMpos.ne']; ring
    rw [heq]; exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hP1.ρ_nonneg) hHpos.le) (skewness_nonneg H E)))
      (by positivity)) (by linarith [hu0])
  have hright : (1 - u) / (2 * β) * R3 = ((H.card : ℝ) / (Fintype.card V : ℝ)) * S +
      θ * (H.card : ℝ) / 2 * ‖lam‖ ^ 2 + (H.card : ℝ) ^ 3 * ψ ^ 2 * β / (Fintype.card V : ℝ) ^ 2 +
        ψ ^ 2 * (H.card : ℝ) * β := by
    dsimp [u, R3]; field_simp [hβ.ne', h1u.ne', hMpos.ne']
  dsimp only [eps, lamBar]
  linarith [hm, hlast, hright, show ((H.card : ℝ) / (Fintype.card V : ℝ)) * S =
    ((H.card : ℝ) / (Fintype.card V : ℝ)) * ∑ i : ↥H, ⟪lamBar t, Gbenign H D t
      (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ - ((H.card : ℝ) / (Fintype.card V : ℝ)) *
      ∑ i : ↥H, ⟪lam, Gbenign H D t (alg2Primal H Ω C D agg byzMsg α β θ t i)⟫_ℝ by
      dsimp [S]; ring]

end WithDecidableEq

end Alg2Lemmas

end Papers.arxiv_2508_08658
