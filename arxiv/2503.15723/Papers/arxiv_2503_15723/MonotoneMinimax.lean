module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.MonotonePsi
public import Papers.arxiv_2503_15723.MonotoneWorstCase
public import PaperLib.Optimization.LinearProgramming.StandardForm

import Mathlib.Data.Nat.Choose.Bounds

/-!
# General Minimax Lower Bound (`thm:gen`(a)) (`arxiv-2503.15723`)

Formalizes the general minimax impossibility theorem `thm:gen`(a) (`non-sparse_iz.tex:416-419`,
`appendix_iz.tex:617-663`) via LP Slater duality over fractional `q`-covers, the planted
likelihood-ratio bound (`posterior_overlap_split_le`), and overlap tail bounds. Re-exports
`MonotonePsi` and `MonotoneWorstCase` (`MonotoneDuality`).

## Main declarations

- `Papers.«arxiv-2503.15723».thm_gen_lower`, `thm_gen_lower_fin`

## Source correspondence

- `non-sparse_iz.tex:416-419`, `appendix_iz.tex:617-663` (`thm:gen`(a)).
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset Matrix ProbabilityTheory

section ThmGenLower

private lemma nat_choose_le_mul_exp_div_pow {n m : ℕ} (hm : 0 < m) :
    (n.choose m : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (m : ℝ)) ^ m := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmfact : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2 := (Finset.single_le_sum (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
    (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  have hinv : ((Nat.factorial m : ℝ))⁻¹ ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, inv_eq_one_div,
      div_le_div_iff₀ hmfact (pow_pos hmpos m), one_mul]
    rw [div_le_iff₀ hmfact] at h2; linarith
  exact ((Nat.choose_le_pow_div m n).trans_eq (div_eq_mul_inv _ _)).trans <|
    (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by rw [← mul_pow, mul_div_assoc'])

private lemma geom_half_sum_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, u ^ m ≤ 2 * u := by
  have himg : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, hk⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨i, hi, hm⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, pow_succ', ← Finset.mul_sum]
  have hmul := geom_sum_mul_neg u k
  have h0 : 0 ≤ ∑ i ∈ Finset.range k, u ^ i := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hu0 _
  exact (mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hu0 k]) hu0).trans_eq (mul_comm u 2)

private lemma exists_spread_prior_of_psiThresh {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 0 < k) {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (SStar : Finset X) (π : Measure (Finset X)), IsProbabilityMeasure π ∧
      (∀ᵐ A ∂π, A ∈ 𝒜 ∧ SStar ⊆ A) ∧ (SStar.card : ℝ) ≤ q * (k : ℝ) ∧
      ∀ T : Finset X, SStar ⊆ T → q * (k : ℝ) ≤ (T.card : ℝ) →
        π.real {A | T ⊆ A} ≤ 2 * psiThresh k 𝒜 q ^ (T \ SStar).card := by
  let ψ := psiThresh k 𝒜 q; have hψ_pos := psiThresh_pos_of_uniform hk hAne hunif hq
  have hψ_lt1 := psiThresh_lt_one hk hAne hunif hq
  let g : Finset X → ℝ := fun S ↦ sSup ((fracCoverHalfThresh S) '' {w | IsQFracCover k 𝒜 q S w})
  classical
  obtain ⟨SStar, hSStar, hgmin⟩ := (Finset.univ.filter fun S : Finset X ↦
    (S.card : ℝ) ≤ q * (k : ℝ)).exists_min_image g
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mul_nonneg hq.1 (Nat.cast_nonneg k)]⟩⟩
  have hSStar_le : (SStar.card : ℝ) ≤ q * (k : ℝ) := (Finset.mem_filter.mp hSStar).2
  have hg_eq : g SStar = ψ := by
    dsimp only [ψ]; rw [psiThresh_of_lt_one k 𝒜 hq.2]; symm
    change sInf (g '' {S : Finset X | (S.card : ℝ) ≤ q * (k : ℝ)}) = g SStar
    exact le_antisymm
      (csInf_le ⟨0, fun _ ⟨S, _, h⟩ ↦ h ▸ Real.sSup_nonneg fun _ ⟨w, _, hw⟩ ↦
        hw ▸ fracCoverHalfThresh_nonneg S w⟩ ⟨SStar, hSStar_le, rfl⟩)
      (le_csInf (Set.Nonempty.image g ⟨∅, by simp [mul_nonneg hq.1 (Nat.cast_nonneg k)]⟩)
        fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hgmin S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))
  have hhalf_le : ∀ w, IsQFracCover k 𝒜 q SStar w → 1 / 2 ≤ fracCoverEnergy SStar w ψ := by
    intro w hw; by_contra hlt; push Not at hlt
    have hcont : Continuous (fracCoverEnergy SStar w) := (funext (fracCoverEnergy_def SStar w) ▸
      continuous_finsetSum Finset.univ fun T _ ↦ continuous_const.mul (continuous_pow _) :
      Continuous (fun p ↦ fracCoverEnergy SStar w p))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (1 / 2 - fracCoverEnergy SStar w ψ) (sub_pos.mpr hlt)
    let p' := min 1 (ψ + δ₀ / 2); have hp'_gt : ψ < p' := lt_min hψ_lt1 (by linarith)
    have hp'_le : p' ≤ ψ + δ₀ / 2 := min_le_right _ _
    have hb := hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp'_gt)]; linarith)
    rw [Real.dist_eq] at hb
    have hp'_en : fracCoverEnergy SStar w p' ≤ 1 / 2 := by
      linarith [le_abs_self (fracCoverEnergy SStar w p' - fracCoverEnergy SStar w ψ)]
    have hle_g : fracCoverHalfThresh SStar w ≤ g SStar :=
      le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; exact fracCoverHalfThresh_le_one SStar _⟩ ⟨w, hw, rfl⟩
    linarith [hg_eq, fracCoverHalfThresh_def SStar w ▸ le_csSup (⟨1, fun _ h ↦ h.1.2⟩ :
      BddAbove {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ fracCoverEnergy SStar w p ≤ 1 / 2})
      ⟨⟨hψ_pos.le.trans hp'_gt.le, min_le_left _ _⟩, hp'_en⟩]
  let 𝒜f : Finset (Finset X) := Finset.univ.filter (fun A ↦ A ∈ 𝒜 ∧ SStar ⊆ A)
  have h𝒜f_ne : 𝒜f.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hhalf_le _ <| (isQFracCover_def k 𝒜 q SStar _).mpr ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ h ↦ absurd rfl h, fun A hA hSA ↦ by
        have : A ∈ 𝒜f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hSA⟩; simp [hemp] at this⟩
    rw [fracCoverEnergy_def] at h0; simp at h0; linarith
  let 𝒯f : Finset (Finset X) := Finset.univ.filter (fun T ↦ SStar ⊆ T ∧ q * (k : ℝ) ≤ (T.card : ℝ))
  let M : Matrix ↥𝒜f (↥𝒯f ⊕ ↥𝒜f) ℝ := Matrix.of fun A j ↦ match j with
    | Sum.inl T => if T.1 ⊆ A.1 then 1 else 0 | Sum.inr B => if A = B then -1 else 0
  let bvec : ↥𝒜f → ℝ := fun _ ↦ 1
  let cvec : ↥𝒯f ⊕ ↥𝒜f → ℝ := fun j ↦ match j with
    | Sum.inl T => ψ ^ (T.1 \ SStar).card | Sum.inr _ => 0
  let z₀ : ↥𝒯f ⊕ ↥𝒜f → ℝ := fun j ↦ match j with
    | Sum.inl _ => 2 | Sum.inr A => (∑ T : ↥𝒯f, if T.1 ⊆ A.1 then (2 : ℝ) else 0) - 1
  have hM_row : ∀ (A : ↥𝒜f) (x : ↥𝒯f ⊕ ↥𝒜f → ℝ), (∑ j, M A j * x j) =
      (∑ T : ↥𝒯f, if T.1 ⊆ A.1 then x (Sum.inl T) else 0) - x (Sum.inr A) := fun A x ↦ by
    rw [Fintype.sum_sum_type, sub_eq_add_neg]; congr 1
    · exact Finset.sum_congr rfl fun T _ ↦ by dsimp [M]; split_ifs <;> simp
    · rw [Finset.sum_eq_single A (fun _ _ h ↦ by simp [M, h.symm])
        (fun h ↦ absurd (Finset.mem_univ A) h)]; simp [M]
  have hz₀_strict : LinearProgramming.IsStrictPrimalFeasible M bvec z₀ := by
    rw [LinearProgramming.isStrictPrimalFeasible_iff]; refine ⟨funext fun A ↦ ?_, fun j ↦ ?_⟩
    · change ∑ j, M A j * z₀ j = bvec A; rw [hM_row]; dsimp only [z₀, bvec]; ring
    · rcases j with T | A; · norm_num [z₀]
      obtain ⟨_, hAmem, hSA⟩ := Finset.mem_filter.mp A.2
      have hAT : A.1 ∈ 𝒯f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSA,
        by rw [hunif A.1 hAmem]; exact mul_le_of_le_one_left (Nat.cast_nonneg k) hq.2.le⟩
      have h2le : (2 : ℝ) ≤ ∑ T : ↥𝒯f, if T.1 ⊆ A.1 then (2 : ℝ) else 0 := by
        simpa using Finset.single_le_sum (f := fun T : ↥𝒯f ↦ if T.1 ⊆ A.1 then (2 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (⟨A.1, hAT⟩ : ↥𝒯f))
      dsimp only [z₀]; linarith
  have hSlater := (LinearProgramming.exists_isStrictPrimalFeasible_iff_hasPrimalSlater_nonnegOrthant
    M bvec).mp ⟨z₀, hz₀_strict⟩
  have hval_ge : ((1 / 2 : ℝ) : EReal) ≤ (ProperCone.nonnegOrthant (↥𝒯f ⊕ ↥𝒜f)).primalOptVal
      M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 bvec) (WithLp.toLp 2 cvec) := by
    rw [ProperCone.le_primalOptVal_iff]; intro z hz
    have hz' := (LinearProgramming.isPrimalFeasible_iff).mp <|
      (LinearProgramming.isPrimalFeasible_iff_mem_nonnegOrthant_primalFeasible M bvec z.ofLp).mpr
        (by simpa using hz)
    let w : Finset X → ℝ := fun T ↦ if hT : T ∈ 𝒯f then min 1 (z.ofLp (Sum.inl ⟨T, hT⟩)) else 0
    have hw_nn : ∀ T, 0 ≤ w T := fun T ↦ by
      dsimp only [w]; split_ifs
      · exact le_min zero_le_one (hz'.2 _)
      · exact le_rfl
    have hw_ub : ∀ T, w T ≤ 1 := fun T ↦ by
      dsimp only [w]; split_ifs
      · exact min_le_left _ _
      · exact zero_le_one
    have hw_cov : IsQFracCover k 𝒜 q SStar w := by
      rw [isQFracCover_def]
      refine ⟨fun T ↦ ⟨hw_nn T, hw_ub T⟩,
        fun T hT ↦ by dsimp only [w] at hT; split_ifs at hT with hm
                      exacts [(Finset.mem_filter.mp hm).2, False.elim (hT rfl)],
        fun A hA hSA ↦ ?_⟩
      by_cases hex : ∃ T₀ : ↥𝒯f, T₀.1 ⊆ A ∧ 1 ≤ z.ofLp (Sum.inl T₀)
      · obtain ⟨T₀, hT₀A, hT₀1⟩ := hex
        linarith [Finset.single_le_sum (fun T _ ↦ hw_nn T) (Finset.mem_powerset.mpr hT₀A),
          show w T₀.1 = 1 by simp [w, T₀.2, min_eq_left hT₀1]]
      · push Not at hex; let A' : ↥𝒜f := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hSA⟩⟩
        have hrow := congrFun hz'.1 A'; change ∑ j, M A' j * z.ofLp j = 1 at hrow
        rw [hM_row] at hrow
        refine (by linarith [hz'.2 (Sum.inr A')] :
          1 ≤ ∑ T : ↥𝒯f, if T.1 ⊆ A then z.ofLp (Sum.inl T) else 0).trans_eq ?_
        have hsum_T : (∑ T : ↥𝒯f, if T.1 ⊆ A then z.ofLp (Sum.inl T) else 0) =
            ∑ T : ↥𝒯f, if T.1 ⊆ A then w T.1 else 0 := Finset.sum_congr rfl fun T _ ↦ by
          split_ifs with hTA
          · simp [w, T.2, min_eq_right (hex T hTA).le]
          · rfl
        rw [hsum_T, Finset.sum_coe_sort 𝒯f (fun T ↦ if T ⊆ A then w T else 0), ← Finset.sum_filter,
          show 𝒯f.filter (· ⊆ A) = A.powerset.filter (· ∈ 𝒯f) by
            ext T; simp [Finset.mem_filter, Finset.mem_powerset, and_comm], Finset.sum_filter]
        exact Finset.sum_congr rfl fun T _ ↦ by by_cases hT : T ∈ 𝒯f <;> simp [w, hT]
    have hinner : fracCoverEnergy SStar w ψ ≤ inner ℝ (WithLp.toLp 2 cvec) z := by
      rw [fracCoverEnergy_def, PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [cvec, RCLike.inner_apply, conj_trivial, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_subset (Finset.subset_univ 𝒯f) fun T _ hT ↦ by simp [w, hT],
        ← Finset.sum_coe_sort 𝒯f (fun T ↦ w T * ψ ^ (T \ SStar).card)]
      exact Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_right
        (by simp [w, T.2]) (pow_nonneg hψ_pos.le _)
    exact EReal.coe_le_coe_iff.mpr ((hhalf_le w hw_cov).trans hinner)
  obtain ⟨yLp, hy_opt, hy_eq⟩ := hSlater.exists_isDualOptimal_of_bot_lt_primalOptVal
    ((EReal.bot_lt_coe (1 / 2)).trans_le hval_ge)
  have hy_feas := (LinearProgramming.isDualFeasible_iff).mp <|
    (LinearProgramming.isDualFeasible_iff_mem_nonnegOrthant_dualFeasible M cvec yLp.ofLp).mpr
      (by simpa using hy_opt.1)
  have hy_nonneg : ∀ B : ↥𝒜f, 0 ≤ yLp.ofLp B := fun B ↦ by
    have hlhs : (Mᵀ *ᵥ yLp.ofLp) (Sum.inr B) = -yLp.ofLp B := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply]
      rw [Finset.sum_eq_single B (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ B) h)]
      simp
    linarith [hlhs ▸ hy_feas (Sum.inr B)]
  let Z : ℝ := ∑ A : ↥𝒜f, yLp.ofLp A
  have hZ_ge : 1 / 2 ≤ Z := by
    have hle := EReal.coe_le_coe_iff.mp (hval_ge.trans_eq hy_eq.symm)
    have heq : inner ℝ (WithLp.toLp 2 bvec) yLp = Z := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [bvec, RCLike.inner_apply, conj_trivial]
    linarith
  have hZ_pos : 0 < Z := by linarith
  let w_pi : Finset X → ℝ := fun A ↦ if hA : A ∈ 𝒜f then Z⁻¹ * yLp.ofLp ⟨A, hA⟩ else 0
  have hw_pi0 : ∀ A, 0 ≤ w_pi A := fun A ↦ by
    dsimp only [w_pi]; split_ifs
    exacts [mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hy_nonneg _), le_rfl]
  have hw_pi1 : ∑ A : Finset X, w_pi A = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ 𝒜f) fun A _ hA ↦ by simp [w_pi, hA],
      ← Finset.sum_coe_sort 𝒜f w_pi,
      show (∑ A : ↥𝒜f, w_pi A.1) = ∑ A : ↥𝒜f, Z⁻¹ * yLp.ofLp A from
        Finset.sum_congr rfl fun A _ ↦ by simp [w_pi, A.2],
      ← Finset.mul_sum]; exact inv_mul_cancel₀ hZ_pos.ne'
  let π := priorOfWeight w_pi; let _ := isProbabilityMeasure_priorOfWeight hw_pi0 hw_pi1
  refine ⟨SStar, π, inferInstance, ?_, hSStar_le, fun T hST hTk ↦ ?_⟩
  · filter_upwards [priorOfWeight_ae_mem (w := w_pi) (𝒜 := (𝒜f : Set (Finset X))) fun A hA ↦ by
      simp [w_pi, Finset.mem_coe.not.mp hA]] with A hA
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  · let T' : ↥𝒯f := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hST, hTk⟩⟩
    have hT_le : (∑ A : ↥𝒜f, if T ⊆ A.1 then yLp.ofLp A else 0) ≤ ψ ^ (T \ SStar).card := by
      simpa [show (Mᵀ *ᵥ yLp.ofLp) (Sum.inl T') = ∑ A : ↥𝒜f, if T ⊆ A.1 then yLp.ofLp A else 0 from
        Finset.sum_congr rfl fun A _ ↦ by simp only [Matrix.transpose_apply, M, Matrix.of_apply, T']
                                          split_ifs <;> simp, cvec, T'] using hy_feas (Sum.inl T')
    let _ := measFinset X
    have hpi_T : π.real {A | T ⊆ A} = Z⁻¹ * ∑ A : ↥𝒜f, if T ⊆ A.1 then yLp.ofLp A else 0 := by
      rw [measureReal_eq_sum_ite, Finset.sum_congr rfl fun A _ ↦ by
          rw [priorOfWeight_singleton_real hw_pi0 A],
        ← Finset.sum_subset (Finset.subset_univ 𝒜f) fun A _ hA ↦ by simp [w_pi, hA],
        ← Finset.sum_coe_sort 𝒜f (fun A ↦ if T ⊆ A then w_pi A else 0), Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp [w_pi, A.2]
    exact (hpi_T ▸ mul_le_mul_of_nonneg_left hT_le (inv_nonneg.mpr hZ_pos.le)).trans
      (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by norm_num) (by linarith))
        (pow_nonneg hψ_pos.le _))

private lemma posterior_overlap_split_le {X : Type*} [Fintype X] {k : ℕ}
    {𝒜 : Set (Finset X)} (hunif : ∀ A ∈ 𝒜, A.card = k) {SStar : Finset X}
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (hsupp_S : ∀ᵐ A ∂π, A ∈ 𝒜 ∧ SStar ⊆ A)
    {p : unitInterval} (hp_pos : 0 < (p : ℝ)) (Zov : Finset X → Finset X → ℝ)
    (hZov_nonneg : ∀ A Y, 0 ≤ Zov A Y) (hZov_le : ∀ A Y, Zov A Y ≤ subsetPosteriorNorm π Y) :
    ∫ ω, Zov ω.1 ω.2 / subsetPosteriorNorm π ω.2 ∂(plantedSubsetJoint X π p) ≤
      2 * Real.sqrt (((p : ℝ) ^ (k - SStar.card))⁻¹ *
        ∫ ω, Zov ω.1 ω.2 ∂(plantedSubsetJoint X π p)) := by
  classical
  let μ := plantedSubsetJoint X π p; let _ := measFinset X
  let Q : Measure (Finset X) := (bernoulliFinsetMeasure X p).map (fun B ↦ SStar ∪ B)
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    (measurable_of_finite_finset _).aemeasurable).mpr inferInstance
  have hQ_singleton : ∀ Y : Finset X, Q.real {Y} = if SStar ⊆ Y then
      (p : ℝ) ^ (Y \ SStar).card * (1 - (p : ℝ)) ^ (Fintype.card X - Y.card) else 0 := fun Y ↦ by
    rw [measureReal_def, Measure.map_apply (measurable_of_finite_finset _)
      (measurableSet_singleton_finset Y), show (fun B ↦ SStar ∪ B) ⁻¹' {Y} = {B | SStar ∪ B = Y}
      from rfl, ← measureReal_def, bernoulliFinsetMeasure_real_union_eq]
  have hm_snd : Measurable (Prod.snd : Finset X × Finset X → Finset X) :=
    measurable_of_finite_finset_prod _
  have hlikelihood : ∀ Y : Finset X, (p : ℝ) ^ (k - SStar.card) * (μ.map Prod.snd).real {Y} =
      subsetPosteriorNorm π Y * Q.real {Y} := fun Y ↦ by
    have hP_Y : (μ.map Prod.snd).real {Y} =
        ∑ A : Finset X, π.real {A} * (bernoulliFinsetMeasure X p).real {B | A ∪ B = Y} := by
      rw [measureReal_def, Measure.map_apply hm_snd (measurableSet_singleton_finset Y),
        ← measureReal_def, plantedSubsetJoint_real_event]; rfl
    rw [hP_Y, Finset.mul_sum, subsetPosteriorNorm_def, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hpi : π.real {A} = 0; · simp [hpi]
    have hA_mem := ae_mem_of_prior_support hsupp_S hpi; rw [bernoulliFinsetMeasure_real_union_eq]
    by_cases hAY : A ⊆ Y
    · have hSY := hA_mem.2.trans hAY; have := Finset.card_le_card hA_mem.2
      have := Finset.card_le_card hAY; have := hunif A hA_mem.1
      have hcard : (Y \ SStar).card = (k - SStar.card) + (Y \ A).card := by
        rw [Finset.card_sdiff_of_subset hSY, Finset.card_sdiff_of_subset hAY]; omega
      simp only [hAY, ↓reduceIte, hQ_singleton, hSY, hcard, pow_add]; ring
    · simp [hAY]
  set M : ℝ := ((p : ℝ) ^ (k - SStar.card))⁻¹ * ∫ ω, Zov ω.1 ω.2 ∂μ
  have hM_nonneg : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (pow_nonneg hp_pos.le _))
    (integral_nonneg fun ω ↦ hZov_nonneg ω.1 ω.2)
  have hI_split : ∀ ε : ℝ, 0 < ε →
      ∫ ω, Zov ω.1 ω.2 / subsetPosteriorNorm π ω.2 ∂μ ≤ ε + ε⁻¹ * M := fun ε hε ↦ by
    let p_pow : ℝ := (p : ℝ) ^ (k - SStar.card); have hp_pow : 0 < p_pow := pow_pos hp_pos _
    let Low : Set (Finset X × Finset X) := {ω | subsetPosteriorNorm π ω.2 ≤ ε * p_pow}
    have hae : (fun ω : Finset X × Finset X ↦ Zov ω.1 ω.2 / subsetPosteriorNorm π ω.2) ≤ᵐ[μ]
        fun ω ↦ Low.indicator (fun _ ↦ (1 : ℝ)) ω + ε⁻¹ * p_pow⁻¹ * Zov ω.1 ω.2 := by
      filter_upwards [ae_pos_subsetPosteriorNorm π p] with ω hZ
      by_cases hlow : ω ∈ Low
      · simp only [Set.indicator_of_mem hlow]
        linarith [(div_le_one hZ).mpr (hZov_le ω.1 ω.2), mul_nonneg (mul_nonneg
          (inv_nonneg.mpr hε.le) (inv_nonneg.mpr hp_pow.le)) (hZov_nonneg ω.1 ω.2)]
      · simp only [Set.indicator_of_notMem hlow, zero_add]
        have hinv := inv_anti₀ (mul_pos hε hp_pow) (lt_of_not_ge hlow).le; rw [mul_inv] at hinv
        simpa [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left hinv (hZov_nonneg ω.1 ω.2)
    have hLow_prob : μ.real Low ≤ ε := by
      let S_Y : Set (Finset X) := {Y | subsetPosteriorNorm π Y ≤ ε * p_pow}
      rw [show Low = Prod.snd ⁻¹' S_Y from rfl, measureReal_def,
        ← Measure.map_apply hm_snd (Set.toFinite S_Y).measurableSet, ← measureReal_def,
        measureReal_eq_sum_ite (μ.map Prod.snd) (fun Y ↦ subsetPosteriorNorm π Y ≤ ε * p_pow)]
      refine (Finset.sum_le_sum (g := fun Y ↦ Q.real {Y} * ε) fun Y _ ↦ ?_).trans_eq <| by
        rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
      by_cases hY : subsetPosteriorNorm π Y ≤ ε * p_pow
      · simp only [hY, ↓reduceIte]
        have hmul := mul_le_mul_of_nonneg_right hY (measureReal_nonneg (μ := Q) (s := {Y}))
        rw [← hlikelihood Y] at hmul
        exact le_of_mul_le_mul_left (hmul.trans_eq (by dsimp only [p_pow]; ring)) hp_pow
      · simp only [hY, ↓reduceIte]; exact mul_nonneg measureReal_nonneg hε.le
    have hint := integral_mono_ae Integrable.of_finite Integrable.of_finite hae
    rw [integral_add Integrable.of_finite (Integrable.of_finite.const_mul _),
      integral_indicator (Set.toFinite Low).measurableSet, setIntegral_const, smul_eq_mul,
      mul_one, integral_const_mul] at hint
    simpa [M, p_pow, mul_assoc] using hint.trans (add_le_add hLow_prob le_rfl)
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · rw [← hM0, Real.sqrt_zero, mul_zero]
    exact le_of_forall_pos_le_add fun ε hε ↦ by simpa [← hM0] using hI_split ε hε
  · have hε := Real.sqrt_pos.mpr hM_pos
    have hsq : (Real.sqrt M)⁻¹ * M = Real.sqrt M := by
      rw [inv_mul_eq_iff_eq_mul₀ hε.ne', Real.mul_self_sqrt hM_nonneg]
    linarith [hI_split (Real.sqrt M) hε]

private lemma overlap_doubleSum_le {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    {𝒜 : Set (Finset X)} (hunif : ∀ A ∈ 𝒜, A.card = k) {q : ℝ}
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 - q)) {SStar : Finset X}
    (hSStar_le : (SStar.card : ℝ) ≤ q * (k : ℝ)) (π : Measure (Finset X)) [IsProbabilityMeasure π]
    (hsupp_S : ∀ᵐ A ∂π, A ∈ 𝒜 ∧ SStar ⊆ A) {ψ : ℝ}
    (hspread : ∀ T : Finset X, SStar ⊆ T → q * (k : ℝ) ≤ (T.card : ℝ) →
      π.real {A | T ⊆ A} ≤ 2 * ψ ^ (T \ SStar).card)
    {p : unitInterval} (hp_pos : 0 < (p : ℝ)) (hψ_pos : 0 < ψ)
    (hratio : 2 * Real.exp 1 / δ ≤ (p : ℝ) / ψ) {A : Finset X} (hpi : π.real {A} ≠ 0) :
    (∑ A' : Finset X, if SStar ⊆ A' ∧ (q + δ) * (k : ℝ) ≤ ((A ∩ A').card : ℝ) then
        π.real {A'} * ((p : ℝ)⁻¹) ^ ((A ∩ A').card - SStar.card) else 0) ≤
      4 * (Real.exp 1 * ψ / (δ * (p : ℝ))) := by
  classical
  let _ := measFinset X; let u : ℝ := Real.exp 1 * ψ / (δ * (p : ℝ))
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (Real.exp_pos 1).le hψ_pos.le)
    (mul_nonneg hδ.1.le hp_pos.le)
  have hu1 : u ≤ 1 / 2 := by
    dsimp only [u]; rw [div_le_iff₀ (mul_pos hδ.1 hp_pos)]
    have h2 := mul_le_mul_of_nonneg_right hratio (mul_pos hδ.1 hψ_pos).le
    rw [show (2 * Real.exp 1 / δ) * (δ * ψ) = 2 * Real.exp 1 * ψ by field_simp [hδ.1.ne'],
      show ((p : ℝ) / ψ) * (δ * ψ) = (p : ℝ) * δ by field_simp [hψ_pos.ne']] at h2
    linarith
  have hA_mem := ae_mem_of_prior_support hsupp_S hpi; have hA_card := hunif A hA_mem.1
  let Iℓ := Finset.Icc (Nat.ceil ((q + δ) * (k : ℝ))) k
  have hpt : ∀ A' : Finset X,
      (if SStar ⊆ A' ∧ (q + δ) * (k : ℝ) ≤ ((A ∩ A').card : ℝ) then
          π.real {A'} * ((p : ℝ)⁻¹) ^ ((A ∩ A').card - SStar.card) else 0) ≤
        ∑ ℓ ∈ Iℓ, ∑ U ∈ (A \ SStar).powersetCard (ℓ - SStar.card),
          if SStar ∪ U ⊆ A' then π.real {A'} * ((p : ℝ)⁻¹) ^ (ℓ - SStar.card) else 0 := fun A' ↦ by
    have hnn : ∀ ℓ ∈ Iℓ, 0 ≤ ∑ U ∈ (A \ SStar).powersetCard (ℓ - SStar.card),
        if SStar ∪ U ⊆ A' then π.real {A'} * ((p : ℝ)⁻¹) ^ (ℓ - SStar.card) else 0 := fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    split_ifs with hcond
    · let ℓ₀ := (A ∩ A').card; let U₀ := (A ∩ A') \ SStar
      have hℓ₀ : ℓ₀ ∈ Iℓ := Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hcond.2,
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hA_card⟩
      have hS_sub : SStar ⊆ A ∩ A' := Finset.subset_inter hA_mem.2 hcond.1
      have hSU : SStar ∪ U₀ ⊆ A' := by
        rw [Finset.union_sdiff_of_subset hS_sub]; exact Finset.inter_subset_right
      have hterm : π.real {A'} * ((p : ℝ)⁻¹) ^ (ℓ₀ - SStar.card) ≤
          ∑ U ∈ (A \ SStar).powersetCard (ℓ₀ - SStar.card),
            if SStar ∪ U ⊆ A' then π.real {A'} * ((p : ℝ)⁻¹) ^ (ℓ₀ - SStar.card) else 0 := by
        have hif : π.real {A'} * ((p : ℝ)⁻¹) ^ (ℓ₀ - SStar.card) = if SStar ∪ U₀ ⊆ A' then
            π.real {A'} * ((p : ℝ)⁻¹) ^ (ℓ₀ - SStar.card) else 0 := by simp [hSU]
        conv_lhs => rw [hif]
        exact Finset.single_le_sum
          (f := fun U ↦ if SStar ∪ U ⊆ A' then π.real {A'} * ((p : ℝ)⁻¹) ^ (ℓ₀ - SStar.card)
            else 0)
          (fun _ _ ↦ by split_ifs <;> positivity)
          (Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff Finset.inter_subset_left
            Finset.Subset.rfl, Finset.card_sdiff_of_subset hS_sub⟩)
      exact hterm.trans (Finset.single_le_sum hnn hℓ₀)
    · exact Finset.sum_nonneg hnn
  have hswap : (∑ A' : Finset X, if SStar ⊆ A' ∧ (q + δ) * (k : ℝ) ≤ ((A ∩ A').card : ℝ) then
        π.real {A'} * ((p : ℝ)⁻¹) ^ ((A ∩ A').card - SStar.card) else 0) ≤
      ∑ ℓ ∈ Iℓ, ∑ U ∈ (A \ SStar).powersetCard (ℓ - SStar.card),
        π.real {A' | SStar ∪ U ⊆ A'} * ((p : ℝ)⁻¹) ^ (ℓ - SStar.card) := by
    refine (Finset.sum_le_sum fun A' _ ↦ hpt A').trans_eq ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [measureReal_eq_sum_ite, Finset.sum_mul]
    exact Finset.sum_congr rfl fun A' _ ↦ by split_ifs <;> ring
  have hspread_sum : ∀ ℓ ∈ Iℓ,
      (∑ U ∈ (A \ SStar).powersetCard (ℓ - SStar.card),
          π.real {A' | SStar ∪ U ⊆ A'} * ((p : ℝ)⁻¹) ^ (ℓ - SStar.card)) ≤
        2 * u ^ (ℓ - SStar.card) := fun ℓ hℓ ↦ by
    have hℓ_ge := Nat.ceil_le.mp (Finset.mem_Icc.mp hℓ).1; have hkpos : (0 : ℝ) < k := by positivity
    have hS_lt : SStar.card < ℓ := by exact_mod_cast (by nlinarith [hδ.1] : (SStar.card : ℝ) < ℓ)
    have hm_ge : δ * (k : ℝ) ≤ ((ℓ - SStar.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hS_lt.le]; linarith
    have hm_pos : 0 < ℓ - SStar.card := by omega
    have hsumU : (∑ U ∈ (A \ SStar).powersetCard (ℓ - SStar.card),
          π.real {A' | SStar ∪ U ⊆ A'} * ((p : ℝ)⁻¹) ^ (ℓ - SStar.card)) ≤
        2 * (((A \ SStar).card.choose (ℓ - SStar.card) : ℝ) *
          (ψ / (p : ℝ)) ^ (ℓ - SStar.card)) := by
      refine (Finset.sum_le_sum (g := fun _ ↦ 2 * (ψ / (p : ℝ)) ^ (ℓ - SStar.card))
        fun U hU ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring)
      obtain ⟨hU_sub, hU_card⟩ := Finset.mem_powersetCard.mp hU
      have hdisj : Disjoint SStar U := Finset.disjoint_left.mpr fun x hx hxu ↦
        (Finset.mem_sdiff.mp (hU_sub hxu)).2 hx
      have hTU_card : ((SStar ∪ U).card : ℝ) = (ℓ : ℝ) := by
        rw [Finset.card_union_of_disjoint hdisj, hU_card]; exact_mod_cast Nat.add_sub_of_le hS_lt.le
      have hsp := hspread (SStar ∪ U) Finset.subset_union_left
        (by rw [hTU_card]; linarith [mul_nonneg hδ.1.le (Nat.cast_nonneg k)])
      have hsdiff : (SStar ∪ U) \ SStar = U := Finset.ext fun x ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hns⟩ ↦ h.resolve_left hns,
          fun hx ↦ ⟨Or.inr hx, fun hxs ↦ Finset.disjoint_left.mp hdisj hxs hx⟩⟩
      rw [hsdiff, hU_card] at hsp
      exact (mul_le_mul_of_nonneg_right hsp (pow_nonneg (inv_nonneg.mpr hp_pos.le) _)).trans_eq
        (by rw [mul_assoc, ← mul_pow, ← div_eq_mul_inv])
    have hch_base : ((A \ SStar).card : ℝ) * Real.exp 1 / ((ℓ - SStar.card : ℕ) : ℝ) ≤
        Real.exp 1 / δ := by
      have hAS : ((A \ SStar).card : ℝ) ≤ (k : ℝ) := by
        rw [Finset.card_sdiff_of_subset hA_mem.2, hA_card]; exact_mod_cast Nat.sub_le k SStar.card
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hm_pos) hδ.1]; have hexp0 := (Real.exp_pos 1).le
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAS hexp0) hδ.1.le).trans_eq
        (by ring)).trans (mul_le_mul_of_nonneg_left hm_ge hexp0)
    have hch := (nat_choose_le_mul_exp_div_pow hm_pos).trans
      (pow_le_pow_left₀ (by positivity) hch_base _)
    exact hsumU.trans <| mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hch
      (by positivity)).trans_eq (by rw [← mul_pow]; congr 1; dsimp only [u]; ring)) (by norm_num)
  have hgeom : (∑ ℓ ∈ Iℓ, (2 : ℝ) * u ^ (ℓ - SStar.card)) ≤ 2 * (2 * u) := by
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hlt_mem : ∀ ℓ ∈ Iℓ, SStar.card < ℓ := fun ℓ hℓ ↦ by
      have := Nat.ceil_le.mp (Finset.mem_Icc.mp hℓ).1; have : (0 : ℝ) < k := by positivity
      exact_mod_cast (show (SStar.card : ℝ) < (ℓ : ℝ) by nlinarith [hδ.1])
    have hinj : Set.InjOn (fun ℓ : ℕ ↦ ℓ - SStar.card) (Iℓ : Set ℕ) := fun a ha b hb hab ↦ by
      dsimp only at hab; have := hlt_mem a ha; have := hlt_mem b hb; omega
    rw [← Finset.sum_image (f := fun m ↦ u ^ m) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
      (fun _ _ _ ↦ pow_nonneg hu0 _)).trans (geom_half_sum_le hu0 hu1 k)
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hm
    have := (Finset.mem_Icc.mp hℓ).2; have := hlt_mem ℓ hℓ
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact hswap.trans ((Finset.sum_le_sum hspread_sum).trans (hgeom.trans_eq (by ring)))

private lemma minimaxRate_ge_of_ratio_ge {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 0 < k) {𝒜 : Set (Finset X)} (hAne : 𝒜.Nonempty) (hunif : ∀ A ∈ 𝒜, A.card = k)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 - q))
    {p : unitInterval} (hratio : 2 * Real.exp 1 / δ ≤ (p : ℝ) / psiThresh k 𝒜 q) :
    1 - q - δ - 2 * Real.sqrt (4 * Real.exp 1 * psiThresh k 𝒜 q / (δ * (p : ℝ))) ≤
      minimaxRate k 𝒜 p := by
  classical
  let ψ := psiThresh k 𝒜 q; have hψ_pos := psiThresh_pos_of_uniform hk hAne hunif hq
  have hp_pos : 0 < (p : ℝ) := (div_pos_iff_of_pos_right hψ_pos).mp
    ((div_pos (mul_pos zero_lt_two (Real.exp_pos 1)) hδ.1).trans_le hratio)
  obtain ⟨SStar, π, hprob, hsupp_S, hSStar_le, hspread⟩ :=
    exists_spread_prior_of_psiThresh hk hAne hunif hq
  have hπ : ∀ᵐ A ∂π, A ∈ 𝒜 := by filter_upwards [hsupp_S] with A hA using hA.1
  let μ := plantedSubsetJoint X π p; let _ := measFinset X
  let Zov : Finset X → Finset X → ℝ := fun A Y ↦
    ∑ A' : Finset X with A' ⊆ Y ∧ (q + δ) * (k : ℝ) ≤ ((A ∩ A').card : ℝ), π.real {A'}
  have hZov_nn : ∀ A Y, 0 ≤ Zov A Y := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hZov_le : ∀ A Y, Zov A Y ≤ subsetPosteriorNorm π Y := fun A Y ↦
    subsetPosteriorNorm_def π Y ▸ Finset.sum_le_sum_of_subset_of_nonneg (fun A' hA' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA').2.1⟩)
      fun _ _ _ ↦ measureReal_nonneg
  have hae_card : ∀ᵐ ω ∂μ, ω.1.card = k :=
    plantedSubsetJoint_ae_of_prior fun A hpi _ ↦ hunif A (ae_mem_of_prior_support hπ hpi)
  have hnish_ub : (1 / (k : ℝ)) * ∫ ω, (subsetPosteriorNorm π ω.2)⁻¹ *
        ∑ A' : Finset X with A' ⊆ ω.2, π.real {A'} * ((ω.1 ∩ A').card : ℝ) ∂μ ≤
      (q + δ) + ∫ ω, Zov ω.1 ω.2 / subsetPosteriorNorm π ω.2 ∂μ := by
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hae : (fun ω : Finset X × Finset X ↦ (subsetPosteriorNorm π ω.2)⁻¹ *
          ∑ A' : Finset X with A' ⊆ ω.2, π.real {A'} * ((ω.1 ∩ A').card : ℝ)) ≤ᵐ[μ]
        fun ω ↦ (q + δ) * (k : ℝ) + (k : ℝ) * (Zov ω.1 ω.2 / subsetPosteriorNorm π ω.2) := by
      filter_upwards [hae_card, ae_pos_subsetPosteriorNorm π p] with ω hcard hZ
      have hsum : (∑ A' : Finset X with A' ⊆ ω.2, π.real {A'} * ((ω.1 ∩ A').card : ℝ)) ≤
          subsetPosteriorNorm π ω.2 * ((q + δ) * (k : ℝ)) + (k : ℝ) * Zov ω.1 ω.2 := by
        rw [subsetPosteriorNorm_def, Finset.sum_mul]; dsimp only [Zov]
        rw [Finset.mul_sum]; simp only [Finset.sum_filter]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun A' _ ↦ ?_
        by_cases hA' : A' ⊆ ω.2
        · simp only [hA', ↓reduceIte, true_and]
          by_cases hov : (q + δ) * (k : ℝ) ≤ ((ω.1 ∩ A').card : ℝ)
          · have hle_k : ((ω.1 ∩ A').card : ℝ) ≤ k := by
              exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq hcard
            have h0 : 0 ≤ π.real {A'} * ((q + δ) * (k : ℝ)) :=
              mul_nonneg measureReal_nonneg (mul_nonneg (by linarith [hq.1, hδ.1]) hkpos.le)
            simp only [hov, ↓reduceIte]
            linarith [mul_le_mul_of_nonneg_left hle_k (measureReal_nonneg (μ := π) (s := {A'}))]
          · push Not at hov; simp only [hov.not_ge, ↓reduceIte, add_zero]
            exact mul_le_mul_of_nonneg_left hov.le measureReal_nonneg
        · simp [hA']
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hZ.le)).trans_eq
        (by field_simp [hZ.ne'])
    have hint := integral_mono_ae Integrable.of_finite Integrable.of_finite hae
    rw [integral_add (integrable_const _) (Integrable.of_finite.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hint
    exact (by field_simp [hkpos.ne'] : (1 / (k : ℝ)) * ((q + δ) * (k : ℝ) + (k : ℝ) *
        ∫ ω, Zov ω.1 ω.2 / subsetPosteriorNorm π ω.2 ∂μ) = (q + δ) +
        ∫ ω, Zov ω.1 ω.2 / subsetPosteriorNorm π ω.2 ∂μ) ▸
      mul_le_mul_of_nonneg_left hint (by positivity)
  have hI_sqrt := posterior_overlap_split_le hunif π hsupp_S hp_pos Zov hZov_nn hZov_le
  let M : ℝ := ((p : ℝ) ^ (k - SStar.card))⁻¹ * ∫ ω, Zov ω.1 ω.2 ∂μ
  have hM_sum : M = ∑ A : Finset X, π.real {A} *
      ∑ A' : Finset X, if SStar ⊆ A' ∧ (q + δ) * (k : ℝ) ≤ ((A ∩ A').card : ℝ) then
        π.real {A'} * ((p : ℝ)⁻¹) ^ ((A ∩ A').card - SStar.card) else 0 := by
    dsimp only [M]; rw [integral_plantedSubsetJoint_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hpi : π.real {A} = 0; · simp [hpi]
    have hA_mem := ae_mem_of_prior_support hsupp_S hpi; have hA_card := hunif A hA_mem.1
    rw [mul_left_comm]; congr 1
    have hB_eq : (∫ B, Zov A (A ∪ B) ∂(bernoulliFinsetMeasure X p)) =
        ∑ A' : Finset X, if SStar ⊆ A' ∧ (q + δ) * (k : ℝ) ≤ ((A ∩ A').card : ℝ) then
          π.real {A'} * (p : ℝ) ^ (A' \ A).card else 0 := by
      rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul, Zov, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A' _ ↦ ?_
      by_cases hpi' : π.real {A'} = 0; · simp [hpi']
      by_cases hcond : (q + δ) * (k : ℝ) ≤ ((A ∩ A').card : ℝ)
      · simp only [hcond, and_true, ↓reduceIte, (ae_mem_of_prior_support hsupp_S hpi').2]
        rw [show (∑ B : Finset X, (bernoulliFinsetMeasure X p).real {B} *
              if A' ⊆ A ∪ B then π.real {A'} else 0) =
            ∫ B, (if A' \ A ⊆ B then π.real {A'} else 0) ∂(bernoulliFinsetMeasure X p) by
          rw [integral_fintype Integrable.of_finite]
          exact Finset.sum_congr rfl fun B _ ↦ by
            rw [smul_eq_mul, if_congr sdiff_le_iff.symm rfl rfl],
          integral_bernoulli_ite_subset]
      · simp [hcond]
    rw [hB_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun A' _ ↦ ?_
    by_cases hpi' : π.real {A'} = 0; · simp [hpi']
    have hA'_mem := ae_mem_of_prior_support hsupp_S hpi'; have hA'_card := hunif A' hA'_mem.1
    split_ifs
    · have := Finset.card_le_card (Finset.subset_inter hA_mem.2 hA'_mem.2)
      have := (Finset.card_le_card (Finset.inter_subset_left : A ∩ A' ⊆ A)).trans_eq hA_card
      have hsum := Finset.card_sdiff_add_card_inter A' A; rw [Finset.inter_comm, hA'_card] at hsum
      have hexp : k - SStar.card = ((A ∩ A').card - SStar.card) + (A' \ A).card := by omega
      rw [hexp, pow_add, inv_pow]; field_simp [hp_pos.ne']
    · simp
  have hM_bound : M ≤ 4 * Real.exp 1 * ψ / (δ * (p : ℝ)) := by
    refine (hM_sum ▸ Finset.sum_le_sum fun A _ ↦
      if hpi : π.real {A} = 0 then by simp [hpi] else
        mul_le_mul_of_nonneg_left (overlap_doubleSum_le hk hunif hδ hSStar_le π
          hsupp_S hspread hp_pos hψ_pos hratio hpi) measureReal_nonneg).trans_eq ?_
    let _ := measFinset X
    rw [← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]; ring
  have hsqrt_le := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt hM_bound) (by norm_num : (0 : ℝ) ≤ 2)
  have hMMSE : 1 - q - δ - 2 * Real.sqrt (4 * Real.exp 1 * ψ / (δ * (p : ℝ))) ≤
      plantedSubsetMMSE X k π p := by
    rw [nishimori_plantedSubset hk π (ae_card_of_uniform_prior hunif hπ) p]; linarith
  rw [minimaxRate_def]
  exact hMMSE.trans (le_csSup ⟨1, fun _ ⟨π', _, hπ', h⟩ ↦ h ▸ plantedSubsetMMSE_le_one
    X (ae_card_of_uniform_prior hunif hπ') p⟩ ⟨π, hprob, hπ, rfl⟩)

/-- **`thm:gen`(a)** (`non-sparse_iz.tex:416-419`, `appendix_iz.tex:617-663`): if `p_N / ψ_q → ∞`
for a sequence of nonempty `k_N`-uniform families (`k_N > 0` eventually, `q ∈ [0, 1)`), then
`1 - q ≤ liminf_N MinMax(𝒜_N, p_N)`. -/
theorem thm_gen_lower {X : ℕ → Type*} [∀ N, Fintype (X N)] [∀ N, DecidableEq (X N)]
    (k : ℕ → ℕ) (hk : ∀ᶠ N in Filter.atTop, 0 < k N)
    (𝒜 : ∀ N, Set (Finset (X N))) (hAne : ∀ N, (𝒜 N).Nonempty)
    (hunif : ∀ N, ∀ A ∈ 𝒜 N, A.card = k N) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q)
      Filter.atTop Filter.atTop) :
    1 - q ≤ Filter.liminf (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop := by
  have hcob := Filter.isCoboundedUnder_ge_of_le Filter.atTop fun N ↦
    minimaxRate_le_one (k N) (hunif N) (p N)
  refine le_of_forall_pos_le_add fun ε hε ↦ sub_le_iff_le_add.mp ?_
  let δ : ℝ := min (ε / 2) ((1 - q) / 2); have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hδ : δ ∈ Set.Ioo (0 : ℝ) (1 - q) :=
    ⟨lt_min (half_pos hε) (half_pos h1q), (min_le_right _ _).trans_lt (half_lt_self h1q)⟩
  refine Filter.le_liminf_of_le hcob ?_
  filter_upwards [hk, hp.eventually_ge_atTop
    (max (2 * Real.exp 1 / δ) (16 * Real.exp 1 / (δ * (ε / 2) ^ 2)))] with N hkN hratioN
  have h1 := minimaxRate_ge_of_ratio_ge hkN (hAne N) (hunif N) hq hδ
    ((le_max_left _ _).trans hratioN)
  have h2 := (le_max_right (2 * Real.exp 1 / δ) _).trans hratioN
  have hψ_pos := psiThresh_pos_of_uniform hkN (hAne N) (hunif N) hq
  have hp_pos : 0 < (p N : ℝ) := (div_pos_iff_of_pos_right hψ_pos).mp
    ((by positivity : 0 < 2 * Real.exp 1 / δ).trans_le ((le_max_left _ _).trans hratioN))
  have h_inside : 4 * Real.exp 1 * psiThresh (k N) (𝒜 N) q / (δ * (p N : ℝ)) ≤ (ε / 2) ^ 2 / 4 := by
    have h2' := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (mul_pos hδ.1 (sq_pos_of_pos (half_pos hε)))).mp h2) hψ_pos.le
    have hEq : (p N : ℝ) / psiThresh (k N) (𝒜 N) q * (δ * (ε / 2) ^ 2) *
        psiThresh (k N) (𝒜 N) q = δ * (ε / 2) ^ 2 * (p N : ℝ) := by field_simp [hψ_pos.ne']
    rw [div_le_div_iff₀ (mul_pos hδ.1 hp_pos) (by norm_num)]; linarith
  have hsqrt : 2 * Real.sqrt (4 * Real.exp 1 * psiThresh (k N) (𝒜 N) q / (δ * (p N : ℝ))) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_inside) (by norm_num)).trans_eq <| by
      rw [show (ε / 2) ^ 2 / 4 = (ε / 4) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _; linarith

/-- **`thm:gen`(a)** specialized to `Fin N`. -/
theorem thm_gen_lower_fin (k : ℕ → ℕ) (hk : ∀ᶠ N in Filter.atTop, 0 < k N)
    (𝒜 : ∀ N, Set (Finset (Fin N))) (hAne : ∀ N, (𝒜 N).Nonempty)
    (hunif : ∀ N, ∀ A ∈ 𝒜 N, A.card = k N) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (p : ℕ → unitInterval)
    (hp : Filter.Tendsto (fun N ↦ (p N : ℝ) / psiThresh (k N) (𝒜 N) q)
      Filter.atTop Filter.atTop) :
    1 - q ≤ Filter.liminf (fun N ↦ minimaxRate (k N) (𝒜 N) (p N)) Filter.atTop :=
  thm_gen_lower k hk 𝒜 hAne hunif hq p hp

end ThmGenLower

end Papers.arxiv_2503_15723
