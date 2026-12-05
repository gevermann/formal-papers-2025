module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaokai Chang, Junfeng Yang, Jianchao Bai,
   Jianxiong Cao, "A primal-dual splitting algorithm with convex combination and larger step
   sizes for composite monotone inclusion problems", arXiv:2510.00437,
   https://arxiv.org/abs/2510.00437. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00437.AlgorithmProperties

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Remark 3.2(ii)–(iii): Baillon Mean Ergodic Theorem, Demiclosedness, and KM Convergence

Formalizes Remark 3.2(ii)–(iii) (`rem-tight`) of Chang–Yang–Bai–Cao (`arXiv:2510.00437`):
- **Remark 3.2(ii)**: Baillon's nonlinear mean ergodic theorem in a weighted metric $M$-norm
  (`Q = 0`, `P = Φ_K ≻ 0`), showing weak convergence of the Cesàro mean of `T_P^k(z₀)` to a
  fixed point,
- **Remark 3.2(iii)**: weak demiclosedness at zero (Browder's principle), $M$-cocoercivity of
  $I - T_P$ and $M$-averagedness of $T_P$ when $Q \succeq \kappa M$, and Krasnosel'skii–Mann weak
  convergence for $T_P$ using canonical `krasnoselskiiMann` under
  $\sum_k \lambda_k (1 + \kappa - \lambda_k) = \infty$.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

/-! ### Remark 3.2(ii): Baillon's Nonlinear Mean Ergodic Theorem (`Q = 0`, `P = Φ_K`) -/

section BaillonErgodic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  let e : E ≃L[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  let x : E := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ E (e.symm f)) x = (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

omit [CompleteSpace E] in
/-- Fixed-point set of an $M$-nonexpansive operator is closed. -/
theorem isClosed_fixedPoints_of_isMetricNonexpansive {M : E →L[ℝ] E} {lM uM : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lM uM) {T : E → E}
    (hT : MonotoneOperator.IsMetricNonexpansive M T) :
    IsClosed (Function.fixedPoints T) := by
  have hLip : MonotoneOperator.IsMetricLipschitz M 1 T :=
    MonotoneOperator.isMetricLipschitz_one_iff_isMetricNonexpansive.mpr hT
  exact isClosed_eq (hLip.continuous hM) continuous_id

omit [CompleteSpace E] in
/-- Fixed-point set of an $M$-nonexpansive operator on a Hilbert space is convex. -/
theorem convex_fixedPoints_of_isMetricNonexpansive {M : E →L[ℝ] E} {lM uM : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lM uM) {T : E → E}
    (hT : MonotoneOperator.IsMetricNonexpansive M T) :
    Convex ℝ (Function.fixedPoints T) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  set q := (1 - b) • p₁ + b • p₂
  have h1 : MonotoneOperator.metricNorm M (T q - p₁) ≤
      b * MonotoneOperator.metricNorm M (p₂ - p₁) := by
    have hne := hT q p₁
    rw [Function.mem_fixedPoints_iff.mp hp₁] at hne
    have hq : q - p₁ = b • (p₂ - p₁) := by dsimp only [q]; module
    rwa [hq, MonotoneOperator.metricNorm_smul, abs_of_nonneg hb] at hne
  have h2 : MonotoneOperator.metricNorm M (T q - p₂) ≤
      (1 - b) * MonotoneOperator.metricNorm M (p₂ - p₁) := by
    have hne := hT q p₂
    rw [Function.mem_fixedPoints_iff.mp hp₂] at hne
    have hq : q - p₂ = -((1 - b) • (p₂ - p₁)) := by dsimp only [q]; module
    rwa [hq, MonotoneOperator.metricNorm_neg, MonotoneOperator.metricNorm_smul,
      abs_of_nonneg ha] at hne
  have hcomb : T q - q = (1 - b) • (T q - p₁) + b • (T q - p₂) := by dsimp only [q]; module
  have hdiff : (T q - p₁) - (T q - p₂) = p₂ - p₁ := by abel
  have hsq : MonotoneOperator.metricNorm M (T q - q) ^ 2 =
      (1 - b) * MonotoneOperator.metricNorm M (T q - p₁) ^ 2 +
        b * MonotoneOperator.metricNorm M (T q - p₂) ^ 2 -
        b * (1 - b) * MonotoneOperator.metricNorm M (p₂ - p₁) ^ 2 := by
    rw [hcomb, MonotoneOperator.metricNorm_one_sub_smul_add_smul_sq hM.isPositive, hdiff]
  have hle0 : MonotoneOperator.metricNorm M (T q - q) ^ 2 ≤ 0 := by
    have h1sq : MonotoneOperator.metricNorm M (T q - p₁) ^ 2 ≤
        (b * MonotoneOperator.metricNorm M (p₂ - p₁)) ^ 2 :=
      pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg M _) h1 2
    have h2sq : MonotoneOperator.metricNorm M (T q - p₂) ^ 2 ≤
        ((1 - b) * MonotoneOperator.metricNorm M (p₂ - p₁)) ^ 2 :=
      pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg M _) h2 2
    have hmul1 := mul_le_mul_of_nonneg_left h1sq ha
    have hmul2 := mul_le_mul_of_nonneg_left h2sq hb
    nlinarith
  have hzero : T q - q = 0 := (MonotoneOperator.metricNorm_eq_zero_iff hM).mp <|
    le_antisymm (by nlinarith [MonotoneOperator.metricNorm_nonneg M (T q - q)])
      (MonotoneOperator.metricNorm_nonneg M _)
  exact sub_eq_zero.mp hzero

/-- **Baillon's nonlinear mean ergodic theorem (1975)** in a weighted $M$-norm: for any
$M$-nonexpansive operator $T : E \to E$ on a real Hilbert space with $\mathrm{Fix}\,T \neq
\varnothing$ and any $z_0 \in E$, the Cesàro means $\frac{1}{N} \sum_{k=0}^{N-1} T^k(z_0)$
converge weakly to a fixed point $z^\star \in \mathrm{Fix}\,T$. -/
theorem tendsto_toWeakSpace_cesaro_of_isMetricNonexpansive
    {M : E →L[ℝ] E} {lM uM : ℝ} (hM : MonotoneOperator.IsMetricOperator M lM uM)
    {T : E → E} (hT : MonotoneOperator.IsMetricNonexpansive M T)
    (hFix : (Function.fixedPoints T).Nonempty) (z₀ : E) :
    ∃ zStar ∈ Function.fixedPoints T,
      Tendsto (fun N : ℕ ↦ toWeakSpace ℝ E (((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, T^[k] z₀))
        atTop (𝓝 (toWeakSpace ℝ E zStar)) := by
  set Λ : Set E := Function.fixedPoints T
  have hΛ_ne : Λ.Nonempty := hFix
  have hΛ_closed : IsClosed Λ := isClosed_fixedPoints_of_isMetricNonexpansive hM hT
  have hΛ_conv : Convex ℝ Λ := convex_fixedPoints_of_isMetricNonexpansive hM hT
  set x : ℕ → E := fun k ↦ T^[k] z₀
  set p : ℕ → E := fun k ↦ MonotoneOperator.metricProj M Λ (x k)
  set d : ℕ → ℝ := fun k ↦ MonotoneOperator.metricNorm M (x k - p k)
  have hx_succ : ∀ k, x (k + 1) = T (x k) := fun k ↦ Function.iterate_succ_apply' T k z₀
  have hp_mem : ∀ k, p k ∈ Λ := fun k ↦
    MonotoneOperator.metricProj_mem hM hΛ_ne hΛ_closed hΛ_conv _
  have hiter_ne : ∀ (a q : E), q ∈ Λ → ∀ m k : ℕ, k ≤ m →
      MonotoneOperator.metricNorm M (T^[m] a - q) ≤
        MonotoneOperator.metricNorm M (T^[k] a - q) := by
    intro a q hq m k hkm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      have h1 := hT (T^[k + r] a) q
      rw [Function.mem_fixedPoints_iff.mp hq] at h1
      exact h1.trans (ih (Nat.le_add_right k r))
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [d]
    rw [MonotoneOperator.metricNorm_sub_metricProj_eq_metricInfDist hM hΛ_ne hΛ_closed hΛ_conv]
    calc MonotoneOperator.metricInfDist M (x (k + 1)) Λ
        ≤ MonotoneOperator.metricNorm M (x (k + 1) - p k) :=
          MonotoneOperator.metricInfDist_le_metricNorm M (hp_mem k)
      _ ≤ MonotoneOperator.metricNorm M (x k - p k) := by
          rw [hx_succ k]
          have h1 := hT (x k) (p k)
          rwa [Function.mem_fixedPoints_iff.mp (hp_mem k)] at h1
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ MonotoneOperator.metricNorm_nonneg M _
  have hd_lim : Tendsto d atTop (𝓝 (⨅ k, d k)) :=
    tendsto_atTop_ciInf hd_anti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ hd_nn k⟩
  have hd2_lim : Tendsto (fun k ↦ d k ^ 2) atTop (𝓝 ((⨅ k, d k) ^ 2)) := hd_lim.pow 2
  have hp_cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < lM * ε ^ 2 / 4 := by positivity [hM.pos_lower]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd2_lim (lM * ε ^ 2 / 4) hε2
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hpair : ∀ a b : ℕ, N ≤ a → a ≤ b →
        MonotoneOperator.metricNorm M (p b - p a) ^ 2 ≤ 2 * (d a ^ 2 - d b ^ 2) := by
      intro a b _ hab
      set mid : E := (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b
      have hmid : mid ∈ Λ :=
        hΛ_conv (hp_mem a) (hp_mem b) (by norm_num) (by norm_num) (by norm_num)
      have hdm : d b ^ 2 ≤ MonotoneOperator.metricNorm M (x b - mid) ^ 2 := by
        have h1 : d b ≤ MonotoneOperator.metricNorm M (x b - mid) := by
          dsimp only [d, p]
          rw [MonotoneOperator.metricNorm_sub_metricProj_eq_metricInfDist
            hM hΛ_ne hΛ_closed hΛ_conv (x b)]
          exact MonotoneOperator.metricInfDist_le_metricNorm M hmid
        exact pow_le_pow_left₀ (hd_nn b) h1 2
      have hsplit : x b - mid = (1 - (1 / 2 : ℝ)) • (x b - p a) + (1 / 2 : ℝ) • (x b - p b) := by
        dsimp only [mid]; module
      have hdiff : (x b - p a) - (x b - p b) = p b - p a := by abel
      have hpar := MonotoneOperator.metricNorm_one_sub_smul_add_smul_sq hM.isPositive
        (1 / 2 : ℝ) (x b - p a) (x b - p b)
      rw [← hsplit, hdiff] at hpar
      have hle_a : MonotoneOperator.metricNorm M (x b - p a) ^ 2 ≤ d a ^ 2 :=
        pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg M _)
          (hiter_ne z₀ (p a) (hp_mem a) b a hab) 2
      linarith
    have hsq_bound : ∀ a b : ℕ, N ≤ a → N ≤ b →
        lM * dist (p a) (p b) ^ 2 < lM * ε ^ 2 := by
      intro a b ha hb
      have hmetric : MonotoneOperator.metricNorm M (p a - p b) ^ 2 ≤
          2 * |d a ^ 2 - d b ^ 2| := by
        rcases le_total a b with hab | hba
        · rw [← MonotoneOperator.metricNorm_neg M (p a - p b), neg_sub]
          exact (hpair a b ha hab).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
        · exact (hpair b a hb hba).trans
            (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
      have hlow : lM * ‖p a - p b‖ ^ 2 ≤ MonotoneOperator.metricNorm M (p a - p b) ^ 2 := by
        rw [MonotoneOperator.metricNorm_sq hM]
        exact hM.lower_le (p a - p b)
      have hdist : |d a ^ 2 - d b ^ 2| < lM * ε ^ 2 / 2 := by
        have ha' := hN a ha
        have hb' := hN b hb
        rw [Real.dist_eq] at ha' hb'
        have htri : |d a ^ 2 - d b ^ 2| ≤ |d a ^ 2 - (⨅ k, d k) ^ 2| +
            |d b ^ 2 - (⨅ k, d k) ^ 2| := by
          calc |d a ^ 2 - d b ^ 2|
              = |(d a ^ 2 - (⨅ k, d k) ^ 2) - (d b ^ 2 - (⨅ k, d k) ^ 2)| := by ring_nf
            _ ≤ |d a ^ 2 - (⨅ k, d k) ^ 2| + |d b ^ 2 - (⨅ k, d k) ^ 2| := abs_sub _ _
        linarith
      rw [dist_eq_norm]
      linarith
    have hlt := hsq_bound m k hm hk
    have hlt' : dist (p m) (p k) ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hlt hM.pos_lower.le
    nlinarith [dist_nonneg (x := p m) (y := p k), hε]
  obtain ⟨pStar, hp_lim⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  have hpStar_mem : pStar ∈ Λ := hΛ_closed.mem_of_tendsto hp_lim (Eventually.of_forall hp_mem)
  obtain ⟨p₀, hp₀⟩ := hFix
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    have hsp : 0 < Real.sqrt lM := Real.sqrt_pos.mpr hM.pos_lower
    refine isBounded_iff_forall_norm_le.mpr
      ⟨MonotoneOperator.metricNorm M (z₀ - p₀) / Real.sqrt lM + ‖p₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : ‖x k - p₀‖ ≤ MonotoneOperator.metricNorm M (z₀ - p₀) / Real.sqrt lM :=
      (le_div_iff₀' hsp).mpr ((MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM _).trans
        (hiter_ne z₀ p₀ hp₀ k 0 (Nat.zero_le k)))
    have h2 : ‖x k‖ ≤ ‖x k - p₀‖ + ‖p₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x k - p₀) p₀
    linarith
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hR_nn : 0 ≤ R := (norm_nonneg (x 0)).trans (hR _ (mem_range_self 0))
  set S : ℕ → E := fun N ↦ ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, x k
  have hS_bdd : Bornology.IsBounded (Set.range S) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨N, rfl⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [S, hR_nn]
    · dsimp only [S]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
      have hsum : ‖∑ k ∈ Finset.range N, x k‖ ≤ (N : ℝ) * R := by
        calc ‖∑ k ∈ Finset.range N, x k‖
            ≤ ∑ k ∈ Finset.range N, ‖x k‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range N, R := Finset.sum_le_sum fun k _ ↦ hR _ (mem_range_self k)
          _ = (N : ℝ) * R := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, x k‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * R) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = R := by
            have hNp : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
            field_simp [hNp]
  have hK : IsCompact (closure (toWeakSpace ℝ E '' Set.range S)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      surjective_inclusionInDoubleDual_hilbert hS_bdd
  have hsubseq_eq : ∀ {ψ : ℕ → ℕ} {w : E}, StrictMono ψ →
      Tendsto (fun j ↦ toWeakSpace ℝ E (S (ψ j))) atTop (𝓝 (toWeakSpace ℝ E w)) →
      w = pStar := by
    intro ψ w hψ hw_lim
    have hw_mem : w ∈ Λ := by
      have hstep : ∀ k : ℕ,
          MonotoneOperator.metricNorm M (w - T w) ^ 2 +
            2 * ⟪x (k + 1) - w, M (w - T w)⟫_ℝ ≤
          MonotoneOperator.metricNorm M (x k - w) ^ 2 -
            MonotoneOperator.metricNorm M (x (k + 1) - w) ^ 2 := by
        intro k
        have h1 : x (k + 1) - T w = (x (k + 1) - w) + (w - T w) := by abel
        have hexp : MonotoneOperator.metricNorm M (x (k + 1) - T w) ^ 2 =
            MonotoneOperator.metricNorm M (x (k + 1) - w) ^ 2 +
              2 * ⟪x (k + 1) - w, M (w - T w)⟫_ℝ +
              MonotoneOperator.metricNorm M (w - T w) ^ 2 := by
          rw [h1, MonotoneOperator.metricNorm_add_sq hM]
        have hne : MonotoneOperator.metricNorm M (x (k + 1) - T w) ^ 2 ≤
            MonotoneOperator.metricNorm M (x k - w) ^ 2 :=
          pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg M _)
            (by rw [hx_succ k]; exact hT (x k) w) 2
        linarith
      have havg : ∀ N : ℕ, 1 ≤ N →
          MonotoneOperator.metricNorm M (w - T w) ^ 2 ≤
            MonotoneOperator.metricNorm M (x 0 - w) ^ 2 / (N : ℝ) +
              2 * ⟪w - S N, M (w - T w)⟫_ℝ +
              2 * ⟪x 0 - x N, M (w - T w)⟫_ℝ / (N : ℝ) := by
        intro N hN
        have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hsum_le : (N : ℝ) * MonotoneOperator.metricNorm M (w - T w) ^ 2 ≤
            MonotoneOperator.metricNorm M (x 0 - w) ^ 2 +
              2 * ⟪(N : ℝ) • w - ∑ k ∈ Finset.range N, x (k + 1), M (w - T w)⟫_ℝ := by
          have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k
          have htele : ∑ k ∈ Finset.range N,
              (MonotoneOperator.metricNorm M (x k - w) ^ 2 -
                MonotoneOperator.metricNorm M (x (k + 1) - w) ^ 2) =
              MonotoneOperator.metricNorm M (x 0 - w) ^ 2 -
                MonotoneOperator.metricNorm M (x N - w) ^ 2 := by
            simpa using Finset.sum_range_sub'
              (fun k ↦ MonotoneOperator.metricNorm M (x k - w) ^ 2) N
          have hconst : ∑ _k ∈ Finset.range N, MonotoneOperator.metricNorm M (w - T w) ^ 2 =
              (N : ℝ) * MonotoneOperator.metricNorm M (w - T w) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have hinner_sum : ∑ k ∈ Finset.range N, 2 * ⟪x (k + 1) - w, M (w - T w)⟫_ℝ =
              -2 * ⟪(N : ℝ) • w - ∑ k ∈ Finset.range N, x (k + 1), M (w - T w)⟫_ℝ := by
            rw [← Finset.mul_sum, ← sum_inner]
            have harg : ∑ k ∈ Finset.range N, (x (k + 1) - w) =
                -((N : ℝ) • w - ∑ k ∈ Finset.range N, x (k + 1)) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
                ← Nat.cast_smul_eq_nsmul ℝ N w]
              abel
            rw [harg, inner_neg_left]
            ring
          rw [Finset.sum_add_distrib, hconst, hinner_sum, htele] at hs
          linarith [sq_nonneg (MonotoneOperator.metricNorm M (x N - w))]
        have hshift_eq : (N : ℝ) • w - ∑ k ∈ Finset.range N, x (k + 1) =
            (N : ℝ) • (w - S N) + (x 0 - x N) := by
          have h1 := Finset.sum_range_sub x N
          rw [Finset.sum_sub_distrib] at h1
          have hSN : (N : ℝ) • S N = ∑ k ∈ Finset.range N, x k := by
            dsimp only [S]
            rw [smul_smul, mul_inv_cancel₀ hNp.ne', one_smul]
          rw [smul_sub, hSN]
          calc (N : ℝ) • w - ∑ k ∈ Finset.range N, x (k + 1)
              = (N : ℝ) • w - (∑ k ∈ Finset.range N, x k + (x N - x 0)) := by
                congr 1; exact eq_add_of_sub_eq' h1
            _ = (N : ℝ) • w - ∑ k ∈ Finset.range N, x k + (x 0 - x N) := by abel
        rw [hshift_eq, inner_add_left, real_inner_smul_left] at hsum_le
        have hdiv := div_le_div_of_nonneg_right hsum_le hNp.le
        rw [mul_div_cancel_left₀ _ hNp.ne'] at hdiv
        have hrhs_eq : (MonotoneOperator.metricNorm M (x 0 - w) ^ 2 +
            2 * ((N : ℝ) * ⟪w - S N, M (w - T w)⟫_ℝ + ⟪x 0 - x N, M (w - T w)⟫_ℝ)) / (N : ℝ) =
            MonotoneOperator.metricNorm M (x 0 - w) ^ 2 / (N : ℝ) +
              2 * ⟪w - S N, M (w - T w)⟫_ℝ +
              2 * ⟪x 0 - x N, M (w - T w)⟫_ℝ / (N : ℝ) := by
          field_simp [hNp.ne']
          ring
        linarith
      have hterm1 : Tendsto (fun j ↦ MonotoneOperator.metricNorm M (x 0 - w) ^ 2 / (ψ j : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)
      have hterm2 : Tendsto (fun j ↦ 2 * ⟪w - S (ψ j), M (w - T w)⟫_ℝ) atTop (𝓝 0) := by
        have hi : Tendsto (fun j ↦ ⟪M (w - T w), S (ψ j)⟫_ℝ) atTop
            (𝓝 ⟪M (w - T w), w⟫_ℝ) := by
          simpa only [innerSL_apply_apply] using
            (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim)
              (innerSL ℝ (M (w - T w)))
        have hdiff : Tendsto (fun j ↦ ⟪M (w - T w), w⟫_ℝ - ⟪M (w - T w), S (ψ j)⟫_ℝ)
            atTop (𝓝 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := ⟪M (w - T w), w⟫_ℝ)).sub hi
        have hdiff2 : Tendsto
            (fun j ↦ 2 * (⟪M (w - T w), w⟫_ℝ - ⟪M (w - T w), S (ψ j)⟫_ℝ))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using hdiff.const_mul 2
        refine hdiff2.congr fun j ↦ ?_
        rw [← inner_sub_right, real_inner_comm]
      have hterm3 : Tendsto (fun j ↦ 2 * ⟪x 0 - x (ψ j), M (w - T w)⟫_ℝ / (ψ j : ℝ))
          atTop (𝓝 0) := by
        have hbd : ∀ j, |2 * ⟪x 0 - x (ψ j), M (w - T w)⟫_ℝ| ≤
            4 * R * ‖M (w - T w)‖ := fun j ↦ by
          have hnorm : ‖x 0 - x (ψ j)‖ ≤ 2 * R := by
            calc ‖x 0 - x (ψ j)‖ ≤ ‖x 0‖ + ‖x (ψ j)‖ := norm_sub_le _ _
              _ ≤ R + R := add_le_add (hR _ (mem_range_self 0)) (hR _ (mem_range_self _))
              _ = 2 * R := by ring
          calc |2 * ⟪x 0 - x (ψ j), M (w - T w)⟫_ℝ|
              = 2 * |⟪x 0 - x (ψ j), M (w - T w)⟫_ℝ| := by
                rw [abs_mul, abs_of_pos two_pos]
            _ ≤ 2 * (‖x 0 - x (ψ j)‖ * ‖M (w - T w)‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
            _ ≤ 2 * (2 * R * ‖M (w - T w)‖) := by gcongr
            _ = 4 * R * ‖M (w - T w)‖ := by ring
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        simp only [Real.norm_eq_abs]
        refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
          ((tendsto_const_nhds (x := 4 * R * ‖M (w - T w)‖)).div_atTop
            (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop))
        rw [abs_div, Nat.abs_cast]
        exact div_le_div_of_nonneg_right (hbd j) (Nat.cast_nonneg _)
      have hrhs : Tendsto (fun j ↦
          MonotoneOperator.metricNorm M (x 0 - w) ^ 2 / (ψ j : ℝ) +
            2 * ⟪w - S (ψ j), M (w - T w)⟫_ℝ +
            2 * ⟪x 0 - x (ψ j), M (w - T w)⟫_ℝ / (ψ j : ℝ)) atTop (𝓝 0) := by
        simpa only [add_zero] using (hterm1.add hterm2).add hterm3
      have hev : ∀ᶠ j in atTop,
          MonotoneOperator.metricNorm M (w - T w) ^ 2 ≤
            MonotoneOperator.metricNorm M (x 0 - w) ^ 2 / (ψ j : ℝ) +
              2 * ⟪w - S (ψ j), M (w - T w)⟫_ℝ +
              2 * ⟪x 0 - x (ψ j), M (w - T w)⟫_ℝ / (ψ j : ℝ) := by
        filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop 1] with j hj
        exact havg (ψ j) hj
      have hsq_le : MonotoneOperator.metricNorm M (w - T w) ^ 2 ≤ 0 := ge_of_tendsto hrhs hev
      have hzero : w - T w = 0 := (MonotoneOperator.metricNorm_eq_zero_iff hM).mp <|
        le_antisymm (by nlinarith [MonotoneOperator.metricNorm_nonneg M (w - T w)])
          (MonotoneOperator.metricNorm_nonneg M _)
      exact (sub_eq_zero.mp hzero).symm
    have he_lim : Tendsto (fun k ↦ (d 0 + MonotoneOperator.metricNorm M (w - pStar)) *
        MonotoneOperator.metricNorm M (p k - pStar)) atTop (𝓝 0) := by
      have hp_norm : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (p k - pStar)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (p k - pStar)) atTop
            (𝓝 (MonotoneOperator.metricNorm M (pStar - pStar))) :=
          (MonotoneOperator.continuous_metricNorm M).continuousAt.tendsto.comp
            (hp_lim.sub tendsto_const_nhds)
        simpa only [sub_self, MonotoneOperator.metricNorm_zero] using h1
      simpa only [mul_zero] using
        hp_norm.const_mul (d 0 + MonotoneOperator.metricNorm M (w - pStar))
    have hces : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        (d 0 + MonotoneOperator.metricNorm M (w - pStar)) *
          MonotoneOperator.metricNorm M (p k - pStar)) atTop (𝓝 0) :=
      he_lim.cesaro
    have hproj_le : ∀ k : ℕ,
        ⟪x k - pStar, M (w - pStar)⟫_ℝ ≤
          (d 0 + MonotoneOperator.metricNorm M (w - pStar)) *
            MonotoneOperator.metricNorm M (p k - pStar) := by
      intro k
      have hvi : ⟪x k - p k, M (w - p k)⟫_ℝ ≤ 0 := by
        rw [← hM.inner_symm]
        exact (MonotoneOperator.metricProj_spec hM hΛ_ne hΛ_closed hΛ_conv (x k)).2 w hw_mem
      have hdecomp : ⟪x k - pStar, M (w - pStar)⟫_ℝ =
          ⟪x k - p k, M (w - p k)⟫_ℝ + ⟪x k - p k, M (p k - pStar)⟫_ℝ +
            ⟪p k - pStar, M (w - pStar)⟫_ℝ := by
        have hx_eq : x k - pStar = (x k - p k) + (p k - pStar) := by abel
        have hw_eq : w - pStar = (w - p k) + (p k - pStar) := by abel
        calc ⟪x k - pStar, M (w - pStar)⟫_ℝ
            = ⟪x k - p k, M (w - pStar)⟫_ℝ + ⟪p k - pStar, M (w - pStar)⟫_ℝ := by
              rw [hx_eq, inner_add_left]
          _ = ⟪x k - p k, M (w - p k)⟫_ℝ + ⟪x k - p k, M (p k - pStar)⟫_ℝ +
                ⟪p k - pStar, M (w - pStar)⟫_ℝ := by
              rw [hw_eq, map_add, inner_add_right]
      have hcs1 : ⟪x k - p k, M (p k - pStar)⟫_ℝ ≤
          d 0 * MonotoneOperator.metricNorm M (p k - pStar) := by
        calc ⟪x k - p k, M (p k - pStar)⟫_ℝ
            ≤ |⟪x k - p k, M (p k - pStar)⟫_ℝ| := le_abs_self _
          _ ≤ d k * MonotoneOperator.metricNorm M (p k - pStar) :=
              MonotoneOperator.abs_inner_metric_le hM (x k - p k) (p k - pStar)
          _ ≤ d 0 * MonotoneOperator.metricNorm M (p k - pStar) :=
              mul_le_mul_of_nonneg_right (hd_anti (Nat.zero_le k))
                (MonotoneOperator.metricNorm_nonneg M _)
      have hcs2 : ⟪p k - pStar, M (w - pStar)⟫_ℝ ≤
          MonotoneOperator.metricNorm M (w - pStar) *
            MonotoneOperator.metricNorm M (p k - pStar) := by
        calc ⟪p k - pStar, M (w - pStar)⟫_ℝ
            ≤ |⟪p k - pStar, M (w - pStar)⟫_ℝ| := le_abs_self _
          _ ≤ MonotoneOperator.metricNorm M (p k - pStar) *
                MonotoneOperator.metricNorm M (w - pStar) :=
              MonotoneOperator.abs_inner_metric_le hM (p k - pStar) (w - pStar)
          _ = MonotoneOperator.metricNorm M (w - pStar) *
                MonotoneOperator.metricNorm M (p k - pStar) := mul_comm _ _
      linarith
    have havg_proj : ∀ N : ℕ, 1 ≤ N →
        ⟪S N - pStar, M (w - pStar)⟫_ℝ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          (d 0 + MonotoneOperator.metricNorm M (w - pStar)) *
            MonotoneOperator.metricNorm M (p k - pStar) := by
      intro N hN
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hlhs : ⟪S N - pStar, M (w - pStar)⟫_ℝ =
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪x k - pStar, M (w - pStar)⟫_ℝ := by
        have harg : S N - pStar = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (x k - pStar) := by
          dsimp only [S]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
            ← Nat.cast_smul_eq_nsmul ℝ N pStar, smul_smul, inv_mul_cancel₀ hNp.ne', one_smul]
        rw [harg, real_inner_smul_left, sum_inner]
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hproj_le k)
        (inv_nonneg.mpr hNp.le)
    have hlhs_lim : Tendsto (fun j ↦ ⟪S (ψ j) - pStar, M (w - pStar)⟫_ℝ) atTop
        (𝓝 (MonotoneOperator.metricNorm M (w - pStar) ^ 2)) := by
      have hi : Tendsto (fun j ↦ ⟪M (w - pStar), S (ψ j)⟫_ℝ) atTop
          (𝓝 ⟪M (w - pStar), w⟫_ℝ) := by
        simpa only [innerSL_apply_apply] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim)
            (innerSL ℝ (M (w - pStar)))
      have hdiff : Tendsto (fun j ↦ ⟪M (w - pStar), S (ψ j)⟫_ℝ - ⟪M (w - pStar), pStar⟫_ℝ)
          atTop (𝓝 (⟪M (w - pStar), w⟫_ℝ - ⟪M (w - pStar), pStar⟫_ℝ)) :=
        hi.sub tendsto_const_nhds
      have hcongr : Tendsto (fun j ↦ ⟪S (ψ j) - pStar, M (w - pStar)⟫_ℝ) atTop
          (𝓝 ⟪w - pStar, M (w - pStar)⟫_ℝ) := by
        have hcongr1 : Tendsto (fun j ↦ ⟪S (ψ j) - pStar, M (w - pStar)⟫_ℝ) atTop
            (𝓝 (⟪M (w - pStar), w⟫_ℝ - ⟪M (w - pStar), pStar⟫_ℝ)) :=
          hdiff.congr fun j ↦ by rw [← inner_sub_right, real_inner_comm]
        rwa [← inner_sub_right, real_inner_comm] at hcongr1
      rwa [← MonotoneOperator.metricNorm_sq hM] at hcongr
    have hev : ∀ᶠ j in atTop,
        ⟪S (ψ j) - pStar, M (w - pStar)⟫_ℝ ≤ (ψ j : ℝ)⁻¹ * ∑ k ∈ Finset.range (ψ j),
          (d 0 + MonotoneOperator.metricNorm M (w - pStar)) *
            MonotoneOperator.metricNorm M (p k - pStar) := by
      filter_upwards [hψ.tendsto_atTop.eventually_ge_atTop 1] with j hj
      exact havg_proj (ψ j) hj
    have hsq_le : MonotoneOperator.metricNorm M (w - pStar) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_lim (hces.comp hψ.tendsto_atTop) hev
    have hzero : w - pStar = 0 := (MonotoneOperator.metricNorm_eq_zero_iff hM).mp <|
      le_antisymm (by nlinarith [MonotoneOperator.metricNorm_nonneg M (w - pStar)])
        (MonotoneOperator.metricNorm_nonneg M _)
    exact sub_eq_zero.mp hzero
  refine ⟨pStar, hpStar_mem, tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨w, τ, hτ, hw_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK
      (u := fun k ↦ S (ν (σ k))) fun k ↦ mem_range_self _
  have heq : w = pStar := hsubseq_eq (hνσ.comp hτ) hw_lim
  exact ⟨fun k ↦ σ (τ k), heq ▸ hw_lim⟩

end BaillonErgodic

section RemarkBaillonPDSA

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Remark 3.2(ii) (`.tex:698`): when $Q = 0$ (specifically $P = \Phi_K \succ 0$), $T_P$ is
$M$-nonexpansive ($M = P^{-1}$), and by Baillon's nonlinear mean ergodic theorem, for any initial
point $\mathbf{z}_0$ (with $\mathrm{Fix}\,T_P \ne \varnothing$), the Cesàro mean
$\frac{1}{N} \sum_{k=0}^{N-1} T_P^k(\mathbf{z}_0)$ converges weakly to a fixed point of $T_P$. -/
theorem theorem_pdsaOp_baillon_ergodic {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator (phiK K (τ * σ)) lP uP)
    (hFix : (Function.fixedPoints (pdsaOp A B K τ σ (phiK K (τ * σ)))).Nonempty)
    (z₀ : WithLp 2 (H × G)) :
    ∃ zStar ∈ Function.fixedPoints (pdsaOp A B K τ σ (phiK K (τ * σ))),
      Tendsto (fun N : ℕ ↦ toWeakSpace ℝ (WithLp 2 (H × G))
        (((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, (pdsaOp A B K τ σ (phiK K (τ * σ)))^[k] z₀))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) zStar)) := by
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hPsd : ∀ w : WithLp 2 (H × G), 0 ≤ quadForm (phiK K (τ * σ) - phiK K (τ * σ)) w := by
    intro w; simp [sub_self]
  exact tendsto_toWeakSpace_cesaro_of_isMetricNonexpansive hM
    (metricNorm_pdsaOp_sub_le hA hB K hτ hσ hP hPsd) hFix z₀

end RemarkBaillonPDSA

/-! ### Remark 3.2(iii): Browder Demiclosedness and Krasnosel'skii–Mann Convergence for $T_P$ -/

section RemarkBrowderKM

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Remark 3.2(iii) (`.tex:700`): whenever $0 \prec P$ and $\Phi_K - P \succeq 0$, $T_P$ is
$M$-nonexpansive and $I - T_P$ is weakly demiclosed at $0$ (Browder's demiclosedness principle).
-/
theorem isWeaklyDemiclosedAtZero_pdsaOp {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP)
    (hPsd : ∀ w : WithLp 2 (H × G), 0 ≤ quadForm (phiK K (τ * σ) - P) w) :
    MonotoneOperator.IsWeaklyDemiclosedAtZero (pdsaOp A B K τ σ P) := by
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  exact MonotoneOperator.IsMetricNonexpansive.isWeaklyDemiclosedAtZero hM
    (metricNorm_pdsaOp_sub_le hA hB K hτ hσ hP hPsd)

/-- Remark 3.2(iii): if $Q \succeq \kappa M$, then $I - T_P$ is $((1 + \kappa)/2)$-cocoercive in
the $M$-norm. -/
theorem isMetricCocoercive_id_sub_pdsaOp {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP) {κ : ℝ}
    (hκ : ∀ w : WithLp 2 (H × G),
      κ * quadForm (MonotoneOperator.metricInv hP) w ≤
        quadForm (qOp K (τ * σ) P (MonotoneOperator.metricInv hP)) w) :
    MonotoneOperator.IsMetricCocoercive (MonotoneOperator.metricInv hP) ((1 + κ) / 2)
      (fun z ↦ z - pdsaOp A B K τ σ P z) := by
  set M := MonotoneOperator.metricInv hP
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  rw [MonotoneOperator.isMetricCocoercive_iff]
  intro z zBar
  set T := pdsaOp A B K τ σ P
  set d := (z - T z) - (zBar - T zBar)
  have hTdiff : T z - T zBar = (z - zBar) - d := by dsimp only [d]; abel
  have hexp : MonotoneOperator.metricNorm M (T z - T zBar) ^ 2 =
      MonotoneOperator.metricNorm M (z - zBar) ^ 2 - 2 * ⟪d, M (z - zBar)⟫_ℝ +
        MonotoneOperator.metricNorm M d ^ 2 := by
    rw [hTdiff, MonotoneOperator.metricNorm_sub_sq hM (z - zBar) d, hM.inner_comm (z - zBar) d]
  have hdesc := pdsaOp_quadForm_le_of_monotone hA hB K hτ hσ hP z zBar
  dsimp only at hdesc
  have hQ : κ * MonotoneOperator.metricNorm M d ^ 2 ≤ quadForm (qOp K (τ * σ) P M) d := by
    rw [← quadForm_eq_metricNorm_sq hM]; exact hκ d
  rw [quadForm_eq_metricNorm_sq hM, quadForm_eq_metricNorm_sq hM] at hdesc
  linarith

/-- Remark 3.2(iii): if $Q \succeq \kappa M$ ($\kappa > 0$), then $T_P$ is
$(1 / (1 + \kappa))$-averaged in the $M$-norm (`MonotoneOperator.IsMetricAveragedIoc`). -/
theorem isMetricAveragedIoc_pdsaOp {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP) {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ : ∀ w : WithLp 2 (H × G),
      κ * quadForm (MonotoneOperator.metricInv hP) w ≤
        quadForm (qOp K (τ * σ) P (MonotoneOperator.metricInv hP)) w) :
    MonotoneOperator.IsMetricAveragedIoc (MonotoneOperator.metricInv hP) (1 / (1 + κ))
      (pdsaOp A B K τ σ P) := by
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  rw [MonotoneOperator.isMetricAveragedIoc_iff_isMetricCocoercive_id_sub hM.isPositive
    (by positivity) (div_le_self zero_le_one (by linarith))]
  have hcoeff : 1 / (2 * (1 / (1 + κ))) = (1 + κ) / 2 := by field_simp [(by linarith : 1 + κ ≠ 0)]
  rw [hcoeff]
  exact isMetricCocoercive_id_sub_pdsaOp hA hB K hτ hσ hP hκ

private lemma metricNorm_km_residual_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : E →L[ℝ] E} {lM uM : ℝ}
    (hM : MonotoneOperator.IsMetricOperator M lM uM) {c : ℝ} {T : E → E}
    (hT : MonotoneOperator.IsMetricCocoercive M c (fun x ↦ x - T x)) {lam : ℕ → ℝ}
    (hlam0 : ∀ k, 0 ≤ lam k) (hlam_top : ∀ k, lam k ≤ 2 * c) (z₀ : E) :
    Antitone (fun k ↦
      MonotoneOperator.metricNorm M
        (krasnoselskiiMann T lam z₀ k - T (krasnoselskiiMann T lam z₀ k)) ^ 2) := by
  set x := krasnoselskiiMann T lam z₀
  refine antitone_nat_of_succ_le fun k ↦ ?_
  set r₀ := x k - T (x k)
  set r₁ := x (k + 1) - T (x (k + 1))
  rcases eq_or_lt_of_le (hlam0 k) with h0 | hk_pos
  · have hx_eq : x (k + 1) = x k := by
      dsimp only [x]
      rw [krasnoselskiiMann_succ, ← h0, sub_zero, one_smul, zero_smul, add_zero]
    rw [show r₁ = r₀ by dsimp only [r₁, r₀]; rw [hx_eq]]
  · have hstep : x (k + 1) - x k = -(lam k • r₀) := by
      dsimp only [x, r₀]; rw [krasnoselskiiMann_succ]; module
    have hcoc : c * MonotoneOperator.metricNorm M (r₁ - r₀) ^ 2 ≤
        ⟪r₁ - r₀, M (x (k + 1) - x k)⟫_ℝ := hT (x (k + 1)) (x k)
    rw [hstep, map_neg, map_smul, inner_neg_right, real_inner_smul_right] at hcoc
    have hcomm : ⟪r₀, M (r₁ - r₀)⟫_ℝ = ⟪r₁ - r₀, M r₀⟫_ℝ := (hM.inner_comm r₀ (r₁ - r₀)).symm
    have hmul_le_neg : lam k * ⟪r₀, M (r₁ - r₀)⟫_ℝ ≤
        -(c * MonotoneOperator.metricNorm M (r₁ - r₀) ^ 2) := by
      rw [hcomm]; linarith
    have hinner : 2 * ⟪r₀, M (r₁ - r₀)⟫_ℝ ≤
        -(2 * c / lam k) * MonotoneOperator.metricNorm M (r₁ - r₀) ^ 2 := by
      have h1 : lam k * (2 * ⟪r₀, M (r₁ - r₀)⟫_ℝ) ≤
          lam k * (-(2 * c / lam k) * MonotoneOperator.metricNorm M (r₁ - r₀) ^ 2) := by
        have hc : lam k * (-(2 * c / lam k)) = -(2 * c) := by
          field_simp [hk_pos.ne']
        nlinarith [mul_assoc (lam k) (-(2 * c / lam k))
          (MonotoneOperator.metricNorm M (r₁ - r₀) ^ 2)]
      exact le_of_mul_le_mul_left h1 hk_pos
    have hexp : MonotoneOperator.metricNorm M r₁ ^ 2 =
        MonotoneOperator.metricNorm M r₀ ^ 2 + 2 * ⟪r₀, M (r₁ - r₀)⟫_ℝ +
          MonotoneOperator.metricNorm M (r₁ - r₀) ^ 2 := by
      have hr : r₁ = r₀ + (r₁ - r₀) := by abel
      conv_lhs => rw [hr, MonotoneOperator.metricNorm_add_sq hM]
    have hcoeff : -(2 * c / lam k) + 1 ≤ 0 := by
      rw [add_comm, ← sub_eq_add_neg, sub_nonpos, le_div_iff₀ hk_pos, one_mul]
      exact hlam_top k
    have hres_le : (-(2 * c / lam k) + 1) * MonotoneOperator.metricNorm M (r₁ - r₀) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
    linarith

/-- Remark 3.2(iii) (`.tex:700`, generalizing [Bauschke–Combettes 2011, Theorem 5.15]): for
$0 \prec P \prec \Phi_K$ with $Q \succeq \kappa M$ ($\kappa > 0$) and $\mathrm{Fix}\,T_P \ne
\varnothing$, any Krasnosel'skii–Mann iteration $\mathbf{z}_{k+1} = (1 - \lambda_k)\mathbf{z}_k +
\lambda_k T_P(\mathbf{z}_k)$ with $0 \le \lambda_k \le 1 + \kappa$ and
$\sum_{k=0}^\infty \lambda_k (1 + \kappa - \lambda_k) = \infty$ converges weakly to a unique
fixed point $\mathbf{z}^\star \in \mathrm{Fix}\,T_P$. -/
theorem theorem_pdsaOp_km_weak_convergence {A : H → Set H} {B : G → Set G}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {P : WithLp 2 (H × G) →L[ℝ] WithLp 2 (H × G)} {lP uP : ℝ}
    (hP : MonotoneOperator.IsMetricOperator P lP uP) {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ : ∀ w : WithLp 2 (H × G),
      κ * quadForm (MonotoneOperator.metricInv hP) w ≤
        quadForm (qOp K (τ * σ) P (MonotoneOperator.metricInv hP)) w)
    (hFix : (Function.fixedPoints (pdsaOp A B K τ σ P)).Nonempty)
    {lam : ℕ → ℝ} (hlam0 : ∀ k, 0 ≤ lam k) (hlam_top : ∀ k, lam k ≤ 1 + κ)
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 + κ - lam k)))
    (z₀ : WithLp 2 (H × G)) :
    ∃! zStar : WithLp 2 (H × G),
      zStar ∈ Function.fixedPoints (pdsaOp A B K τ σ P) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G))
        (krasnoselskiiMann (pdsaOp A B K τ σ P) lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) zStar)) := by
  set M := MonotoneOperator.metricInv hP
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  set T := pdsaOp A B K τ σ P
  set c : ℝ := (1 + κ) / 2
  have hT_coc : MonotoneOperator.IsMetricCocoercive M c (fun z ↦ z - T z) :=
    isMetricCocoercive_id_sub_pdsaOp hA hB K hτ hσ hP hκ
  have hc_half : 1 / 2 ≤ c := by dsimp only [c]; linarith
  have hT_ne : MonotoneOperator.IsMetricNonexpansive M T :=
    hT_coc.isMetricNonexpansive_of_id_sub hM.isPositive hc_half
  set x := krasnoselskiiMann T lam z₀
  have h2c : 2 * c = 1 + κ := by dsimp only [c]; ring
  have hstep : ∀ zStar ∈ Function.fixedPoints T, ∀ k : ℕ,
      MonotoneOperator.metricNorm M (x (k + 1) - zStar) ^ 2 +
        lam k * (1 + κ - lam k) * MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2 ≤
      MonotoneOperator.metricNorm M (x k - zStar) ^ 2 := by
    intro zStar hz k
    simpa only [h2c] using
      MonotoneOperator.metricNorm_krasnoselskiiMann_succ_sub_sq_le hM.isPositive hT_coc z₀ hz
        (hlam0 k)
  have hlim : ∀ zStar ∈ Function.fixedPoints T,
      ∃ l : ℝ, Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x k - zStar)) atTop (𝓝 l) := by
    intro zStar hz
    have hanti : Antitone (fun k ↦ MonotoneOperator.metricNorm M (x k - zStar) ^ 2) :=
      antitone_nat_of_succ_le fun k ↦ by
        have hk := hstep zStar hz k
        have hnn : 0 ≤ lam k * (1 + κ - lam k) *
            MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2 :=
          mul_nonneg (mul_nonneg (hlam0 k) (sub_nonneg.mpr (hlam_top k))) (sq_nonneg _)
        linarith
    have hL := tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ sq_nonneg _⟩
    refine ⟨Real.sqrt (⨅ k, MonotoneOperator.metricNorm M (x k - zStar) ^ 2), ?_⟩
    exact ((Real.continuous_sqrt.tendsto _).comp hL).congr fun k ↦
      Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg M _)
  have hFix' : (Function.fixedPoints T).Nonempty := hFix
  obtain ⟨p₀, hp₀⟩ := hFix
  have hres_sum : Summable (fun k ↦
      lam k * (1 + κ - lam k) * MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2) := by
    refine summable_of_sum_range_le
      (c := MonotoneOperator.metricNorm M (x 0 - p₀) ^ 2) (fun k ↦
      mul_nonneg (mul_nonneg (hlam0 k) (sub_nonneg.mpr (hlam_top k))) (sq_nonneg _)) fun N ↦ ?_
    have htel : ∑ k ∈ Finset.range N,
        lam k * (1 + κ - lam k) * MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2 ≤
        ∑ k ∈ Finset.range N,
          (MonotoneOperator.metricNorm M (x k - p₀) ^ 2 -
            MonotoneOperator.metricNorm M (x (k + 1) - p₀) ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hstep p₀ hp₀ k]
    rw [Finset.sum_range_sub' (fun k ↦ MonotoneOperator.metricNorm M (x k - p₀) ^ 2) N] at htel
    linarith [sq_nonneg (MonotoneOperator.metricNorm M (x N - p₀))]
  set rsq : ℕ → ℝ := fun k ↦ MonotoneOperator.metricNorm M (x k - T (x k)) ^ 2
  have hrsq_anti : Antitone rsq :=
    metricNorm_km_residual_antitone hM hT_coc hlam0 (fun k ↦ h2c ▸ hlam_top k) z₀
  have hrsq_lim : Tendsto rsq atTop (𝓝 (⨅ k, rsq k)) :=
    tendsto_atTop_ciInf hrsq_anti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ sq_nonneg _⟩
  have hinf0 : (⨅ k, rsq k) = 0 := by
    by_contra hne
    have hpos : 0 < ⨅ k, rsq k :=
      lt_of_le_of_ne (le_ciInf fun k ↦ sq_nonneg _) (Ne.symm hne)
    have hle : ∀ k, (⨅ j, rsq j) * (lam k * (1 + κ - lam k)) ≤
        lam k * (1 + κ - lam k) * rsq k := fun k ↦ by
      rw [mul_comm (⨅ j, rsq j)]
      exact mul_le_mul_of_nonneg_left (ciInf_le ⟨0, fun _ ⟨j, hj⟩ ↦ hj ▸ sq_nonneg _⟩ k)
        (mul_nonneg (hlam0 k) (sub_nonneg.mpr (hlam_top k)))
    have hsum_scaled : Summable (fun k ↦ (⨅ j, rsq j) * (lam k * (1 + κ - lam k))) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg hpos.le (mul_nonneg (hlam0 k) (sub_nonneg.mpr (hlam_top k))))
        hle hres_sum
    have hsum := hsum_scaled.mul_left (⨅ j, rsq j)⁻¹
    simp only [inv_mul_cancel_left₀ hpos.ne'] at hsum
    exact hdiv hsum
  rw [hinf0] at hrsq_lim
  have hres_m0 : Tendsto (fun k ↦ MonotoneOperator.metricNorm M (x k - T (x k))) atTop (𝓝 0) := by
    dsimp only [rsq] at hrsq_lim
    simpa only [Real.sqrt_zero, Function.comp_def,
      Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg M _)] using
      (Real.continuous_sqrt.tendsto 0).comp hrsq_lim
  have hres_0 : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsp : 0 < Real.sqrt lM := Real.sqrt_pos.mpr hM.pos_lower
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (le_div_iff₀' hsp).mpr (MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM _))
      (by simpa using hres_m0.div_const (Real.sqrt lM))
  exact MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub hM hFix' hlim
    fun φ hφ z hz_lim ↦
      (hT_ne.isWeaklyDemiclosedAtZero hM) (fun k ↦ x (φ k)) z hz_lim
        (hres_0.comp hφ.tendsto_atTop)

end RemarkBrowderKM

end Papers.arxiv_2510_00437
