module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.HolderPerturbationDefs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Piecewise-LTI Trajectory Perturbation Bounds under Locally Hölder-Smooth Hessians

Discrete Duhamel + Gronwall piecewise-LTI trajectory discrepancy bounds extending
`Papers.arxiv_2506_13033.HolderPerturbationDefs` (`arXiv:2506.13033v3`) under standard Lean
axioms:

- `perturbed_mode_error_le_holder_of_params` and `perturbed_mode_error_le_holder`: piecewise-LTI
  Duhamel + discrete Gronwall trajectory perturbation bound of order
  `‖x 0 - x^\star‖^{1 + \alpha_H} \prod_{k=1}^{t-1} \rho(m_k, m)`.
-/

namespace Papers.arxiv_2506_13033

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

public section

noncomputable section

/-! ### Duhamel and Switching Gronwall Helpers -/

private lemma duhamel_const_seg_gronwall {d : ℕ} {G : Fin d → Matrix (Fin 2) (Fin 2) ℝ}
    {E e : ℕ → Fin d → Fin 2 → ℝ} {R u c : ℕ → ℝ} {B ρs C_sum M_Q0 base α_H : ℝ}
    {a b t : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hρs_pos : 0 < ρs) (hC_sum_nn : 0 ≤ C_sum) (hMQ0_nn : 0 ≤ M_Q0)
    (hbase_nn : 0 ≤ base) (hαH : 0 ≤ α_H)
    (hR_pos : ∀ k ≤ t, 0 < R k) (hu_eq : ∀ k ≤ t, u k = holderModeVecNorm (E k) / R k)
    (hu_nn : ∀ k ≤ t, 0 ≤ u k) (hc_nn : ∀ j : ℕ, 0 ≤ c j)
    (hmat_pow : ∀ (m : ℕ) (v : Fin d → Fin 2 → ℝ),
      holderModeVecNorm (fun i ↦ (G i ^ m) *ᵥ v i) ≤
        Real.sqrt B * ρs ^ m * holderModeVecNorm v)
    (hR_split : ∀ p q : ℕ, a ≤ p → p ≤ q → q ≤ b → R q = R p * ρs ^ (q - p))
    (hE_step : ∀ k ∈ Finset.Ico a b, ∀ i : Fin d, E (k + 1) i = G i *ᵥ E k i + e k i)
    (hpert_div : ∀ j, 1 ≤ j → j < t →
      Real.sqrt B * (holderModeVecNorm (e j) / R (j + 1)) ≤ c j * (M_Q0 * base + u j))
    (hsub_c : ∑ j ∈ Finset.Ico a b, c j ≤ C_sum * base ^ α_H)
    (hC_sum_base : C_sum * base ^ α_H ≤ 1) :
    u b ≤ (Real.exp 1 * Real.sqrt B) * u a + (Real.exp 1 * C_sum * M_Q0) * base ^ (1 + α_H) := by
  have hduh := holder_duhamel_Ico (G := G) (E := E) (e := e) (a := a) (b := b) hE_step
  have hA_def : ∀ n ∈ Finset.Icc a b,
      u n ≤ (Real.sqrt B * u a + (∑ j ∈ Finset.Ico a b, c j) * (M_Q0 * base)) +
        ∑ j ∈ Finset.Ico a n, c j * u j := by
    intro n hn
    obtain ⟨han, hnb⟩ := Finset.mem_Icc.mp hn
    have hEn_fun : E n =
        (fun i ↦ (G i ^ (n - a)) *ᵥ E a i) +
          (fun i ↦ ∑ j ∈ Finset.Ico a n, (G i ^ (n - 1 - j)) *ᵥ e j i) := by
      ext i p; exact congr_fun (hduh n hn i) p
    have hnorm_n : holderModeVecNorm (E n) ≤
        Real.sqrt B * ρs ^ (n - a) * holderModeVecNorm (E a) +
          ∑ j ∈ Finset.Ico a n, Real.sqrt B * ρs ^ (n - 1 - j) * holderModeVecNorm (e j) := by
      rw [hEn_fun]
      refine (holderModeVecNorm_add_le _ _).trans (add_le_add (hmat_pow (n - a) (E a)) ?_)
      exact (holderModeVecNorm_sum_le (Finset.Ico a n) _).trans
        (Finset.sum_le_sum fun j _ ↦ hmat_pow (n - 1 - j) (e j))
    have hRn_pos : 0 < R n := hR_pos n (hnb.trans hbt)
    have hdiv_n := div_le_div_of_nonneg_right hnorm_n hRn_pos.le
    rw [add_div, Finset.sum_div] at hdiv_n
    have hterm1 : Real.sqrt B * ρs ^ (n - a) * holderModeVecNorm (E a) / R n =
        Real.sqrt B * u a := by
      rw [hR_split a n le_rfl han hnb, hu_eq a (by omega)]
      field_simp [(hR_pos a (by omega)).ne', (pow_pos hρs_pos (n - a)).ne']
    have hterm2 : ∑ j ∈ Finset.Ico a n,
        Real.sqrt B * ρs ^ (n - 1 - j) * holderModeVecNorm (e j) / R n =
        ∑ j ∈ Finset.Ico a n, Real.sqrt B * (holderModeVecNorm (e j) / R (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨haj, hjn⟩ := Finset.mem_Ico.mp hj
      rw [hR_split (j + 1) n (by omega) hjn hnb, show n - (j + 1) = n - 1 - j by omega]
      field_simp [(hR_pos (j + 1) (by omega)).ne', (pow_pos hρs_pos (n - 1 - j)).ne']
    have hsum_bd : ∑ j ∈ Finset.Ico a n, Real.sqrt B * (holderModeVecNorm (e j) / R (j + 1)) ≤
        (∑ j ∈ Finset.Ico a b, c j) * (M_Q0 * base) + ∑ j ∈ Finset.Ico a n, c j * u j := by
      have h1 : ∑ j ∈ Finset.Ico a n, Real.sqrt B * (holderModeVecNorm (e j) / R (j + 1)) ≤
          ∑ j ∈ Finset.Ico a n, (c j * (M_Q0 * base) + c j * u j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨haj, hjn⟩ := Finset.mem_Ico.mp hj
        exact (hpert_div j (by omega) (by omega)).trans_eq (by ring)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
      have hsub_sum : ∑ j ∈ Finset.Ico a n, c j ≤ ∑ j ∈ Finset.Ico a b, c j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
            lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hnb⟩) (fun j _ _ ↦ hc_nn j)
      linarith [mul_le_mul_of_nonneg_right hsub_sum (mul_nonneg hMQ0_nn hbase_nn)]
    rw [hu_eq n (hnb.trans hbt)]
    rw [hterm1, hterm2] at hdiv_n
    linarith
  have hgron := holder_discrete_gronwall_Ico hab
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg B) (hu_nn a (by omega)))
      (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hc_nn j) (mul_nonneg hMQ0_nn hbase_nn)))
    (fun j _ ↦ hc_nn j) hA_def
  have hexp_le : Real.exp (∑ j ∈ Finset.Ico a b, c j) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (hsub_c.trans hC_sum_base)
  have hA_le : Real.sqrt B * u a + (∑ j ∈ Finset.Ico a b, c j) * (M_Q0 * base) ≤
      Real.sqrt B * u a + C_sum * M_Q0 * base ^ (1 + α_H) := by
    have h1 := mul_le_mul_of_nonneg_right hsub_c (mul_nonneg hMQ0_nn hbase_nn)
    rw [holder_rpow_one_add_eq hbase_nn hαH]
    linarith [show C_sum * base ^ α_H * (M_Q0 * base) = C_sum * M_Q0 * (base ^ α_H * base) by ring]
  have hA_nn : 0 ≤ Real.sqrt B * u a + C_sum * M_Q0 * base ^ (1 + α_H) :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg B) (hu_nn a (by omega))) (by positivity)
  exact (hgron.trans (mul_le_mul hA_le hexp_le (Real.exp_pos _).le hA_nn)).trans_eq (by ring)

private lemma discrete_switch_gronwall_ind {mEst u : ℕ → ℝ} {S' : ℕ → Finset ℕ}
    (hS' : ∀ n k, k ∈ S' n ↔ k ∈ Finset.Ico 2 n ∧ mEst k < mEst (k - 1))
    {K D base : ℝ} (hK1 : 1 ≤ K) (hD_nn : 0 ≤ D) (hbase_nn : 0 ≤ base) {t : ℕ}
    (hconst_seg : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ t →
      (∀ k ∈ Finset.Ico (a + 1) b, ¬ (mEst k < mEst (k - 1))) → u b ≤ K * u a + D * base) :
    ∀ sw n : ℕ, (S' n).card = sw → 1 ≤ n → n ≤ t →
      u n ≤ K ^ (sw + 1) * (u 1 + ((sw + 1 : ℕ) : ℝ) * D * base) := by
  intro sw; induction sw with
  | zero =>
    intro n hcard hn1 hnt
    have hS_empty : S' n = ∅ := Finset.card_eq_zero.mp hcard
    have hno : ∀ k ∈ Finset.Ico 2 n, ¬ (mEst k < mEst (k - 1)) := fun k hk hlt ↦ by
      have : k ∈ S' n := (hS' n k).mpr ⟨hk, hlt⟩
      rw [hS_empty] at this; exact Finset.notMem_empty k this
    have hseg := hconst_seg 1 n le_rfl hn1 hnt hno
    simp only [zero_add, pow_one, Nat.cast_one, one_mul]
    have hKD : D * base ≤ K * (D * base) := le_mul_of_one_le_left (mul_nonneg hD_nn hbase_nn) hK1
    linarith [hseg, show K * (u 1 + D * base) = K * u 1 + K * (D * base) by ring]
  | succ sw ih =>
    intro n hcard hn1 hnt
    have hne_S : (S' n).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hs_eq⟩ : ∃ s, (S' n).max' hne_S = s := ⟨_, rfl⟩
    have hs_mem : s ∈ S' n := hs_eq ▸ Finset.max'_mem (S' n) hne_S
    obtain ⟨hs2, hsn⟩ : 2 ≤ s ∧ s < n := Finset.mem_Ico.mp ((hS' n s).mp hs_mem).1
    have hle_s : ∀ k ∈ S' n, k ≤ s := fun k hk ↦ hs_eq ▸ Finset.le_max' (S' n) k hk
    have hno_tail : ∀ k ∈ Finset.Ico (s + 1) n, ¬ (mEst k < mEst (k - 1)) := fun k hk hlt ↦ by
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
      have := hle_s k ((hS' n k).mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hk_hi⟩, hlt⟩)
      omega
    have hS_erase : S' s = (S' n).erase s := by
      ext k; simp only [hS', Finset.mem_Ico, Finset.mem_erase]
      refine ⟨fun ⟨⟨hk2, hks⟩, hlt⟩ ↦ ⟨by omega, ⟨hk2, by omega⟩, hlt⟩,
        fun ⟨hk_ne, ⟨hk2, hkn⟩, hlt⟩ ↦ ⟨⟨hk2, lt_of_le_of_ne
          (hle_s k ((hS' n k).mpr ⟨Finset.mem_Ico.mpr ⟨hk2, hkn⟩, hlt⟩)) hk_ne⟩, hlt⟩⟩
    have hcard_s : (S' s).card = sw := by rw [hS_erase, Finset.card_erase_of_mem hs_mem]; omega
    have hih_s := ih s hcard_s (by omega) (by omega)
    have htail := hconst_seg s n (by omega) hsn.le hnt hno_tail
    have hK_pow1 : 1 ≤ K ^ (sw + 2) := one_le_pow₀ hK1
    have hK_nn : 0 ≤ K := zero_le_one.trans hK1
    have hstep := htail.trans (add_le_add (mul_le_mul_of_nonneg_left hih_s hK_nn) le_rfl)
    have hD_nn' : 0 ≤ D * base := mul_nonneg hD_nn hbase_nn
    calc
      u n ≤ K * (K ^ (sw + 1) * (u 1 + ((sw + 1 : ℕ) : ℝ) * D * base)) + D * base := hstep
      _ = K ^ (sw + 2) * (u 1 + ((sw + 1 : ℕ) : ℝ) * D * base) + 1 * (D * base) := by
          rw [pow_succ']; ring
      _ ≤ K ^ (sw + 2) * (u 1 + ((sw + 1 : ℕ) : ℝ) * D * base) + K ^ (sw + 2) * (D * base) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_pow1 hD_nn')
      _ = K ^ (sw + 2) * (u 1 + ((sw + 2 : ℕ) : ℝ) * D * base) := by push_cast; ring

/-! ### Piecewise-LTI Trajectory Perturbation Bound Under Hölder Smoothness -/

/-- Explicit-parameter piecewise-LTI trajectory perturbation bound under local Hessian Hölder
smoothness: while `mEst k > (1 + δm) m` on `k < t`, the `ℓ²` mode-state discrepancy between the
true trajectory and the open-loop quadratic-model trajectory is
`O(‖x 0 - minimizer f‖ ^ (1 + α_H) * ∏_{k=1}^{t-1} ρ(m_k, m))`. -/
theorem perturbed_mode_error_le_holder_of_params {d : ℕ} [NeZero d]
    {L m LBar γ δLam δm L_H δ_H α_H : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hLH : 0 < L_H) (hδH : 0 < δ_H) (hαH : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - minimizer f‖ ≤ δ_H →
      DifferentiableAt ℝ (∇ f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖ ^ α_H)
    (hLLBar : L < LBar) (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hδm : 0 < δm) :
    ∃ C_pert > 0, ∃ ε_pert > 0,
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        ‖x 0 - minimizer f‖ ≤ ε_pert →
        ∀ {t : ℕ}, 1 ≤ t → (∀ k < t, (1 + δm) * m < mEst k) →
          let xStar := minimizer f
          let fQ := quadraticModel (hessianOp f xStar) xStar
          let xQ := nagFreeDrivenX fQ LBar (x 0) mEst
          Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i t - modeState f xStar xQ i t)) ≤
            C_pert * ‖x 0 - xStar‖ ^ (1 + α_H) *
              ∏ k ∈ Finset.Ico 1 t, nagSpectralRadius LBar (mEst k) m := by
  classical
  set xStar := minimizer f
  have hm := hf.strong_pos; have hL := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth
  have hLBar : 0 < LBar := hL.trans hLLBar
  have hm_lt_LBar : m < LBar := hmL.trans_lt hLLBar
  have hgrad_xStar : DifferentiableAt ℝ (∇ f) xStar :=
    (hhol xStar (by rw [sub_self, norm_zero]; exact hδH.le)).1
  set δSep := min δLam (δm * m / L)
  have hδSep : 0 < δSep := lt_min hδLam.1 (by positivity)
  set B := max 1 (16 / ((LBar - L) / LBar * δSep * (L / LBar)))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  set ρMin := accRate (LBar / m)
  have hρMin_pos : 0 < ρMin := (accRate_mem_Ioo ((one_lt_div hm).mpr hm_lt_LBar)).1
  have hκBar_gt1 : 1 < LBar / m := (one_lt_div hm).mpr hm_lt_LBar
  set q := Real.sqrt (gdRate (LBar / m))
  have hgd_nn : 0 ≤ gdRate (LBar / m) := by
    rw [gdRate_apply]; exact div_nonneg (by linarith) (by linarith)
  have hgd_lt1 : gdRate (LBar / m) < 1 := by
    rw [gdRate_apply, div_lt_one (by linarith)]; linarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hgd_nn hgd_lt1
  set qα := q ^ α_H
  have hqα0 : 0 ≤ qα := Real.rpow_nonneg hq0 α_H
  have hqα1 : qα < 1 := Real.rpow_lt_one hq0 hq1 hαH
  have h1mqα : 0 < 1 - qα := sub_pos.mpr hqα1
  set C_init := 6 * Real.sqrt (LBar / m)
  have hC_init_pos : 0 < C_init := by
    have := Real.sqrt_pos.mpr (div_pos hLBar hm); dsimp [C_init]; positivity
  set C_sum := Real.sqrt B * (8 * L_H * C_init ^ α_H / (LBar * ρMin * (1 - qα)))
  have hC_sum_pos : 0 < C_sum := by
    have : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have : 0 < C_init ^ α_H := Real.rpow_pos_of_pos hC_init_pos α_H
    dsimp [C_sum]; positivity
  set M_Q0 := Real.sqrt (quadModeUpperConst LBar L m γ δSep)
  have hMQ0_pos : 0 < M_Q0 :=
    Real.sqrt_pos.mpr (by linarith [quadModeUpperConst_ge_two LBar L m γ δSep])
  set K_step := Real.exp 1 * Real.sqrt B
  have hK1 : 1 ≤ K_step := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
    nlinarith
  set D_step := Real.exp 1 * C_sum * M_Q0
  have hD_pos : 0 < D_step := mul_pos (mul_pos (Real.exp_pos 1) hC_sum_pos) hMQ0_pos
  set N_sw := Nat.floor (Real.logb γ (L / m)) + 1
  set C_pert := K_step ^ (N_sw + 1) * (2 * L_H / LBar + ((N_sw + 1 : ℕ) : ℝ) * D_step)
  have hC_pert_pos : 0 < C_pert := by
    have hK_pos : 0 < K_step := zero_lt_one.trans_le hK1
    have h1 : 0 < 2 * L_H / LBar := by positivity
    have h2 : 0 ≤ ((N_sw + 1 : ℕ) : ℝ) * D_step := by positivity
    exact mul_pos (pow_pos hK_pos _) (by linarith)
  set ε_pert := min (δ_H / C_init) ((1 / C_sum) ^ (1 / α_H))
  have hε_pert_pos : 0 < ε_pert :=
    lt_min (div_pos hδH hC_init_pos)
      (Real.rpow_pos_of_pos (div_pos zero_lt_one hC_sum_pos) (1 / α_H))
  refine ⟨C_pert, hC_pert_pos, ε_pert, hε_pert_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hx0_le t ht_ge1 hm_gt
  set fQ := quadraticModel (hessianOp f xStar) xStar
  set xQ := nagFreeDrivenX fQ LBar (x 0) mEst
  set yQ := nagFreeDrivenY fQ LBar (x 0) mEst
  obtain ⟨hy0, hy_step, hx_step, hant, hm0_le, hm_pos, _, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  obtain ⟨_, _, hsep_all⟩ := (hasEigenvalueSeparation_def δLam L m f xStar mEst).mp hsep
  have hSym : (hessianOp f xStar).toLinearMap.IsSymmetric :=
    isSymmetric_hessianOp hf.differentiable hgrad_xStar
  have hgradQ : ∀ z, ∇ fQ z = hessianOp f xStar (z - xStar) :=
    (hf.quadraticModel_hessian hgrad_xStar).2.2.2.2
  have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
    fun i ↦ hf.hessianEigenvalues_mem_Icc hgrad_xStar i
  have hm_ge : ∀ r < t, m ≤ mEst r := fun r hr ↦ by
    linarith [hm_gt r hr, mul_pos hδm hm]
  have hm_mem : ∀ k : ℕ, mEst k ∈ Ioc 0 LBar := fun k ↦
    ⟨hm_pos k, (hant (Nat.zero_le k)).trans (hm0_le.trans hLLBar.le)⟩
  have hsep_all_modes :
      ∀ k < t, ∀ i : Fin d, δSep * L ≤ |mEst k - hessianEigenvalues f xStar i| := by
    intro k hk i
    rcases eq_or_lt_of_le (heig_mem i).1 with hEq | hlt_i
    · rw [← hEq, abs_of_pos (by linarith [hm_gt k hk, mul_pos hδm hm])]
      have h1 : δSep * L ≤ (δm * m / L) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
      rw [div_mul_cancel₀ _ hL.ne'] at h1
      linarith [hm_gt k hk]
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le).trans (hsep_all k i hlt_i).le
  have hx_decay := holder_norm_x_sub_minimizer_le_of_ge hf hmL hLLBar.le htraj hm_ge
  have hx_ball : ∀ k ≤ t, ‖x k - xStar‖ ≤ δ_H := fun k hk ↦ by
    have h1 := hx_decay k hk
    have hq_pow : q ^ (k - 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
    have h2 : ‖x k - xStar‖ ≤ C_init * ‖x 0 - xStar‖ := by
      calc ‖x k - xStar‖ ≤ C_init * q ^ (k - 1) * ‖x 0 - xStar‖ := h1
        _ ≤ C_init * 1 * ‖x 0 - xStar‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_pow hC_init_pos.le)
              (norm_nonneg _)
        _ = C_init * ‖x 0 - xStar‖ := by ring
    exact h2.trans ((le_div_iff₀' hC_init_pos).mp (hx0_le.trans (min_le_left _ _)))
  have hρ_ge_min : ∀ k < t, ρMin ≤ nagSpectralRadius LBar (mEst k) m := fun k hk ↦ by
    have h1 := monotoneOn_nagSpectralRadius_snd hLBar hm.le hm_lt_LBar.le
      ⟨le_rfl, hm_lt_LBar.le⟩ ⟨hm_ge k hk, (hm_mem k).2⟩ (hm_ge k hk)
    dsimp only at h1
    rwa [nagSpectralRadius_self hLBar hm hm_lt_LBar.le] at h1
  let R : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.Ico 1 k, nagSpectralRadius LBar (mEst j) m
  have hR_pos : ∀ k ≤ t, 0 < R k := fun k hk ↦
    Finset.prod_pos fun j hj ↦ hρMin_pos.trans_le (hρ_ge_min j (by
      have := (Finset.mem_Ico.mp hj).2; omega))
  let E : ℕ → Fin d → Fin 2 → ℝ :=
    fun k i ↦ modeState f xStar x i k - modeState f xStar xQ i k
  let e : ℕ → Fin d → Fin 2 → ℝ :=
    fun k i ↦ ![0, eigenCoord f xStar (modePertVec f LBar xStar x mEst k) i]
  let u : ℕ → ℝ := fun k ↦ holderModeVecNorm (E k) / R k
  have hu_nn : ∀ k ≤ t, 0 ≤ u k := fun k hk ↦
    div_nonneg (holderModeVecNorm_nonneg _) (hR_pos k hk).le
  have hE_step : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin d,
      E (k + 1) i = companionMat LBar (mEst k) (hessianEigenvalues f xStar i) *ᵥ E k i + e k i := by
    intro k hk i
    have hx_eq := modeState_succ_eq_companionMat_add hSym LBar hy_step hx_step i hk
    have hxQ_eq := modeState_succ_eq_companionMat hSym hgradQ LBar
      (fun r ↦ nagFreeDrivenY_succ fQ LBar (x 0) mEst r)
      (fun r ↦ nagFreeDrivenX_succ fQ LBar (x 0) mEst r) i hk
    dsimp only [E, e]
    rw [hx_eq, hxQ_eq, Matrix.mulVec_sub]; abel
  have hXQ_norm : ∀ j, 1 ≤ j → j ≤ t →
      holderModeVecNorm (fun i ↦ modeState f xStar xQ i j) ≤ M_Q0 * R j * ‖x 0 - xStar‖ := by
    intro j hj1 hjt
    rw [holderModeVecNorm_def]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg hMQ0_pos.le (hR_pos j hjt).le)
      (norm_nonneg _), ?_⟩
    have hyQ0 : yQ 0 = xQ 0 :=
      (nagFreeDrivenY_zero fQ LBar (x 0) mEst).trans (nagFreeDrivenX_zero fQ LBar (x 0) mEst).symm
    have hper : ∀ i : Fin d, modeNormSq (modeState f xStar xQ i j) ≤
        quadModeUpperConst LBar L m γ δSep * R j ^ 2 * eigenCoord f xStar (x 0 - xStar) i ^ 2 := by
      intro i
      have h1 := modeState_norm_sq_le hm hmL hLLBar hSym hgradQ (x := xQ) (y := yQ)
        hyQ0 (fun r ↦ nagFreeDrivenY_succ fQ LBar (x 0) mEst r)
        (fun r ↦ nagFreeDrivenX_succ fQ LBar (x 0) mEst r)
        hant hm0_le hgeom ⟨hm.le.trans (heig_mem i).1, (heig_mem i).2⟩ hδSep hj1
        (fun k hk ↦ hsep_all_modes k (by have := (Finset.mem_Ico.mp hk).2; omega) i)
      have hxQ0 : xQ 0 = x 0 := nagFreeDrivenX_zero fQ LBar (x 0) mEst
      rw [hxQ0] at h1
      have hprod_le : ∏ k ∈ Finset.Ico 1 j,
            nagSpectralRadius LBar (mEst k) (hessianEigenvalues f xStar i) ^ 2 ≤ R j ^ 2 := by
        dsimp [R]; rw [← Finset.prod_pow]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun k hk ↦
          pow_le_pow_left₀ (nagSpectralRadius_nonneg _ _ _)
            (nagSpectralRadius_le_of_le (hm_mem k) hm.le (heig_mem i).1
              ((heig_mem i).2.trans hLLBar.le)) 2
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_le
          (by linarith [quadModeUpperConst_ge_two LBar L m γ δSep])) (sq_nonneg _))
    calc
      ∑ i : Fin d, modeNormSq (modeState f xStar xQ i j)
        ≤ ∑ i : Fin d, quadModeUpperConst LBar L m γ δSep * R j ^ 2 *
            eigenCoord f xStar (x 0 - xStar) i ^ 2 := Finset.sum_le_sum fun i _ ↦ hper i
      _ = quadModeUpperConst LBar L m γ δSep * R j ^ 2 *
            ∑ i : Fin d, eigenCoord f xStar (x 0 - xStar) i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (M_Q0 * R j * ‖x 0 - xStar‖) ^ 2 := by
          rw [sum_eigenCoord_sq_eq_norm_sq, mul_pow, mul_pow,
            Real.sq_sqrt (by linarith [quadModeUpperConst_ge_two LBar L m γ δSep])]
  let c : ℕ → ℝ := fun j ↦
    Real.sqrt B * (4 * L_H * C_init ^ α_H / (LBar * ρMin)) *
      qα ^ (j - 2) * ‖x 0 - xStar‖ ^ α_H
  have hc_nn : ∀ j : ℕ, 0 ≤ c j := fun j ↦ by dsimp [c]; positivity
  have hc_sum_le : ∑ j ∈ Finset.Ico 1 t, c j ≤ C_sum * ‖x 0 - xStar‖ ^ α_H := by
    have hfac : ∑ j ∈ Finset.Ico 1 t, c j =
        Real.sqrt B * (4 * L_H * C_init ^ α_H / (LBar * ρMin)) * ‖x 0 - xStar‖ ^ α_H *
          ∑ j ∈ Finset.Ico 1 t, qα ^ (j - 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left (holder_sum_Ico_pow_sub_two_le hqα0 hqα1 t)
      (by positivity)).trans_eq
      (by dsimp [C_sum]; field_simp [hLBar.ne', hρMin_pos.ne', h1mqα.ne']; ring)
  have hC_sum_x0 : C_sum * ‖x 0 - xStar‖ ^ α_H ≤ 1 := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hx0_le.trans (min_le_right _ _)) hαH.le
    rw [holder_rpow_inv_rpow_eq (div_nonneg zero_le_one hC_sum_pos.le) hαH] at h1
    exact (mul_le_mul_of_nonneg_left h1 hC_sum_pos.le).trans_eq (mul_one_div_cancel hC_sum_pos.ne')
  have hpert_div : ∀ j, 1 ≤ j → j < t →
      Real.sqrt B * (holderModeVecNorm (e j) / R (j + 1)) ≤ c j * (M_Q0 * ‖x 0 - xStar‖ + u j) := by
    intro j hj1 hjt
    have he_eq : holderModeVecNorm (e j) = ‖modePertVec f LBar xStar x mEst j‖ := by
      rw [holderModeVecNorm_def]; dsimp only [e]
      simp only [modeNormSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_pow two_ne_zero, zero_add, sum_eigenCoord_sq_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hX_sq : holderModeVecNorm (fun i ↦ modeState f xStar x i j) ^ 2 =
        ‖x (j - 1) - xStar‖ ^ 2 + ‖x j - xStar‖ ^ 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [holderModeVecNorm_sq, sum_modeNormSq_modeState_succ, Nat.add_sub_cancel]
    have hmp := norm_modePertVec_le_holder hf hLBar hLH.le hδH.le hαH.le hhol
      (hm_mem j).1 (hm_mem j).2 (hx_ball j (by omega)) (hx_ball (j - 1) (by omega))
    have hx_j_le : ‖x j - xStar‖ ≤ C_init * q ^ (j - 2) * ‖x 0 - xStar‖ := by
      have hq_le : q ^ (j - 1) ≤ q ^ (j - 2) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
        rcases r with _ | r
        · simp
        · simp only [Nat.add_sub_cancel, show r + 1 + 1 - 2 = r by omega, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hq0 r) hq1.le
      exact (hx_decay j (by omega)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_le hC_init_pos.le) (norm_nonneg _))
    have hx_jm_le : ‖x (j - 1) - xStar‖ ≤ C_init * q ^ (j - 2) * ‖x 0 - xStar‖ := by
      have hdec := hx_decay (j - 1) (by omega)
      rwa [show j - 1 - 1 = j - 2 by omega] at hdec
    set M := C_init * q ^ (j - 2) * ‖x 0 - xStar‖
    have hM_rpow : M ^ α_H = C_init ^ α_H * qα ^ (j - 2) * ‖x 0 - xStar‖ ^ α_H := by
      dsimp [M]
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow hC_init_pos.le (pow_nonneg hq0 _), holder_rpow_nat_comm hq0 (j - 2)]
    have hr1 : ‖x (j - 1) - xStar‖ ^ (1 + α_H) ≤ M ^ α_H * ‖x (j - 1) - xStar‖ := by
      rw [holder_rpow_one_add_eq (norm_nonneg _) hαH.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hx_jm_le hαH.le) (norm_nonneg _)
    have hr2 : ‖x j - xStar‖ ^ (1 + α_H) ≤ M ^ α_H * ‖x j - xStar‖ := by
      rw [holder_rpow_one_add_eq (norm_nonneg _) hαH.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hx_j_le hαH.le) (norm_nonneg _)
    have hX_tri : holderModeVecNorm (fun i ↦ modeState f xStar x i j) ≤
        holderModeVecNorm (fun i ↦ modeState f xStar xQ i j) + holderModeVecNorm (E j) := by
      have hfun : (fun i : Fin d ↦ modeState f xStar x i j) =
          (fun i : Fin d ↦ modeState f xStar xQ i j) + E j := by
        ext i p; dsimp [E]; ring
      rw [hfun]; exact holderModeVecNorm_add_le _ _
    have hX_bd2 : holderModeVecNorm (fun i ↦ modeState f xStar x i j) ≤
        R j * (M_Q0 * ‖x 0 - xStar‖ + u j) := by
      have hRj := hR_pos j (by omega)
      have hE_eq : holderModeVecNorm (E j) = R j * u j := by dsimp [u]; field_simp [hRj.ne']
      linarith [hXQ_norm j hj1 (by omega)]
    have hsum_x_le : ‖x (j - 1) - xStar‖ + ‖x j - xStar‖ ≤
        2 * (R j * (M_Q0 * ‖x 0 - xStar‖ + u j)) := by
      have hx1_le : ‖x (j - 1) - xStar‖ ≤
          holderModeVecNorm (fun i ↦ modeState f xStar x i j) := by
        rw [holderModeVecNorm_def]
        exact Real.le_sqrt_of_sq_le
          (by rw [← holderModeVecNorm_sq]; linarith [hX_sq, sq_nonneg ‖x j - xStar‖])
      have hx2_le : ‖x j - xStar‖ ≤
          holderModeVecNorm (fun i ↦ modeState f xStar x i j) := by
        rw [holderModeVecNorm_def]
        exact Real.le_sqrt_of_sq_le
          (by rw [← holderModeVecNorm_sq]; linarith [hX_sq, sq_nonneg ‖x (j - 1) - xStar‖])
      linarith
    have hmp2 : holderModeVecNorm (e j) ≤
        (4 * L_H * C_init ^ α_H / LBar) * qα ^ (j - 2) * ‖x 0 - xStar‖ ^ α_H *
          (R j * (M_Q0 * ‖x 0 - xStar‖ + u j)) := by
      rw [he_eq]
      calc
        ‖modePertVec f LBar xStar x mEst j‖
          ≤ (2 * L_H / LBar) * (M ^ α_H * (‖x (j - 1) - xStar‖ + ‖x j - xStar‖)) :=
            hmp.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ ≤ (2 * L_H / LBar) * (M ^ α_H * (2 * (R j * (M_Q0 * ‖x 0 - xStar‖ + u j)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_x_le (by positivity))
              (by positivity)
        _ = (4 * L_H * C_init ^ α_H / LBar) * qα ^ (j - 2) * ‖x 0 - xStar‖ ^ α_H *
              (R j * (M_Q0 * ‖x 0 - xStar‖ + u j)) := by rw [hM_rpow]; ring
    have hR_succ : ρMin * R j ≤ R (j + 1) := by
      dsimp [R]
      rw [show Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp)]
      exact mul_le_mul_of_nonneg_right (hρ_ge_min j hjt) (hR_pos j (by omega)).le
    have hdiv1 := (div_le_div_of_nonneg_right hmp2 (hR_pos (j + 1) (by omega)).le).trans
      (div_le_div_of_nonneg_left (by
        have := hu_nn j (by omega); have := hR_pos j (by omega); positivity)
        (mul_pos hρMin_pos (hR_pos j (by omega))) hR_succ)
    have hmul_b := mul_le_mul_of_nonneg_left hdiv1 (Real.sqrt_nonneg B)
    have hRj_ne : R j ≠ 0 := (hR_pos j (by omega)).ne'
    exact hmul_b.trans_eq (by dsimp [c]; field_simp [hLBar.ne', hρMin_pos.ne', hRj_ne])
  have hconst_seg : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ t →
      (∀ k ∈ Finset.Ico (a + 1) b, ¬ (mEst k < mEst (k - 1))) →
      u b ≤ K_step * u a + D_step * ‖x 0 - xStar‖ ^ (1 + α_H) := by
    intro a b ha hab hbt hno
    rcases eq_or_lt_of_le hab with rfl | _
    · have hu_a := hu_nn a hbt
      nlinarith [mul_nonneg hD_pos.le (Real.rpow_nonneg (norm_nonneg (x 0 - xStar)) (1 + α_H))]
    · have hm_eq_aux : ∀ k, a ≤ k → k < b → mEst k = mEst a := by
        intro k hak
        induction k, hak using Nat.le_induction with
        | base => intro _; rfl
        | succ k hak ih =>
          intro hk1
          have hnot : ¬ (mEst (k + 1) < mEst k) := by
            simpa using hno (k + 1) (Finset.mem_Ico.mpr ⟨by omega, hk1⟩)
          exact (le_antisymm (hant (Nat.le_succ k)) (not_lt.mp hnot)).trans (ih (by omega))
      have hm_eq : ∀ k ∈ Finset.Ico a b, mEst k = mEst a := fun k hk ↦
        hm_eq_aux k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
      set s := mEst a; set ρs := nagSpectralRadius LBar s m
      have hρs_pos : 0 < ρs := hρMin_pos.trans_le (hρ_ge_min a (by omega))
      have hmat_pow : ∀ (m : ℕ) (v : Fin d → Fin 2 → ℝ),
          holderModeVecNorm
              (fun i ↦ (companionMat LBar s (hessianEigenvalues f xStar i) ^ m) *ᵥ v i) ≤
            Real.sqrt B * ρs ^ m * holderModeVecNorm v := fun m v ↦ by
        rw [holderModeVecNorm_def]
        refine Real.sqrt_le_iff.mpr ⟨mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg B) (pow_nonneg hρs_pos.le m))
          (holderModeVecNorm_nonneg v), ?_⟩
        have hper : ∀ i : Fin d,
            modeNormSq ((companionMat LBar s (hessianEigenvalues f xStar i) ^ m) *ᵥ v i) ≤
              B * ρs ^ (2 * m) * modeNormSq (v i) := fun i ↦ by
          have h1 := modeNormSq_companionMat_pow_le_of_sep hL hLLBar (hm_mem a)
            ⟨hm.le.trans (heig_mem i).1, (heig_mem i).2⟩ hδSep
            (hsep_all_modes a (by omega) i) m (v i)
          have hρ_le : nagSpectralRadius LBar s (hessianEigenvalues f xStar i) ≤ ρs :=
            nagSpectralRadius_le_of_le (hm_mem a) hm.le (heig_mem i).1
              ((heig_mem i).2.trans hLLBar.le)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _)
              (pow_le_pow_left₀ (nagSpectralRadius_nonneg _ _ _) hρ_le (2 * m))
              (pow_nonneg (nagSpectralRadius_nonneg _ _ _) _) hB_pos.le)
            (modeNormSq_nonneg _))
        calc
          ∑ i : Fin d, modeNormSq ((companionMat LBar s (hessianEigenvalues f xStar i) ^ m) *ᵥ v i)
            ≤ ∑ i : Fin d, B * ρs ^ (2 * m) * modeNormSq (v i) :=
              Finset.sum_le_sum fun i _ ↦ hper i
          _ = B * ρs ^ (2 * m) * ∑ i : Fin d, modeNormSq (v i) := (Finset.mul_sum _ _ _).symm
          _ = (Real.sqrt B * ρs ^ m * holderModeVecNorm v) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hB_pos.le, holderModeVecNorm_sq,
                ← pow_mul, mul_comm m 2]
      have hR_split : ∀ p q : ℕ, a ≤ p → p ≤ q → q ≤ b → R q = R p * ρs ^ (q - p) := by
        intro p q hap hpq hqb
        dsimp [R]
        rw [← Finset.prod_Ico_consecutive (fun r ↦ nagSpectralRadius LBar (mEst r) m)
            (by omega : 1 ≤ p) hpq]
        congr 1
        calc
          ∏ r ∈ Finset.Ico p q, nagSpectralRadius LBar (mEst r) m
            = ∏ _r ∈ Finset.Ico p q, ρs :=
              Finset.prod_congr rfl fun r hr ↦ by
                have := Finset.mem_Ico.mp hr
                rw [hm_eq r (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
          _ = ρs ^ (q - p) := by simp [Nat.card_Ico]
      have hsub_c : ∑ j ∈ Finset.Ico a b, c j ≤ C_sum * ‖x 0 - xStar‖ ^ α_H :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨ha.trans (Finset.mem_Ico.mp hj).1,
            lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbt⟩) (fun j _ _ ↦ hc_nn j)).trans hc_sum_le
      exact (duhamel_const_seg_gronwall ha hab hbt hρs_pos hC_sum_pos.le hMQ0_pos.le
        (norm_nonneg _) hαH.le hR_pos (fun _ _ ↦ rfl) hu_nn hc_nn hmat_pow hR_split
        (fun k hk i ↦ by
          have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
          rw [← hm_eq k hk]; exact hE_step k hk1 i)
        hpert_div hsub_c hC_sum_x0).trans_eq rfl
  let S' : ℕ → Finset ℕ := fun n ↦ (Finset.Ico 2 n).filter (fun k ↦ mEst k < mEst (k - 1))
  have hind := discrete_switch_gronwall_ind (S' := S')
    (fun n k ↦ by simp only [S', Finset.mem_filter])
    hK1 hD_pos.le (Real.rpow_nonneg (norm_nonneg (x 0 - xStar)) (1 + α_H)) hconst_seg
  have hu1_le : u 1 ≤ (2 * L_H / LBar) * ‖x 0 - xStar‖ ^ (1 + α_H) := by
    have hR1 : R 1 = 1 := by simp [R]
    have hE1 : holderModeVecNorm (E 1) = ‖x 1 - xQ 1‖ := by
      rw [holderModeVecNorm_def]; dsimp only [E]
      have hsum : ∑ i : Fin d, modeNormSq (modeState f xStar x i 1 - modeState f xStar xQ i 1) =
          ‖x 1 - xQ 1‖ ^ 2 := by
        rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x 1 - xQ 1)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [modeState_succ, modeNormSq_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, xQ, nagFreeDrivenX_zero, sub_self,
          zero_pow two_ne_zero, zero_add]
        rw [← eigenCoord_sub_eq, show (x 1 - xStar) - (nagFreeDrivenX fQ LBar (x 0) mEst 1 - xStar)
          = x 1 - nagFreeDrivenX fQ LBar (x 0) mEst 1 by abel]
      rw [hsum, Real.sqrt_sq (norm_nonneg _)]
    dsimp [u]; rw [hR1, div_one, hE1]
    exact norm_sub_nagFreeDrivenX_one_le_holder hf hLBar hLH.le hδH.le hαH.le hhol hy0 hy_step
      hx_step (hm_mem 0).1 (hm_mem 0).2 (hx_ball 0 (Nat.zero_le t))
  have hsw_le : (S' t).card ≤ N_sw := switch_card_le_floor_logb hm hant hm0_le hgeom t
  have hpow_le : K_step ^ ((S' t).card + 1) ≤ K_step ^ (N_sw + 1) :=
    pow_le_pow_right₀ hK1 (by omega)
  have hcast_le : (((S' t).card + 1 : ℕ) : ℝ) ≤ ((N_sw + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hut : u t ≤ C_pert * ‖x 0 - xStar‖ ^ (1 + α_H) := by
    refine (hind (S' t).card t rfl ht_ge1 le_rfl).trans ?_
    have hinner : u 1 + (((S' t).card + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ (1 + α_H) ≤
        (2 * L_H / LBar + ((N_sw + 1 : ℕ) : ℝ) * D_step) * ‖x 0 - xStar‖ ^ (1 + α_H) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcast_le hD_pos.le)
        (Real.rpow_nonneg (norm_nonneg (x 0 - xStar)) (1 + α_H))
      linarith
    have hterm_nn : 0 ≤ u 1 + (((S' t).card + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ (1 + α_H) :=
      add_nonneg (hu_nn 1 ht_ge1)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD_pos.le) (by positivity))
    exact (mul_le_mul hpow_le hinner hterm_nn
      (pow_nonneg (zero_le_one.trans hK1) _)).trans_eq (by dsimp only [C_pert]; ring)
  exact (holderModeVecNorm_def (E t)).symm.trans_le ((div_le_iff₀ (hR_pos t le_rfl)).mp hut)

/-- Piecewise-LTI trajectory perturbation bound for any `HasLocallyHolderHessianAt` objective
`f ∈ \mathcal{S}(L, m)`: there exist `α_H > 0`, `C_pert > 0`, and `ε_pert > 0` such that while
`mEst k > (1 + δm) m` on `k < t`, the `ℓ²` mode-state discrepancy between `x` and `xQ` is bounded
by `C_pert * ‖x 0 - xStar‖ ^ (1 + α_H) * ∏_{k=1}^{t-1} ρ(m_k, m)`. -/
theorem perturbed_mode_error_le_holder {d : ℕ} [NeZero d] {L m LBar γ δLam δm : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyHolderHessianAt f (minimizer f))
    (hLLBar : L < LBar) (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hδm : 0 < δm) :
    ∃ α_H > (0 : ℝ), ∃ C_pert > 0, ∃ ε_pert > 0,
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        ‖x 0 - minimizer f‖ ≤ ε_pert →
        ∀ {t : ℕ}, 1 ≤ t → (∀ k < t, (1 + δm) * m < mEst k) →
          let xStar := minimizer f
          let fQ := quadraticModel (hessianOp f xStar) xStar
          let xQ := nagFreeDrivenX fQ LBar (x 0) mEst
          Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i t - modeState f xStar xQ i t)) ≤
            C_pert * ‖x 0 - xStar‖ ^ (1 + α_H) *
              ∏ k ∈ Finset.Ico 1 t, nagSpectralRadius LBar (mEst k) m := by
  obtain ⟨L_H, hLH, δ_H, hδH, α_H, hαH, hhol⟩ := hasLocallyHolderHessianAt_iff.mp hH
  obtain ⟨C_pert, hC, ε_pert, hε, hmain⟩ :=
    perturbed_mode_error_le_holder_of_params (L_H := L_H) (δ_H := δ_H) (α_H := α_H)
      hf hLH hδH hαH hhol hLLBar hδLam hδm
  exact ⟨α_H, hαH, C_pert, hC, ε_pert, hε, hmain⟩

end

end

end Papers.arxiv_2506_13033
