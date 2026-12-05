module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Sadok Jerad, Karl Welzel,
   "On Global Rates for Regularization Methods based on Secant Derivative Approximations",
   arXiv:2509.07580, https://arxiv.org/abs/2509.07580. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07580.StepAndCurvatureBounds

/-!
# Step-Sum and Uniform Regularization Bounds (`arXiv:2509.07580`, Section 3.2 & Appendix B)
Formalization of Lemma 3.6 (`sumsjbound`) and Lemma 3.7 (`sigmakbound` with Appendix B via
`Real.lambertWLower`) of `arXiv:2509.07580` under standard Lean axioms.

## Source correspondence (`lazytensor.tex`)
- Lemma 3.6 (`\label{sumsjbound}`, `\label{exprsumsjbound}`, `\label{firstboundellj}`,
  `\label{secboundellj}`, L699–756): `kappaLog`, `kappaConst`, `one_le_kappaLog`,
  `double_sum_Icc_le`, `double_sum_Icc_shift_le`, `sum_norm_step_pow_le`.
- Lemma 3.7 & Appendix B (`\label{sigmakbound}`, `\label{sigmakboundexpr}`, `\label{Sigmakineq}`,
  `\label{sigmamaxrxpr}`, L760–770 & L1236–1301): `kappaADesc`, `alphaPDesc`, `sigmaMax`,
  `sigma_le_sigmaMax`. -/

public section

namespace Papers.arxiv_2509_07580

open Finset Optimization
open scoped RealInnerProductSpace

private lemma pfx_iff_sb {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) :
    1 ≤ m ∧ 0 < σ₀ ∧ 1 < θ₁ ∧ 1 < θ₂ ∧ 0 ≤ κ_A ∧ 0 ≤ κ_B ∧ 1 ≤ κ_C ∧ σ 0 = σ₀ ∧
      ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
        IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k) ∧
        IsTensorApproxStep f p m κ_A κ_B κ_C x s T k :=
  (isARpApproxPrefix_iff f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K).mp h
private lemma extSigma_neg_eq_div_pow {σ₀ : ℝ} {σ : ℕ → ℝ} {r : ℕ} (hσ0 : σ 0 = σ₀)
    (hr : 1 ≤ r) : extSigma σ₀ σ (1 - (r : ℤ)) = σ₀ / (2 : ℝ) ^ (r - 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr1
  · rw [show (1 - ((1 : ℕ) : ℤ)) = ((0 : ℕ) : ℤ) by norm_num, extSigma_natCast, hσ0]; norm_num
  · rw [extSigma_of_neg σ₀ σ (by omega : 1 - (r : ℤ) < 0),
      show (-(1 - (r : ℤ))).toNat = r - 1 by omega]
private lemma sum_Icc_pred_eq {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 1 (2 * m - 1), (r - 1) = (m - 1) * (2 * m - 1) := by
  have h1 : ∑ r ∈ Finset.Icc 1 (2 * m - 1), (r - 1) = ∑ t ∈ Finset.range (2 * m - 1), t :=
    Finset.sum_nbij' (· - 1) (· + 1)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun t ht ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega))
      (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [h1, Finset.sum_range_id, show 2 * m - 1 - 1 = 2 * (m - 1) by omega, mul_comm (2 * m - 1),
    show 2 * (m - 1) * (2 * m - 1) = 2 * ((m - 1) * (2 * m - 1)) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
private lemma sum_Icc_self_eq {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 1 (2 * m - 1), r = m * (2 * m - 1) := by
  rw [show ∑ r ∈ Finset.Icc 1 (2 * m - 1), r = ∑ r ∈ Finset.Icc 1 (2 * m - 1), ((r - 1) + 1)
      from Finset.sum_congr rfl fun r hr ↦ by have := (Finset.mem_Icc.mp hr).1; omega,
    Finset.sum_add_distrib, sum_Icc_pred_eq hm, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
    mul_one, show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega]
  zify [hm, show 1 ≤ 2 * m by omega]; ring
private lemma double_sum_window_swap {α : Type*} [AddCommMonoid α] (S : Finset ℕ) (m : ℕ)
    (g : ℤ → α) :
    (∑ i ∈ S, ∑ j ∈ Finset.Icc ((i : ℤ) - 2 * (m : ℤ) + 1) ((i : ℤ) - 1), g j) =
      ∑ r ∈ Finset.Icc 1 (2 * m - 1), ∑ i ∈ S, g ((i : ℤ) - (r : ℤ)) := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_nbij' (fun j ↦ ((i : ℤ) - j).toNat) (fun r ↦ (i : ℤ) - (r : ℤ))
    (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact congrArg g (by omega))
private lemma sum_Icc_window_log_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    (δ : ℕ) (hδ : δ ≤ 1) {k : ℕ} (hk : k ≤ K + 1) :
    ∑ i ∈ Finset.Icc 1 k,
        ∑ j ∈ Finset.Icc ((i : ℤ) - 2 * (m : ℤ) + 1 - (δ : ℤ)) ((i : ℤ) - 1 - (δ : ℤ)),
          (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) ≤
      ((2 * m - 1 : ℕ) : ℝ) * (Real.log (σ k) - Real.log σ₀) +
        (((m - 1 + δ : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ)) * Real.log 2 := by
  have hpfx := pfx_iff_sb h; have hm := hpfx.1; have hσ₀ := hpfx.2.1
  have hσ0 := hpfx.2.2.2.2.2.2.2.1
  have hswap : (∑ i ∈ Finset.Icc 1 k,
        ∑ j ∈ Finset.Icc ((i : ℤ) - 2 * (m : ℤ) + 1 - (δ : ℤ)) ((i : ℤ) - 1 - (δ : ℤ)),
          (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1)) =
      ∑ r ∈ Finset.Icc 1 (2 * m - 1), ∑ i ∈ Finset.Icc 1 k,
        (extSigma σ₀ σ (((i : ℤ) - (r : ℤ) - (δ : ℤ)) + 1) -
          extSigma σ₀ σ ((i : ℤ) - (r : ℤ) - (δ : ℤ))) /
            extSigma σ₀ σ (((i : ℤ) - (r : ℤ) - (δ : ℤ)) + 1) := by
    rw [← double_sum_window_swap (Finset.Icc 1 k) m
      (fun t ↦ (extSigma σ₀ σ (t - (δ : ℤ) + 1) - extSigma σ₀ σ (t - (δ : ℤ))) /
        extSigma σ₀ σ (t - (δ : ℤ) + 1))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_nbij' (· + (δ : ℤ)) (· - (δ : ℤ))
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by ring_nf)
  rw [hswap]
  have hr_bd : ∀ r ∈ Finset.Icc 1 (2 * m - 1), ∑ i ∈ Finset.Icc 1 k,
        (extSigma σ₀ σ (((i : ℤ) - (r : ℤ) - (δ : ℤ)) + 1) -
          extSigma σ₀ σ ((i : ℤ) - (r : ℤ) - (δ : ℤ))) /
            extSigma σ₀ σ (((i : ℤ) - (r : ℤ) - (δ : ℤ)) + 1) ≤
      Real.log (σ k) - Real.log σ₀ + ((r - 1 + δ : ℕ) : ℝ) * Real.log 2 := fun r hr ↦ by
    have hr1 := (Finset.mem_Icc.mp hr).1
    have hreidx : (∑ i ∈ Finset.Icc 1 k,
          (extSigma σ₀ σ (((i : ℤ) - (r : ℤ) - (δ : ℤ)) + 1) -
            extSigma σ₀ σ ((i : ℤ) - (r : ℤ) - (δ : ℤ))) /
              extSigma σ₀ σ (((i : ℤ) - (r : ℤ) - (δ : ℤ)) + 1)) =
        ∑ z ∈ Finset.Icc ((1 - (r : ℤ) - (δ : ℤ)) + 1) ((k : ℤ) + 1 - (r : ℤ) - (δ : ℤ)),
          (extSigma σ₀ σ z - extSigma σ₀ σ (z - 1)) / extSigma σ₀ σ z :=
      Finset.sum_nbij' (fun i : ℕ ↦ (i : ℤ) + 1 - (r : ℤ) - (δ : ℤ))
        (fun z : ℤ ↦ (z - 1 + (r : ℤ) + (δ : ℤ)).toNat)
        (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun z hz ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hz; omega))
        (fun i hi ↦ by have := Finset.mem_Icc.mp hi; omega)
        (fun z hz ↦ by have := Finset.mem_Icc.mp hz; omega) (fun _ _ ↦ by ring_nf)
    rw [hreidx]
    have hlog := h.sum_extSigma_sub_div_le_log (a := 1 - (r : ℤ) - (δ : ℤ))
      (b := (k : ℤ) + 1 - (r : ℤ) - (δ : ℤ)) (by omega) (by omega)
    have htop : extSigma σ₀ σ ((k : ℤ) + 1 - (r : ℤ) - (δ : ℤ)) ≤ σ k := by
      simpa [extSigma_natCast] using h.extSigma_mono
        (i := (k : ℤ) + 1 - (r : ℤ) - (δ : ℤ)) (j := (k : ℤ)) (by omega) (by exact_mod_cast hk)
    have htop_log := Real.log_le_log (h.extSigma_pos (by omega)) htop
    have hbot : Real.log (extSigma σ₀ σ (1 - (r : ℤ) - (δ : ℤ))) =
        Real.log σ₀ - ((r - 1 + δ : ℕ) : ℝ) * Real.log 2 := by
      rw [show 1 - (r : ℤ) - (δ : ℤ) = 1 - ((r + δ : ℕ) : ℤ) by push_cast; ring,
        extSigma_neg_eq_div_pow hσ0 (by omega : 1 ≤ r + δ), show r + δ - 1 = r - 1 + δ by omega,
        Real.log_div hσ₀.ne' (by positivity), Real.log_pow]
    linarith
  have hsum := Finset.sum_le_sum hr_bd
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega, ← Finset.sum_mul] at hsum
  have hcast : (∑ r ∈ Finset.Icc 1 (2 * m - 1), ((r - 1 + δ : ℕ) : ℝ)) =
      ((m - 1 + δ : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) := by
    have hnat : ∑ r ∈ Finset.Icc 1 (2 * m - 1), (r - 1 + δ) = (m - 1 + δ) * (2 * m - 1) := by
      rw [Finset.sum_add_distrib, sum_Icc_pred_eq hm, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
        show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega, mul_comm (2 * m - 1) δ, Nat.add_mul]
    exact_mod_cast hnat
  rw [hcast] at hsum; exact hsum
private lemma sum_range_sigma_sub_div_le_log {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K + 1) :
    ∑ j ∈ Finset.range k, (σ (j + 1) - σ j) / σ (j + 1) ≤ Real.log (σ k) - Real.log σ₀ := by
  have hreidx : ∑ j ∈ Finset.range k, (σ (j + 1) - σ j) / σ (j + 1) =
      ∑ z ∈ Finset.Icc ((0 : ℤ) + 1) (k : ℤ),
        (extSigma σ₀ σ z - extSigma σ₀ σ (z - 1)) / extSigma σ₀ σ z :=
    Finset.sum_nbij' (fun j : ℕ ↦ ((j + 1 : ℕ) : ℤ)) (fun z : ℤ ↦ z.toNat - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun z hz ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hz; omega))
      (fun _ _ ↦ by simp) (fun z hz ↦ by have := Finset.mem_Icc.mp hz; omega) fun j _ ↦ by
        rw [extSigma_natCast, show (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) by push_cast; ring,
          extSigma_natCast]
  rw [hreidx]
  have hlog := h.sum_extSigma_sub_div_le_log (a := ((0 : ℕ) : ℤ)) (b := (k : ℤ))
    (Int.natCast_nonneg k) (by exact_mod_cast hk)
  rwa [extSigma_natCast, extSigma_natCast, (pfx_iff_sb h).2.2.2.2.2.2.2.1] at hlog

/-! ### Section 1: Constants and Lemma 3.6 (`sumsjbound`) -/
/-- Logarithmic coefficient `κ_log` in Lemma 3.6 (`\label{exprsumsjbound}`, L702), with
`1 ≤ kappaLog`. -/
noncomputable def kappaLog (p m : ℕ) (L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p : ℝ) : ℝ :=
  let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
  let η : ℝ := etaStep p m σ₀ κ_high κ_B κ_C κ_p; let κ_D : ℝ := kappaD p m L_p κ_A κ_C
  let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
    (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q₁ / σ₀ ^ q₁ + (θ₁ / (p.factorial : ℝ)) ^ q₁)
  let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
  let C_g : ℝ := (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁ *
    (C₁ + C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * ((2 * m - 1 : ℕ) : ℝ))
  let C_χ : ℝ := (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂
  let C_c : ℝ := C_χ *
    ((if p = 2 then ((2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3) * (2 * m - 1 : ℕ) else 0) +
      4 * kappaThree p L_p σ₀ θ₂ + 4 * kappaFour p m L_p σ₀ κ_A κ_C * (2 * m - 1 : ℕ))
  1 + (2 * η) ^ (p + 1) + C_g + C_c
theorem kappaLog_def (p m : ℕ) (L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p : ℝ) :
    kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p =
      let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
      let η : ℝ := etaStep p m σ₀ κ_high κ_B κ_C κ_p; let κ_D : ℝ := kappaD p m L_p κ_A κ_C
      let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q₁ /
        σ₀ ^ q₁ + (θ₁ / (p.factorial : ℝ)) ^ q₁)
      let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
      let C_g : ℝ := (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁ *
        (C₁ + C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * ((2 * m - 1 : ℕ) : ℝ))
      let C_χ : ℝ := (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂
      let C_c : ℝ := C_χ *
        ((if p = 2 then ((2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3) * (2 * m - 1 : ℕ) else 0) +
          4 * kappaThree p L_p σ₀ θ₂ + 4 * kappaFour p m L_p σ₀ κ_A κ_C * (2 * m - 1 : ℕ))
      1 + (2 * η) ^ (p + 1) + C_g + C_c := by rfl
/-- Constant term `κ_const` in Lemma 3.6 (`\label{exprsumsjbound}`, L702), defined as
`κ_init - κ_log * log σ₀` so that `sum_norm_step_pow_le` holds for all `σ₀ > 0`. -/
noncomputable def kappaConst {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
  let κ_D : ℝ := kappaD p m L_p κ_A κ_C
  let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
  let C_g0 : ℝ := (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁ *
    ((‖fderiv ℝ f x0‖ / σ₀) ^ q₁ +
      C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * ((m : ℝ) * (2 * m - 1 : ℕ)) * Real.log 2)
  let C_χ : ℝ := (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂
  let C_c0 : ℝ := C_χ *
    (4 * (trueNegCurv f x0 ^ q₂ / σ₀ ^ q₂ + if p = 2 then (m : ℝ) ^ 3 * κ_A ^ 3 / σ₀ ^ 3 else 0) +
      ((if p = 2 then (2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3 else 0) * ((m - 1 : ℕ) : ℝ) +
        4 * kappaFour p m L_p σ₀ κ_A κ_C * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * Real.log 2)
  (C_g0 + C_c0) - kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p * Real.log σ₀
theorem kappaConst_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    kappaConst f p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p x0 =
      let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
      let κ_D : ℝ := kappaD p m L_p κ_A κ_C
      let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
      let C_g0 : ℝ := (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁ *
        ((‖fderiv ℝ f x0‖ / σ₀) ^ q₁ + C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) *
          ((m : ℝ) * (2 * m - 1 : ℕ)) * Real.log 2)
      let C_χ : ℝ := (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂
      let C_c0 : ℝ := C_χ * (4 * (trueNegCurv f x0 ^ q₂ / σ₀ ^ q₂ +
          if p = 2 then (m : ℝ) ^ 3 * κ_A ^ 3 / σ₀ ^ 3 else 0) +
        ((if p = 2 then (2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3 else 0) * ((m - 1 : ℕ) : ℝ) +
          4 * kappaFour p m L_p σ₀ κ_A κ_C * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * Real.log 2)
      (C_g0 + C_c0) - kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p * Real.log σ₀ := by rfl
/-- `1 ≤ kappaLog` under standing assumptions (`p ≥ 2`, `0 < σ₀`, `0 ≤ L_p`, `0 ≤ κ_*`). -/
theorem one_le_kappaLog {p m : ℕ} (hp : 2 ≤ p) {L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p : ℝ}
    (hσ₀ : 0 < σ₀) (hL : 0 ≤ L_p) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hA : 0 ≤ κ_A) (_hB : 0 ≤ κ_B)
    (hC : 0 ≤ κ_C) (hhigh : 0 ≤ κ_high) :
    1 ≤ kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p := by
  rw [kappaLog_def]; dsimp only
  have hη : (0 : ℝ) ≤ (2 * etaStep p m σ₀ κ_high κ_B κ_C κ_p) ^ (p + 1) :=
    pow_nonneg (mul_nonneg zero_le_two (etaStep_nonneg p m hσ₀.le hhigh κ_B κ_C κ_p)) _
  have hL1 : 0 ≤ L_p + ((p : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hκD := kappaD_nonneg p m L_p hA hC; have hκ3 := kappaThree_nonneg p hL hσ₀.le hθ₂
  have hκ4 := kappaFour_nonneg p m L_p hσ₀.le hA hC
  have hc2 : 0 ≤ if p = 2 then ((2 : ℝ) ^ (2 * m + 1) * kappaD p m L_p κ_A κ_C / σ₀ ^ 3) *
      ((2 * m - 1 : ℕ) : ℝ) else 0 := by split_ifs <;> positivity
  linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ (((p : ℝ) + 1) / p) *
      ((3 : ℝ) ^ (1 / (p : ℝ)) * (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ (((p : ℝ) + 1) /
        p) / σ₀ ^ (((p : ℝ) + 1) / p) + (θ₁ / (p.factorial : ℝ)) ^ (((p : ℝ) + 1) / p)) +
      (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ (((p : ℝ) + 1) / p) *
        (kappaD p m L_p κ_A κ_C * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ (((p : ℝ) + 1) / p)) *
        ((2 * m - 1 : ℕ) : ℝ)) by positivity,
    show (0 : ℝ) ≤ (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ (((p : ℝ) + 1) /
      ((p : ℝ) - 1)) * ((if p = 2 then ((2 : ℝ) ^ (2 * m + 1) * kappaD p m L_p κ_A κ_C / σ₀ ^ 3) *
        (2 * m - 1 : ℕ) else 0) + 4 * kappaThree p L_p σ₀ θ₂ +
        4 * kappaFour p m L_p σ₀ κ_A κ_C * (2 * m - 1 : ℕ)) by positivity]
/-- Initial nonnegativity `0 ≤ kappaConst + kappaLog * log σ₀`. -/
theorem kappaConst_add_kappaLog_mul_log_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p m : ℕ} {L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p : ℝ} (hσ₀ : 0 < σ₀) (hA : 0 ≤ κ_A)
    (hC : 0 ≤ κ_C) (x0 : EuclideanSpace ℝ (Fin n)) :
    0 ≤ kappaConst f p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p x0 +
      kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p * Real.log σ₀ := by
  rw [kappaConst_def]; dsimp only
  have hκD := kappaD_nonneg p m L_p hA hC; have hκ4 := kappaFour_nonneg p m L_p hσ₀.le hA hC
  have hβ := trueNegCurv_nonneg f x0; have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hi1 : 0 ≤ if p = 2 then (m : ℝ) ^ 3 * κ_A ^ 3 / σ₀ ^ 3 else 0 := by split_ifs <;> positivity
  have hi2 : 0 ≤ if p = 2 then (2 : ℝ) ^ (2 * m + 1) * kappaD p m L_p κ_A κ_C / σ₀ ^ 3 else 0 := by
    split_ifs <;> positivity
  have hg : 0 ≤ (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ (((p : ℝ) + 1) / p) *
      ((‖fderiv ℝ f x0‖ / σ₀) ^ (((p : ℝ) + 1) / p) + (3 : ℝ) ^ (1 / (p : ℝ)) *
        (1 / (p.factorial : ℝ)) ^ (((p : ℝ) + 1) / p) * (kappaD p m L_p κ_A κ_C *
          (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ (((p : ℝ) + 1) / p)) * ((m : ℝ) * (2 * m - 1 : ℕ)) *
            Real.log 2) := by positivity
  have hc : 0 ≤ (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ (((p : ℝ) + 1) /
      ((p : ℝ) - 1)) * (4 * (trueNegCurv f x0 ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) /
        σ₀ ^ (((p : ℝ) + 1) / ((p : ℝ) - 1)) +
          if p = 2 then (m : ℝ) ^ 3 * κ_A ^ 3 / σ₀ ^ 3 else 0) +
        ((if p = 2 then (2 : ℝ) ^ (2 * m + 1) * kappaD p m L_p κ_A κ_C / σ₀ ^ 3 else 0) *
          ((m - 1 : ℕ) : ℝ) + 4 * kappaFour p m L_p σ₀ κ_A κ_C * (m : ℝ)) *
            ((2 * m - 1 : ℕ) : ℝ) * Real.log 2) := by
    have ha : 0 ≤ (if p = 2 then (2 : ℝ) ^ (2 * m + 1) * kappaD p m L_p κ_A κ_C / σ₀ ^ 3 else 0) *
        ((m - 1 : ℕ) : ℝ) + 4 * kappaFour p m L_p σ₀ κ_A κ_C * (m : ℝ) := by positivity
    positivity
  linarith
/-- Double-sum logarithmic bound `\label{firstboundellj}` (L734–738) on `Finset.Icc 1 k`. -/
theorem IsARpApproxPrefix.double_sum_Icc_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K + 1) :
    ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc ((i : ℤ) - 2 * (m : ℤ) + 1) ((i : ℤ) - 1),
        (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) ≤
      ((2 * m - 1 : ℕ) : ℝ) * (Real.log (σ k) - Real.log σ₀) +
        ((m - 1 : ℕ) : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * Real.log 2 := by
  simpa using sum_Icc_window_log_le h 0 zero_le_one hk
/-- Shifted double-sum logarithmic bound `\label{secboundellj}` (L744) on `Finset.Icc 1 k`. -/
theorem IsARpApproxPrefix.double_sum_Icc_shift_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K + 1) :
    ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc ((i : ℤ) - 2 * (m : ℤ)) ((i : ℤ) - 2),
        (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) ≤
      ((2 * m - 1 : ℕ) : ℝ) * (Real.log (σ k) - Real.log σ₀) +
        (m : ℝ) * ((2 * m - 1 : ℕ) : ℝ) * Real.log 2 := by
  have hm := (pfx_iff_sb h).1
  simpa [Nat.sub_add_cancel hm, show ∀ i : ℕ, (i : ℤ) - 2 * (m : ℤ) + 1 - 1 = (i : ℤ) - 2 * (m : ℤ)
      by intro; ring,
    show ∀ i : ℕ, (i : ℤ) - 1 - 1 = (i : ℤ) - 2 by intro; ring] using
    sum_Icc_window_log_le h 1 le_rfl hk
private lemma sum_neg_curv_div_sigma_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    (hp : 2 ≤ p) {L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1); let κ_D : ℝ := kappaD p m L_p κ_A κ_C
    ∑ i ∈ Finset.range (k + 1), approxNegCurv f p (T i) (x i) ^ q₂ / σ i ^ q₂ ≤
      4 * (trueNegCurv f (x 0) ^ q₂ / σ₀ ^ q₂ +
          if p = 2 then (m : ℝ) ^ 3 * κ_A ^ 3 / σ₀ ^ 3 else 0) +
        ((if p = 2 then (2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3 else 0) * ((m - 1 : ℕ) : ℝ) +
          4 * kappaFour p m L_p σ₀ κ_A κ_C * (m : ℝ)) * ((2 * m - 1 : ℕ) : ℝ) * Real.log 2 +
        ((if p = 2 then ((2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3) * ((2 * m - 1 : ℕ) : ℝ) else 0) +
          4 * kappaThree p L_p σ₀ θ₂ + 4 * kappaFour p m L_p σ₀ κ_A κ_C * ((2 * m - 1 : ℕ) : ℝ)) *
            (Real.log (σ (k + 1)) - Real.log σ₀) := by
  intro q₂ κ_D
  have hpfx := pfx_iff_sb h; have hσ₀ := hpfx.2.1; have hL := hlip.1
  have hσ0 := hpfx.2.2.2.2.2.2.2.1; have hA := hpfx.2.2.2.2.1
  have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hθ₂ : 0 ≤ θ₂ := by linarith [hpfx.2.2.2.1]
  have hκD := kappaD_nonneg p m L_p hA hC; have hκ3 := kappaThree_nonneg p hL hσ₀.le hθ₂
  have hκ4 := kappaFour_nonneg p m L_p hσ₀.le hA hC
  have hc2 : 0 ≤ if p = 2 then (2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3 else 0 := by
    split_ifs <;> positivity
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), show Finset.Ico 1 (k + 1) = Finset.Icc 1 k
    from by ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  have h0 := h.approxNegCurv_zero_rpow_div_sigma_le hp
  have hpos : ∑ i ∈ Finset.Icc 1 k, approxNegCurv f p (T i) (x i) ^ q₂ / σ i ^ q₂ ≤
      ∑ i ∈ Finset.Icc 1 k, ((if p = 2 then (2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3 else 0) *
          ∑ j ∈ Finset.Icc ((i : ℤ) - 2 * (m : ℤ) + 1) ((i : ℤ) - 1),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1) +
        4 * kappaThree p L_p σ₀ θ₂ * ((σ i - σ (i - 1)) / σ i) +
        4 * kappaFour p m L_p σ₀ κ_A κ_C *
          ∑ j ∈ Finset.Icc ((i : ℤ) - 2 * (m : ℤ)) ((i : ℤ) - 2),
            (extSigma σ₀ σ (j + 1) - extSigma σ₀ σ j) / extSigma σ₀ σ (j + 1)) :=
    Finset.sum_le_sum fun i hi ↦ h.approxNegCurv_rpow_div_sigma_le hp hf hlip
      (Finset.mem_Icc.mp hi).1 ((Finset.mem_Icc.mp hi).2.trans hk)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hpos
  have h2 : ∑ i ∈ Finset.Icc 1 k, (σ i - σ (i - 1)) / σ i ≤ Real.log (σ (k + 1)) - Real.log σ₀ := by
    have hreidx : ∑ i ∈ Finset.Icc 1 k, (σ i - σ (i - 1)) / σ i =
        ∑ j ∈ Finset.Icc ((0 : ℤ) + 1) (k : ℤ),
          (extSigma σ₀ σ j - extSigma σ₀ σ (j - 1)) / extSigma σ₀ σ j :=
      Finset.sum_nbij' (fun i : ℕ ↦ (i : ℤ)) (fun j : ℤ ↦ j.toNat)
        (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
        (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun _ _ ↦ rfl) (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) fun i hi ↦ by
          have hi1 := (Finset.mem_Icc.mp hi).1
          rw [extSigma_natCast, show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega, extSigma_natCast]
    rw [hreidx]
    have hlog := h.sum_extSigma_sub_div_le_log (a := ((0 : ℕ) : ℤ)) (b := (k : ℤ))
      (Int.natCast_nonneg k) (by exact_mod_cast Nat.le_succ_of_le hk)
    rw [extSigma_natCast, extSigma_natCast, hσ0] at hlog
    exact hlog.trans (sub_le_sub_right (Real.log_le_log (h.sigma_pos (by omega))
      (h.sigma_mono k.le_succ (Nat.succ_le_succ hk))) _)
  have hlogk : Real.log (σ k) - Real.log σ₀ ≤ Real.log (σ (k + 1)) - Real.log σ₀ :=
    sub_le_sub_right (Real.log_le_log (h.sigma_pos (by omega))
      (h.sigma_mono k.le_succ (Nat.succ_le_succ hk))) _
  have h1' := mul_le_mul_of_nonneg_left ((h.double_sum_Icc_le (Nat.le_succ_of_le hk)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hlogk (Nat.cast_nonneg _)) le_rfl)) hc2
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * kappaThree p L_p σ₀ θ₂)
  have h3' := mul_le_mul_of_nonneg_left ((h.double_sum_Icc_shift_le (Nat.le_succ_of_le hk)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hlogk (Nat.cast_nonneg _)) le_rfl))
    (by positivity : 0 ≤ 4 * kappaFour p m L_p σ₀ κ_A κ_C)
  have hite : (if p = 2 then (2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3 else 0) * ((2 * m - 1 : ℕ) : ℝ) =
      if p = 2 then ((2 : ℝ) ^ (2 * m + 1) * κ_D / σ₀ ^ 3) * ((2 * m - 1 : ℕ) : ℝ) else 0 := by
    split_ifs <;> ring
  calc approxNegCurv f p (T 0) (x 0) ^ q₂ / σ 0 ^ q₂ +
        ∑ i ∈ Finset.Icc 1 k, approxNegCurv f p (T i) (x i) ^ q₂ / σ i ^ q₂
      ≤ _ := add_le_add h0 (hpos.trans (add_le_add (add_le_add h1' h2') h3'))
    _ = _ := by rw [← hite]; ring
private lemma sum_grad_rpow_div_sigma_prefix_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let κ_D : ℝ := kappaD p m L_p κ_A κ_C
    let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
      (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q₁ / σ₀ ^ q₁ + (θ₁ / (p.factorial : ℝ)) ^ q₁)
    let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q₁
    ∑ j ∈ Finset.range (k + 1), ‖fderiv ℝ f (x j)‖ ^ q₁ / σ j ^ q₁ ≤
      (‖fderiv ℝ f (x 0)‖ / σ₀) ^ q₁ +
        C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * ((m : ℝ) * (2 * m - 1 : ℕ)) * Real.log 2 +
        (C₁ + C₂ * (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * ((2 * m - 1 : ℕ) : ℝ)) *
          (Real.log (σ (k + 1)) - Real.log σ₀) := by
  intro q₁ κ_D C₁ C₂
  have hpfx := pfx_iff_sb h; have hm := hpfx.1; have hσ₀ := hpfx.2.1
  have hθ₁ : 0 ≤ θ₁ := by linarith [hpfx.2.2.1]
  have hσ0 := hpfx.2.2.2.2.2.2.2.1; have hA := hpfx.2.2.2.2.1
  have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hL1 : 0 ≤ L_p + ((p : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith [hlip.1]
  have hC1 : 0 ≤ C₁ := by positivity
  have hC2 : 0 ≤ C₂ := by positivity
  have hκD := kappaD_nonneg p m L_p hA hC; rw [Finset.sum_range_succ']
  have h0_eq : ‖fderiv ℝ f (x 0)‖ ^ q₁ / σ 0 ^ q₁ = (‖fderiv ℝ f (x 0)‖ / σ₀) ^ q₁ := by
    rw [hσ0, Real.div_rpow (norm_nonneg _) hσ₀.le]
  have hsplit : ∑ j ∈ Finset.range k, ‖fderiv ℝ f (x (j + 1))‖ ^ q₁ / σ (j + 1) ^ q₁ ≤
      C₁ * (Real.log (σ k) - Real.log σ₀) +
        C₂ * ∑ j ∈ Finset.range k, ‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ q₁ := by
    have hstep_le : ∀ j ∈ Finset.range k, ‖fderiv ℝ f (x (j + 1))‖ ^ q₁ / σ (j + 1) ^ q₁ ≤
        C₁ * ((σ (j + 1) - σ j) / σ (j + 1)) +
          C₂ * (‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ q₁) := fun j hj ↦ by
      have hjK : j ≤ K := (Finset.mem_range.mp hj).le.trans hk
      have hst := hpfx.2.2.2.2.2.2.2.2 j hjK
      have hstep := (isARpStep_iff _ _ _ _ _ _ _ _).mp hst.2.2.1; rw [hst.1]
      exact grad_next_rpow_div_sigma_le_self_pow (by omega : 1 ≤ p) hθ₁ hσ₀
        (h.sigma_ge_init (by omega)) hf hlip (T j) (x j) (s j) hst.2.1 hstep.2.1
    have hsum1 := Finset.sum_le_sum hstep_le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    exact hsum1.trans (add_le_add
      (mul_le_mul_of_nonneg_left (sum_range_sigma_sub_div_le_log h (by omega)) hC1) le_rfl)
  have hT_bd : ∀ j ∈ Finset.range k, ‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ q₁ ≤
      (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) *
        ∑ i ∈ Finset.Icc ((j : ℤ) - 2 * (m : ℤ) + 1) ((j : ℤ) - 1),
          (extSigma σ₀ σ (i + 1) - extSigma σ₀ σ i) / extSigma σ₀ σ (i + 1) := fun j hj ↦ by
    have hjK : j ≤ K := (Finset.mem_range.mp hj).le.trans hk
    have hσj_ge := h.sigma_ge_init (by omega : j ≤ K + 1); have hσj_pos := hσ₀.trans_le hσj_ge
    have hT := div_le_div_of_nonneg_right (h.norm_tensor_sub_pow_le_xiSeq hf hlip hjK)
      (Real.rpow_pos_of_pos hσj_pos q₁).le; rw [mul_div_assoc] at hT
    have hxi_div : xiSeq m p s j / σ j ^ q₁ ≤ ((2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) *
        ∑ i ∈ Finset.Icc ((j : ℤ) - 2 * (m : ℤ) + 1) ((j : ℤ) - 1),
          (extSigma σ₀ σ (i + 1) - extSigma σ₀ σ i) / extSigma σ₀ σ (i + 1) := by
      rw [h.xiSeq_eq_sum_Icc_extSigma (by omega : j ≤ K + 1), Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi; have hi_pos := h.extSigma_pos (j := i) (by omega)
      have hi1_pos := h.extSigma_pos (j := i + 1) (by omega)
      have hi_mono := h.extSigma_mono (i := i) (j := i + 1) (by omega) (by omega)
      have hi_le_j : extSigma σ₀ σ (i + 1) ≤ σ j := by
        simpa [extSigma_natCast] using h.extSigma_mono (j := (j : ℤ)) (by omega) (by omega)
      have hden : (σ₀ ^ q₁ / (2 : ℝ) ^ (2 * m - 1)) * extSigma σ₀ σ (i + 1) ≤
          extSigma σ₀ σ i * σ j ^ q₁ := by
        have hq1_eq : q₁ = 1 + 1 / (p : ℝ) := by dsimp [q₁]; field_simp [hp_pos.ne']
        rw [hq1_eq, Real.rpow_add hσ₀, Real.rpow_one, Real.rpow_add hσj_pos, Real.rpow_one,
          show σ₀ * σ₀ ^ (1 / (p : ℝ)) / (2 : ℝ) ^ (2 * m - 1) * extSigma σ₀ σ (i + 1) =
            (σ₀ / (2 : ℝ) ^ (2 * m - 1)) * (extSigma σ₀ σ (i + 1) * σ₀ ^ (1 / (p : ℝ))) by ring]
        exact mul_le_mul (h.extSigma_ge_div_two_pow (by omega) (by omega))
          (mul_le_mul hi_le_j (Real.rpow_le_rpow hσ₀.le hσj_ge (by positivity))
            (Real.rpow_nonneg hσ₀.le _) hσj_pos.le) (by positivity) hi_pos.le
      rw [div_div]
      exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hi_mono) (by positivity) hden).trans_eq (by
        field_simp [(Real.rpow_pos_of_pos hσ₀ q₁).ne', hi1_pos.ne',
          (by positivity : (2 : ℝ) ^ (2 * m - 1) ≠ 0)])
    exact hT.trans ((mul_le_mul_of_nonneg_left hxi_div hκD).trans_eq (by ring))
  have hdbl : ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Icc ((j : ℤ) - 2 * (m : ℤ) + 1) ((j : ℤ) - 1),
        (extSigma σ₀ σ (i + 1) - extSigma σ₀ σ i) / extSigma σ₀ σ (i + 1) ≤
      ((2 * m - 1 : ℕ) : ℝ) * (Real.log (σ (k + 1)) - Real.log σ₀) +
        ((m : ℝ) * ((2 * m - 1 : ℕ) : ℝ)) * Real.log 2 := by
    rw [double_sum_window_swap (Finset.range k) m
      (fun t ↦ (extSigma σ₀ σ (t + 1) - extSigma σ₀ σ t) / extSigma σ₀ σ (t + 1))]
    have hr_bd : ∀ r ∈ Finset.Icc 1 (2 * m - 1), ∑ j ∈ Finset.range k,
          (extSigma σ₀ σ (((j : ℤ) - (r : ℤ)) + 1) - extSigma σ₀ σ ((j : ℤ) - (r : ℤ))) /
            extSigma σ₀ σ (((j : ℤ) - (r : ℤ)) + 1) ≤
        Real.log (σ (k + 1)) - Real.log σ₀ + (r : ℝ) * Real.log 2 := fun r hr ↦ by
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hreidx : (∑ j ∈ Finset.range k,
          (extSigma σ₀ σ (((j : ℤ) - (r : ℤ)) + 1) - extSigma σ₀ σ ((j : ℤ) - (r : ℤ))) /
            extSigma σ₀ σ (((j : ℤ) - (r : ℤ)) + 1)) =
          ∑ z ∈ Finset.Icc ((-(r : ℤ)) + 1) ((k : ℤ) - (r : ℤ)),
            (extSigma σ₀ σ z - extSigma σ₀ σ (z - 1)) / extSigma σ₀ σ z :=
        Finset.sum_nbij' (fun j : ℕ ↦ (j : ℤ) + 1 - (r : ℤ))
          (fun z : ℤ ↦ (z - 1 + (r : ℤ)).toNat)
          (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun z hz ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hz; omega))
          (fun _ _ ↦ by omega)
          (fun z hz ↦ by have := Finset.mem_Icc.mp hz; omega) (fun _ _ ↦ by ring_nf)
      rw [hreidx]
      have hlog := h.sum_extSigma_sub_div_le_log (a := -(r : ℤ)) (b := (k : ℤ) - (r : ℤ))
        (by omega) (by omega)
      have htop : extSigma σ₀ σ ((k : ℤ) - (r : ℤ)) ≤ extSigma σ₀ σ ((k + 1 : ℕ) : ℤ) :=
        h.extSigma_mono (by omega) (by exact_mod_cast Nat.succ_le_succ hk)
      rw [extSigma_natCast] at htop
      have hbot : Real.log (extSigma σ₀ σ (-(r : ℤ))) = Real.log σ₀ - (r : ℝ) * Real.log 2 := by
        rw [show -(r : ℤ) = 1 - ((r + 1 : ℕ) : ℤ) by push_cast; ring,
          extSigma_neg_eq_div_pow hσ0 (by omega : 1 ≤ r + 1), Nat.add_sub_cancel,
          Real.log_div hσ₀.ne' (by positivity), Real.log_pow]
      linarith [Real.log_le_log (h.extSigma_pos (by omega)) htop]
    have hsum := Finset.sum_le_sum hr_bd
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega, ← Finset.sum_mul] at hsum
    have hcast : (∑ r ∈ Finset.Icc 1 (2 * m - 1), (r : ℝ)) =
        (m : ℝ) * ((2 * m - 1 : ℕ) : ℝ) := by
      have hnat : ∑ r ∈ Finset.Icc 1 (2 * m - 1), r = m * (2 * m - 1) := sum_Icc_self_eq hm
      simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
    rw [hcast] at hsum; exact hsum
  have hlogk : Real.log (σ k) - Real.log σ₀ ≤ Real.log (σ (k + 1)) - Real.log σ₀ :=
    sub_le_sub_right (Real.log_le_log (h.sigma_pos (by omega))
      (h.sigma_mono k.le_succ (Nat.succ_le_succ hk))) _
  have hT_sum : ∑ j ∈ Finset.range k, ‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ q₁ ≤
      (κ_D * (2 : ℝ) ^ (2 * m - 1) / σ₀ ^ q₁) * (((2 * m - 1 : ℕ) : ℝ) *
        (Real.log (σ (k + 1)) - Real.log σ₀) + ((m : ℝ) * ((2 * m - 1 : ℕ) : ℝ)) * Real.log 2) :=
    (Finset.sum_le_sum hT_bd).trans (by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hdbl (by positivity))
  have hstep1 := hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left hlogk hC1)
    (mul_le_mul_of_nonneg_left hT_sum hC2))
  linarith [h0_eq, hstep1]
/-- Lemma 3.6 (`sumsjbound`, `\label{exprsumsjbound}`, L699–756) on a finite prefix `k ≤ K`. -/
theorem IsARpApproxPrefix.sum_norm_step_pow_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h4 : HasLowerBoundedIntermDerivs f p κ_high) (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) {k : ℕ} (hk : k ≤ K) :
    ∑ j ∈ Finset.range (k + 1), ‖s j‖ ^ (p + 1) ≤
      kappaConst f p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p (x 0) +
        kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p * Real.log (σ (k + 1)) := by
  have hpfx := pfx_iff_sb h; have hσ₀ := hpfx.2.1; have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  let η : ℝ := etaStep p m σ₀ κ_high κ_B κ_C κ_p
  let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
  have hη_nn : 0 ≤ η := etaStep_nonneg p m hσ₀.le
    ((hasLowerBoundedIntermDerivs_iff f p κ_high).mp h4).1 κ_B κ_C κ_p
  have hj_le : ∀ j ∈ Finset.range (k + 1), ‖s j‖ ^ (p + 1) ≤
      (1 + (2 * η) ^ (p + 1)) * ((σ (j + 1) - σ j) / σ (j + 1)) +
        (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁ *
          (‖fderiv ℝ f (x j)‖ ^ q₁ / σ j ^ q₁) +
        (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂ *
          (approxNegCurv f p (T j) (x j) ^ q₂ / σ j ^ q₂) := fun j hj ↦ by
    have hjK : j ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk
    have hσj_pos := h.sigma_pos (Nat.le_succ_of_le hjK)
    have ht1_nn : 0 ≤ (1 + (2 * η) ^ (p + 1)) * ((σ (j + 1) - σ j) / σ (j + 1)) :=
      mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr
        (h.sigma_mono j.le_succ (Nat.succ_le_succ hjK))) (h.sigma_pos (Nat.succ_le_succ hjK)).le)
    have ht2_nn : 0 ≤ (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁ *
        (‖fderiv ℝ f (x j)‖ ^ q₁ / σ j ^ q₁) := by positivity
    have ht3_nn : 0 ≤ (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂ *
        (approxNegCurv f p (T j) (x j) ^ q₂ / σ j ^ q₂) := by
      have := approxNegCurv_nonneg f p (T j) (x j); positivity
    have hns : ‖s j‖ / 2 ≤ max η (max
        ((((p + 1).factorial : ℝ) * ‖fderiv ℝ f (x j)‖ / σ j) ^ (1 / (p : ℝ)))
        ((((p + 1).factorial : ℝ) * approxNegCurv f p (T j) (x j) / (2 * σ j)) ^
          (1 / ((p : ℝ) - 1)))) := by linarith [h.norm_step_le hp hf h4 h5 hjK]
    rcases le_max_iff.mp hns with hs1 | hs23
    · have := h.step_pow_le_of_le_two_mul hjK (by linarith : ‖s j‖ ≤ 2 * η); linarith
    · rcases le_max_iff.mp hs23 with hs2 | hs3
      · have h2 : ‖s j‖ ≤ 2 * ((((p + 1).factorial : ℝ) * ‖fderiv ℝ f (x j)‖ / σ j) ^
            (1 / (p : ℝ))) := by linarith
        have hpow := Real.rpow_le_rpow (norm_nonneg _) h2
          (by positivity : 0 ≤ ((p + 1 : ℕ) : ℝ))
        rw [Real.rpow_natCast, Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_mul (by positivity),
          show (1 / (p : ℝ)) * ((p + 1 : ℕ) : ℝ) = q₁ by dsimp [q₁]; push_cast; ring,
          Real.div_rpow (by positivity) hσj_pos.le,
          Real.mul_rpow (by positivity) (norm_nonneg _), Real.rpow_natCast] at hpow
        have hpow' : ‖s j‖ ^ (p + 1) ≤ (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁ *
            (‖fderiv ℝ f (x j)‖ ^ q₁ / σ j ^ q₁) := hpow.trans_eq (by ring)
        linarith
      · have h3 : ‖s j‖ ≤ 2 * ((((p + 1).factorial : ℝ) * approxNegCurv f p (T j) (x j) /
            (2 * σ j)) ^ (1 / ((p : ℝ) - 1))) := by linarith
        have hχ := approxNegCurv_nonneg f p (T j) (x j)
        have hpow := Real.rpow_le_rpow (norm_nonneg _) h3
          (by positivity : 0 ≤ ((p + 1 : ℕ) : ℝ))
        rw [Real.rpow_natCast, Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_mul (by positivity),
          show (1 / ((p : ℝ) - 1)) * ((p + 1 : ℕ) : ℝ) = q₂ by dsimp [q₂]; push_cast; ring,
          show ((p + 1).factorial : ℝ) * approxNegCurv f p (T j) (x j) / (2 * σ j) =
            (((p + 1).factorial : ℝ) / 2) * (approxNegCurv f p (T j) (x j) / σ j) by ring,
          Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hχ hσj_pos.le,
          Real.rpow_natCast] at hpow
        have hpow' : ‖s j‖ ^ (p + 1) ≤ (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂ *
            (approxNegCurv f p (T j) (x j) ^ q₂ / σ j ^ q₂) := hpow.trans_eq (by ring)
        linarith
  have hsum := Finset.sum_le_sum hj_le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hsum_σ := mul_le_mul_of_nonneg_left
    (sum_range_sigma_sub_div_le_log h (k := k + 1) (Nat.succ_le_succ hk))
    (by positivity : 0 ≤ 1 + (2 * η) ^ (p + 1))
  have hsum_g := mul_le_mul_of_nonneg_left (sum_grad_rpow_div_sigma_prefix_le hp hf hlip h hk)
    (by positivity : 0 ≤ (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ) ^ q₁)
  have hsum_c := mul_le_mul_of_nonneg_left (sum_neg_curv_div_sigma_le hp hf hlip h hk)
    (by positivity : 0 ≤ (2 : ℝ) ^ (p + 1) * (((p + 1).factorial : ℝ) / 2) ^ q₂)
  refine hsum.trans ((add_le_add (add_le_add hsum_σ hsum_g) hsum_c).trans_eq ?_)
  rw [kappaConst_def, kappaLog_def]; dsimp only [η, q₁, q₂]; ring
theorem IsARpApproxTrajectory.sum_norm_step_pow_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h4 : HasLowerBoundedIntermDerivs f p κ_high) (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ‖s j‖ ^ (p + 1) ≤
      kappaConst f p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p (x 0) +
        kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p * Real.log (σ (k + 1)) := by
  exact (h.isARpApproxPrefix k).sum_norm_step_pow_le hp hf hlip h4 h5 le_rfl

/-! ### Section 2: Uniform Regularization Bound `σ_k ≤ σ_max` (Lemma 3.7 & Appendix B) -/
/-- Descent coefficient `κ_a` in Appendix B (L1244) from Gratton–Jerad–Toint (2025). -/
noncomputable def kappaADesc (p : ℕ) (L_p : ℝ) : ℝ :=
  L_p / ((p + 1).factorial : ℝ) +
    ∑ i ∈ Finset.Icc 1 p, (i : ℝ) / ((i.factorial : ℝ) * ((p : ℝ) + 1))
theorem kappaADesc_def (p : ℕ) (L_p : ℝ) : kappaADesc p L_p =
    L_p / ((p + 1).factorial : ℝ) +
      ∑ i ∈ Finset.Icc 1 p, (i : ℝ) / ((i.factorial : ℝ) * ((p : ℝ) + 1)) := by rfl
theorem kappaADesc_pos {p : ℕ} (hp : 1 ≤ p) {L_p : ℝ} (hL : 0 ≤ L_p) : 0 < kappaADesc p L_p := by
  rw [kappaADesc_def]
  have h1 : 0 < ((1 : ℕ) : ℝ) / (((1 : ℕ).factorial : ℝ) * ((p : ℝ) + 1)) := by positivity
  exact add_pos_of_nonneg_of_pos (by positivity) (h1.trans_le
    (Finset.single_le_sum (f := fun i : ℕ ↦ (i : ℝ) / ((i.factorial : ℝ) * ((p : ℝ) + 1)))
      (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩)))
/-- Error coefficient `α_p` in Appendix B (L1244) from Gratton–Jerad–Toint (2025). -/
noncomputable def alphaPDesc (p : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 p, ((p : ℝ) + (i : ℝ) - 1) / ((i.factorial : ℝ) * ((p : ℝ) + 1))
theorem alphaPDesc_def (p : ℕ) : alphaPDesc p =
    ∑ i ∈ Finset.Icc 1 p, ((p : ℝ) + (i : ℝ) - 1) / ((i.factorial : ℝ) * ((p : ℝ) + 1)) := by rfl
theorem alphaPDesc_nonneg (p : ℕ) : 0 ≤ alphaPDesc p := by
  rw [alphaPDesc_def]; refine Finset.sum_nonneg fun i hi ↦ div_nonneg ?_ (by positivity)
  linarith [show (1 : ℝ) ≤ (i : ℝ) from by exact_mod_cast (Finset.mem_Icc.mp hi).1]
/-- Explicit uniform upper bound `\sigma_{\max}` on `\sigma_k` via `Real.lambertWLower`
(`\label{sigmamaxrxpr}`, Appendix B L1297). -/
noncomputable def sigmaMax {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let κ_a := kappaADesc p L_p; let α_p := alphaPDesc p; let κ_D := kappaD p m L_p κ_A κ_C
  let κ_c := kappaConst f p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p x0
  let κ_l := kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p
  let γ₁ := κ_a * κ_l + ((2 * m - 1 : ℕ) : ℝ) * κ_D * α_p * κ_l
  let γ₃ := f x0 - f_low + σ₀ / ((p + 1).factorial : ℝ) + κ_a * κ_c +
    ((2 * m - 1 : ℕ) : ℝ) * κ_D * α_p * ((m : ℝ) + κ_c)
  (-((p + 1).factorial : ℝ) * γ₁) * Real.lambertWLower
    ((-1 / (((p + 1).factorial : ℝ) * γ₁)) * Real.exp (-(γ₃ / γ₁)))
theorem sigmaMax_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C x0 =
      let κ_a := kappaADesc p L_p; let α_p := alphaPDesc p; let κ_D := kappaD p m L_p κ_A κ_C
      let κ_c := kappaConst f p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p x0
      let κ_l := kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p
      let γ₁ := κ_a * κ_l + ((2 * m - 1 : ℕ) : ℝ) * κ_D * α_p * κ_l
      let γ₃ := f x0 - f_low + σ₀ / ((p + 1).factorial : ℝ) + κ_a * κ_c +
        ((2 * m - 1 : ℕ) : ℝ) * κ_D * α_p * ((m : ℝ) + κ_c)
      (-((p + 1).factorial : ℝ) * γ₁) * Real.lambertWLower
        ((-1 / (((p + 1).factorial : ℝ) * γ₁)) * Real.exp (-(γ₃ / γ₁))) := by rfl
private lemma sum_xiSeq_le {n : ℕ} {m p : ℕ} (hm : 1 ≤ m) (s : ℕ → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : ∑ j ∈ Finset.range (k + 1), xiSeq m p s j ≤
      (m : ℝ) * ((2 * m - 1 : ℕ) : ℝ) +
        ((2 * m - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range k, ‖s j‖ ^ (p + 1) := by
  have hswap : (∑ j ∈ Finset.range (k + 1), xiSeq m p s j) = ∑ i ∈ Finset.Icc 1 (2 * m - 1),
      ∑ j ∈ Finset.range (k + 1), extStepNorm s ((j : ℤ) - (i : ℤ)) ^ (p + 1) := by
    simp only [xiSeq_def]; rw [Finset.sum_comm]
  rw [hswap]
  have hi_bd : ∀ i ∈ Finset.Icc 1 (2 * m - 1),
      ∑ j ∈ Finset.range (k + 1), extStepNorm s ((j : ℤ) - (i : ℤ)) ^ (p + 1) ≤
        (i : ℝ) + ∑ j ∈ Finset.range k, ‖s j‖ ^ (p + 1) := fun i hi ↦ by
    have hi1 := (Finset.mem_Icc.mp hi).1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (· < i)]
    have h1 : ∑ j ∈ (Finset.range (k + 1)).filter (· < i),
        extStepNorm s ((j : ℤ) - (i : ℤ)) ^ (p + 1) ≤ (i : ℝ) := by
      have heq : ∑ j ∈ (Finset.range (k + 1)).filter (· < i),
          extStepNorm s ((j : ℤ) - (i : ℤ)) ^ (p + 1) =
          (((Finset.range (k + 1)).filter (· < i)).card : ℝ) := by
        rw [Finset.sum_congr rfl fun j hj ↦ by
          have hj_lt : j < i := (Finset.mem_filter.mp hj).2
          rw [extStepNorm_of_neg s (by omega : (j : ℤ) - (i : ℤ) < 0), one_pow],
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (Finset.range (k + 1)).filter (· < i) ⊆ Finset.range i := fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      rw [heq]; exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range i)
    have h2 : ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ ¬ j < i),
        extStepNorm s ((j : ℤ) - (i : ℤ)) ^ (p + 1) ≤ ∑ j ∈ Finset.range k, ‖s j‖ ^ (p + 1) := by
      have hinj : ∑ j ∈ (Finset.range (k + 1)).filter (fun j ↦ ¬ j < i),
          extStepNorm s ((j : ℤ) - (i : ℤ)) ^ (p + 1) =
          ∑ r ∈ ((Finset.range (k + 1)).filter (fun j ↦ ¬ j < i)).image (· - i),
            ‖s r‖ ^ (p + 1) := by
        rw [Finset.sum_image (f := fun r ↦ ‖s r‖ ^ (p + 1))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_ge : i ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
          rw [show (j : ℤ) - (i : ℤ) = ((j - i : ℕ) : ℤ) by omega, extStepNorm_natCast]
        · intro a ha b hb hab
          have ha1 := not_lt.mp (Finset.mem_filter.mp ha).2
          have hb1 := not_lt.mp (Finset.mem_filter.mp hb).2; dsimp only at hab; omega
      rw [hinj]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_)
        (fun _ _ _ ↦ pow_nonneg (norm_nonneg _) _)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      have hj1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hj2 := not_lt.mp (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
    exact add_le_add h1 h2
  have hsum := Finset.sum_le_sum hi_bd
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show 2 * m - 1 + 1 - 1 = 2 * m - 1 by omega] at hsum
  have hcast : (∑ i ∈ Finset.Icc 1 (2 * m - 1), (i : ℝ)) =
      (m : ℝ) * ((2 * m - 1 : ℕ) : ℝ) := by
    have hnat : ∑ i ∈ Finset.Icc 1 (2 * m - 1), i = m * (2 * m - 1) := sum_Icc_self_eq hm
    simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
  rw [hcast] at hsum; exact hsum
/-- Lemma 3.7 (`sigmakbound`, `\label{sigmakboundexpr}`, L760–770 & Appendix B L1236–1301):
uniform bound `σ k ≤ sigmaMax ...` for `k ≤ K + 1` on a finite prefix. -/
theorem IsARpApproxPrefix.sigma_le_sigmaMax {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) (h : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K)
    {k : ℕ} (hk : k ≤ K + 1) :
    σ k ≤ sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) := by
  have hpfx := pfx_iff_sb h; have hm := hpfx.1; have hσ₀ := hpfx.2.1; have hL := hlip.1
  have hθ₁ : 0 ≤ θ₁ := by linarith [hpfx.2.2.1]
  have hθ₂ : 0 ≤ θ₂ := by linarith [hpfx.2.2.2.1]
  have hA := hpfx.2.2.2.2.1; have hB := hpfx.2.2.2.2.2.1
  have hC : 0 ≤ κ_C := by linarith [hpfx.2.2.2.2.2.2.1]
  have hhigh := ((hasLowerBoundedIntermDerivs_iff f p κ_high).mp h4).1
  suffices hsucc : ∀ k' ≤ K,
      σ (k' + 1) ≤ sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
    · exact (h.sigma_mono zero_le_one (Nat.succ_le_succ (Nat.zero_le K))).trans
        (hsucc 0 (Nat.zero_le K))
    · simpa [Nat.sub_add_cancel hk1] using hsucc (k - 1) (by omega)
  intro k' hk'
  let κ_a := kappaADesc p L_p; let α_p := alphaPDesc p; let κ_D := kappaD p m L_p κ_A κ_C
  let κ_c := kappaConst f p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p (x 0)
  let κ_l := kappaLog p m L_p σ₀ θ₁ θ₂ κ_A κ_B κ_C κ_high κ_p
  have hκa_pos := kappaADesc_pos (by omega : 1 ≤ p) hL
  have hαp_nn := alphaPDesc_nonneg p; have hκD_nn := kappaD_nonneg p m L_p hA hC
  have hκl_ge := one_le_kappaLog (p := p) (m := m) (κ_p := κ_p) hp hσ₀ hL hθ₁ hθ₂ hA hB hC hhigh
  have hdec : ∀ j ≤ k', (σ j / ((p + 1).factorial : ℝ)) * ‖s j‖ ^ (p + 1) ≤
      f (x j) - f (x (j + 1)) + κ_a * ‖s j‖ ^ (p + 1) + κ_D * α_p * xiSeq m p s j := fun j hj ↦ by
    have hjK : j ≤ K := hj.trans hk'; have hst := hpfx.2.2.2.2.2.2.2.2 j hjK
    have hstep := (isARpStep_iff _ _ _ _ _ _ _ _).mp hst.2.2.1; have hmod := hstep.1
    rw [regularizedModel_zero_right f (by omega), regularizedModel_def] at hmod
    have hgt := inexactTaylor_descent_bound_graJerToin (by omega : 1 ≤ p) hf hlip (T j) (x j) (s j)
      hmod
    rw [← hst.1] at hgt
    have hT_xi := h.norm_tensor_sub_pow_le_xiSeq hf hlip hjK
    calc (σ j / ((p + 1).factorial : ℝ)) * ‖s j‖ ^ (p + 1)
        ≤ f (x j) - f (x (j + 1)) + κ_a * ‖s j‖ ^ (p + 1) +
            α_p * ‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) := hgt
      _ ≤ f (x j) - f (x (j + 1)) + κ_a * ‖s j‖ ^ (p + 1) + α_p * (κ_D * xiSeq m p s j) := by
            linarith [mul_le_mul_of_nonneg_left hT_xi hαp_nn]
      _ = _ := by ring
  have hsum_dec : (σ (k' + 1) - σ₀) / ((p + 1).factorial : ℝ) ≤
      (f (x 0) - f_low) + κ_a * ∑ j ∈ Finset.range (k' + 1), ‖s j‖ ^ (p + 1) +
        κ_D * α_p * ∑ j ∈ Finset.range (k' + 1), xiSeq m p s j := by
    have htel : ∑ j ∈ Finset.range (k' + 1), (σ j / ((p + 1).factorial : ℝ)) * ‖s j‖ ^ (p + 1) =
        (σ (k' + 1) - σ₀) / ((p + 1).factorial : ℝ) := by
      have h1 : ∀ j ∈ Finset.range (k' + 1),
          (σ j / ((p + 1).factorial : ℝ)) * ‖s j‖ ^ (p + 1) =
            (σ (j + 1) - σ j) / ((p + 1).factorial : ℝ) := fun j hj ↦ by
        rw [(hpfx.2.2.2.2.2.2.2.2 j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk')).2.1]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_range_sub σ (k' + 1),
        hpfx.2.2.2.2.2.2.2.1]
    have hftel : ∑ j ∈ Finset.range (k' + 1), (f (x j) - f (x (j + 1))) ≤ f (x 0) - f_low := by
      rw [Finset.sum_range_sub' (fun j ↦ f (x j)) (k' + 1)]; linarith [h2 (x (k' + 1))]
    have hs := Finset.sum_le_sum fun j hj ↦ hdec j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [htel, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      at hs; linarith
  have hs_all := h.sum_norm_step_pow_le hp hf hlip h4 h5 hk'
  have hs_prev : ∑ j ∈ Finset.range k', ‖s j‖ ^ (p + 1) ≤ κ_c + κ_l * Real.log (σ (k' + 1)) := by
    have hκl_nn : 0 ≤ κ_l := by dsimp [κ_l]; linarith
    cases k' with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (kappaConst_add_kappaLog_mul_log_nonneg f hσ₀ hA hC (x 0)).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Real.log_le_log hσ₀ (h.sigma_ge_init (by omega))) hκl_nn))
    | succ k'' =>
      exact (h.sum_norm_step_pow_le hp hf hlip h4 h5 (k := k'') (by omega)).trans (add_le_add
        le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log (h.sigma_pos (by omega))
          (h.sigma_mono (k'' + 1).le_succ (Nat.succ_le_succ hk'))) hκl_nn))
  have hxi_all := (sum_xiSeq_le hm s k').trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs_prev (Nat.cast_nonneg (2 * m - 1))))
  let γ₁ := κ_a * κ_l + ((2 * m - 1 : ℕ) : ℝ) * κ_D * α_p * κ_l
  let γ₂ : ℝ := -(1 / ((p + 1).factorial : ℝ))
  let γ₃ := f (x 0) - f_low + σ₀ / ((p + 1).factorial : ℝ) + κ_a * κ_c +
    ((2 * m - 1 : ℕ) : ℝ) * κ_D * α_p * ((m : ℝ) + κ_c)
  have hγ₁ : 0 < γ₁ := by
    dsimp [γ₁]; nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (2 * m - 1))
      (mul_nonneg hκD_nn hαp_nn)) (by linarith : 0 ≤ κ_l)]
  have hγ₂ : γ₂ < 0 := by dsimp [γ₂]; norm_num; positivity
  have hineq : 0 ≤ γ₁ * Real.log (σ (k' + 1)) + γ₂ * σ (k' + 1) + γ₃ := by
    have h1 := mul_le_mul_of_nonneg_left hs_all hκa_pos.le
    have h2 := mul_le_mul_of_nonneg_left hxi_all (mul_nonneg hκD_nn hαp_nn)
    have hfac_eq : (σ (k' + 1) - σ₀) / ((p + 1).factorial : ℝ) =
        -(γ₂ * σ (k' + 1)) - σ₀ / ((p + 1).factorial : ℝ) := by dsimp only [γ₂]; ring
    rw [hfac_eq] at hsum_dec; dsimp only [γ₁, γ₃]; linarith
  have hW := (le_div_mul_lambertWLower_of_log_ineq hγ₁ hγ₂
    (h.sigma_pos (Nat.succ_le_succ hk')) hineq).2
  have hdiv1 : γ₁ / γ₂ = -((p + 1).factorial : ℝ) * γ₁ := by
    dsimp [γ₂]; rw [div_neg, div_div_eq_mul_div, div_one, neg_mul, mul_comm]
  have hdiv2 : γ₂ / γ₁ = -1 / (((p + 1).factorial : ℝ) * γ₁) := by
    dsimp [γ₂]; field_simp [hγ₁.ne', (by positivity : ((p + 1).factorial : ℝ) ≠ 0)]
  rw [hdiv1, hdiv2] at hW; rw [sigmaMax_def]; exact hW
theorem IsARpApproxTrajectory.sigma_le_sigmaMax {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p)
    (h : IsARpApproxTrajectory f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ) (k : ℕ) :
    σ k ≤ sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) := by
  exact (h.isARpApproxPrefix k).sigma_le_sigmaMax hp hf h2 hlip h4 h5 (Nat.le_succ k)
end Papers.arxiv_2509_07580
