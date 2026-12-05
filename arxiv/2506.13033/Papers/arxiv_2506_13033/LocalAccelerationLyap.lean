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

public import Papers.arxiv_2506_13033.LocalPerturbation
public import Papers.arxiv_2506_13033.QuadraticAcceleration

/-!
# Perturbed Block-Diagonal Lyapunov Contraction (`\label{thm:la}`, `\alpha_H = 1`)

Perturbed block-diagonal Lyapunov contraction lemmas and `localAccSigma` multiplier for the
locally Lipschitz Hessian (`\alpha_H = 1`) local acceleration analysis (`arXiv:2506.13033v3`)
under standard Lean axioms:

- `modeState_perturbed_lyap_const_seg`: perturbed Lyapunov contraction along a constant-`mEst`
  segment `[p, q]`.
- `modeState_perturbed_lyap_at_most_one_switch`: perturbed Lyapunov contraction across a segment
  `[a, b]` containing at most one downward switch of `mEst`.
- `localAccSigma` and `two_mul_quadSigma_le_localAccSigma`: condition-number multiplier
  `\sigma(\gamma)` depending solely on `\gamma`.
-/

namespace Papers.arxiv_2506_13033

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

public section

noncomputable section

/-! ### Perturbed Block-Diagonal Lyapunov Contraction -/

private lemma sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  have hA_nn : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hcross_nn : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (hb i hi)
  have hcross_le : ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ i ∈ s, b i ^ 2) := by
    rw [← Real.sqrt_mul hA_nn]
    exact (Real.sqrt_sq hcross_nn).symm.trans_le (Real.sqrt_le_sqrt hcs)
  have hsq_le : ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
    have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
        (∑ i ∈ s, a i ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, b i ^ 2) := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [hexp, add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    linarith
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Perturbed block-diagonal Lyapunov contraction along a constant-`mEst` segment `[p, q]` under
local Hessian Lipschitz continuity. -/
lemma modeState_perturbed_lyap_const_seg {d : ℕ} {L m LBar L_H ε_H r δ r₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hSym : (hessianOp f (minimizer f)).toLinearMap.IsSymmetric) (hLBar : 0 < LBar)
    (hLH : 0 < L_H) (hεH : 0 < ε_H)
    (hlip : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - minimizer f‖ ≤ ε_H →
      DifferentiableAt ℝ (∇ f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hm_pos : ∀ t, 0 < mEst t) (hm_le : ∀ t, mEst t ≤ LBar)
    (hr_half : 1 / 2 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr₁_lt : (1 + δ) * r < r₂) (hr₂_le1 : r₂ ≤ 1)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hconst : ∀ k ∈ Finset.Ico p q, mEst k = mEst p)
    (hρ : p < q →
      ∀ i : Fin d, nagSpectralRadius LBar (mEst p) (hessianEigenvalues f (minimizer f) i) ≤ r)
    (hsmall : Real.sqrt (416 / δ ^ 3) *
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i p)) ≤
      min ε_H ((r₂ - (1 + δ) * r) / (Real.sqrt (416 / δ ^ 3) * (2 * L_H / LBar)))) :
    Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i q)) ≤
      Real.sqrt (416 / δ ^ 3) * r₂ ^ (q - p) *
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i p)) := by
  set xStar := minimizer f
  set cP := 416 / δ ^ 3
  have hcP_ge1 : 1 ≤ cP := by
    dsimp [cP]; rw [one_le_div (pow_pos hδ0 3)]
    have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1; linarith
  have hcP_pos : 0 < cP := zero_lt_one.trans_le hcP_ge1
  have hsqcP_ge1 : 1 ≤ Real.sqrt cP := Real.one_le_sqrt.mpr hcP_ge1
  have hsqcP_pos : 0 < Real.sqrt cP := zero_lt_one.trans_le hsqcP_ge1
  have hr₁_pos : 0 < (1 + δ) * r := by nlinarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, mul_one]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hsqcP_ge1
  · set V : Fin d → (Fin 2 → ℝ) → ℝ :=
      fun i v ↦ modeLyapVal LBar (mEst p) (hessianEigenvalues f xStar i) r δ v
    have hV_prop : ∀ i : Fin d,
        (∀ v, modeNormSq v ≤ V i v) ∧
        (∀ v, V i v ≤ cP * modeNormSq v) ∧
        (∀ v, V i (companionMat LBar (mEst p) (hessianEigenvalues f xStar i) *ᵥ v) ≤
          ((1 + δ) * r) ^ 2 * V i v) ∧
        (∀ u w, Real.sqrt (V i (u + w)) ≤ Real.sqrt (V i u) + Real.sqrt (V i w)) := fun i ↦ by
      obtain ⟨hlb, hub, _, hcontr, htri⟩ :=
        modeLyapVal_properties (hρ hlt i) hr_half hr_one hδ0 hδ1
      exact ⟨hlb, hub, hcontr, htri⟩
    set R : ℕ → ℝ := fun k ↦ Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i k))
    set W : ℕ → ℝ := fun k ↦ Real.sqrt (∑ i : Fin d, V i (modeState f xStar x i k))
    have hR_le_W : ∀ k : ℕ, R k ≤ W k := fun k ↦
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ (hV_prop i).1 _)
    have hW_le_R : ∀ k : ℕ, W k ≤ Real.sqrt cP * R k := fun k ↦ by
      have hsum : ∑ i : Fin d, V i (modeState f xStar x i k) ≤
          cP * ∑ i : Fin d, modeNormSq (modeState f xStar x i k) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hV_prop i).2.1 _
      exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_mul hcP_pos.le _)
    set B_seg := min ε_H ((r₂ - (1 + δ) * r) / (Real.sqrt cP * (2 * L_H / LBar)))
    have hWp_le_B : W p ≤ B_seg := (hW_le_R p).trans hsmall
    have hiter : ∀ n : ℕ, p + n ≤ q → W (p + n) ≤ r₂ ^ n * W p := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hpn1
        set k := p + n
        have hk_mem : k ∈ Finset.Ico p q := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hk1 : 1 ≤ k := by omega
        have hWk_le : W k ≤ r₂ ^ n * W p := ih (by omega)
        have hRk_le_B : R k ≤ B_seg := by
          have hr2n : r₂ ^ n ≤ 1 := pow_le_one₀ hr₂_pos.le hr₂_le1
          exact (hR_le_W k).trans
            (hWk_le.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hr2n).trans hWp_le_B))
        have hRk_le_εH : R k ≤ ε_H := hRk_le_B.trans (min_le_left _ _)
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk1
        have hRk_sq : R k ^ 2 = ‖x (k - 1) - xStar‖ ^ 2 + ‖x k - xStar‖ ^ 2 := by
          have hnn : 0 ≤ ∑ i : Fin d, modeNormSq (modeState f xStar x i k) :=
            Finset.sum_nonneg fun _ _ ↦ modeNormSq_nonneg _
          dsimp [R]; rw [Real.sq_sqrt hnn, hj, Nat.add_sub_cancel, sum_modeNormSq_modeState_succ]
        have hxk_le : ‖x k - xStar‖ ≤ ε_H := by
          have hsq : ‖x k - xStar‖ ^ 2 ≤ R k ^ 2 := by linarith [sq_nonneg ‖x (k - 1) - xStar‖]
          exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
            ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))).trans hRk_le_εH
        have hxkm_le : ‖x (k - 1) - xStar‖ ≤ ε_H := by
          have hsq : ‖x (k - 1) - xStar‖ ^ 2 ≤ R k ^ 2 := by linarith [sq_nonneg ‖x k - xStar‖]
          exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
            ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))).trans hRk_le_εH
        have hpert_norm : ‖modePertVec f LBar xStar x mEst k‖ ≤ (2 * L_H / LBar) * R k ^ 2 := by
          rw [hRk_sq]
          exact norm_modePertVec_le hf hLBar hLH.le hεH.le hlip (hm_pos k) (hm_le k) hxk_le hxkm_le
        set e : Fin d → Fin 2 → ℝ :=
          fun i ↦ ![0, eigenCoord f xStar (modePertVec f LBar xStar x mEst k) i]
        set g : Fin d → Fin 2 → ℝ :=
          fun i ↦ companionMat LBar (mEst p) (hessianEigenvalues f xStar i) *ᵥ
            modeState f xStar x i k
        have hW_step : W (k + 1) ≤
            Real.sqrt (∑ i : Fin d, V i (g i)) + Real.sqrt (∑ i : Fin d, V i (e i)) := by
          have hterm : ∀ i : Fin d,
              V i (modeState f xStar x i (k + 1)) ≤
                (Real.sqrt (V i (g i)) + Real.sqrt (V i (e i))) ^ 2 := fun i ↦ by
            have hrec := modeState_succ_eq_companionMat_add hSym LBar hy_step hx_step i hk1
            rw [hconst k hk_mem] at hrec
            have htri := (hV_prop i).2.2.2 (g i) (e i)
            rw [← hrec] at htri
            have hVi_nn : 0 ≤ V i (modeState f xStar x i (k + 1)) :=
              (modeNormSq_nonneg _).trans ((hV_prop i).1 _)
            rw [← Real.sq_sqrt hVi_nn]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
          have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
          have hmink := sqrt_sum_sq_add_le Finset.univ
            (a := fun i ↦ Real.sqrt (V i (g i))) (b := fun i ↦ Real.sqrt (V i (e i)))
            (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
          have hsqA : ∀ i : Fin d, Real.sqrt (V i (g i)) ^ 2 = V i (g i) := fun i ↦
            Real.sq_sqrt ((modeNormSq_nonneg _).trans ((hV_prop i).1 _))
          have hsqB : ∀ i : Fin d, Real.sqrt (V i (e i)) ^ 2 = V i (e i) := fun i ↦
            Real.sq_sqrt ((modeNormSq_nonneg _).trans ((hV_prop i).1 _))
          simp_rw [hsqA, hsqB] at hmink
          exact (Real.sqrt_le_sqrt hsum_le).trans hmink
        have hterm1 : Real.sqrt (∑ i : Fin d, V i (g i)) ≤ ((1 + δ) * r) * W k := by
          have hsum : ∑ i : Fin d, V i (g i) ≤
              ((1 + δ) * r) ^ 2 * ∑ i : Fin d, V i (modeState f xStar x i k) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hV_prop i).2.2.1 _
          exact (Real.sqrt_le_sqrt hsum).trans_eq
            (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr₁_pos.le])
        have hterm2 : Real.sqrt (∑ i : Fin d, V i (e i)) ≤ (r₂ - (1 + δ) * r) * W k := by
          have hsum_e : ∑ i : Fin d, V i (e i) ≤
              cP * ‖modePertVec f LBar xStar x mEst k‖ ^ 2 := by
            calc
              ∑ i : Fin d, V i (e i) ≤ ∑ i : Fin d, cP * modeNormSq (e i) :=
                Finset.sum_le_sum fun i _ ↦ (hV_prop i).2.1 _
              _ = cP * ∑ i : Fin d,
                    eigenCoord f xStar (modePertVec f LBar xStar x mEst k) i ^ 2 := by
                rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _
                simp [e, modeNormSq_apply]
              _ = cP * ‖modePertVec f LBar xStar x mEst k‖ ^ 2 := by
                rw [sum_eigenCoord_sq_eq_norm_sq]
          have hsqrt_e : Real.sqrt (∑ i : Fin d, V i (e i)) ≤
              Real.sqrt cP * ‖modePertVec f LBar xStar x mEst k‖ :=
            (Real.sqrt_le_sqrt hsum_e).trans_eq
              (by rw [Real.sqrt_mul hcP_pos.le, Real.sqrt_sq (norm_nonneg _)])
          have hcoef_le : Real.sqrt cP * (2 * L_H / LBar) * R k ≤ r₂ - (1 + δ) * r := by
            have hB_le : B_seg ≤ (r₂ - (1 + δ) * r) / (Real.sqrt cP * (2 * L_H / LBar)) :=
              min_le_right _ _
            have hden_pos : 0 < Real.sqrt cP * (2 * L_H / LBar) := by positivity
            have h1 := (le_div_iff₀' hden_pos).mp (hRk_le_B.trans hB_le)
            linarith
          calc
            Real.sqrt (∑ i : Fin d, V i (e i)) ≤
                Real.sqrt cP * ((2 * L_H / LBar) * R k ^ 2) :=
              hsqrt_e.trans (mul_le_mul_of_nonneg_left hpert_norm hsqcP_pos.le)
            _ = (Real.sqrt cP * (2 * L_H / LBar) * R k) * R k := by ring
            _ ≤ (r₂ - (1 + δ) * r) * W k :=
              mul_le_mul hcoef_le (hR_le_W k) (Real.sqrt_nonneg _) (by linarith)
        have hstep_r2 : W (k + 1) ≤ r₂ * W k := by linarith
        rw [Nat.add_succ, pow_succ', mul_assoc]
        exact hstep_r2.trans (mul_le_mul_of_nonneg_left hWk_le hr₂_pos.le)
    have hWq := hiter (q - p) (by omega)
    rw [Nat.add_sub_of_le hpq] at hWq
    calc
      R q ≤ W q := hR_le_W q
      _ ≤ r₂ ^ (q - p) * W p := hWq
      _ ≤ r₂ ^ (q - p) * (Real.sqrt cP * R p) :=
        mul_le_mul_of_nonneg_left (hW_le_R p) (pow_nonneg hr₂_pos.le _)
      _ = Real.sqrt cP * r₂ ^ (q - p) * R p := by ring

/-- Perturbed block-diagonal Lyapunov contraction across a segment `[a, b]` containing at most one
downward switch of `mEst` under local Hessian Lipschitz continuity. -/
lemma modeState_perturbed_lyap_at_most_one_switch {d : ℕ} {L m LBar L_H ε_H r δ r₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hSym : (hessianOp f (minimizer f)).toLinearMap.IsSymmetric) (hLBar : 0 < LBar)
    (hLH : 0 < L_H) (hεH : 0 < ε_H)
    (hlip : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - minimizer f‖ ≤ ε_H →
      DifferentiableAt ℝ (∇ f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ}
    (hy_step : ∀ t, y (t + 1) = nagFreeDescentStep f LBar (x t))
    (hx_step : ∀ t, x (t + 1) = nagFreeExtrapStep LBar (mEst t) (y (t + 1)) (y t))
    (hant : Antitone mEst) (hm_pos : ∀ t, 0 < mEst t) (hm_le : ∀ t, mEst t ≤ LBar)
    (hr_half : 1 / 2 ≤ r) (hr_one : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr₁_lt : (1 + δ) * r < r₂) (hr₂_le1 : r₂ ≤ 1)
    {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b)
    (hρ : ∀ k ∈ Finset.Ico a b, ∀ i : Fin d,
      nagSpectralRadius LBar (mEst k) (hessianEigenvalues f (minimizer f) i) ≤ r)
    (hone_sw : ∀ k₁ k₂ : ℕ, a ≤ k₁ → k₁ < k₂ →
      mEst (k₁ + 1) < mEst k₁ → ¬ (mEst (k₂ + 1) < mEst k₂))
    (hsmall : (416 / δ ^ 3) *
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i a)) ≤
      min ε_H ((r₂ - (1 + δ) * r) / (Real.sqrt (416 / δ ^ 3) * (2 * L_H / LBar)))) :
    Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i b)) ≤
      (416 / δ ^ 3) * r₂ ^ (b - a) *
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f (minimizer f) x i a)) := by
  classical
  set xStar := minimizer f
  set cP := 416 / δ ^ 3
  have hcP_ge1 : 1 ≤ cP := by
    dsimp [cP]; rw [one_le_div (pow_pos hδ0 3)]
    have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1; linarith
  have hcP_pos : 0 < cP := zero_lt_one.trans_le hcP_ge1
  have hsqcP_ge1 : 1 ≤ Real.sqrt cP := Real.one_le_sqrt.mpr hcP_ge1
  have hsqcP_le : Real.sqrt cP ≤ cP := by
    calc Real.sqrt cP = 1 * Real.sqrt cP := (one_mul _).symm
      _ ≤ Real.sqrt cP * Real.sqrt cP := mul_le_mul_of_nonneg_right hsqcP_ge1 (Real.sqrt_nonneg _)
      _ = cP := Real.mul_self_sqrt hcP_pos.le
  have hr₂_pos : 0 < r₂ := (by nlinarith : (0 : ℝ) < (1 + δ) * r).trans hr₁_lt
  have hsmall_a : Real.sqrt cP *
      Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i a)) ≤
      min ε_H ((r₂ - (1 + δ) * r) / (Real.sqrt cP * (2 * L_H / LBar))) :=
    (mul_le_mul_of_nonneg_right hsqcP_le (Real.sqrt_nonneg _)).trans hsmall
  have hno_sw_const : ∀ p q : ℕ, p ≤ q →
      (∀ k ∈ Finset.Ico p q, k + 1 < q → ¬ (mEst (k + 1) < mEst k)) →
      ∀ k ∈ Finset.Ico p q, mEst k = mEst p := by
    intro p q _ hno
    have haux : ∀ k, p ≤ k → k < q → mEst k = mEst p := by
      intro k hpk; induction k, hpk using Nat.le_induction with
      | base => intro _; rfl
      | succ k hpk ih =>
        intro hk1
        have hnot := hno k (Finset.mem_Ico.mpr ⟨hpk, by omega⟩) hk1
        exact (le_antisymm (hant (Nat.le_succ k)) (not_lt.mp hnot)).trans (ih (by omega))
    exact fun k hk ↦ haux k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  set Sw := (Finset.Ico a b).filter (fun k ↦ k + 1 < b ∧ mEst (k + 1) < mEst k)
  by_cases hSw : Sw.Nonempty
  · set s := Sw.min' hSw
    have hs_mem : s ∈ Sw := Finset.min'_mem Sw hSw
    obtain ⟨h1_mem, hs1_lt_b, hs_drop⟩ := Finset.mem_filter.mp hs_mem
    have hs_ico := Finset.mem_Ico.mp h1_mem
    have hconst1 : ∀ k ∈ Finset.Ico a (s + 1), mEst k = mEst a := by
      refine hno_sw_const a (s + 1) (by omega) fun k hk hk1 hlt ↦ ?_
      have hk_in : k ∈ Sw := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1, by omega⟩, ⟨by omega, hlt⟩⟩
      have := Finset.min'_le Sw k hk_in; omega
    have hconst2 : ∀ k ∈ Finset.Ico (s + 1) b, mEst k = mEst (s + 1) := by
      refine hno_sw_const (s + 1) b (by omega) fun k hk _ hlt ↦ ?_
      have hk_lo := (Finset.mem_Ico.mp hk).1
      exact hone_sw s k hs_ico.1 (by omega) hs_drop hlt
    have hseg1 := modeState_perturbed_lyap_const_seg hf hSym hLBar hLH hεH hlip hy_step hx_step
      hm_pos hm_le hr_half hr_one hδ0 hδ1 hr₁_lt hr₂_le1 ha1 (by omega : a ≤ s + 1) hconst1
      (fun _ i ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) i) hsmall_a
    have hsmall_s1 : Real.sqrt cP *
        Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i (s + 1))) ≤
        min ε_H ((r₂ - (1 + δ) * r) / (Real.sqrt cP * (2 * L_H / LBar))) := by
      have hpow1 : r₂ ^ (s + 1 - a) ≤ 1 := pow_le_one₀ hr₂_pos.le hr₂_le1
      calc
        Real.sqrt cP * Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i (s + 1))) ≤
            Real.sqrt cP * (Real.sqrt cP * r₂ ^ (s + 1 - a) *
              Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i a))) :=
          mul_le_mul_of_nonneg_left hseg1 (Real.sqrt_nonneg _)
        _ = cP * r₂ ^ (s + 1 - a) *
              Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i a)) := by
          rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hcP_pos.le]
        _ ≤ cP * Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i a)) := by
          have := mul_le_mul_of_nonneg_left hpow1 hcP_pos.le
          rw [mul_one] at this
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        _ ≤ _ := hsmall
    have hseg2 := modeState_perturbed_lyap_const_seg hf hSym hLBar hLH hεH hlip hy_step hx_step
      hm_pos hm_le hr_half hr_one hδ0 hδ1 hr₁_lt hr₂_le1 (by omega : 1 ≤ s + 1)
      (by omega : s + 1 ≤ b) hconst2
      (fun _ i ↦ hρ (s + 1) (Finset.mem_Ico.mpr ⟨by omega, hs1_lt_b⟩) i) hsmall_s1
    have hpow_split : r₂ ^ (b - (s + 1)) * r₂ ^ (s + 1 - a) = r₂ ^ (b - a) := by
      rw [← pow_add]; congr 1; omega
    calc
      Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i b)) ≤
          Real.sqrt cP * r₂ ^ (b - (s + 1)) *
            (Real.sqrt cP * r₂ ^ (s + 1 - a) *
              Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i a))) :=
        hseg2.trans (mul_le_mul_of_nonneg_left hseg1 (by positivity))
      _ = (Real.sqrt cP * Real.sqrt cP) * (r₂ ^ (b - (s + 1)) * r₂ ^ (s + 1 - a)) *
            Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i a)) := by ring
      _ = cP * r₂ ^ (b - a) *
            Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i a)) := by
        rw [Real.mul_self_sqrt hcP_pos.le, hpow_split]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSw
    have hconst : ∀ k ∈ Finset.Ico a b, mEst k = mEst a := by
      refine hno_sw_const a b hab fun k hk hk1 hlt ↦ ?_
      have hk_in : k ∈ Sw := Finset.mem_filter.mpr ⟨hk, ⟨hk1, hlt⟩⟩
      rw [hSw] at hk_in; exact Finset.notMem_empty k hk_in
    have hseg := modeState_perturbed_lyap_const_seg hf hSym hLBar hLH hεH hlip hy_step hx_step
      hm_pos hm_le hr_half hr_one hδ0 hδ1 hr₁_lt hr₂_le1 ha1 hab hconst
      (fun hlt i ↦ hρ a (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩) i) hsmall_a
    exact hseg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsqcP_le (pow_nonneg hr₂_pos.le _)) (Real.sqrt_nonneg _))

/-! ### Local Acceleration Multiplier -/

/-- Condition-number multiplier `\sigma(\gamma)` for local acceleration,
depending solely on `\gamma`. -/
def localAccSigma (γ : ℝ) : ℝ :=
  2 * max γ (max (1 + 2 * (1 / 2 : ℝ) + 2 * Real.sqrt ((1 / 2 : ℝ) * (1 + 1 / 2)))
    (sSup (sigmaPhi (1 / 4) (1 / 5) '' Ici (6 / 5))))

theorem localAccSigma_def (γ : ℝ) :
    localAccSigma γ =
      2 * max γ (max (1 + 2 * (1 / 2 : ℝ) + 2 * Real.sqrt ((1 / 2 : ℝ) * (1 + 1 / 2)))
        (sSup (sigmaPhi (1 / 4) (1 / 5) '' Ici (6 / 5)))) := by rfl

/-- `2 * quadSigma γ (1 / 2) (1 / 4) κBar ≤ localAccSigma γ` for all `κBar ≥ 6 / 5`. -/
theorem two_mul_quadSigma_le_localAccSigma (γ : ℝ) {κBar : ℝ} (hκ : 6 / 5 ≤ κBar) :
    2 * quadSigma γ (1 / 2) (1 / 4) κBar ≤ localAccSigma γ := by
  rw [quadSigma_def, localAccSigma_def]
  have hδl : (1 + (1 / 2 : ℝ)) / (1 + (1 / 4 : ℝ)) - 1 = 1 / 5 := by norm_num
  rw [hδl]
  have hbdd : BddAbove (sigmaPhi (1 / 4) (1 / 5) '' Ici (6 / 5)) := by
    rw [show (6 / 5 : ℝ) = 1 + 1 / 5 by norm_num]
    exact bddAbove_sigmaPhi (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 5)
  have hmem : sigmaPhi (1 / 4) (1 / 5) κBar ∈ sigmaPhi (1 / 4) (1 / 5) '' Ici (6 / 5) :=
    ⟨κBar, hκ, rfl⟩
  have hle : sigmaPhi (1 / 4) (1 / 5) κBar ≤ sSup (sigmaPhi (1 / 4) (1 / 5) '' Ici (6 / 5)) :=
    le_csSup hbdd hmem
  gcongr

end

end

end Papers.arxiv_2506_13033
