module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_17314.CSPAlgQuadStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale, Word-Width, and Running-Time Bounds for Theorem 4.3(2)

Provides the arithmetic scale, word-width (`quad_fit_bounds`), and asymptotic running-time
(`quad_time_bound`) bounds used to certify `quadMaxCSPProg` in `CSPAlgQuad`.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-- Starting odd-memory address for the quadratic Word-RAM solver workspace. -/
@[expose] def quadOddStart {F : ConstraintFamily} (Φ : CSPInstance F) : ℕ :=
  2 * ((encodeCSPInstance Φ).length + 1 + 2 * (Φ.n + 1) ^ 2) + 1

/-- Constant factor bounding every workspace address and counter of `quadMaxCSPProg`. -/
@[expose] def quadCFitBig (F : ConstraintFamily) (k K_mm : ℕ) : ℕ :=
  let R_max := familyMaxArity F
  (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * 4 ^ k +
    (K_mm + 1) * 2 ^ (k + 4) + 500 * (k + 1) ^ 2 * (F.length + 1) + 1000

/-- Explicit formula for `quadCFitBig`. -/
theorem quadCFitBig_eq (F : ConstraintFamily) (k K_mm : ℕ) :
    quadCFitBig F k K_mm =
      (4 ^ familyMaxArity F + familyMaxArity F + F.length + 200) * 64 * (k + 1) ^ 2 *
        2 ^ k * 4 ^ k +
      (K_mm + 1) * 2 ^ (k + 4) + 500 * (k + 1) ^ 2 * (F.length + 1) + 1000 := rfl

/-- Per-iteration work constant for `quadMaxCSPProg`. -/
@[expose] def quadCIterConst (k r_mm K_mm : ℕ) : ℕ :=
  let C_in := 12 * k * k + 2 * k + 65
  (12 * k * k + 2 * k + 90) * 8 + 2 * k + 120 + r_mm + 11 * K_mm + 44 +
    (C_in + 2 * k + 30 + 10) + 76 + 150 + 30

/-- Initialization step-count constant for `quadMaxCSPProg`. -/
@[expose] def quadKInit (F : ConstraintFamily) (k : ℕ) : ℕ :=
  let R_max := familyMaxArity F
  let W := max R_max 2
  let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 24
  let C_p1 := 2 ^ R_max * T_sub + 12 * F.length + 30
  let T_s := 12 * (k + k * k) + 5 * k + 90
  C_p1 * (F.length + 1) + 300 * (F.length + 1) + 12 +
    T_s * (3 * 2 ^ k + 3) + 20 * (6 * (k + k * k) * 16 * (F.length + 1) + 9) +
    84 * (3 * 2 ^ k) + 5 * k + 500

/-- `quadKInit F k` is at least `300 * (F.length + 1) + 500`. -/
theorem quadKInit_ge (F : ConstraintFamily) (k : ℕ) :
    300 * (F.length + 1) + 500 ≤ quadKInit F k := by
  dsimp only [quadKInit]; omega

/-- Main-loop step-count constant for `quadMaxCSPProg`. -/
@[expose] noncomputable def quadKLoop (F : ConstraintFamily) (k r_mm K_mm : ℕ) (γ' γ₁ : ℝ) : ℕ :=
  quadCIterConst k r_mm K_mm * (12 * 2 ^ k * quadNumTriples F k) *
    (⌈(2 : ℝ) ^ γ₁ / ((γ₁ - γ') * Real.log 2)⌉₊ + 1)

/-- Word-width and fit inequalities for all sub-instances and workspace values of
`quadMaxCSPProg`. -/
theorem quad_fit_bounds {F : ConstraintFamily} {k w D P kW_mm K_mm M : ℕ} {γ' γ₁ : ℝ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (time_mm : RectMatMulInstance → ℕ → ℕ)
    (hD2 : 2 ≤ D) (hP_eq : P = 2 ^ D) (hDprev : 2 ^ (D - 1) < x.inst.n)
    (hS_ge3 : 3 ≤ x.inst.scale) (hγ'_lt_γ₁ : γ' < γ₁) (hγ₁_le_k1 : γ₁ ≤ ((k + 1 : ℕ) : ℝ))
    (hw_sub_base : logWidth ((max kW_mm 3) * (2 * k + 2) + 1) x.inst.scale ≤ w)
    (hK_mm_bd : ∀ (n : ℕ) (M : RectMatMulInstance) (w : ℕ), 1 ≤ n →
      M.p ≤ 2 * n ^ quadA1 k → M.q ≤ 2 * n ^ quadA2 k → M.r ≤ 2 * n ^ quadA3 k →
      logWidth kW_mm M.scale ≤ w → (time_mm M w : ℝ) ≤ (K_mm : ℝ) * (n : ℝ) ^ γ')
    (hfit_big : Fits w (quadCFitBig F k K_mm * x.inst.scale ^ (k + 1)))
    (hinv_M : ∀ t ≤ M, QuadSimInv x D P k (quadOddStart x.inst) hk mem0
      (quadSimRun x.inst D P k (quadOddStart x.inst) hk mem0 t))
    (hct_M : ∀ t < M,
      (quadSimRun x.inst D P k (quadOddStart x.inst) hk mem0 t).ctrl.cont = 1) :
    let Φ := x.inst; let n := Φ.n; let m := Φ.constraints.length
    let oddStart := quadOddStart Φ
    let sl := mkQuadSlots n m P k
    let oddLogBase := oddStart + 2 * sl.totalSlots
    let run := quadSimRun Φ D P k oddStart hk mem0
    let childOf (t : ℕ) :=
      quadChildBoxOf k ((run t).prevBoxes.getD (run t).ctrl.bIdx (0, 0, 0)) (run t).ctrl.cIdx
    let matOf (t : ℕ) :=
      quadChildMat Φ P k oddStart hk mem0 (childOf t) (run t).ctrl.sNext
        (run t).ctrl.w12 (run t).ctrl.w23
    (∀ t < M, logWidth kW_mm (matOf t).scale ≤ w - 1 ∧
        InputFits (w - 1) (encodeRectMatMul (matOf t))) ∧
      (∀ t < M, (time_mm (matOf t) (w - 1) : ℝ) ≤ (K_mm : ℝ) * ((run t).ctrl.sNext : ℝ) ^ γ') ∧
      Fits w (oddStart + 2 * sl.totalSlots + 4 * (n + 1) ^ 2 +
        16 * m + 2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
        2 * quadNodeShift m (quadA3 k) + 32 * k * k * F.length + 16 * k * k * m +
        quadW12Max F k + quadW23Max F k + quadW13Max F k +
        10 * P ^ k + 3 * P + D + 2 ^ k + 100) ∧
      (∀ t < M, Fits w (oddLogBase + 2 * time_mm (matOf t) (w - 1) + 2)) ∧
      (∀ t < M, Fits w (2 * (encodeRectMatMul (matOf t)).length + 2)) := by
  intro Φ n m oddStart sl oddLogBase run childOf matOf
  have hS3 : 3 ≤ Φ.scale := hS_ge3
  have hDp : 2 ^ (D - 1) < n := hDprev
  let R_max := familyMaxArity F
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let e_sub := 2 * k + 2
  have hbb : ∀ v ≤ quadCFitBig F k K_mm * Φ.scale ^ (k + 1), Fits w v :=
    fun _ hv ↦ hfit_big.of_le hv
  have hP_lt2n : P < 2 * n := by
    rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ]; omega
  have hP_pos : 0 < P := by rw [hP_eq]; exact Nat.two_pow_pos D
  have hP_pow_le : ∀ e ≤ k, P ^ e ≤ 2 ^ k * Φ.scale ^ k := fun e he ↦ by
    have hn_le_S : n ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
    calc P ^ e ≤ (2 * Φ.scale) ^ e := Nat.pow_le_pow_left (by omega) e
      _ ≤ (2 * Φ.scale) ^ k := Nat.pow_le_pow_right (by omega) he
      _ = 2 ^ k * Φ.scale ^ k := Nat.mul_pow 2 Φ.scale k
  have hoddStart_le : oddStart ≤ 12 * Φ.scale ^ 2 := by
    have hlen := length_encodeCSPInstance_le Φ
    have hRm : R_max ≤ 2 := har
    have hm_le : m ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
    have hn_le : n ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
    have h1 : Φ.scale ≤ Φ.scale ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    dsimp only [oddStart, quadOddStart]
    clear * - hlen hRm hm_le hn_le h1 hS3; nlinarith
  have hsl_tot_le : sl.totalSlots ≤ 200 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ k := by
    obtain ⟨_, _, _, hasum⟩ := quadA_pos_and_sum hk
    have hS2_k : Φ.scale ^ 2 ≤ Φ.scale ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hS1_k : Φ.scale ≤ Φ.scale ^ k :=
      (by rw [sq]; exact Nat.le_mul_self _ : Φ.scale ≤ Φ.scale ^ 2).trans hS2_k
    have h1_k : 1 ≤ 2 ^ k * Φ.scale ^ k :=
      Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow k _ (by omega))
    have hP1 := hP_pow_le (quadA1 k) (by omega)
    have hP2 := hP_pow_le (quadA2 k) (by omega)
    have hP3 := hP_pow_le (quadA3 k) (by omega)
    have hP23 : N2 * N3 ≤ 2 ^ k * Φ.scale ^ k := by
      dsimp [N2, N3]; rw [← Nat.pow_add]; exact hP_pow_le _ (by omega)
    have hP13 : N1 * N3 ≤ 2 ^ k * Φ.scale ^ k := by
      dsimp [N1, N3]; rw [← Nat.pow_add]; exact hP_pow_le _ (by omega)
    have hP12 : N1 * N2 ≤ 2 ^ k * Φ.scale ^ k := by
      dsimp [N1, N2]; rw [← Nat.pow_add]; exact hP_pow_le _ (by omega)
    have hns : ∀ a ≤ k, 2 * quadNodeShift m a + 2 ≤
        32 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k) := fun a ha ↦ by
      have haa : a + a * a + 1 ≤ (k + 1) ^ 2 := by clear * - ha; nlinarith
      have hm_k : m ≤ 2 ^ k * Φ.scale ^ k := by
        have : m ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
        exact (this.trans hS1_k).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      have h1 : m * (a + a * a) + (2 ^ k * Φ.scale ^ k) ≤
          (2 ^ k * Φ.scale ^ k) * (k + 1) ^ 2 := by
        calc m * (a + a * a) + (2 ^ k * Φ.scale ^ k)
            ≤ (2 ^ k * Φ.scale ^ k) * (a + a * a) + (2 ^ k * Φ.scale ^ k) * 1 := by
              rw [Nat.mul_one]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_k) _
          _ = (2 ^ k * Φ.scale ^ k) * (a + a * a + 1) := by rw [← Nat.mul_add]
          _ ≤ (2 ^ k * Φ.scale ^ k) * (k + 1) ^ 2 := Nat.mul_le_mul_left _ haa
      have h2 : 32 * ((2 ^ k * Φ.scale ^ k) * (k + 1) ^ 2) =
          32 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k) := by ring
      rw [quadNodeShift_eq]
      rw [show 2 * ((a + a * a) * (16 * m)) = 32 * (m * (a + a * a)) from by ring]; omega
    have hB1 := hns (quadA1 k) (by omega)
    have hB2 := hns (quadA2 k) (by omega)
    have hB3 := hns (quadA3 k) (by omega)
    have hcSz : (n + 1) ^ 2 ≤ 2 * (2 ^ k * Φ.scale ^ k) := by
      have : n + 1 ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
      have hsq : (n + 1) ^ 2 ≤ Φ.scale ^ 2 := Nat.pow_le_pow_left this 2
      have : Φ.scale ^ k ≤ 2 ^ k * Φ.scale ^ k := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      omega
    have htot_form : sl.totalSlots = 2 * (n + 1) ^ 2 + 4 * N1 + 4 * N2 + 4 * N3 +
        12 * (N2 * N3 + N1 * N3 + N1 * N2) +
        2 * (2 * quadNodeShift m (quadA1 k) + 2) + 2 * (2 * quadNodeShift m (quadA2 k) + 2) +
        2 * (2 * quadNodeShift m (quadA3 k) + 2) + 4 := by
      simp only [sl, mkQuadSlots_totalSlots, N1, N2, N3]; ring
    rw [htot_form]
    have h1 : 200 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ k =
        192 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k) +
        8 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k) := by ring
    have h192 : 2 * (32 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k)) +
        2 * (32 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k)) +
        2 * (32 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k)) =
        192 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k) := by ring
    have hk2 : 16 ≤ (k + 1) ^ 2 := by clear * - hk; nlinarith
    have h56 : 56 * (2 ^ k * Φ.scale ^ k) ≤ 8 * (k + 1) ^ 2 * (2 ^ k * Φ.scale ^ k) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [h1]; omega
  have hmat_scale_lt : ∀ t < M, (matOf t).scale < (Φ.scale + 1) ^ e_sub := by
    intro t ht
    obtain ⟨hcd, hsn_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      (hinv_M t ht.le).active_inv (hct_M t ht)
    have hsn_le_P : (run t).ctrl.sNext ≤ P := by
      rw [hsn_eq, hP_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨_, _, _, hasum⟩ := quadA_pos_and_sum hk
    have hpa : ∀ a ≤ k, (run t).ctrl.sNext ^ a ≤ 2 ^ k * Φ.scale ^ k := fun a ha ↦
      (Nat.pow_le_pow_left hsn_le_P a).trans (hP_pow_le a ha)
    have h1 := hpa (quadA1 k) (by omega)
    have h2 := hpa (quadA2 k) (by omega)
    have h3 := hpa (quadA3 k) (by omega)
    have hms : (matOf t).scale = (run t).ctrl.sNext ^ quadA1 k +
        (run t).ctrl.sNext ^ quadA2 k + (run t).ctrl.sNext ^ quadA3 k + 6 := by
      dsimp only [matOf]
      rw [RectMatMulInstance.scale_eq, quadChildMat_p, quadChildMat_q, quadChildMat_r]; omega
    rw [hms]
    have h3_le : 3 * (2 ^ k * Φ.scale ^ k) + 6 ≤ 4 * (2 ^ k * Φ.scale ^ k) := by
      have : 6 ≤ 2 ^ k * Φ.scale ^ k := by
        have h2k : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
        have hSk : 1 ≤ Φ.scale ^ k := Nat.one_le_pow k _ (by omega)
        clear * - h2k hSk; nlinarith
      omega
    have h2k_le : 2 ^ k ≤ (Φ.scale + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have hSk_le : Φ.scale ^ k ≤ (Φ.scale + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) k
    have h4_lt : 4 < (Φ.scale + 1) ^ 2 := by clear * - hS_ge3; nlinarith
    have hpow_pos : 0 < (Φ.scale + 1) ^ (2 * k) := Nat.pow_pos (by omega)
    calc (run t).ctrl.sNext ^ quadA1 k + (run t).ctrl.sNext ^ quadA2 k +
          (run t).ctrl.sNext ^ quadA3 k + 6
        ≤ 3 * (2 ^ k * Φ.scale ^ k) + 6 := by omega
      _ ≤ 4 * (2 ^ k * Φ.scale ^ k) := h3_le
      _ ≤ 4 * ((Φ.scale + 1) ^ k * (Φ.scale + 1) ^ k) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul h2k_le hSk_le)
      _ = 4 * (Φ.scale + 1) ^ (2 * k) := by rw [← pow_add, two_mul]
      _ < (Φ.scale + 1) ^ 2 * (Φ.scale + 1) ^ (2 * k) :=
        Nat.mul_lt_mul_of_pos_right h4_lt hpow_pos
      _ = (Φ.scale + 1) ^ e_sub := by
        rw [← pow_add, show 2 + 2 * k = e_sub from by dsimp [e_sub]; omega]
  have hsub_width : ∀ t < M,
      logWidth kW_mm (matOf t).scale ≤ w - 1 ∧ InputFits (w - 1) (encodeRectMatMul (matOf t)) :=
    fun t ht ↦ by
      obtain ⟨hlw, _⟩ := logWidth_le_sub_one_of_lt_pow (kW_sub := max kW_mm 3)
        (by dsimp [e_sub]; omega) (hmat_scale_lt t ht) hw_sub_base
      exact ⟨(logWidth_mono (le_max_left kW_mm 3) le_rfl).trans hlw,
        (inputFits_encodeRectMatMul (matOf t)).mono
          ((logWidth_mono (le_max_right kW_mm 3) le_rfl).trans hlw)⟩
  have hNsub_bd : ∀ t < M,
      (time_mm (matOf t) (w - 1) : ℝ) ≤ (K_mm : ℝ) * ((run t).ctrl.sNext : ℝ) ^ γ' := fun t ht ↦ by
    obtain ⟨hcd, hsn_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      (hinv_M t ht.le).active_inv (hct_M t ht)
    have hsn_pos : 1 ≤ (run t).ctrl.sNext := by rw [hsn_eq]; exact Nat.one_le_two_pow
    have hp1 : 1 ≤ (run t).ctrl.sNext ^ quadA1 k := Nat.one_le_pow _ _ hsn_pos
    have hq1 : 1 ≤ (run t).ctrl.sNext ^ quadA2 k := Nat.one_le_pow _ _ hsn_pos
    have hr1 : 1 ≤ (run t).ctrl.sNext ^ quadA3 k := Nat.one_le_pow _ _ hsn_pos
    exact hK_mm_bd (run t).ctrl.sNext (matOf t) (w - 1) hsn_pos
      (by simp [matOf]; omega) (by simp [matOf]; omega)
      (by simp [matOf]; omega) (hsub_width t ht).1
  have hNsub_nat : ∀ t < M,
      time_mm (matOf t) (w - 1) ≤ K_mm * 2 ^ (k + 1) * Φ.scale ^ (k + 1) := fun t ht ↦ by
    obtain ⟨_, hsn_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      (hinv_M t ht.le).active_inv (hct_M t ht)
    have hsn_le : (run t).ctrl.sNext ≤ 2 * Φ.scale := by
      have : (run t).ctrl.sNext ≤ P := by
        rw [hsn_eq, hP_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have : n ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
      omega
    have hsn_ge1 : (1 : ℝ) ≤ ((run t).ctrl.sNext : ℝ) := by
      rw [hsn_eq]; exact_mod_cast Nat.one_le_two_pow
    have hreal : (time_mm (matOf t) (w - 1) : ℝ) ≤
        (K_mm * 2 ^ (k + 1) * Φ.scale ^ (k + 1) : ℕ) := by
      calc (time_mm (matOf t) (w - 1) : ℝ)
          ≤ (K_mm : ℝ) * ((run t).ctrl.sNext : ℝ) ^ γ' := hNsub_bd t ht
        _ ≤ (K_mm : ℝ) * ((run t).ctrl.sNext : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
            gcongr; exact hγ'_lt_γ₁.le.trans hγ₁_le_k1
        _ = (K_mm : ℝ) * (((run t).ctrl.sNext : ℝ) ^ (k + 1)) := by rw [Real.rpow_natCast]
        _ ≤ (K_mm : ℝ) * ((2 * (Φ.scale : ℝ)) ^ (k + 1)) := by gcongr; exact_mod_cast hsn_le
        _ = ((K_mm * 2 ^ (k + 1) * Φ.scale ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast hreal
  have hSk : Φ.scale ^ k ≤ Φ.scale ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega : k ≤ k + 1)
  have hS2 : Φ.scale ^ 2 ≤ Φ.scale ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hS1 : Φ.scale ≤ Φ.scale ^ (k + 1) :=
    (by rw [sq]; exact Nat.le_mul_self _ : Φ.scale ≤ Φ.scale ^ 2).trans hS2
  have h1_S : 1 ≤ Φ.scale ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
  have h4k : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have hk2p : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hsl_big : 2 * sl.totalSlots ≤ 400 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ (k + 1) := by
    calc 2 * sl.totalSlots ≤ 2 * (200 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ k) :=
          Nat.mul_le_mul_left 2 hsl_tot_le
      _ = 400 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ k := by ring
      _ ≤ 400 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ (k + 1) := Nat.mul_le_mul_left _ hSk
  have hbig415 : 415 * (k + 1) ^ 2 * 2 ^ k ≤
      (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * 4 ^ k := by
    have h415 : 415 ≤ (4 ^ R_max + R_max + F.length + 200) * 64 :=
      (by decide : 415 ≤ 200 * 64).trans (Nat.mul_le_mul_right 64 (Nat.le_add_left 200 _))
    have hmul := Nat.mul_le_mul_right ((k + 1) ^ 2 * 2 ^ k) h415
    calc 415 * (k + 1) ^ 2 * 2 ^ k = 415 * ((k + 1) ^ 2 * 2 ^ k) := by ring
      _ ≤ (4 ^ R_max + R_max + F.length + 200) * 64 * ((k + 1) ^ 2 * 2 ^ k) := hmul
      _ = (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h4k
  have hPk := (hP_pow_le k le_rfl).trans (Nat.mul_le_mul_left _ hSk)
  refine ⟨hsub_width, hNsub_bd, ?_, ?_, ?_⟩
  · refine hbb _ (by
      have hm_S : m ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
      have hn_S : n + 1 ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
      have hFl_S : F.length ≤ Φ.scale := by rw [CSPInstance.scale_eq]; omega
      have hP1 := (hP_pow_le 1 (by omega)).trans (Nat.mul_le_mul_left _ hSk)
      rw [pow_one] at hP1
      have hD_P : D ≤ P := by rw [hP_eq]; exact (Nat.lt_two_pow_self).le
      have hns : ∀ a ≤ k, 2 * quadNodeShift m a ≤ 32 * (k + 1) ^ 2 * Φ.scale ^ (k + 1) :=
        fun a ha ↦ by
          have h1 : a + a * a ≤ (k + 1) ^ 2 := by clear * - ha; nlinarith
          rw [quadNodeShift_eq]; clear * - h1 hm_S hS1; nlinarith
      have ⟨hA1, hA2, hA3⟩ := quadA_eq k
      have hns1 := hns (quadA1 k) (by omega)
      have hns2 := hns (quadA2 k) (by omega)
      have hns3 := hns (quadA3 k) (by omega)
      have hW : quadW12Max F k + quadW23Max F k + quadW13Max F k ≤
          200 * (k + 1) ^ 2 * F.length := by
        have ⟨hW12, hW23, hW13⟩ := quadWMax_eq F k
        rw [hW12, hW23, hW13, quadCrossShift_eq, quadCrossShift_eq, quadCrossShift_eq]
        have h1 : quadA1 k ≤ k ∧ quadA2 k ≤ k ∧ quadA3 k ≤ k := by omega
        have h2 : quadA1 k * quadA2 k ≤ (k + 1) ^ 2 ∧ quadA2 k * quadA3 k ≤ (k + 1) ^ 2 ∧
            quadA1 k * quadA3 k ≤ (k + 1) ^ 2 :=
          ⟨by clear * - h1; nlinarith, by clear * - h1; nlinarith, by clear * - h1; nlinarith⟩
        clear * - h2; nlinarith
      have hkk : k * k ≤ (k + 1) ^ 2 := by clear * -; nlinarith
      have h2k_le : 2 ^ k ≤ 2 ^ k * Φ.scale ^ (k + 1) := Nat.le_mul_of_pos_right _ h1_S
      have hC_ge : (4 ^ R_max + R_max + F.length + 200) * 64 * (k + 1) ^ 2 * 2 ^ k * 4 ^ k +
          500 * (k + 1) ^ 2 * (F.length + 1) + 1000 ≤ quadCFitBig F k K_mm := by
        dsimp only [quadCFitBig, R_max]; omega
      have hbig2 : (4 * (n + 1) ^ 2) ≤ 4 * Φ.scale ^ (k + 1) :=
        Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_left hn_S 2).trans hS2)
      have hbig3 : 32 * k * k * F.length + 16 * k * k * m + 16 * m + 12 * Φ.scale ^ 2 ≤
          (48 * (k + 1) ^ 2 + 28) * Φ.scale ^ (k + 1) := by
        clear * - hkk hFl_S hm_S hS1 hS2; nlinarith
      have hW_S : quadW12Max F k + quadW23Max F k + quadW13Max F k ≤
          200 * (k + 1) ^ 2 * Φ.scale ^ (k + 1) := by clear * - hW hFl_S hS1; nlinarith
      have hRest : (400 * (k + 1) ^ 2 * 2 ^ k + 400 * (k + 1) ^ 2 + 15 * 2 ^ k + 200) ≤
          quadCFitBig F k K_mm := by
        have h15 : 15 * 2 ^ k ≤ 15 * ((k + 1) ^ 2 * 2 ^ k) :=
          Nat.mul_le_mul_left 15 (Nat.le_mul_of_pos_left _ hk2p)
        have h415_eq : 400 * (k + 1) ^ 2 * 2 ^ k + 15 * ((k + 1) ^ 2 * 2 ^ k) =
            415 * (k + 1) ^ 2 * 2 ^ k := by ring
        have h1 : 500 * (k + 1) ^ 2 ≤ 500 * (k + 1) ^ 2 * (F.length + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      have hLHS : oddStart + 2 * sl.totalSlots + 4 * (n + 1) ^ 2 + 16 * m +
          2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
          2 * quadNodeShift m (quadA3 k) + 32 * k * k * F.length + 16 * k * k * m +
          quadW12Max F k + quadW23Max F k + quadW13Max F k +
          10 * P ^ k + 3 * P + D + 2 ^ k + 100 ≤
          (400 * (k + 1) ^ 2 * 2 ^ k + 400 * (k + 1) ^ 2 + 15 * 2 ^ k + 200) *
            Φ.scale ^ (k + 1) := by
        have hrhs : (400 * (k + 1) ^ 2 * 2 ^ k + 400 * (k + 1) ^ 2 + 15 * 2 ^ k + 200) *
            Φ.scale ^ (k + 1) =
            400 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ (k + 1) +
            400 * ((k + 1) ^ 2 * Φ.scale ^ (k + 1)) +
            15 * (2 ^ k * Φ.scale ^ (k + 1)) + 200 * Φ.scale ^ (k + 1) := by ring
        have hb3 : (48 * (k + 1) ^ 2 + 28) * Φ.scale ^ (k + 1) =
            48 * ((k + 1) ^ 2 * Φ.scale ^ (k + 1)) + 28 * Φ.scale ^ (k + 1) := by ring
        have h32 : 32 * (k + 1) ^ 2 * Φ.scale ^ (k + 1) =
            32 * ((k + 1) ^ 2 * Φ.scale ^ (k + 1)) := by ring
        have h200 : 200 * (k + 1) ^ 2 * Φ.scale ^ (k + 1) =
            200 * ((k + 1) ^ 2 * Φ.scale ^ (k + 1)) := by ring
        rw [hb3] at hbig3; rw [h32] at hns1 hns2 hns3; rw [h200] at hW_S; rw [hrhs]
        omega
      exact hLHS.trans (Nat.mul_le_mul_right _ hRest))
  · intro t ht
    refine hbb _ (by
      have hNs := hNsub_nat t ht
      have h2k4 : 2 * 2 ^ (k + 1) ≤ 2 ^ (k + 4) := by
        calc 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by
              rw [← pow_succ', show k + 1 + 1 = k + 2 from by omega]
          _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have hNs2 : 2 * time_mm (matOf t) (w - 1) ≤ (K_mm + 1) * 2 ^ (k + 4) * Φ.scale ^ (k + 1) := by
        calc 2 * time_mm (matOf t) (w - 1) ≤ 2 * (K_mm * 2 ^ (k + 1) * Φ.scale ^ (k + 1)) :=
              Nat.mul_le_mul_left 2 hNs
          _ = K_mm * (2 * 2 ^ (k + 1)) * Φ.scale ^ (k + 1) := by ring
          _ ≤ (K_mm + 1) * 2 ^ (k + 4) * Φ.scale ^ (k + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_succ _) h2k4)
      have h400 : 400 * (k + 1) ^ 2 * 2 ^ k ≤ 415 * (k + 1) ^ 2 * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      have hC_ge : 400 * (k + 1) ^ 2 * 2 ^ k + (K_mm + 1) * 2 ^ (k + 4) + 14 ≤
          quadCFitBig F k K_mm := by
        dsimp only [quadCFitBig]; dsimp only [R_max] at hbig415; omega
      dsimp only [oddLogBase]
      calc oddStart + 2 * sl.totalSlots + 2 * time_mm (matOf t) (w - 1) + 2
          ≤ 12 * Φ.scale ^ (k + 1) + 400 * (k + 1) ^ 2 * 2 ^ k * Φ.scale ^ (k + 1) +
              (K_mm + 1) * 2 ^ (k + 4) * Φ.scale ^ (k + 1) + 2 * Φ.scale ^ (k + 1) := by
            clear * - hoddStart_le hS2 hsl_big hNs2 h1_S; omega
        _ = (400 * (k + 1) ^ 2 * 2 ^ k + (K_mm + 1) * 2 ^ (k + 4) + 14) * Φ.scale ^ (k + 1) := by
            ring
        _ ≤ quadCFitBig F k K_mm * Φ.scale ^ (k + 1) := Nat.mul_le_mul_right _ hC_ge)
  · intro t ht
    refine hbb _ (by
      obtain ⟨hcd, hsn_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        (hinv_M t ht.le).active_inv (hct_M t ht)
      have hsn_pos : 1 ≤ (run t).ctrl.sNext := by rw [hsn_eq]; exact Nat.one_le_two_pow
      have hsn_le_P : (run t).ctrl.sNext ≤ P := by
        rw [hsn_eq, hP_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨_, _, _, hasum⟩ := quadA_pos_and_sum hk
      have h1 : 1 ≤ (run t).ctrl.sNext ^ quadA1 k := Nat.one_le_pow _ _ hsn_pos
      have h2 : 1 ≤ (run t).ctrl.sNext ^ quadA2 k := Nat.one_le_pow _ _ hsn_pos
      have h3 : 1 ≤ (run t).ctrl.sNext ^ quadA3 k := Nat.one_le_pow _ _ hsn_pos
      have hpq : ((run t).ctrl.sNext ^ quadA1 k + 1) * ((run t).ctrl.sNext ^ quadA2 k + 1) ≤
          4 * P ^ k := by
        calc ((run t).ctrl.sNext ^ quadA1 k + 1) * ((run t).ctrl.sNext ^ quadA2 k + 1)
            ≤ (2 * (run t).ctrl.sNext ^ quadA1 k) * (2 * (run t).ctrl.sNext ^ quadA2 k) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * (run t).ctrl.sNext ^ (quadA1 k + quadA2 k) := by rw [pow_add]; ring
          _ ≤ 4 * P ^ (quadA1 k + quadA2 k) :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsn_le_P _)
          _ ≤ 4 * P ^ k := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hP_pos (by omega))
      have hqr : ((run t).ctrl.sNext ^ quadA2 k + 1) * ((run t).ctrl.sNext ^ quadA3 k + 1) ≤
          4 * P ^ k := by
        calc ((run t).ctrl.sNext ^ quadA2 k + 1) * ((run t).ctrl.sNext ^ quadA3 k + 1)
            ≤ (2 * (run t).ctrl.sNext ^ quadA2 k) * (2 * (run t).ctrl.sNext ^ quadA3 k) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * (run t).ctrl.sNext ^ (quadA2 k + quadA3 k) := by rw [pow_add]; ring
          _ ≤ 4 * P ^ (quadA2 k + quadA3 k) :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsn_le_P _)
          _ ≤ 4 * P ^ k := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hP_pos (by omega))
      have hL_eq : (encodeRectMatMul (matOf t)).length = 3 + ((run t).ctrl.sNext ^ quadA1 k + 1) *
          ((run t).ctrl.sNext ^ quadA2 k + 1) +
          ((run t).ctrl.sNext ^ quadA2 k + 1) * ((run t).ctrl.sNext ^ quadA3 k + 1) := by
        rw [length_encodeRectMatMul]; rfl
      have h16_le : 16 * 2 ^ k + 8 ≤ quadCFitBig F k K_mm := by
        have h16 : 16 * 2 ^ k ≤ (K_mm + 1) * 2 ^ (k + 4) := by
          rw [pow_add, show 2 ^ 4 = 16 from by decide, Nat.mul_comm (2 ^ k)]
          exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        dsimp only [quadCFitBig]; omega
      calc 2 * (encodeRectMatMul (matOf t)).length + 2 ≤ 16 * P ^ k + 8 := by omega
        _ ≤ 16 * (2 ^ k * Φ.scale ^ (k + 1)) + 8 * Φ.scale ^ (k + 1) := by omega
        _ = (16 * 2 ^ k + 8) * Φ.scale ^ (k + 1) := by ring
        _ ≤ quadCFitBig F k K_mm * Φ.scale ^ (k + 1) := Nat.mul_le_mul_right _ h16_le)

/-- Total instruction-count bound for `quadMaxCSPProg` in terms of `⌈n ^ γ₁⌉₊`. -/
theorem quad_time_bound {F : ConstraintFamily} {k D P r_mm K_mm M tot : ℕ} {γ' γ₁ : ℝ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (N_sub : ℕ → ℕ)
    (hn1 : 1 ≤ x.inst.n) (hD2 : 2 ≤ D) (hP_eq : P = 2 ^ D) (hDprev : 2 ^ (D - 1) < x.inst.n)
    (hom_lt_γ' : quadOmega k < γ') (hγ'_lt_γ₁ : γ' < γ₁)
    (hstat0 : QuadStaticTables x.inst D P k (quadOddStart x.inst) mem0)
    (hinv_M : ∀ t ≤ M, QuadSimInv x D P k (quadOddStart x.inst) hk mem0
      (quadSimRun x.inst D P k (quadOddStart x.inst) hk mem0 t))
    (hct_M : ∀ t < M,
      (quadSimRun x.inst D P k (quadOddStart x.inst) hk mem0 t).ctrl.cont = 1)
    (hstrict_M : ∀ t < M,
      quadStepKey F k D P (quadSimRun x.inst D P k (quadOddStart x.inst) hk mem0 t).ctrl <
      quadStepKey F k D P (quadSimRun x.inst D P k (quadOddStart x.inst) hk mem0 (t + 1)).ctrl)
    (hNsub_bd : ∀ t < M, (N_sub t : ℝ) ≤ (K_mm : ℝ) *
      ((quadSimRun x.inst D P k (quadOddStart x.inst) hk mem0 t).ctrl.sNext : ℝ) ^ γ') :
    let Φ := x.inst; let n := Φ.n; let m := Φ.constraints.length
    let R_max := familyMaxArity F; let W := max R_max 2
    let T_sub := 2 * (W * (5 * W + 1) + 1) + 6 * W + 24
    let C_p1 := 2 ^ R_max * T_sub + 12 * F.length + 30
    let T_s := 12 * (k + k * k) + 5 * k + 90
    let C_in := 12 * k * k + 2 * k + 65
    let endDirty := (encodeCSPInstance Φ).length + 1 + 2 * (n + 1) ^ 2
    let oddStart := quadOddStart Φ
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let D_cap := N2 * N3 + N1 * N3 + N1 * N2
    let run := quadSimRun Φ D P k oddStart hk mem0
    let childOf (t : ℕ) :=
      quadChildBoxOf k ((run t).prevBoxes.getD (run t).ctrl.bIdx (0, 0, 0)) (run t).ctrl.cIdx
    let matOf (t : ℕ) :=
      quadChildMat Φ P k oddStart hk mem0 (childOf t) (run t).ctrl.sNext
        (run t).ctrl.w12 (run t).ctrl.w23
    let L_inp (t : ℕ) := (encodeRectMatMul (matOf t)).length
    let T_prep (t : ℕ) :=
      (12 * k * k + 2 * k + 90) *
        (((run t).ctrl.sNext ^ quadA1 k + 1) * ((run t).ctrl.sNext ^ quadA2 k + 1) +
         ((run t).ctrl.sNext ^ quadA2 k + 1) * ((run t).ctrl.sNext ^ quadA3 k + 1)) + 2 * k + 120
    let T_post (t : ℕ) :=
      1 + (((run t).ctrl.sNext ^ quadA1 k *
        ((run t).ctrl.sNext ^ quadA3 k * C_in + 2 * k + 30) + 10) + 75 +
        (42 * quadSimCommitCost Φ D P k oddStart hk mem0 (run t) + 55))
    let T_init_ge := C_p1 * (m + 1) + 18 * (n + 1) ^ 2 + 4 * endDirty + 12 * n +
      T_s * (N1 + N2 + N3 + 3) +
      20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
        2 * quadNodeShift m (quadA3 k) + 9) + 84 * D_cap + 5 * k + 330
    (tot ≤ T_init_ge +
      (Finset.range M).sum (fun t ↦ T_prep t + r_mm + 11 * N_sub t +
        4 * L_inp t + T_post t + 30) + 1 + 6) →
    tot ≤ (quadKInit F k + quadKLoop F k r_mm K_mm γ' γ₁ + 100) * ⌈(x.inst.n : ℝ) ^ γ₁⌉₊ := by
  intro Φ n m R_max W T_sub C_p1 T_s C_in endDirty oddStart N1 N2 N3 D_cap
    run childOf matOf L_inp T_prep T_post T_init_ge htot_le
  have hn1' : 1 ≤ n := hn1
  have hDp : 2 ^ (D - 1) < n := hDprev
  let C_iter_const := quadCIterConst k r_mm K_mm
  let C_exp_nat := ⌈(2 : ℝ) ^ γ₁ / ((γ₁ - γ') * Real.log 2)⌉₊ + 1
  let K_init := quadKInit F k
  let K_loop := quadKLoop F k r_mm K_mm γ' γ₁
  let K_tot := K_init + K_loop + 100
  obtain ⟨h2_le_om, ha12_le, ha23_le, ha13_le, _⟩ := quadOmega_bounds hk
  have h2_le_γ' : (2 : ℝ) ≤ γ' := le_trans h2_le_om hom_lt_γ'.le
  have h2_le_γ₁ : (2 : ℝ) ≤ γ₁ := le_trans h2_le_γ' hγ'_lt_γ₁.le
  have hγ₁_nn : (0 : ℝ) ≤ γ₁ := by linarith
  have hP_lt2n : P < 2 * n := by
    rw [hP_eq, show D = (D - 1) + 1 from by omega, pow_succ]; omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1'
  have h1_le_nγ : (1 : ℝ) ≤ (n : ℝ) ^ γ₁ := Real.one_le_rpow hn_ge1 hγ₁_nn
  have hn2_le_nγ : ((n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ γ₁ := by
    calc ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by norm_cast
      _ ≤ (n : ℝ) ^ γ₁ := Real.rpow_le_rpow_of_exponent_le hn_ge1 h2_le_γ₁
  have hm_n2 : m ≤ F.length * n ^ 2 :=
    (card_nodup_constraints_le x hn1').trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1' har))
  have hPa_nγ : ∀ e : ℕ, e ≤ k → (e : ℝ) ≤ γ₁ →
      ((P ^ e : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ := fun e he heγ ↦ by
    have hP_2n : (P : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hP_lt2n.le
    have h2e : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) he
    calc ((P ^ e : ℕ) : ℝ) = (P : ℝ) ^ e := by push_cast; rfl
      _ ≤ (2 * (n : ℝ)) ^ e := by gcongr
      _ = (2 : ℝ) ^ e * (n : ℝ) ^ (e : ℝ) := by rw [mul_pow, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ := by gcongr
  obtain ⟨_, _, _, hasum⟩ := quadA_pos_and_sum hk
  have hN1_le : (N1 : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ :=
    hPa_nγ (quadA1 k) (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) (quadA2 k)])
  have hN2_le : (N2 : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ :=
    hPa_nγ (quadA2 k) (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) (quadA1 k)])
  have hN3_le : (N3 : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ :=
    hPa_nγ (quadA3 k) (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) (quadA2 k)])
  have hDcap_le_nγ : (D_cap : ℝ) ≤ 3 * (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ := by
    have h23 : ((N2 * N3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ := by
      have : N2 * N3 = P ^ (quadA2 k + quadA3 k) := (Nat.pow_add P _ _).symm
      rw [this]; exact hPa_nγ _ (by omega) (by push_cast; linarith)
    have h13 : ((N1 * N3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ := by
      have : N1 * N3 = P ^ (quadA1 k + quadA3 k) := (Nat.pow_add P _ _).symm
      rw [this]; exact hPa_nγ _ (by omega) (by push_cast; linarith)
    have h12 : ((N1 * N2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k * (n : ℝ) ^ γ₁ := by
      have : N1 * N2 = P ^ (quadA1 k + quadA2 k) := (Nat.pow_add P _ _).symm
      rw [this]; exact hPa_nγ _ (by omega) (by push_cast; linarith)
    dsimp only [D_cap]; push_cast at h23 h13 h12 ⊢; linarith
  have hinit_le : ((T_init_ge + 7 : ℕ) : ℝ) ≤ (K_init : ℝ) * (n : ℝ) ^ γ₁ := by
    have hlen_le := length_encodeCSPInstance_le Φ
    have hRm : R_max ≤ 2 := har
    have h1n2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1'
    have hend_n2 : 18 * (n + 1) ^ 2 + 4 * endDirty ≤ 300 * (F.length + 1) * n ^ 2 := by
      dsimp only [endDirty]; clear * - hlen_le hRm hm_n2 h1n2 hn1'; nlinarith
    have hns_n2 : 2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
        2 * quadNodeShift m (quadA3 k) ≤ 6 * (k + k * k) * 16 * (F.length + 1) * n ^ 2 := by
      have ha1 : quadA1 k + quadA1 k * quadA1 k ≤ k + k * k := by
        have hle : quadA1 k ≤ k := by omega
        clear * - hle; nlinarith
      have ha2 : quadA2 k + quadA2 k * quadA2 k ≤ k + k * k := by
        have hle : quadA2 k ≤ k := by omega
        clear * - hle; nlinarith
      have ha3 : quadA3 k + quadA3 k * quadA3 k ≤ k + k * k := by
        have hle : quadA3 k ≤ k := by omega
        clear * - hle; nlinarith
      rw [quadNodeShift_eq, quadNodeShift_eq, quadNodeShift_eq]
      clear * - ha1 ha2 ha3 hm_n2; nlinarith
    have hm1_n2 : m + 1 ≤ (F.length + 1) * n ^ 2 := by clear * - hm_n2 h1n2; nlinarith
    have hcast_part1 : ((C_p1 * (m + 1) + (18 * (n + 1) ^ 2 + 4 * endDirty) + 12 * n +
        20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
          2 * quadNodeShift m (quadA3 k) + 9) + 5 * k + 337 : ℕ) : ℝ) ≤
        ((C_p1 * (F.length + 1) + 300 * (F.length + 1) + 12 +
          20 * (6 * (k + k * k) * 16 * (F.length + 1) + 9) + 5 * k + 500 : ℕ) : ℝ) *
          (n : ℝ) ^ γ₁ := by
      have hA : (C_p1 * (m + 1) : ℕ) ≤ C_p1 * (F.length + 1) * n ^ 2 := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm1_n2
      have hB : 20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
          2 * quadNodeShift m (quadA3 k) + 9) ≤
          20 * (6 * (k + k * k) * 16 * (F.length + 1) + 9) * n ^ 2 := by
        clear * - hns_n2 h1n2; nlinarith
      have hC : 12 * n ≤ 12 * n ^ 2 :=
        Nat.mul_le_mul_left 12 (by rw [sq]; exact Nat.le_mul_self _)
      have hD : 5 * k + 337 ≤ (5 * k + 500) * n ^ 2 :=
        (by omega : 5 * k + 337 ≤ 5 * k + 500).trans (Nat.le_mul_of_pos_right _ h1n2)
      have hnat : C_p1 * (m + 1) + (18 * (n + 1) ^ 2 + 4 * endDirty) + 12 * n +
          20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
            2 * quadNodeShift m (quadA3 k) + 9) + 5 * k + 337 ≤
          (C_p1 * (F.length + 1) + 300 * (F.length + 1) + 12 +
            20 * (6 * (k + k * k) * 16 * (F.length + 1) + 9) + 5 * k + 500) * n ^ 2 := by
        clear * - hA hB hC hD hend_n2; nlinarith
      have hreal : ((C_p1 * (m + 1) + (18 * (n + 1) ^ 2 + 4 * endDirty) + 12 * n +
          20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
            2 * quadNodeShift m (quadA3 k) + 9) + 5 * k + 337 : ℕ) : ℝ) ≤
          ((C_p1 * (F.length + 1) + 300 * (F.length + 1) + 12 +
            20 * (6 * (k + k * k) * 16 * (F.length + 1) + 9) + 5 * k + 500 : ℕ) : ℝ) *
            ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      exact hreal.trans (mul_le_mul_of_nonneg_left hn2_le_nγ (Nat.cast_nonneg _))
    have hTs_part : ((T_s * (N1 + N2 + N3 + 3) : ℕ) : ℝ) ≤
        ((T_s * (3 * 2 ^ k + 3) : ℕ) : ℝ) * (n : ℝ) ^ γ₁ := by
      have h1 : (N1 + N2 + N3 + 3 : ℝ) ≤ (3 * (2 : ℝ) ^ k + 3) * (n : ℝ) ^ γ₁ := by linarith
      push_cast
      have hTs0 : (0 : ℝ) ≤ (T_s : ℝ) := Nat.cast_nonneg _
      calc (T_s : ℝ) * ((N1 : ℝ) + N2 + N3 + 3)
          ≤ (T_s : ℝ) * ((3 * (2 : ℝ) ^ k + 3) * (n : ℝ) ^ γ₁) :=
            mul_le_mul_of_nonneg_left h1 hTs0
        _ = (T_s : ℝ) * (3 * (2 : ℝ) ^ k + 3) * (n : ℝ) ^ γ₁ := by ring
    have hDc_part : ((84 * D_cap : ℕ) : ℝ) ≤
        ((84 * (3 * 2 ^ k) : ℕ) : ℝ) * (n : ℝ) ^ γ₁ := by push_cast; linarith
    have hT_split : ((T_init_ge + 7 : ℕ) : ℝ) =
        ((C_p1 * (m + 1) + (18 * (n + 1) ^ 2 + 4 * endDirty) + 12 * n +
          20 * (2 * quadNodeShift m (quadA1 k) + 2 * quadNodeShift m (quadA2 k) +
            2 * quadNodeShift m (quadA3 k) + 9) + 5 * k + 337 : ℕ) : ℝ) +
        ((T_s * (N1 + N2 + N3 + 3) : ℕ) : ℝ) + ((84 * D_cap : ℕ) : ℝ) := by
      dsimp only [T_init_ge]; push_cast; ring
    have hK_split : (K_init : ℝ) =
        ((C_p1 * (F.length + 1) + 300 * (F.length + 1) + 12 +
          20 * (6 * (k + k * k) * 16 * (F.length + 1) + 9) + 5 * k + 500 : ℕ) : ℝ) +
        ((T_s * (3 * 2 ^ k + 3) : ℕ) : ℝ) + ((84 * (3 * 2 ^ k) : ℕ) : ℝ) := by
      dsimp only [K_init, quadKInit, C_p1, T_sub, W, R_max, T_s]; push_cast; ring
    rw [hT_split, hK_split]; linarith
  have hloop_le :
      (((Finset.range M).sum fun t ↦
          T_prep t + r_mm + 11 * N_sub t + 4 * L_inp t + T_post t + 30 : ℕ) : ℝ) ≤
        (K_loop : ℝ) * (n : ℝ) ^ γ₁ := by
    have hterm : ∀ t ∈ Finset.range M,
        ((T_prep t + r_mm + 11 * N_sub t + 4 * L_inp t + T_post t + 30 : ℕ) : ℝ) ≤
          (C_iter_const : ℝ) *
            (((run t).ctrl.sNext : ℝ) ^ γ' +
              (quadSimCommitCost Φ D P k oddStart hk mem0 (run t) : ℝ) + 1) := by
      intro t ht
      have htM := Finset.mem_range.mp ht
      obtain ⟨_, hsn_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        (hinv_M t htM.le).active_inv (hct_M t htM)
      let s := (run t).ctrl.sNext
      have hs_pos : 1 ≤ s := by dsimp [s]; rw [hsn_eq]; exact Nat.one_le_two_pow
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
      have hs_pow : ∀ a : ℕ, (a : ℝ) ≤ γ' → (s : ℝ) ^ a ≤ (s : ℝ) ^ γ' := fun a ha ↦ by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hs_ge1 ha
      have h1p : 1 ≤ s ^ quadA1 k := Nat.one_le_pow _ _ hs_pos
      have h1q : 1 ≤ s ^ quadA2 k := Nat.one_le_pow _ _ hs_pos
      have h1r : 1 ≤ s ^ quadA3 k := Nat.one_le_pow _ _ hs_pos
      have hpq : ((s : ℝ) ^ quadA1 k + 1) * ((s : ℝ) ^ quadA2 k + 1) ≤ 4 * (s : ℝ) ^ γ' := by
        have hle : (s ^ quadA1 k + 1) * (s ^ quadA2 k + 1) ≤ 4 * s ^ (quadA1 k + quadA2 k) := by
          calc (s ^ quadA1 k + 1) * (s ^ quadA2 k + 1)
              ≤ (2 * s ^ quadA1 k) * (2 * s ^ quadA2 k) := Nat.mul_le_mul (by omega) (by omega)
            _ = 4 * s ^ (quadA1 k + quadA2 k) := by rw [pow_add]; ring
        have h1 : ((s : ℝ) ^ quadA1 k + 1) * ((s : ℝ) ^ quadA2 k + 1) ≤
            4 * (s : ℝ) ^ (quadA1 k + quadA2 k) := by exact_mod_cast hle
        exact h1.trans (mul_le_mul_of_nonneg_left
          (hs_pow _ (by push_cast; linarith)) (by positivity))
      have hqr : ((s : ℝ) ^ quadA2 k + 1) * ((s : ℝ) ^ quadA3 k + 1) ≤ 4 * (s : ℝ) ^ γ' := by
        have hle : (s ^ quadA2 k + 1) * (s ^ quadA3 k + 1) ≤ 4 * s ^ (quadA2 k + quadA3 k) := by
          calc (s ^ quadA2 k + 1) * (s ^ quadA3 k + 1)
              ≤ (2 * s ^ quadA2 k) * (2 * s ^ quadA3 k) := Nat.mul_le_mul (by omega) (by omega)
            _ = 4 * s ^ (quadA2 k + quadA3 k) := by rw [pow_add]; ring
        have h1 : ((s : ℝ) ^ quadA2 k + 1) * ((s : ℝ) ^ quadA3 k + 1) ≤
            4 * (s : ℝ) ^ (quadA2 k + quadA3 k) := by exact_mod_cast hle
        exact h1.trans (mul_le_mul_of_nonneg_left
          (hs_pow _ (by push_cast; linarith)) (by positivity))
      have hpr : (s : ℝ) ^ quadA1 k * (s : ℝ) ^ quadA3 k ≤ (s : ℝ) ^ γ' := by
        rw [← pow_add]; exact hs_pow _ (by push_cast; linarith)
      have hp_le : (s : ℝ) ^ quadA1 k ≤ (s : ℝ) ^ γ' :=
        hs_pow _ (by linarith [Nat.cast_nonneg (α := ℝ) (quadA2 k)])
      have hL_bd : (L_inp t : ℝ) ≤ 8 * (s : ℝ) ^ γ' + 3 := by
        have hL_eq : L_inp t = 3 + (s ^ quadA1 k + 1) * (s ^ quadA2 k + 1) +
            (s ^ quadA2 k + 1) * (s ^ quadA3 k + 1) := by
          dsimp [L_inp, s]; rw [length_encodeRectMatMul]; rfl
        rw [hL_eq]; push_cast; linarith
      have hTp_bd : (T_prep t : ℝ) ≤
          ((12 * (k : ℝ) * k + 2 * k + 90) * 8) * (s : ℝ) ^ γ' + (2 * k + 120) := by
        dsimp only [T_prep]; change (((12 * k * k + 2 * k + 90) *
          ((s ^ quadA1 k + 1) * (s ^ quadA2 k + 1) +
            (s ^ quadA2 k + 1) * (s ^ quadA3 k + 1)) + 2 * k + 120 : ℕ) : ℝ) ≤ _
        push_cast
        have hnn : (0 : ℝ) ≤ (12 * (k : ℝ) * k + 2 * k + 90) := by positivity
        clear * - hpq hqr hnn; nlinarith
      have hNs_bd : (N_sub t : ℝ) ≤ (K_mm : ℝ) * (s : ℝ) ^ γ' := hNsub_bd t htM
      have hTpo_bd : (T_post t : ℝ) ≤
          ((C_in : ℝ) + 2 * k + 30) * (s : ℝ) ^ γ' +
          42 * (quadSimCommitCost Φ D P k oddStart hk mem0 (run t) : ℝ) + 141 := by
        dsimp only [T_post]
        have hmul : s ^ quadA1 k * (s ^ quadA3 k * C_in + 2 * k + 30) =
            C_in * (s ^ quadA1 k * s ^ quadA3 k) + (2 * k + 30) * s ^ quadA1 k := by ring
        change ((1 + ((s ^ quadA1 k * (s ^ quadA3 k * C_in + 2 * k + 30) + 10) + 75 +
          (42 * quadSimCommitCost Φ D P k oddStart hk mem0 (run t) + 55)) : ℕ) : ℝ) ≤ _
        rw [hmul]; push_cast
        have hc0 : (0 : ℝ) ≤ (C_in : ℝ) := Nat.cast_nonneg _
        have hk0 : (0 : ℝ) ≤ (2 * (k : ℝ) + 30) := by positivity
        clear * - hpr hp_le hc0 hk0; nlinarith
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) ^ γ' := by positivity
      have hcc_nn : (0 : ℝ) ≤ (quadSimCommitCost Φ D P k oddStart hk mem0 (run t) : ℝ) :=
        Nat.cast_nonneg _
      have hC_ge_s : (12 * (k : ℝ) * k + 2 * k + 90) * 8 + 11 * (K_mm : ℝ) + 32 +
          ((C_in : ℝ) + 2 * k + 30) ≤ (C_iter_const : ℝ) := by
        have hn : (12 * k * k + 2 * k + 90) * 8 + 11 * K_mm + 32 +
            (C_in + 2 * k + 30) ≤ C_iter_const := by
          dsimp only [C_iter_const, quadCIterConst, C_in]; omega
        exact_mod_cast hn
      have hC_ge_c : (42 : ℝ) ≤ (C_iter_const : ℝ) := by
        have hn : 42 ≤ C_iter_const := by dsimp only [C_iter_const, quadCIterConst]; omega
        exact_mod_cast hn
      have hC_ge_1 : (2 * (k : ℝ) + 120) + (r_mm : ℝ) + 12 + 141 + 30 ≤ (C_iter_const : ℝ) := by
        have hn : (2 * k + 120) + r_mm + 12 + 141 + 30 ≤ C_iter_const := by
          dsimp only [C_iter_const, quadCIterConst]; omega
        exact_mod_cast hn
      push_cast
      change (T_prep t : ℝ) + (r_mm : ℝ) + 11 * (N_sub t : ℝ) + 4 * (L_inp t : ℝ) +
          (T_post t : ℝ) + 30 ≤
        (C_iter_const : ℝ) * ((s : ℝ) ^ γ' +
          (quadSimCommitCost Φ D P k oddStart hk mem0 (run t) : ℝ) + 1)
      clear * - hTp_bd hNs_bd hL_bd hTpo_bd hs_nn hcc_nn hC_ge_s hC_ge_c hC_ge_1; nlinarith
    have hsum_work := sum_quadSim_work_le hk x mem0 hstat0 hinv_M hct_M hstrict_M hom_lt_γ'.le
    have hlog_abs := dyadic_log_absorb hP_eq hP_lt2n hγ'_lt_γ₁ hγ₁_nn
    have hCexp : (2 : ℝ) ^ γ₁ / ((γ₁ - γ') * Real.log 2) ≤ (C_exp_nat : ℝ) := by
      have := Nat.le_ceil ((2 : ℝ) ^ γ₁ / ((γ₁ - γ') * Real.log 2))
      dsimp only [C_exp_nat]; push_cast; linarith
    calc (((Finset.range M).sum fun t ↦
            T_prep t + r_mm + 11 * N_sub t + 4 * L_inp t + T_post t + 30 : ℕ) : ℝ)
        = ∑ t ∈ Finset.range M,
            ((T_prep t + r_mm + 11 * N_sub t + 4 * L_inp t + T_post t + 30 : ℕ) : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ t ∈ Finset.range M,
            (C_iter_const : ℝ) * (((run t).ctrl.sNext : ℝ) ^ γ' +
              (quadSimCommitCost Φ D P k oddStart hk mem0 (run t) : ℝ) + 1) :=
          Finset.sum_le_sum hterm
      _ = (C_iter_const : ℝ) * ∑ t ∈ Finset.range M,
            (((run t).ctrl.sNext : ℝ) ^ γ' +
              (quadSimCommitCost Φ D P k oddStart hk mem0 (run t) : ℝ) + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ (C_iter_const : ℝ) *
            ((12 * (2 ^ k : ℕ) * quadNumTriples F k : ℝ) * (D : ℝ) * (P : ℝ) ^ γ') :=
          mul_le_mul_of_nonneg_left hsum_work (Nat.cast_nonneg _)
      _ = ((C_iter_const * (12 * 2 ^ k * quadNumTriples F k) : ℕ) : ℝ) *
            ((D : ℝ) * (P : ℝ) ^ γ') := by push_cast; ring
      _ ≤ ((C_iter_const * (12 * 2 ^ k * quadNumTriples F k) : ℕ) : ℝ) *
            (((2 : ℝ) ^ γ₁ / ((γ₁ - γ') * Real.log 2)) * (n : ℝ) ^ γ₁) :=
          mul_le_mul_of_nonneg_left hlog_abs (Nat.cast_nonneg _)
      _ ≤ ((C_iter_const * (12 * 2 ^ k * quadNumTriples F k) : ℕ) : ℝ) *
            ((C_exp_nat : ℝ) * (n : ℝ) ^ γ₁) := by gcongr
      _ = (K_loop : ℝ) * (n : ℝ) ^ γ₁ := by
          dsimp only [K_loop, quadKLoop, C_iter_const, C_exp_nat]; push_cast; ring
  have htot_real : (tot : ℝ) ≤ (K_tot : ℝ) * (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) := by
    have h1 : (tot : ℝ) ≤ ((T_init_ge + 7 : ℕ) : ℝ) +
        (((Finset.range M).sum fun t ↦
          T_prep t + r_mm + 11 * N_sub t + 4 * L_inp t + T_post t + 30 : ℕ) : ℝ) := by
      have : tot ≤ (T_init_ge + 7) +
          (Finset.range M).sum fun t ↦
            T_prep t + r_mm + 11 * N_sub t + 4 * L_inp t + T_post t + 30 := by omega
      exact_mod_cast this
    have hceil := Nat.le_ceil ((n : ℝ) ^ γ₁)
    have hK_nn : (0 : ℝ) ≤ (K_tot : ℝ) := Nat.cast_nonneg _
    have hK_ge : (K_init : ℝ) + (K_loop : ℝ) ≤ (K_tot : ℝ) := by
      dsimp only [K_tot]; push_cast; linarith
    have hnγ_nn : (0 : ℝ) ≤ (n : ℝ) ^ γ₁ := by positivity
    calc (tot : ℝ) ≤ (K_init : ℝ) * (n : ℝ) ^ γ₁ + (K_loop : ℝ) * (n : ℝ) ^ γ₁ := by linarith
      _ = ((K_init : ℝ) + (K_loop : ℝ)) * (n : ℝ) ^ γ₁ := by ring
      _ ≤ (K_tot : ℝ) * (n : ℝ) ^ γ₁ := mul_le_mul_of_nonneg_right hK_ge hnγ_nn
      _ ≤ (K_tot : ℝ) * (⌈(n : ℝ) ^ γ₁⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil hK_nn
  exact_mod_cast htot_real

end Papers.arxiv_2505_17314

end
