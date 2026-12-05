module

/-
Source paper attribution (adapted work):
  Title: Neural Operators for Adaptive Control of Traffic Flow Models
  Authors: Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Copyright (c) 2025 Kaijing Lyu, Junmin Wang, Yihuai Zhang, Huan Yu
  Source: https://arxiv.org/abs/2505.07353 (arXiv:2505.07353v1; DOI: 10.1016/j.ifacol.2025.08.059)
  License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
    https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties.
  Changes: Formalized in Lean 4 as an AI-authored adapted work; no author endorsement implied.
-/

public import Papers.arxiv_2505_07353.TargetSystem
public import Papers.arxiv_2505_07353.KernelTimeBounds
public import Papers.arxiv_2505_07353.LyapunovCore

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Target-System Lyapunov Analysis (`IFAC_TrafficFlow.tex`, Theorem 3, Part A)

Establishes `L²([0, 1])` operator bounds for `backsteppingT` and `backsteppingTInv`, constructs
explicit Lyapunov weights `(a, δ, k)` and approximation threshold `ε₀`, proves the differential
inequality `V'(t) ≤ -(1 / 2) V(t) + l₆(t) V(t) + l₇(t)`, and deduces `V ∈ L¹ ∩ L∞`, `V(t) → 0`,
window-supremum integrability, and `‖u‖, ‖v‖, ‖û‖, ‖v̂‖ ∈ L² ∩ L∞` under standard Lean axioms.
-/

namespace Papers.arxiv_2505_07353

public section

noncomputable section

open Set MeasureTheory Filter Topology

/-! ## Section 1: Operator `L²` Bounds for `backsteppingT` and `backsteppingTInv` -/

private def clampTriLoc (p : ℝ × ℝ) : ℝ × ℝ :=
  (clampUnit p.1, min (clampUnit p.1) (clampUnit p.2))

private lemma continuous_clampTriLoc : Continuous clampTriLoc :=
  (continuous_clampUnit.comp continuous_fst).prodMk
    ((continuous_clampUnit.comp continuous_fst).min (continuous_clampUnit.comp continuous_snd))

private lemma clampTriLoc_mem (p : ℝ × ℝ) : clampTriLoc p ∈ kernelTriangle := by
  have h1 := clampUnit_mem p.1; have h2 := clampUnit_mem p.2
  simp only [BacksteppingKernel.mem_backsteppingTriangle, clampTriLoc]
  exact ⟨le_min h1.1 h2.1, min_le_left _ _, h1.2⟩

private lemma clampTriLoc_of_mem {p : ℝ × ℝ} (hp : p ∈ kernelTriangle) : clampTriLoc p = p := by
  simp only [BacksteppingKernel.mem_backsteppingTriangle] at hp
  simp only [clampTriLoc, clampUnit_of_mem ⟨hp.1.trans hp.2.1, hp.2.2⟩,
    clampUnit_of_mem ⟨hp.1, hp.2.1.trans hp.2.2⟩, min_eq_right hp.2.1]

private lemma continuousOn_volterra_tri {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hK : ContinuousOn K kernelTriangle) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ) (Icc (0 : ℝ) 1) := by
  let Ψ : ℝ → ℝ → ℝ := fun x ξ ↦ (K ∘ clampTriLoc) (x, ξ) * (f ∘ clampUnit) ξ
  have hΨ : Continuous Ψ.uncurry :=
    ((hK.comp_continuous continuous_clampTriLoc clampTriLoc_mem).comp
      (continuous_fst.prodMk continuous_snd)).mul
      ((hf.comp_continuous continuous_clampUnit clampUnit_mem).comp continuous_snd)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΨ
    continuous_id).continuousOn.congr fun x hx ↦ intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  rw [uIcc_of_le hx.1] at hξ
  simp [Ψ, clampTriLoc_of_mem (p := (x, ξ)) ⟨hξ.1, hξ.2, hx.2⟩,
    clampUnit_of_mem ⟨hξ.1, hξ.2.trans hx.2⟩]

private lemma volterra_integral_sq_le {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hK : ContinuousOn K kernelTriangle) (hK_bd : ∀ p ∈ kernelTriangle, |K p| ≤ M)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ) ^ 2 ≤ M ^ 2 * spatialL2Sq f := by
  have hK_x : ContinuousOn (fun ξ ↦ K (x, ξ)) (Icc (0 : ℝ) x) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
  have hf_x : ContinuousOn f (Icc (0 : ℝ) x) := hf.mono (Icc_subset_Icc_right hx.2)
  have habs_le : |∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ| ≤ M * ∫ ξ in (0 : ℝ)..1, |f ξ| := by
    have h2 : ∫ ξ in (0 : ℝ)..x, |K (x, ξ) * f ξ| ≤ ∫ ξ in (0 : ℝ)..x, M * |f ξ| :=
      intervalIntegral.integral_mono_on hx.1 ((hK_x.mul hf_x).abs.intervalIntegrable_of_Icc hx.1)
        ((continuousOn_const.mul hf_x.abs).intervalIntegrable_of_Icc hx.1) fun ξ hξ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hK_bd (x, ξ) ⟨hξ.1, hξ.2, hx.2⟩) (abs_nonneg _)
    have h3 : ∫ ξ in (0 : ℝ)..x, |f ξ| ≤ ∫ ξ in (0 : ℝ)..1, |f ξ| := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf_x.abs.intervalIntegrable_of_Icc hx.1)
        ((hf.mono (Icc_subset_Icc_left hx.1)).abs.intervalIntegrable_of_Icc hx.2)]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2
    exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
      (h2.trans (mul_le_mul_of_nonneg_left h3 hM))
  have hsq : (∫ ξ in (0 : ℝ)..x, K (x, ξ) * f ξ) ^ 2 ≤ M ^ 2 * (∫ ξ in (0 : ℝ)..1, |f ξ|) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) habs_le 2; rwa [sq_abs, mul_pow] at h
  have hcs := intervalIntegral_cauchy_schwarz zero_le_one hf (continuousOn_const (c := (1 : ℝ)))
  simp only [abs_one, mul_one, one_pow, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hcs
  rw [spatialL2Sq_def]; exact hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg M))

private lemma spatialL2Sq_volterra_comb_le {K1 K2 : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} {M s : ℝ}
    (hM : 0 ≤ M) (hs : s ^ 2 = 1)
    (hK1 : ContinuousOn K1 kernelTriangle) (hK2 : ContinuousOn K2 kernelTriangle)
    (hK1_bd : ∀ p ∈ kernelTriangle, |K1 p| ≤ M) (hK2_bd : ∀ p ∈ kernelTriangle, |K2 p| ≤ M)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialL2Sq (fun x ↦ g x + s * (∫ ξ in (0 : ℝ)..x, K1 (x, ξ) * f ξ) +
        s * ∫ ξ in (0 : ℝ)..x, K2 (x, ξ) * g ξ) ≤
      3 * M ^ 2 * spatialL2Sq f + (3 + 3 * M ^ 2) * spatialL2Sq g := by
  have hC : ContinuousOn (fun x ↦ g x + s * (∫ ξ in (0 : ℝ)..x, K1 (x, ξ) * f ξ) +
      s * ∫ ξ in (0 : ℝ)..x, K2 (x, ξ) * g ξ) (Icc (0 : ℝ) 1) :=
    (hg.add ((continuousOn_const (c := s)).mul (continuousOn_volterra_tri hK1 hf))).add
      ((continuousOn_const (c := s)).mul (continuousOn_volterra_tri hK2 hg))
  have hi1 : IntervalIntegrable (fun x ↦ 3 * (g x) ^ 2) volume 0 1 :=
    (continuousOn_const.mul (hg.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hm : ∫ x in (0 : ℝ)..1, (g x + s * (∫ ξ in (0 : ℝ)..x, K1 (x, ξ) * f ξ) +
      s * ∫ ξ in (0 : ℝ)..x, K2 (x, ξ) * g ξ) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (3 * (g x) ^ 2 + (3 * M ^ 2 * spatialL2Sq f +
        3 * M ^ 2 * spatialL2Sq g)) :=
    intervalIntegral.integral_mono_on zero_le_one ((hC.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (hi1.add intervalIntegrable_const) fun x hx ↦ by
        set b := ∫ ξ in (0 : ℝ)..x, K1 (x, ξ) * f ξ
        set c := ∫ ξ in (0 : ℝ)..x, K2 (x, ξ) * g ξ
        have h1 := volterra_integral_sq_le hM hK1 hK1_bd hf hx
        have h2 := volterra_integral_sq_le hM hK2 hK2_bd hg hx
        have htri : (g x + s * b + s * c) ^ 2 ≤ 3 * (g x) ^ 2 + 3 * (s * b) ^ 2 + 3 * (s * c) ^ 2 :=
          by nlinarith [sq_nonneg (g x - s * b), sq_nonneg (g x - s * c), sq_nonneg (s * b - s * c)]
        rw [mul_pow, mul_pow, hs, one_mul, one_mul] at htri; linarith
  rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul, ← spatialL2Sq_def, ← spatialL2Sq_def] at hm
  linarith

/-- `L²([0, 1])` operator bound for the forward backstepping transformation `T[f, g]`. -/
theorem spatialL2Sq_backsteppingT_le {Ku Kv : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} {KBar : ℝ}
    (hKBar : 0 ≤ KBar) (hKu : ContinuousOn Ku kernelTriangle) (hKv : ContinuousOn Kv kernelTriangle)
    (hKu_bd : ∀ p ∈ kernelTriangle, |Ku p| ≤ KBar) (hKv_bd : ∀ p ∈ kernelTriangle, |Kv p| ≤ KBar)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialL2Sq (backsteppingT Ku Kv f g) ≤
      3 * KBar ^ 2 * spatialL2Sq f + (3 + 3 * KBar ^ 2) * spatialL2Sq g := by
  have h := spatialL2Sq_volterra_comb_le (s := -1) hKBar (by norm_num) hKu hKv hKu_bd hKv_bd hf hg
  have heq : (fun x ↦ g x + -1 * (∫ ξ in (0 : ℝ)..x, Ku (x, ξ) * f ξ) +
      -1 * ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) * g ξ) = backsteppingT Ku Kv f g := by
    ext x; rw [backsteppingT_def]; ring
  rwa [heq] at h

/-- `L²([0, 1])` operator bound for `T[0, g]`. -/
theorem spatialL2Sq_backsteppingT_zero_le {Ku Kv : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {KBar : ℝ}
    (hKBar : 0 ≤ KBar) (hKv : ContinuousOn Kv kernelTriangle)
    (hKv_bd : ∀ p ∈ kernelTriangle, |Kv p| ≤ KBar) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialL2Sq (backsteppingT Ku Kv (fun _ ↦ 0) g) ≤ (2 + 2 * KBar ^ 2) * spatialL2Sq g := by
  have hT_eq : EqOn (backsteppingT Ku Kv (fun _ ↦ 0) g)
      (fun x ↦ g x - ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) * g ξ) (Icc (0 : ℝ) 1) := fun x _ ↦ by
    rw [backsteppingT_def]; simp
  have hi1 : IntervalIntegrable (fun x ↦ 2 * (g x) ^ 2) volume 0 1 :=
    (continuousOn_const.mul (hg.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hm : ∫ x in (0 : ℝ)..1, (backsteppingT Ku Kv (fun _ ↦ 0) g x) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (2 * (g x) ^ 2 + 2 * KBar ^ 2 * spatialL2Sq g) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((((hg.sub (continuousOn_volterra_tri hKv hg)).congr hT_eq).pow 2).intervalIntegrable_of_Icc
        zero_le_one) (hi1.add intervalIntegrable_const) fun x hx ↦ by
        rw [hT_eq hx]
        have h2 := volterra_integral_sq_le hKBar hKv hKv_bd hg hx
        nlinarith [sq_nonneg (g x + ∫ ξ in (0 : ℝ)..x, Kv (x, ξ) * g ξ)]
  rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    one_mul, ← spatialL2Sq_def, ← spatialL2Sq_def] at hm
  linarith

/-- `L²([0, 1])` operator bound for the inverse backstepping transformation `T⁻¹[w, z]`. -/
theorem spatialL2Sq_backsteppingTInv_le {Lu Lv : ℝ × ℝ → ℝ} {w z : ℝ → ℝ} {LBar : ℝ}
    (hLBar : 0 ≤ LBar) (hLu : ContinuousOn Lu kernelTriangle) (hLv : ContinuousOn Lv kernelTriangle)
    (hLu_bd : ∀ p ∈ kernelTriangle, |Lu p| ≤ LBar) (hLv_bd : ∀ p ∈ kernelTriangle, |Lv p| ≤ LBar)
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hz : ContinuousOn z (Icc (0 : ℝ) 1)) :
    spatialL2Sq (backsteppingTInv Lu Lv w z) ≤
      3 * LBar ^ 2 * spatialL2Sq w + (3 + 3 * LBar ^ 2) * spatialL2Sq z := by
  have h := spatialL2Sq_volterra_comb_le (s := 1) hLBar (by norm_num) hLu hLv hLu_bd hLv_bd hw hz
  have heq : (fun x ↦ z x + 1 * (∫ ξ in (0 : ℝ)..x, Lu (x, ξ) * w ξ) +
      1 * ∫ ξ in (0 : ℝ)..x, Lv (x, ξ) * z ξ) = backsteppingTInv Lu Lv w z := by
    ext x; rw [backsteppingTInv_def]; ring
  rwa [heq] at h

/-! ## Section 2: Explicit Target-System Lyapunov Parameters -/

/-- Target Lyapunov weight `a = (λ r² + 1) / μ > 0` canceling the `z(0, t)²` boundary term. -/
def lyapA (P : SystemParams) : ℝ := (P.lam * P.r ^ 2 + 1) / P.mu

theorem lyapA_def (P : SystemParams) : lyapA P = (P.lam * P.r ^ 2 + 1) / P.mu := by rfl

theorem lyapA_pos (P : SystemParams) : 0 < lyapA P := by
  rw [lyapA_def]; exact div_pos (by nlinarith [P.hlam, sq_nonneg P.r]) P.hmu

/-- Exponential weight `δ ≥ 1` in `V₁(t) = ∫₀¹ e^{-δ x} w(x, t)² dx`. -/
def lyapDelta (P : SystemParams) : ℝ :=
  max 1 (((1 + lyapA P) * (2 + 2 * (3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2)) + 1) /
    P.lam)

theorem lyapDelta_def (P : SystemParams) : lyapDelta P = max 1
    (((1 + lyapA P) * (2 + 2 * (3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2)) + 1) /
      P.lam) := by rfl

theorem one_le_lyapDelta (P : SystemParams) : 1 ≤ lyapDelta P := by
  rw [lyapDelta_def]; exact le_max_left _ _

theorem lyapDelta_pos (P : SystemParams) : 0 < lyapDelta P :=
  lt_of_lt_of_le zero_lt_one (one_le_lyapDelta P)

/-- Exponential weight `k > 0` in `V₂(t) = ∫₀¹ e^{k x} z(x, t)² dx`. -/
def lyapK (P : SystemParams) : ℝ :=
  (3 * lyapA P + (1 + lyapA P) * (2 * (3 + 3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2)) +
    lyapA P) / (lyapA P * P.mu)

theorem lyapK_def (P : SystemParams) : lyapK P = (3 * lyapA P + (1 + lyapA P) *
    (2 * (3 + 3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2)) + lyapA P) /
    (lyapA P * P.mu) := by rfl

theorem lyapK_pos (P : SystemParams) : 0 < lyapK P := by
  rw [lyapK_def]; have := lyapA_pos P; have := P.hmu; positivity

/-- Boundary coupling constant `Γ₀ > 0` bounding `z(1, t)² ≤ Γ₀ ε² V(t)`. -/
def lyapGammaConst (P : SystemParams) : ℝ :=
  2 * max ((1 + 3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2) * Real.exp (lyapDelta P))
    ((3 + 3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2) / lyapA P)

theorem lyapGammaConst_def (P : SystemParams) : lyapGammaConst P =
    2 * max ((1 + 3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2) * Real.exp (lyapDelta P))
      ((3 + 3 * (inverseBoundLBar P.lam P.mu P.r P.cBar) ^ 2) / lyapA P) := by rfl

theorem lyapGammaConst_pos (P : SystemParams) : 0 < lyapGammaConst P := by
  rw [lyapGammaConst_def]; exact mul_pos two_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _))

/-- Explicit neural-operator approximation threshold `ε₀ > 0` guaranteeing target stability. -/
def approxEpsZero (P : SystemParams) : ℝ :=
  1 / Real.sqrt (2 * lyapA P * P.mu * Real.exp (lyapK P) * lyapGammaConst P)

theorem approxEpsZero_def (P : SystemParams) : approxEpsZero P =
    1 / Real.sqrt (2 * lyapA P * P.mu * Real.exp (lyapK P) * lyapGammaConst P) := by rfl

theorem approxEpsZero_pos (P : SystemParams) : 0 < approxEpsZero P := by
  rw [approxEpsZero_def]; have := lyapA_pos P; have := P.hmu; have := lyapGammaConst_pos P
  positivity

/-- Explicit constant `Θ₁ > 0` bounding `∫₀^∞ l₆(t) dt ≤ Θ₁ V₃(0)`. -/
def lyapTheta1 (P : SystemParams) : ℝ :=
  let a := lyapA P; let d := lyapDelta P; let k := lyapK P
  let KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
  let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  let Cs := kernelTimeSchurConst P.lam P.mu P.r P.cBar
  let CeW := Real.exp P.gamma / (2 * P.rho); let CepsW := 1 / (2 * a * P.rho)
  let Cc := (P.gamma1 * Real.exp P.gamma) ^ 2 / (2 * a * P.rho)
  Real.exp (2 * d) * P.rho ^ 2 * CeW + a * Real.exp (k + d) * Cs ^ 2 * (1 + 3 * LBar ^ 2) * Cc +
    Real.exp k * Cs ^ 2 * (3 + 3 * LBar ^ 2) * Cc +
    Real.exp (d + 2 * k) * P.rho ^ 2 * (3 + 3 * KBar ^ 2) * (CeW + CepsW)

theorem lyapTheta1_def (P : SystemParams) : lyapTheta1 P =
    let a := lyapA P; let d := lyapDelta P; let k := lyapK P
    let KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
    let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
    let Cs := kernelTimeSchurConst P.lam P.mu P.r P.cBar
    let CeW := Real.exp P.gamma / (2 * P.rho); let CepsW := 1 / (2 * a * P.rho)
    let Cc := (P.gamma1 * Real.exp P.gamma) ^ 2 / (2 * a * P.rho)
    Real.exp (2 * d) * P.rho ^ 2 * CeW + a * Real.exp (k + d) * Cs ^ 2 * (1 + 3 * LBar ^ 2) * Cc +
      Real.exp k * Cs ^ 2 * (3 + 3 * LBar ^ 2) * Cc +
      Real.exp (d + 2 * k) * P.rho ^ 2 * (3 + 3 * KBar ^ 2) * (CeW + CepsW) := by rfl

theorem lyapTheta1_pos (P : SystemParams) : 0 < lyapTheta1 P := by
  rw [lyapTheta1_def]; have := lyapA_pos P; have := P.hrho; have := P.hgamma1
  have := kernelTimeSchurConst_pos P.hlam P.hmu P.r P.cBar; positivity

/-- Explicit constant `Θ₂ > 1` bounding `∫₀^∞ l₇(t) dt ≤ Θ₂ V₃(0)`. -/
def lyapTheta2 (P : SystemParams) : ℝ :=
  let a := lyapA P; let KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
  let Ce := Real.exp P.gamma / (P.gamma * P.lam); let Ceps := 1 / (a * P.mu * P.gamma)
  1 + 2 * (1 + a) * Real.exp (-lyapDelta P) * (Ce + Ceps) +
    a * Real.exp (lyapK P) * (2 + 2 * KBar ^ 2) * P.cBar ^ 2 * Ce

theorem lyapTheta2_def (P : SystemParams) : lyapTheta2 P =
    let a := lyapA P; let KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
    let Ce := Real.exp P.gamma / (P.gamma * P.lam); let Ceps := 1 / (a * P.mu * P.gamma)
    1 + 2 * (1 + a) * Real.exp (-lyapDelta P) * (Ce + Ceps) +
      a * Real.exp (lyapK P) * (2 + 2 * KBar ^ 2) * P.cBar ^ 2 * Ce := by rfl

theorem one_lt_lyapTheta2 (P : SystemParams) : 1 < lyapTheta2 P := by
  rw [lyapTheta2_def]; have := lyapA_pos P; have := P.hlam; have := P.hmu; have := P.hgamma
  have h1 : 0 < 2 * (1 + lyapA P) * Real.exp (-lyapDelta P) *
      (Real.exp P.gamma / (P.gamma * P.lam) + 1 / (lyapA P * P.mu * P.gamma)) := by positivity
  have h2 : 0 ≤ lyapA P * Real.exp (lyapK P) *
      (2 + 2 * (kernelBoundKBar P.lam P.mu P.r P.cBar) ^ 2) * P.cBar ^ 2 *
      (Real.exp P.gamma / (P.gamma * P.lam)) := by positivity
  linarith

/-! ## Section 3: Pointwise Target-System Energy Estimates -/

private abbrev targetZ {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) (x t : ℝ) : ℝ :=
  backsteppingT (kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
    (kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t))
    (fun ξ ↦ sol.uHat ξ t) (fun ξ ↦ sol.vHat ξ t) x

private lemma slice_cont {f fx ft : ℝ → ℝ → ℝ} (hf : IsC1OnStrip f fx ft)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : ContinuousOn (fun x ↦ f x t) (Icc (0 : ℝ) 1) :=
  ((isC1OnStrip_iff _ _ _).mp hf).1.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hx ↦ ⟨hx, ht⟩

private lemma varpiNormSq_nonneg (u v : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ varpiNormSq u v t := by
  rw [varpiNormSq_def]; exact add_nonneg (spatialL2Sq_nonneg _) (spatialL2Sq_nonneg _)

private lemma spatialL2Sq_decomp_le {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    spatialL2Sq f ≤ 2 * spatialL2Sq g + 2 * spatialL2Sq (fun x ↦ f x - g x) := by
  rw [spatialL2Sq_def, spatialL2Sq_def, spatialL2Sq_def]
  have h1 : IntervalIntegrable (fun x ↦ 2 * (g x) ^ 2) volume 0 1 :=
    (continuousOn_const.mul (hg.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun x ↦ 2 * (f x - g x) ^ 2) volume 0 1 :=
    (continuousOn_const.mul ((hf.sub hg).pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hm : (∫ x in (0 : ℝ)..1, (f x) ^ 2) ≤
      ∫ x in (0 : ℝ)..1, (2 * (g x) ^ 2 + 2 * (f x - g x) ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)
      (h1.add h2) fun x _ ↦ by nlinarith [sq_nonneg (f x - 2 * g x)]
  rwa [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm

private lemma lyapV1_nonneg (d : ℝ) (w : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ lyapV1 d w t := by
  rw [lyapV1_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
    (sq_nonneg _)

private lemma lyapV2_nonneg (k : ℝ) (z : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ lyapV2 k z t := by
  rw [lyapV2_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
    (sq_nonneg _)

private lemma exp_neg_mul_spatialL2Sq_le_lyapV1 {d : ℝ} (hd : 0 ≤ d) {w : ℝ → ℝ → ℝ}
    {t : ℝ} (hw : ContinuousOn (fun x ↦ w x t) (Icc (0 : ℝ) 1)) :
    Real.exp (-d) * spatialL2Sq (fun x ↦ w x t) ≤ lyapV1 d w t := by
  rw [spatialL2Sq_def, lyapV1_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_const.mul (hw.pow 2)).intervalIntegrable_of_Icc zero_le_one)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (hw.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2])) (sq_nonneg _)

private lemma spatialL2Sq_le_exp_lyapV1 {d : ℝ} (hd : 0 ≤ d) {w : ℝ → ℝ → ℝ}
    {t : ℝ} (hw : ContinuousOn (fun x ↦ w x t) (Icc (0 : ℝ) 1)) :
    spatialL2Sq (fun x ↦ w x t) ≤ Real.exp d * lyapV1 d w t := by
  have h := mul_le_mul_of_nonneg_left (exp_neg_mul_spatialL2Sq_le_lyapV1 hd hw) (Real.exp_pos d).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

private lemma spatialL2Sq_le_lyapV2 {k : ℝ} (hk : 0 ≤ k) {z : ℝ → ℝ → ℝ}
    {t : ℝ} (hz : ContinuousOn (fun x ↦ z x t) (Icc (0 : ℝ) 1)) :
    spatialL2Sq (fun x ↦ z x t) ≤ lyapV2 k z t := by
  rw [spatialL2Sq_def, lyapV2_def]
  refine intervalIntegral.integral_mono_on zero_le_one ((hz.pow 2).intervalIntegrable_of_Icc
    zero_le_one) (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hz.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun x hx ↦ by
        nlinarith [Real.one_le_exp (mul_nonneg hk hx.1), sq_nonneg (z x t)]

private lemma young_exp_W {d A W : ℝ} (hW : 0 ≤ W) :
    2 * A * W ≤ Real.exp d * A ^ 2 * W + Real.exp (-d) * W := by
  have he1 : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he2 : Real.exp d ^ 2 * Real.exp (-d) = Real.exp d := by rw [sq, mul_assoc, he1, mul_one]
  have hsq := mul_nonneg (sq_nonneg (Real.exp d * A - 1)) (mul_nonneg (Real.exp_pos (-d)).le hW)
  have hex : (Real.exp d * A - 1) ^ 2 * (Real.exp (-d) * W) =
      Real.exp d * A ^ 2 * W - 2 * A * W + Real.exp (-d) * W := by
    calc _ = (Real.exp d ^ 2 * Real.exp (-d)) * A ^ 2 * W -
            2 * (Real.exp d * Real.exp (-d)) * A * W + Real.exp (-d) * W := by ring
      _ = _ := by rw [he1, he2]; ring
  linarith

private lemma integral_exp_mul_le_abs {α C M : ℝ} {f g : ℝ → ℝ} (hM : 0 ≤ M)
    (hα : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (α * x) ≤ C)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, 2 * Real.exp (α * x) * f x * (M * g x)) ≤
      2 * C * M * ∫ x in (0 : ℝ)..1, |f x| * |g x| := by
  have hexp : ContinuousOn (fun x ↦ Real.exp (α * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hm : (∫ x in (0 : ℝ)..1, 2 * Real.exp (α * x) * f x * (M * g x)) ≤
      ∫ x in (0 : ℝ)..1, (2 * C * M) * (|f x| * |g x|) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((((continuousOn_const.mul hexp).mul hf).mul
        (continuousOn_const.mul hg)).intervalIntegrable_of_Icc zero_le_one)
      ((continuousOn_const.mul (hf.abs.mul hg.abs)).intervalIntegrable_of_Icc zero_le_one)
      fun x hx ↦ by
        have h1 : f x * g x ≤ |f x| * |g x| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : Real.exp (α * x) * (f x * g x) ≤ C * (|f x| * |g x|) :=
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right (hα x hx) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg two_pos.le hM)
        linarith
  rwa [intervalIntegral.integral_const_mul] at hm

private lemma targetZ_slice_cont {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ContinuousOn (fun x ↦ targetZ sol x t) (Icc (0 : ℝ) 1) := by
  have hc := slice_cont sol.hcHat_c1 ht; have hu := slice_cont sol.huHat_c1 ht
  have hv := slice_cont sol.hvHat_c1 ht
  exact ((hv.sub (continuousOn_volterra_tri (continuousOn_kernelKu P.hlam P.hmu P.r hc) hu)).sub
    (continuousOn_volterra_tri (continuousOn_kernelKv P.hlam P.hmu P.r hc) hv)).congr
      fun x _ ↦ backsteppingT_def _ _ _ _ x

private lemma vHat_spatialL2Sq_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
    spatialL2Sq (fun x ↦ sol.vHat x t) ≤
      3 * LBar ^ 2 * spatialL2Sq (fun x ↦ sol.uHat x t) +
        (3 + 3 * LBar ^ 2) * spatialL2Sq (fun x ↦ targetZ sol x t) := by
  intro LBar
  have hc := slice_cont sol.hcHat_c1 ht; have hu := slice_cont sol.huHat_c1 ht
  have hv := slice_cont sol.hvHat_c1 ht
  have heq : spatialL2Sq (fun x ↦ sol.vHat x t) =
      spatialL2Sq (backsteppingTInv (inverseKernelLu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
        (inverseKernelLv P.lam P.mu P.r (fun s ↦ sol.cHat s t))
        (fun x ↦ sol.uHat x t) (fun x ↦ targetZ sol x t)) := by
    rw [spatialL2Sq_def, spatialL2Sq_def]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [backsteppingTInv_backsteppingT P.hlam P.hmu hc hu hv hx]
  rw [heq]
  exact spatialL2Sq_backsteppingTInv_le (inverseBoundLBar_pos P.hlam P.hmu P.r P.cBar).le
    (continuousOn_inverseKernelLu P.hlam P.hmu P.r hc)
    (continuousOn_inverseKernelLv P.hlam P.hmu P.r hc)
    (fun p hp ↦ abs_inverseKernelLu_le P.hlam P.hmu hc (fun x hx ↦ sol.hcHat_bound x hx t ht) hp)
    (fun p hp ↦ abs_inverseKernelLv_le P.hlam P.hmu hc (fun x hx ↦ sol.hcHat_bound x hx t ht) hp)
    hu (targetZ_slice_cont sol ht)

private lemma varpiNormSq_exp_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
    Real.exp (-lyapDelta P) * varpiNormSq sol.u sol.v t ≤
      (2 + 2 * (3 * LBar ^ 2)) * lyapV1 (lyapDelta P) sol.uHat t +
        Real.exp (-lyapDelta P) * (2 * (3 + 3 * LBar ^ 2)) * lyapV2 (lyapK P) (targetZ sol) t +
        2 * Real.exp (-lyapDelta P) *
          (spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t) +
            spatialL2Sq (fun x ↦ sol.v x t - sol.vHat x t)) := by
  intro LBar
  have hu_le := spatialL2Sq_decomp_le (slice_cont sol.hu_c1 ht) (slice_cont sol.huHat_c1 ht)
  have hv_le := spatialL2Sq_decomp_le (slice_cont sol.hv_c1 ht) (slice_cont sol.hvHat_c1 ht)
  have hvH_le := vHat_spatialL2Sq_le sol ht
  have hwV1 := exp_neg_mul_spatialL2Sq_le_lyapV1 (lyapDelta_pos P).le (slice_cont sol.huHat_c1 ht)
  have hzV2 := spatialL2Sq_le_lyapV2 (lyapK_pos P).le (targetZ_slice_cont sol ht)
  have hW : varpiNormSq sol.u sol.v t ≤
      (2 + 2 * (3 * LBar ^ 2)) * spatialL2Sq (fun x ↦ sol.uHat x t) +
        (2 * (3 + 3 * LBar ^ 2)) * spatialL2Sq (fun x ↦ targetZ sol x t) +
        2 * (spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t) +
          spatialL2Sq (fun x ↦ sol.v x t - sol.vHat x t)) := by
    rw [varpiNormSq_def]; linarith
  have h1 := mul_le_mul_of_nonneg_left hW (Real.exp_pos (-lyapDelta P)).le
  nlinarith [mul_le_mul_of_nonneg_left hwV1 (show 0 ≤ 2 + 2 * (3 * LBar ^ 2) by positivity),
    mul_le_mul_of_nonneg_left hzV2
      (show 0 ≤ Real.exp (-lyapDelta P) * (2 * (3 + 3 * LBar ^ 2)) by positivity)]

private lemma target_z1_sq_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ}
    (happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    (targetZ sol 1 t) ^ 2 ≤ lyapGammaConst P * ε ^ 2 *
        lyapV (lyapA P) (lyapDelta P) (lyapK P) sol.uHat (targetZ sol) t := by
  obtain ⟨_, _, _, _, _, _, hbc1⟩ := adaptiveTarget_c1_pde sol
  have hc := slice_cont sol.hcHat_c1 ht; have huH := slice_cont sol.huHat_c1 ht
  have hvH := slice_cont sol.hvHat_c1 ht
  have hKu_t := (continuousOn_kernelKu P.hlam P.hmu P.r hc).comp
    (continuousOn_const.prodMk continuousOn_id) fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) ↦ ⟨hξ.1, hξ.2,
      le_rfl⟩
  have hKv_t := (continuousOn_kernelKv P.hlam P.hmu P.r hc).comp
    (continuousOn_const.prodMk continuousOn_id) fun ξ (hξ : ξ ∈ Icc (0 : ℝ) 1) ↦ ⟨hξ.1, hξ.2,
      le_rfl⟩
  have habs_z1 : |targetZ sol 1 t| ≤
      ε * ((∫ ξ in (0 : ℝ)..1, |sol.uHat ξ t|) + ∫ ξ in (0 : ℝ)..1, |sol.vHat ξ t|) := by
    have hz1_eq : targetZ sol 1 t = ∫ ξ in (0 : ℝ)..1,
        ((KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)) * sol.uHat ξ t +
          (KvHat (1, ξ) t -
            kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)) * sol.vHat ξ t) :=
      hbc1 t ht
    rw [hz1_eq]
    have h2 : ∫ ξ in (0 : ℝ)..1,
        |(KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)) * sol.uHat ξ t +
        (KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)) * sol.vHat ξ t| ≤
        ∫ ξ in (0 : ℝ)..1, ε * (|sol.uHat ξ t| + |sol.vHat ξ t|) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((((((sol.hKuHat_cont t ht).sub hKu_t).mul huH).add
          (((sol.hKvHat_cont t ht).sub hKv_t).mul hvH))).abs.intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul (huH.abs.add hvH.abs)).intervalIntegrable_of_Icc zero_le_one)
        fun ξ hξ ↦ by
          have ⟨hdu, hdv⟩ := happrox t ht ξ hξ
          have htri := abs_add_le
            ((KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)) *
              sol.uHat ξ t)
            ((KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)) *
              sol.vHat ξ t)
          rw [abs_mul, abs_mul] at htri
          nlinarith [mul_le_mul_of_nonneg_right hdu (abs_nonneg (sol.uHat ξ t)),
            mul_le_mul_of_nonneg_right hdv (abs_nonneg (sol.vHat ξ t))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (huH.abs.intervalIntegrable_of_Icc zero_le_one)
      (hvH.abs.intervalIntegrable_of_Icc zero_le_one)] at h2
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans h2
  have hcs_u := intervalIntegral_cauchy_schwarz zero_le_one huH (continuousOn_const (c := (1 : ℝ)))
  have hcs_v := intervalIntegral_cauchy_schwarz zero_le_one hvH (continuousOn_const (c := (1 : ℝ)))
  simp only [abs_one, mul_one, one_pow, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hcs_u hcs_v
  have hz1_sq : (targetZ sol 1 t) ^ 2 ≤
      2 * ε ^ 2 * (spatialL2Sq (fun x ↦ sol.uHat x t) + spatialL2Sq (fun x ↦ sol.vHat x t)) := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs_z1 2; rw [sq_abs, mul_pow] at hpow
    have hsum : ((∫ ξ in (0 : ℝ)..1, |sol.uHat ξ t|) + ∫ ξ in (0 : ℝ)..1, |sol.vHat ξ t|) ^ 2 ≤
        2 * (spatialL2Sq (fun x ↦ sol.uHat x t) + spatialL2Sq (fun x ↦ sol.vHat x t)) := by
      rw [spatialL2Sq_def, spatialL2Sq_def]
      nlinarith [sq_nonneg ((∫ ξ in (0 : ℝ)..1, |sol.uHat ξ t|) -
        ∫ ξ in (0 : ℝ)..1, |sol.vHat ξ t|)]
    exact hpow.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg ε)).trans_eq (by ring))
  set LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  set M := max ((1 + 3 * LBar ^ 2) * Real.exp (lyapDelta P)) ((3 + 3 * LBar ^ 2) / lyapA P)
  have ha := lyapA_pos P
  have h1 : (1 + 3 * LBar ^ 2) * spatialL2Sq (fun x ↦ sol.uHat x t) ≤
      M * lyapV1 (lyapDelta P) sol.uHat t :=
    (mul_le_mul_of_nonneg_left (spatialL2Sq_le_exp_lyapV1 (lyapDelta_pos P).le huH)
      (by positivity)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (lyapV1_nonneg _ _ _))
  have h2 : (3 + 3 * LBar ^ 2) * spatialL2Sq (fun x ↦ targetZ sol x t) ≤
      M * (lyapA P * lyapV2 (lyapK P) (targetZ sol) t) :=
    ((mul_le_mul_of_nonneg_left (spatialL2Sq_le_lyapV2 (lyapK_pos P).le (targetZ_slice_cont sol ht))
      (by positivity)).trans_eq (by field_simp [ha.ne'])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ha.le (lyapV2_nonneg _ _ _)))
  have hsum_V : spatialL2Sq (fun x ↦ sol.uHat x t) + spatialL2Sq (fun x ↦ sol.vHat x t) ≤
      M * lyapV (lyapA P) (lyapDelta P) (lyapK P) sol.uHat (targetZ sol) t := by
    rw [lyapV_def]; linarith [vHat_spatialL2Sq_le sol ht]
  exact hz1_sq.trans ((mul_le_mul_of_nonneg_left hsum_V (by positivity)).trans_eq
    (by rw [lyapGammaConst_def]; ring))

private lemma target_V1_deriv_bound {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
    let d := lyapDelta P
    (∫ x in (0 : ℝ)..1, 2 * Real.exp (-(d * x)) * sol.uHat x t * sol.uHat_t x t) ≤
      P.lam * P.r ^ 2 * (targetZ sol 0 t) ^ 2 -
        (P.lam * d - (2 + 2 * (3 * LBar ^ 2))) * lyapV1 d sol.uHat t +
        Real.exp (-d) * (2 * (3 + 3 * LBar ^ 2)) * lyapV2 (lyapK P) (targetZ sol) t +
        (Real.exp (2 * d) * P.rho ^ 2 * spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t) *
          varpiNormSq sol.u sol.v t) * lyapV1 d sol.uHat t +
        2 * Real.exp (-d) * (spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t) +
            spatialL2Sq (fun x ↦ sol.v x t - sol.vHat x t)) := by
  intro LBar d
  have huH := slice_cont sol.huHat_c1 ht; have he := slice_cont (sol.hu_c1.sub sol.huHat_c1) ht
  have huHx : ContinuousOn (fun x ↦ sol.uHat_x x t) (Icc (0 : ℝ) 1) :=
    ((isC1OnStrip_iff _ _ _).mp sol.huHat_c1).2.1.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, ht⟩
  have hexp_c : ContinuousOn (fun x ↦ Real.exp ((-d) * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  set W := varpiNormSq sol.u sol.v t; have hW_nn : 0 ≤ W := varpiNormSq_nonneg sol.u sol.v t
  have hsplit : (∫ x in (0 : ℝ)..1, 2 * Real.exp (-(d * x)) * sol.uHat x t * sol.uHat_t x t) =
      (-P.lam) * (∫ x in (0 : ℝ)..1, 2 * Real.exp ((-d) * x) * sol.uHat x t * sol.uHat_x x t) +
      ∫ x in (0 : ℝ)..1, 2 * Real.exp ((-d) * x) * sol.uHat x t *
        ((P.rho * W) * (sol.u x t - sol.uHat x t)) := by
    have hi1 : IntervalIntegrable (fun x ↦ (-P.lam) *
        (2 * Real.exp ((-d) * x) * sol.uHat x t * sol.uHat_x x t)) volume 0 1 :=
      (continuousOn_const.mul (((continuousOn_const.mul hexp_c).mul huH).mul
        huHx)).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun x ↦ 2 * Real.exp ((-d) * x) * sol.uHat x t *
        ((P.rho * W) * (sol.u x t - sol.uHat x t))) volume 0 1 :=
      (((continuousOn_const.mul hexp_c).mul huH).mul
        (continuousOn_const.mul he)).intervalIntegrable_of_Icc zero_le_one
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx; rw [sol.hid_u x hx t ht, neg_mul]; dsimp only [W]; ring
  have hibp := integral_exp_mul_deriv_sq (-d) huH huHx
    fun x hx ↦ sol.huHat_c1.hasDerivWithinAt_x ht hx
  rw [show (∫ x in (0 : ℝ)..1, Real.exp ((-d) * x) * (sol.uHat x t) ^ 2) = lyapV1 d sol.uHat t by
    rw [lyapV1_def]; exact intervalIntegral.integral_congr fun _ _ ↦ by rw [neg_mul]] at hibp
  have hbc0 : sol.uHat 0 t = P.r * targetZ sol 0 t := by
    rw [targetZ, backsteppingT_def, intervalIntegral.integral_same, intervalIntegral.integral_same]
    simp [sol.hid_bc0 t ht]
  have htrans : (-P.lam) * (∫ x in (0 : ℝ)..1, 2 * Real.exp ((-d) * x) * sol.uHat x t *
      sol.uHat_x x t) ≤
        P.lam * P.r ^ 2 * (targetZ sol 0 t) ^ 2 - P.lam * d * lyapV1 d sol.uHat t := by
    rw [hibp, hbc0]; have := P.hlam
    nlinarith [show 0 ≤ P.lam * Real.exp (-d) * (sol.uHat 1 t) ^ 2 by positivity]
  set Iwe := ∫ x in (0 : ℝ)..1, |sol.uHat x t| * |sol.u x t - sol.uHat x t|
  have hforc1 := integral_exp_mul_le_abs (α := -d) (C := 1) (mul_nonneg P.hrho.le hW_nn)
    (fun x hx ↦ Real.exp_le_one_iff.mpr (by nlinarith [lyapDelta_pos P, hx.1])) huH he
  have hyoung := young_exp_W (d := d) (A := P.rho * Iwe) hW_nn
  have hcs := intervalIntegral_cauchy_schwarz zero_le_one huH he
  rw [← spatialL2Sq_def, ← spatialL2Sq_def] at hcs
  have hIwe : Real.exp d * (P.rho * Iwe) ^ 2 * W ≤
      (Real.exp (2 * d) * P.rho ^ 2 * spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t) * W) *
        lyapV1 d sol.uHat t := by
    have h1 := hcs.trans (mul_le_mul_of_nonneg_right
      (spatialL2Sq_le_exp_lyapV1 (lyapDelta_pos P).le huH) (spatialL2Sq_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
      (mul_nonneg (Real.exp_pos d).le (sq_nonneg P.rho))) hW_nn
    have hex2 : Real.exp d * Real.exp d = Real.exp (2 * d) := by rw [← Real.exp_add]; congr 1; ring
    rw [mul_pow]
    calc Real.exp d * (P.rho ^ 2 * Iwe ^ 2) * W
        = Real.exp d * P.rho ^ 2 * Iwe ^ 2 * W := by ring
      _ ≤ Real.exp d * P.rho ^ 2 * (Real.exp d * lyapV1 d sol.uHat t *
            spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t)) * W := h2
      _ = _ := by rw [← hex2]; ring
  have hW_exp := varpiNormSq_exp_le sol ht
  dsimp only [Iwe, d, LBar, W] at hforc1 hyoung hIwe hW_exp ⊢; linarith

private lemma target_V2_deriv_bound {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {zx zt : ℝ → ℝ → ℝ}
    (hz_c1 : IsC1OnStrip (targetZ sol) zx zt)
    (hpde : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ici (0 : ℝ),
      zt x t = P.mu * zx x t -
        (∫ ξ in (0 : ℝ)..x, kernelKu_t P.lam P.mu P.r sol.cHat sol.cHat_t (x, ξ) t * sol.uHat ξ t) -
        (∫ ξ in (0 : ℝ)..x, kernelKv_t P.lam P.mu P.r sol.cHat sol.cHat_t (x, ξ) t * sol.vHat ξ t) +
        backsteppingT (kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
          (kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t))
          (fun ξ ↦ P.rho * (sol.u ξ t - sol.uHat ξ t) * varpiNormSq sol.u sol.v t)
          (fun ξ ↦ sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t) +
            P.rho * (sol.v ξ t - sol.vHat ξ t) * varpiNormSq sol.u sol.v t) x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
    let LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
    let Cs := kernelTimeSchurConst P.lam P.mu P.r P.cBar
    let d := lyapDelta P; let k := lyapK P
    let cSq := (∫ s in (0 : ℝ)..1, |sol.cHat_t s t|) ^ 2
    let nE := spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t)
    let nEps := spatialL2Sq (fun x ↦ sol.v x t - sol.vHat x t)
    (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * zt x t) ≤
      P.mu * Real.exp k * (targetZ sol 1 t) ^ 2 - P.mu * (targetZ sol 0 t) ^ 2 +
        (2 + 2 * (3 * LBar ^ 2)) * lyapV1 d sol.uHat t -
        (P.mu * k - 3 - Real.exp (-d) * (2 * (3 + 3 * LBar ^ 2))) * lyapV2 k (targetZ sol) t +
        (Real.exp (k + d) * Cs ^ 2 * (1 + 3 * LBar ^ 2) * cSq) * lyapV1 d sol.uHat t +
        (Real.exp k * Cs ^ 2 * (3 + 3 * LBar ^ 2) * cSq +
          Real.exp (d + 2 * k) * P.rho ^ 2 * (3 + 3 * KBar ^ 2) * (nE + nEps) *
            varpiNormSq sol.u sol.v t) * lyapV2 k (targetZ sol) t +
        (Real.exp k * (2 + 2 * KBar ^ 2) * P.cBar ^ 2 * nE +
          2 * Real.exp (-d) * (nE + nEps)) := by
  intro KBar LBar Cs d k cSq nE nEps
  have hz := slice_cont hz_c1 ht; have huH := slice_cont sol.huHat_c1 ht
  have hvH := slice_cont sol.hvHat_c1 ht; have hc := slice_cont sol.hcHat_c1 ht
  have he := slice_cont (sol.hu_c1.sub sol.huHat_c1) ht
  have heps := slice_cont (sol.hv_c1.sub sol.hvHat_c1) ht
  have hzx : ContinuousOn (fun x ↦ zx x t) (Icc (0 : ℝ) 1) :=
    ((isC1OnStrip_iff _ _ _).mp hz_c1).2.1.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, ht⟩
  have hKu_c := continuousOn_kernelKu P.hlam P.hmu P.r hc
  have hKv_c := continuousOn_kernelKv P.hlam P.hmu P.r hc
  have hKu_bd : ∀ p ∈ kernelTriangle, |kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) p| ≤ KBar :=
    fun p hp ↦ abs_kernelKu_le P.hlam P.hmu hc (fun x hx ↦ sol.hcHat_bound x hx t ht) hp
  have hKv_bd : ∀ p ∈ kernelTriangle, |kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) p| ≤ KBar :=
    fun p hp ↦ abs_kernelKv_le P.hlam P.hmu hc (fun x hx ↦ sol.hcHat_bound x hx t ht) hp
  have hcH0 := ((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).1
  have hcHt0 := ((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).2.2.1
  set W := varpiNormSq sol.u sol.v t; have hW_nn : 0 ≤ W := varpiNormSq_nonneg sol.u sol.v t
  let Iu : ℝ → ℝ := fun x ↦
    ∫ ξ in (0 : ℝ)..x, kernelKu_t P.lam P.mu P.r sol.cHat sol.cHat_t (x, ξ) t * sol.uHat ξ t
  let Iv : ℝ → ℝ := fun x ↦
    ∫ ξ in (0 : ℝ)..x, kernelKv_t P.lam P.mu P.r sol.cHat sol.cHat_t (x, ξ) t * sol.vHat ξ t
  let Tc := backsteppingT (kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
    (kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t)) (fun _ ↦ 0)
    (fun ξ ↦ sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t))
  let Tee := backsteppingT (kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
    (kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t))
    (fun ξ ↦ sol.u ξ t - sol.uHat ξ t) (fun ξ ↦ sol.v ξ t - sol.vHat ξ t)
  have hIu_c : ContinuousOn Iu (Icc (0 : ℝ) 1) := continuousOn_volterra_tri
    ((continuousOn_kernelKu_t P.hlam P.hmu hcH0 hcHt0).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hp ↦ ⟨hp, ht⟩) huH
  have hIv_c : ContinuousOn Iv (Icc (0 : ℝ) 1) := continuousOn_volterra_tri
    ((continuousOn_kernelKv_t P.hlam P.hmu hcH0 hcHt0).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hp ↦ ⟨hp, ht⟩) hvH
  have hTc_c : ContinuousOn Tc (Icc (0 : ℝ) 1) :=
    (((hc.mul he).sub (continuousOn_volterra_tri hKu_c continuousOn_const)).sub
      (continuousOn_volterra_tri hKv_c (hc.mul he))).congr fun x _ ↦ backsteppingT_def _ _ _ _ x
  have hTee_c : ContinuousOn Tee (Icc (0 : ℝ) 1) :=
    ((heps.sub (continuousOn_volterra_tri hKu_c he)).sub
      (continuousOn_volterra_tri hKv_c heps)).congr fun x _ ↦ backsteppingT_def _ _ _ _ x
  have hT_lin : ∀ x ∈ Icc (0 : ℝ) 1,
      backsteppingT (kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
        (kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t))
        (fun ξ ↦ P.rho * (sol.u ξ t - sol.uHat ξ t) * W)
        (fun ξ ↦ sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t) +
          P.rho * (sol.v ξ t - sol.vHat ξ t) * W) x = Tc x + P.rho * W * Tee x := fun x hx ↦ by
    have hKv_x : ContinuousOn (fun ξ ↦ kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ))
        (Icc (0 : ℝ) x) := hKv_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun ξ hξ ↦ ⟨hξ.1, hξ.2, hx.2⟩
    dsimp only [Tc, Tee]; rw [backsteppingT_def, backsteppingT_def, backsteppingT_def]
    have h1 : (∫ ξ in (0 : ℝ)..x, kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ) *
        (P.rho * (sol.u ξ t - sol.uHat ξ t) * W)) = (P.rho * W) * ∫ ξ in (0 : ℝ)..x,
        kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ) * (sol.u ξ t - sol.uHat ξ t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have h2a : IntervalIntegrable (fun ξ ↦ kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ) *
        (sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t))) volume 0 x :=
      (hKv_x.mul ((hc.mono (Icc_subset_Icc_right hx.2)).mul
        (he.mono (Icc_subset_Icc_right hx.2)))).intervalIntegrable_of_Icc hx.1
    have h2b : IntervalIntegrable (fun ξ ↦ kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ) *
        (sol.v ξ t - sol.vHat ξ t)) volume 0 x :=
      (hKv_x.mul (heps.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
    have h2 : (∫ ξ in (0 : ℝ)..x, kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ) *
        (sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t) + P.rho * (sol.v ξ t - sol.vHat ξ t) * W)) =
        (∫ ξ in (0 : ℝ)..x, kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ) *
          (sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t))) + (P.rho * W) * ∫ ξ in (0 : ℝ)..x,
          kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (x, ξ) * (sol.v ξ t - sol.vHat ξ t) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add h2a (h2b.const_mul (P.rho * W))]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    simp only [mul_zero, intervalIntegral.integral_zero, sub_zero]; rw [h1, h2]; ring
  have hexp_c : ContinuousOn (fun x ↦ Real.exp (k * x)) (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hwt_z := ((continuousOn_const (c := (2 : ℝ))).mul hexp_c).mul hz
  have hI0 : IntervalIntegrable (fun x ↦ 2 * Real.exp (k * x) * targetZ sol x t * (P.mu * zx x t))
      volume 0 1 := (hwt_z.mul (continuousOn_const.mul hzx)).intervalIntegrable_of_Icc zero_le_one
  have hI1 : IntervalIntegrable (fun x ↦ 2 * Real.exp (k * x) * targetZ sol x t * (-Iu x))
      volume 0 1 := (hwt_z.mul hIu_c.neg).intervalIntegrable_of_Icc zero_le_one
  have hI2 : IntervalIntegrable (fun x ↦ 2 * Real.exp (k * x) * targetZ sol x t * (-Iv x))
      volume 0 1 := (hwt_z.mul hIv_c.neg).intervalIntegrable_of_Icc zero_le_one
  have hI3 : IntervalIntegrable (fun x ↦ 2 * Real.exp (k * x) * targetZ sol x t * Tc x)
      volume 0 1 := (hwt_z.mul hTc_c).intervalIntegrable_of_Icc zero_le_one
  have hI4 : IntervalIntegrable (fun x ↦
      2 * Real.exp (k * x) * targetZ sol x t * ((P.rho * W) * Tee x)) volume 0 1 :=
    (hwt_z.mul (continuousOn_const.mul hTee_c)).intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * zt x t) =
      ((((∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * (P.mu * zx x t)) +
        ∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * (-Iu x)) +
        ∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * (-Iv x)) +
        ∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * Tc x) +
        ∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * ((P.rho * W) * Tee x) := by
    rw [← intervalIntegral.integral_add hI0 hI1, ← intervalIntegral.integral_add (hI0.add hI1) hI2,
      ← intervalIntegral.integral_add ((hI0.add hI1).add hI2) hI3,
      ← intervalIntegral.integral_add (((hI0.add hI1).add hI2).add hI3) hI4]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx; rw [hpde x hx t ht, hT_lin x hx]; dsimp only [Iu, Iv]; ring
  have htrans : (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * (P.mu * zx x t)) =
      P.mu * Real.exp k * (targetZ sol 1 t) ^ 2 - P.mu * (targetZ sol 0 t) ^ 2 -
        P.mu * k * lyapV2 k (targetZ sol) t := by
    rw [show (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * (P.mu * zx x t)) =
        P.mu * ∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * zx x t by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    rw [integral_exp_mul_deriv_sq k hz hzx fun x hx ↦ hz_c1.hasDerivWithinAt_x ht hx, ← lyapV2_def]
    ring
  have hyoung_exp : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (0 : ℝ) 1) →
      (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * f x) ≤
        lyapV2 k (targetZ sol) t + Real.exp k * spatialL2Sq f := fun {f} hf ↦ by
    have hiA : IntervalIntegrable (fun x ↦ Real.exp (k * x) * (targetZ sol x t) ^ 2) volume 0 1 :=
      (hexp_c.mul (hz.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have hiB : IntervalIntegrable (fun x ↦ Real.exp k * (f x) ^ 2) volume 0 1 :=
      (continuousOn_const.mul (hf.pow 2)).intervalIntegrable_of_Icc zero_le_one
    have hm : (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * f x) ≤
        ∫ x in (0 : ℝ)..1, (Real.exp (k * x) * (targetZ sol x t) ^ 2 + Real.exp k * (f x) ^ 2) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hwt_z.mul hf).intervalIntegrable_of_Icc zero_le_one) (hiA.add hiB) fun x hx ↦ by
          have h1 : 2 * Real.exp (k * x) * targetZ sol x t * f x ≤
              Real.exp (k * x) * (targetZ sol x t) ^ 2 + Real.exp (k * x) * (f x) ^ 2 := by
            nlinarith [sq_nonneg (targetZ sol x t - f x), Real.exp_pos (k * x)]
          have h2 : Real.exp (k * x) * (f x) ^ 2 ≤ Real.exp k * (f x) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith [lyapK_pos P, hx.2])) (sq_nonneg (f x))
          linarith
    rwa [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
      ← lyapV2_def, ← spatialL2Sq_def] at hm
  have hexp_add : Real.exp k * Real.exp d = Real.exp (k + d) := (Real.exp_add k d).symm
  have hterm1 : (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * (-Iu x)) ≤
      lyapV2 k (targetZ sol) t + Real.exp (k + d) * Cs ^ 2 * cSq * lyapV1 d sol.uHat t := by
    have hy := hyoung_exp hIu_c.neg
    rw [show spatialL2Sq (-Iu) = ∫ x in (0 : ℝ)..1, (Iu x) ^ 2 by
      rw [spatialL2Sq_def]; exact intervalIntegral.integral_congr fun _ _ ↦ by simp] at hy
    have hsch := kernelKu_t_schur_L2_le (r := P.r) P.hlam P.hmu hcH0 hcHt0 sol.hcHat_bound ht huH
    rw [← spatialL2Sq_def (f := fun ξ ↦ sol.uHat ξ t)] at hsch
    have hmul := mul_le_mul_of_nonneg_left (hsch.trans (mul_le_mul_of_nonneg_left
      (spatialL2Sq_le_exp_lyapV1 (lyapDelta_pos P).le huH) (by positivity))) (Real.exp_pos k).le
    calc _ ≤ lyapV2 k (targetZ sol) t + Real.exp k * (Cs ^ 2 * cSq *
          (Real.exp d * lyapV1 d sol.uHat t)) := by
          dsimp only [Pi.neg_apply, Iu, Cs, cSq, d] at hy hmul ⊢; linarith
      _ = _ := by rw [← hexp_add]; ring
  have hterm2 : (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * (-Iv x)) ≤
      lyapV2 k (targetZ sol) t +
        Real.exp (k + d) * Cs ^ 2 * (3 * LBar ^ 2) * cSq * lyapV1 d sol.uHat t +
        Real.exp k * Cs ^ 2 * (3 + 3 * LBar ^ 2) * cSq * lyapV2 k (targetZ sol) t := by
    have hy := hyoung_exp hIv_c.neg
    rw [show spatialL2Sq (-Iv) = ∫ x in (0 : ℝ)..1, (Iv x) ^ 2 by
      rw [spatialL2Sq_def]; exact intervalIntegral.integral_congr fun _ _ ↦ by simp] at hy
    have hsch := kernelKv_t_schur_L2_le (r := P.r) P.hlam P.hmu hcH0 hcHt0 sol.hcHat_bound ht hvH
    have hvH_V : spatialL2Sq (fun x ↦ sol.vHat x t) ≤
        3 * LBar ^ 2 * Real.exp d * lyapV1 d sol.uHat t +
          (3 + 3 * LBar ^ 2) * lyapV2 k (targetZ sol) t := by
      have ha1 := mul_le_mul_of_nonneg_left (spatialL2Sq_le_exp_lyapV1 (lyapDelta_pos P).le huH)
        (show 0 ≤ 3 * LBar ^ 2 by positivity)
      have ha2 := mul_le_mul_of_nonneg_left (spatialL2Sq_le_lyapV2 (lyapK_pos P).le hz)
        (show 0 ≤ 3 + 3 * LBar ^ 2 by positivity)
      linarith [vHat_spatialL2Sq_le sol ht]
    rw [← spatialL2Sq_def (f := fun ξ ↦ sol.vHat ξ t)] at hsch
    have hmul := mul_le_mul_of_nonneg_left (hsch.trans (mul_le_mul_of_nonneg_left hvH_V
      (by positivity))) (Real.exp_pos k).le
    calc _ ≤ lyapV2 k (targetZ sol) t + Real.exp k * (Cs ^ 2 * cSq *
          (3 * LBar ^ 2 * Real.exp d * lyapV1 d sol.uHat t +
            (3 + 3 * LBar ^ 2) * lyapV2 k (targetZ sol) t)) := by
          dsimp only [Pi.neg_apply, Iv, Cs, cSq, d] at hy hmul ⊢; linarith
      _ = _ := by rw [← hexp_add]; ring
  have hterm3 : (∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * targetZ sol x t * Tc x) ≤
      lyapV2 k (targetZ sol) t + Real.exp k * (2 + 2 * KBar ^ 2) * P.cBar ^ 2 * nE := by
    have hy := hyoung_exp hTc_c
    have hTc_le := spatialL2Sq_backsteppingT_zero_le
      (Ku := kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t))
      (g := fun ξ ↦ sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t))
      (kernelBoundKBar_pos P.hlam P.hmu P.r P.cBar).le hKv_c hKv_bd (hc.mul he)
    have hce_le : spatialL2Sq (fun ξ ↦ sol.cHat ξ t * (sol.u ξ t - sol.uHat ξ t)) ≤
        P.cBar ^ 2 * nE := by
      dsimp only [nE]; rw [spatialL2Sq_def, spatialL2Sq_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hc.mul he).pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.mul (he.pow 2)).intervalIntegrable_of_Icc zero_le_one) fun ξ hξ ↦ by
          rw [mul_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (sol.hcHat_bound ξ hξ t ht) 2
          rw [sq_abs] at hsq; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (hTc_le.trans (mul_le_mul_of_nonneg_left hce_le
      (by positivity))) (Real.exp_pos k).le
    dsimp only [Tc, KBar] at hy ⊢; linarith
  have hterm4 : (∫ x in (0 : ℝ)..1,
    2 * Real.exp (k * x) * targetZ sol x t * ((P.rho * W) * Tee x)) ≤
      (Real.exp (d + 2 * k) * P.rho ^ 2 * (3 + 3 * KBar ^ 2) * (nE + nEps) * W) *
          lyapV2 k (targetZ sol) t + (2 + 2 * (3 * LBar ^ 2)) * lyapV1 d sol.uHat t +
        Real.exp (-d) * (2 * (3 + 3 * LBar ^ 2)) * lyapV2 k (targetZ sol) t +
        2 * Real.exp (-d) * (nE + nEps) := by
    set IzT := ∫ x in (0 : ℝ)..1, |targetZ sol x t| * |Tee x|
    have h1 := integral_exp_mul_le_abs (α := k) (C := Real.exp k) (mul_nonneg P.hrho.le hW_nn)
      (fun x hx ↦ Real.exp_le_exp.mpr (by nlinarith [lyapK_pos P, hx.2])) hz hTee_c
    have hy := young_exp_W (d := d) (A := Real.exp k * P.rho * IzT) hW_nn
    have hex : Real.exp d * (Real.exp k * P.rho * IzT) ^ 2 =
        Real.exp (d + 2 * k) * P.rho ^ 2 * IzT ^ 2 := by
      have hkk : Real.exp d * Real.exp k ^ 2 = Real.exp (d + 2 * k) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, hkk]
    rw [hex] at hy
    have hcs := intervalIntegral_cauchy_schwarz zero_le_one hz hTee_c
    rw [← spatialL2Sq_def, ← spatialL2Sq_def] at hcs
    have hTee_le : spatialL2Sq Tee ≤ (3 + 3 * KBar ^ 2) * (nE + nEps) := by
      have hT := spatialL2Sq_backsteppingT_le (kernelBoundKBar_pos P.hlam P.hmu P.r P.cBar).le
        hKu_c hKv_c hKu_bd hKv_bd he heps
      nlinarith [spatialL2Sq_nonneg (fun x ↦ sol.u x t - sol.uHat x t)]
    have hIzT := hcs.trans (mul_le_mul (spatialL2Sq_le_lyapV2 (lyapK_pos P).le hz) hTee_le
      (spatialL2Sq_nonneg _) (lyapV2_nonneg _ _ _))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIzT
      (mul_nonneg (Real.exp_pos (d + 2 * k)).le (sq_nonneg P.rho))) hW_nn
    have hW_exp := varpiNormSq_exp_le sol ht
    dsimp only [IzT, d, k, LBar, KBar, W, nE, nEps] at h1 hy h2 hW_exp ⊢; linarith
  linarith

private lemma combine_target_ineq
    {V1 V2 V1' V2' z0sq z1sq a lam mu r d k Bw Bz l1 l2 l3 l4 l5 l7 ed ek : ℝ}
    (ha : 0 < a) (hV1_nn : 0 ≤ V1) (hV2_nn : 0 ≤ V2) (hz0 : 0 ≤ z0sq)
    (hl13 : 0 ≤ l1 + a * l3) (hl4 : 0 ≤ l4) (hed : ed ≤ 1) (hBz : 0 ≤ Bz)
    (hamu : a * mu = lam * r ^ 2 + 1) (hld : (1 + a) * Bw + 1 ≤ lam * d)
    (hmk : a * mu * k = 3 * a + (1 + a) * Bz + a)
    (hz1 : a * (mu * ek * z1sq) ≤ (1 / 2) * (V1 + a * V2))
    (hV1 : V1' ≤ lam * r ^ 2 * z0sq - (lam * d - Bw) * V1 + ed * Bz * V2 + l1 * V1 + l2)
    (hV2 : V2' ≤ mu * ek * z1sq - mu * z0sq + Bw * V1 - (mu * k - 3 - ed * Bz) * V2 +
      l3 * V1 + l4 * V2 + l5) (hl7 : l2 + a * l5 = l7) :
    V1' + a * V2' ≤ -(1 / 2 * (V1 + a * V2)) + ((l1 + a * l3) + l4) * (V1 + a * V2) + l7 := by
  have h1 := mul_le_mul_of_nonneg_left hV2 ha.le
  have hcross : (l1 + a * l3) * V1 + l4 * (a * V2) ≤ ((l1 + a * l3) + l4) * (V1 + a * V2) := by
    nlinarith [mul_nonneg hl13 (mul_nonneg ha.le hV2_nn), mul_nonneg hl4 hV1_nn]
  have hBz_le : (1 + a) * ed * Bz ≤ (1 + a) * Bz :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) hed) hBz
  have hdamp1 : V1 ≤ (lam * d - (1 + a) * Bw) * V1 := by nlinarith
  have hdamp2 : a * V2 ≤ (a * mu * k - 3 * a - (1 + a) * ed * Bz) * V2 := by nlinarith
  nlinarith

/-! ## Section 4: Main Target-System Lyapunov Theorems -/

/-- Target-system Lyapunov differential inequality `V'(t) ≤ -(1 / 2) V(t) + l₆(t) V(t) + l₇(t)`
with explicit `L¹` bounds on `l₆` and `l₇` in terms of `V₃(0)`
(`IFAC_TrafficFlow.tex`, Theorem 3, Part A). -/
theorem target_lyapV_deriv_le {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < approxEpsZero P)
    (happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε) :
    let Ku := fun p t ↦ kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) p
    let Kv := fun p t ↦ kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) p
    let w := sol.uHat
    let z := fun x t ↦ backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t)
      (fun ξ ↦ sol.uHat ξ t) (fun ξ ↦ sol.vHat ξ t) x
    let V := fun t ↦ lyapV (lyapA P) (lyapDelta P) (lyapK P) w z t
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let cTilde := fun x t ↦ c x - sol.cHat x t
    let V30 := lyapV3 (lyapV3Weight P) P.gamma P.gamma1 e eps cTilde 0
    ∃ V' l6 l7 : ℝ → ℝ,
      ContinuousOn V' (Ici (0 : ℝ)) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t) ∧
      ContinuousOn l6 (Ici (0 : ℝ)) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t) ∧
      IntegrableOn l6 (Ici (0 : ℝ)) volume ∧ ∫ t in Ici (0 : ℝ), l6 t ≤ lyapTheta1 P * V30 ∧
      ContinuousOn l7 (Ici (0 : ℝ)) ∧ (∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t) ∧
      IntegrableOn l7 (Ici (0 : ℝ)) volume ∧ ∫ t in Ici (0 : ℝ), l7 t ≤ lyapTheta2 P * V30 ∧
      (∀ t ∈ Ici (0 : ℝ), V' t ≤ -(1 / 2 * V t) + l6 t * V t + l7 t) ∧
      ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t := by
  intro Ku Kv w z V e eps cTilde V30
  obtain ⟨zx, zt, hz_c1, _, hpde, _, _⟩ := adaptiveTarget_c1_pde sol
  set a := lyapA P; set d := lyapDelta P; set k := lyapK P
  set KBar := kernelBoundKBar P.lam P.mu P.r P.cBar
  set LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  set Cs := kernelTimeSchurConst P.lam P.mu P.r P.cBar
  let V' : ℝ → ℝ := fun t ↦ (∫ x in (0 : ℝ)..1, 2 * Real.exp (-(d * x)) * w x t * sol.uHat_t x t) +
    a * ∫ x in (0 : ℝ)..1, 2 * Real.exp (k * x) * z x t * zt x t
  let nE : ℝ → ℝ := fun t ↦ spatialL2Sq (fun x ↦ e x t)
  let nEps : ℝ → ℝ := fun t ↦ spatialL2Sq (fun x ↦ eps x t)
  let nEW : ℝ → ℝ := fun t ↦ nE t * varpiNormSq sol.u sol.v t
  let nEpsW : ℝ → ℝ := fun t ↦ nEps t * varpiNormSq sol.u sol.v t
  let cSq : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..1, |sol.cHat_t s t|) ^ 2
  let c61 := Real.exp (2 * d) * P.rho ^ 2
  let c62 := a * Real.exp (k + d) * Cs ^ 2 * (1 + 3 * LBar ^ 2) +
    Real.exp k * Cs ^ 2 * (3 + 3 * LBar ^ 2)
  let c63 := Real.exp (d + 2 * k) * P.rho ^ 2 * (3 + 3 * KBar ^ 2)
  let l6 : ℝ → ℝ := fun t ↦ c61 * nEW t + c62 * cSq t + c63 * (nEW t + nEpsW t)
  let c71 := 2 * (1 + a) * Real.exp (-d) + a * Real.exp k * (2 + 2 * KBar ^ 2) * P.cBar ^ 2
  let c72 := 2 * (1 + a) * Real.exp (-d)
  let l7 : ℝ → ℝ := fun t ↦ c71 * nE t + c72 * nEps t
  have ha_pos := lyapA_pos P
  have hcont_L2 : ∀ {f fx ft : ℝ → ℝ → ℝ}, IsC1OnStrip f fx ft →
      ContinuousOn (fun t ↦ spatialL2Sq (fun x ↦ f x t)) (Ici (0 : ℝ)) := fun hf ↦
    (continuousOn_strip_integral (((isC1OnStrip_iff _ _ _).mp hf).1.pow 2)).congr
      fun s _ ↦ by rw [spatialL2Sq_def]; rfl
  have hnE_c := hcont_L2 (sol.hu_c1.sub sol.huHat_c1)
  have hnEps_c := hcont_L2 (sol.hv_c1.sub sol.hvHat_c1)
  have hW_c : ContinuousOn (varpiNormSq sol.u sol.v) (Ici (0 : ℝ)) :=
    ((hcont_L2 sol.hu_c1).add (hcont_L2 sol.hv_c1)).congr fun s _ ↦ by rw [varpiNormSq_def]; rfl
  have hV'_cont : ContinuousOn V' (Ici (0 : ℝ)) :=
    (continuousOn_strip_integral (((continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst).neg).continuousOn).mul
      ((isC1OnStrip_iff _ _ _).mp sol.huHat_c1).1).mul
      ((isC1OnStrip_iff _ _ _).mp sol.huHat_c1).2.2.1)).add
    (continuousOn_const.mul (continuousOn_strip_integral (((continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
      ((isC1OnStrip_iff _ _ _).mp hz_c1).1).mul ((isC1OnStrip_iff _ _ _).mp hz_c1).2.2.1)))
  have hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici (0 : ℝ)) t := fun t ht ↦ by
    have hd1 := hasDerivWithinAt_weighted_L2_integral (w := fun x ↦ Real.exp (-(d * x)))
      sol.huHat_c1
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn ht
    have hd2 := hasDerivWithinAt_weighted_L2_integral (w := fun x ↦ Real.exp (k * x))
      hz_c1 (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ht
    rw [show V = fun s ↦ (∫ x in (0 : ℝ)..1, Real.exp (-(d * x)) * (w x s) ^ 2) +
        a * ∫ x in (0 : ℝ)..1, Real.exp (k * x) * (z x s) ^ 2 by
      ext s; dsimp only [V]; rw [lyapV_def, lyapV1_def, lyapV2_def]]
    exact hd1.add (hd2.const_mul a)
  have hl6_cont : ContinuousOn l6 (Ici (0 : ℝ)) :=
    ((continuousOn_const.mul (hnE_c.mul hW_c)).add (continuousOn_const.mul
      ((continuousOn_strip_integral
        (((isC1OnStrip_iff _ _ _).mp sol.hcHat_c1).2.2.1.abs)).pow 2))).add
      (continuousOn_const.mul ((hnE_c.mul hW_c).add (hnEps_c.mul hW_c)))
  have hl7_cont : ContinuousOn l7 (Ici (0 : ℝ)) :=
    (continuousOn_const.mul hnE_c).add (continuousOn_const.mul hnEps_c)
  have hl6_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l6 t := fun t _ ↦ by
    have := mul_nonneg (spatialL2Sq_nonneg (fun x ↦ e x t)) (varpiNormSq_nonneg sol.u sol.v t)
    have := mul_nonneg (spatialL2Sq_nonneg (fun x ↦ eps x t)) (varpiNormSq_nonneg sol.u sol.v t)
    have := sq_nonneg (∫ s in (0 : ℝ)..1, |sol.cHat_t s t|)
    dsimp only [l6, c61, c62, c63, nEW, nEpsW, nE, nEps, cSq]; positivity
  have hl7_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ l7 t := fun t _ ↦ by
    have := spatialL2Sq_nonneg (fun x ↦ e x t); have := spatialL2Sq_nonneg (fun x ↦ eps x t)
    dsimp only [l7, c71, c72, nE, nEps]; positivity
  rcases lyapV3_integrals_le sol with
    ⟨⟨hI_e, hB_e⟩, ⟨hI_eW, hB_eW⟩, ⟨hI_eps, hB_eps⟩, ⟨hI_epsW, hB_epsW⟩⟩
  rcases cHat_t_L1_sq_integrable_le sol with ⟨_, hI_c, hB_c⟩
  have hp_eq : lyapV3Weight P = a := by dsimp only [a]; rw [lyapV3Weight_def, lyapA_def]
  have hV30_nn : 0 ≤ V30 := by
    dsimp only [V30]; rw [lyapV3_def]
    exact add_nonneg (add_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mul_nonneg (lyapV3Weight_pos P).le
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))))
      (mul_nonneg (div_nonneg (lyapV3Weight_pos P).le P.hgamma1.le) (spatialL2Sq_nonneg _))
  have hIe_le : ∫ t in Ici (0 : ℝ), nE t ≤ (Real.exp P.gamma / (P.gamma * P.lam)) * V30 :=
    ((le_div_iff₀' (by have := P.hgamma; have := P.hlam; positivity)).mpr hB_e).trans_eq <| by
      rw [Real.exp_neg]; field_simp [P.hgamma.ne', P.hlam.ne', (Real.exp_pos P.gamma).ne']; ring
  have hIeW_le : ∫ t in Ici (0 : ℝ), nEW t ≤ (Real.exp P.gamma / (2 * P.rho)) * V30 :=
    ((le_div_iff₀' (by have := P.hrho; positivity)).mpr hB_eW).trans_eq <| by
      rw [Real.exp_neg]; field_simp [P.hrho.ne', (Real.exp_pos P.gamma).ne']; ring
  have hIeps_le : ∫ t in Ici (0 : ℝ), nEps t ≤ (1 / (a * P.mu * P.gamma)) * V30 := by
    have hp : 0 < a * P.mu * P.gamma := by have := P.hmu; have := P.hgamma; positivity
    exact ((le_div_iff₀' hp).mpr (by rwa [← hp_eq])).trans_eq (one_div_mul_eq_div _ _).symm
  have hIepsW_le : ∫ t in Ici (0 : ℝ), nEpsW t ≤ (1 / (2 * a * P.rho)) * V30 := by
    have hp : 0 < 2 * a * P.rho := by have := P.hrho; positivity
    exact ((le_div_iff₀' hp).mpr (by rwa [← hp_eq])).trans_eq (one_div_mul_eq_div _ _).symm
  have hIc_le : ∫ t in Ici (0 : ℝ), cSq t ≤
      (P.gamma1 * Real.exp P.gamma) ^ 2 / (2 * a * P.rho) * V30 := by rwa [← hp_eq]
  have hl6_int : IntegrableOn l6 (Ici (0 : ℝ)) volume :=
    ((hI_eW.const_mul c61).add (hI_c.const_mul c62)).add ((hI_eW.add hI_epsW).const_mul c63)
  have hl7_int : IntegrableOn l7 (Ici (0 : ℝ)) volume :=
    (hI_e.const_mul c71).add (hI_eps.const_mul c72)
  have hl6_le : ∫ t in Ici (0 : ℝ), l6 t ≤ lyapTheta1 P * V30 := by
    have hA : IntegrableOn (fun t ↦ c61 * nEW t) (Ici (0 : ℝ)) volume := hI_eW.const_mul c61
    have hB : IntegrableOn (fun t ↦ c62 * cSq t) (Ici (0 : ℝ)) volume := hI_c.const_mul c62
    have hAB : IntegrableOn (fun t ↦ c61 * nEW t + c62 * cSq t) (Ici (0 : ℝ)) volume := hA.add hB
    have hC : IntegrableOn (fun t ↦ c63 * (nEW t + nEpsW t)) (Ici (0 : ℝ)) volume :=
      (hI_eW.add hI_epsW).const_mul c63
    dsimp only [l6]
    rw [integral_add hAB hC, integral_add hA hB, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_add hI_eW hI_epsW]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hIeW_le (show 0 ≤ c61 by dsimp only [c61]; positivity))
      (mul_le_mul_of_nonneg_left hIc_le (show 0 ≤ c62 by dsimp only [c62]; positivity)))
      (mul_le_mul_of_nonneg_left (add_le_add hIeW_le hIepsW_le)
        (show 0 ≤ c63 by dsimp only [c63]; positivity))).trans_eq (by
      rw [lyapTheta1_def]; dsimp only [c61, c62, c63, a, d, k, KBar, LBar, Cs]; ring)
  have hl7_le : ∫ t in Ici (0 : ℝ), l7 t ≤ lyapTheta2 P * V30 := by
    have hA : IntegrableOn (fun t ↦ c71 * nE t) (Ici (0 : ℝ)) volume := hI_e.const_mul c71
    have hB : IntegrableOn (fun t ↦ c72 * nEps t) (Ici (0 : ℝ)) volume := hI_eps.const_mul c72
    dsimp only [l7]; rw [integral_add hA hB, integral_const_mul, integral_const_mul]
    have hsum := add_le_add
      (mul_le_mul_of_nonneg_left hIe_le (show 0 ≤ c71 by dsimp only [c71]; positivity))
      (mul_le_mul_of_nonneg_left hIeps_le (show 0 ≤ c72 by dsimp only [c72]; positivity))
    have hdiff : c71 * (Real.exp P.gamma / (P.gamma * P.lam) * V30) +
        c72 * (1 / (a * P.mu * P.gamma) * V30) + V30 = lyapTheta2 P * V30 := by
      rw [lyapTheta2_def]; dsimp only [c71, c72, a, d, k, KBar]; ring
    linarith
  have heps_bd : a * P.mu * Real.exp k * lyapGammaConst P * ε ^ 2 ≤ 1 / 2 := by
    set C := 2 * a * P.mu * Real.exp k * lyapGammaConst P
    have hC : 0 < C := by have := P.hmu; have := lyapGammaConst_pos P; positivity
    have hsq := pow_le_pow_left₀ hε0 (by rw [approxEpsZero_def] at hε; exact hε.le : ε ≤
      1 / Real.sqrt C) 2
    rw [div_pow, one_pow, Real.sq_sqrt hC.le] at hsq
    have h1 := mul_le_mul_of_nonneg_left hsq hC.le; rw [mul_one_div_cancel hC.ne'] at h1
    dsimp only [C] at h1; linarith
  have hineq : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(1 / 2 * V t) + l6 t * V t + l7 t := fun t ht ↦ by
    have hV1 := target_V1_deriv_bound sol ht
    have hV2 := target_V2_deriv_bound sol hz_c1 hpde ht
    have hz1 := target_z1_sq_le sol happrox ht
    have hV_nn : 0 ≤ V t := by
      dsimp only [V]; rw [lyapV_def]
      exact add_nonneg (lyapV1_nonneg _ _ _) (mul_nonneg ha_pos.le (lyapV2_nonneg _ _ _))
    have hbd_z1 : a * (P.mu * Real.exp k * (z 1 t) ^ 2) ≤
        (1 / 2) * (lyapV1 d w t + a * lyapV2 k z t) := by
      have hmu := P.hmu
      have h1 := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ a * P.mu * Real.exp k by positivity)
      have h2 := mul_le_mul_of_nonneg_right heps_bd hV_nn
      dsimp only [V] at h2; rw [lyapV_def] at h1 h2; linarith
    have hl6_eq : l6 t =
        (c61 * nEW t + a * (Real.exp (k + d) * Cs ^ 2 * (1 + 3 * LBar ^ 2) * cSq t)) +
        (Real.exp k * Cs ^ 2 * (3 + 3 * LBar ^ 2) * cSq t +
          Real.exp (d + 2 * k) * P.rho ^ 2 * (3 + 3 * KBar ^ 2) * (nE t + nEps t) *
            varpiNormSq sol.u sol.v t) := by dsimp only [l6, c62, c63, nEW, nEpsW]; ring
    have hl7_eq : 2 * Real.exp (-d) * (nE t + nEps t) +
        a * (Real.exp k * (2 + 2 * KBar ^ 2) * P.cBar ^ 2 * nE t +
          2 * Real.exp (-d) * (nE t + nEps t)) = l7 t := by dsimp only [l7, c71, c72]; ring
    dsimp only [V]; rw [lyapV_def, hl6_eq]
    refine combine_target_ineq (lam := P.lam) (mu := P.mu) (r := P.r) (d := d) (k := k)
      (Bw := 2 + 2 * (3 * LBar ^ 2)) (Bz := 2 * (3 + 3 * LBar ^ 2))
      (ed := Real.exp (-d)) (ek := Real.exp k) ha_pos (lyapV1_nonneg _ _ _) (lyapV2_nonneg _ _ _)
      (sq_nonneg _) ?_ ?_ (Real.exp_le_one_iff.mpr (by linarith [one_le_lyapDelta P]))
      (by positivity) (by dsimp only [a]; rw [lyapA_def]; field_simp [P.hmu.ne'])
      ((div_le_iff₀' P.hlam).mp (by dsimp only [d]; rw [lyapDelta_def]; exact le_max_right _ _))
      (by dsimp only [k, a, LBar]; rw [lyapK_def]; field_simp [ha_pos.ne', P.hmu.ne'])
      hbd_z1 (hV1.trans_eq (by dsimp only [c61, nEW, nE, d, LBar]; ring)) hV2 hl7_eq
    · have := mul_nonneg (spatialL2Sq_nonneg (fun x ↦ e x t)) (varpiNormSq_nonneg sol.u sol.v t)
      have := sq_nonneg (∫ s in (0 : ℝ)..1, |sol.cHat_t s t|)
      dsimp only [c61, nEW, nE, cSq]; positivity
    · have := spatialL2Sq_nonneg (fun x ↦ e x t); have := spatialL2Sq_nonneg (fun x ↦ eps x t)
      have := varpiNormSq_nonneg sol.u sol.v t
      have := sq_nonneg (∫ s in (0 : ℝ)..1, |sol.cHat_t s t|)
      dsimp only [nE, nEps, cSq]; positivity
  refine ⟨V', l6, l7, hV'_cont, hV_deriv, hl6_cont, hl6_nn, hl6_int, hl6_le,
    hl7_cont, hl7_nn, hl7_int, hl7_le, hineq, fun t _ ↦ ?_⟩
  dsimp only [V]; rw [lyapV_def]
  exact add_nonneg (lyapV1_nonneg _ _ _) (mul_nonneg ha_pos.le (lyapV2_nonneg _ _ _))

/-- `L¹ ∩ L∞`, asymptotic decay `V(t) → 0`, window-supremum integrability, and explicit
integrating-factor bound for the target-system Lyapunov functional `V`
(`IFAC_TrafficFlow.tex`, Theorem 3, Part A). -/
theorem target_lyapV_properties {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < approxEpsZero P)
    (happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε) :
    let Ku := fun p t ↦ kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) p
    let Kv := fun p t ↦ kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) p
    let w := sol.uHat
    let z := fun x t ↦ backsteppingT (fun p ↦ Ku p t) (fun p ↦ Kv p t)
      (fun ξ ↦ sol.uHat ξ t) (fun ξ ↦ sol.vHat ξ t) x
    let V := fun t ↦ lyapV (lyapA P) (lyapDelta P) (lyapK P) w z t
    let e := fun x t ↦ sol.u x t - sol.uHat x t
    let eps := fun x t ↦ sol.v x t - sol.vHat x t
    let cTilde := fun x t ↦ c x - sol.cHat x t
    let V30 := lyapV3 (lyapV3Weight P) P.gamma P.gamma1 e eps cTilde 0
    (IsL1InTime V ∧ IsLinfInTime V ∧ Tendsto V atTop (𝓝 0)) ∧
    (∀ Δ : ℝ, 0 < Δ → IntegrableOn (fun t ↦ sSup (V '' Icc (t - Δ) t)) (Ici (2 * Δ)) volume) ∧
    ∀ t ∈ Ici (0 : ℝ),
      V t ≤ (Real.exp (-(1 / 2 * t)) * V 0 + lyapTheta2 P * V30) *
        Real.exp (lyapTheta1 P * V30) := by
  intro Ku Kv w z V e eps cTilde V30
  obtain ⟨V', l6, l7, hV'_c, hV_d, hl6_c, hl6_nn, hl6_int, hl6_le,
    hl7_c, hl7_nn, hl7_int, hl7_le, hineq, hV_nn⟩ := target_lyapV_deriv_le sol hε0 hε happrox
  have hd : (0 : ℝ) < 1 / 2 := by norm_num
  have hL1 := lyapunov_isL1InTime hd hV_nn hV_d hV'_c hl6_c hl7_c hl6_nn hl7_nn
    hl6_int hl7_int hineq
  have hLinf := lyapunov_isLinfInTime hd hV_nn hV_d hl6_c hl7_c hl6_nn hl7_nn
    hl6_int hl7_int hineq
  have hlim := lyapunov_tendsto_zero hd hV_nn hV_d hV'_c hl6_c hl7_c hl6_nn hl7_nn
    hl6_int hl7_int hineq
  have hM := lyapunov_bound_const hd hV_nn hV_d hl6_c hl7_c hl6_nn hl7_nn hl6_int hl7_int hineq
  set M := (V 0 + ∫ s in Ici (0 : ℝ), l7 s) * Real.exp (∫ s in Ici (0 : ℝ), l6 s)
  have hM_nn : 0 ≤ M := (hV_nn 0 self_mem_Ici).trans (hM 0 self_mem_Ici)
  refine ⟨⟨hL1, hLinf, hlim⟩, fun Δ hΔ ↦ ?_, fun t ht ↦ ?_⟩
  · refine window_sup_integrable_of_deriv_le hΔ hV_nn hV_d hV'_c ((isL1InTime_iff V).mp hL1)
      (((continuousOn_const (c := M)).mul hl6_c).add hl7_c)
      (fun t ht ↦ add_nonneg (mul_nonneg hM_nn (hl6_nn t ht)) (hl7_nn t ht))
      ((hl6_int.const_mul M).add hl7_int) fun t ht ↦ by
        simp only [Pi.add_apply, Pi.mul_apply]
        nlinarith [hineq t ht, hl6_nn t ht, hM t ht, hV_nn t ht]
  · have hif := lyapunov_integrating_factor_bound hd hV_nn hV_d hl6_c hl7_c hl6_nn hl7_nn
      hl6_int hl7_int hineq t ht
    have hfac_nn : 0 ≤ Real.exp (-(1 / 2 * t)) * V 0 + ∫ s in Ici (0 : ℝ), l7 s :=
      add_nonneg (mul_nonneg (Real.exp_pos _).le (hV_nn 0 self_mem_Ici))
        (setIntegral_nonneg measurableSet_Ici hl7_nn)
    exact hif.trans (mul_le_mul (add_le_add le_rfl hl7_le) (Real.exp_le_exp.mpr hl6_le)
      (Real.exp_pos _).le (hfac_nn.trans (add_le_add le_rfl hl7_le)))

private lemma isL2_and_isLinf_of_sq_le {f fx ft : ℝ → ℝ → ℝ} (hf : IsC1OnStrip f fx ft)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ici (0 : ℝ)) volume) (hg_inf : IsLinfInTime g)
    (hle : ∀ t ∈ Ici (0 : ℝ), spatialL2Sq (fun x ↦ f x t) ≤ g t) :
    IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ f x t)) ∧
      IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ f x t)) := by
  have hcont : ContinuousOn (fun t ↦ (spatialL2Norm (fun x ↦ f x t)) ^ 2) (Ici (0 : ℝ)) :=
    (continuousOn_strip_integral (((isC1OnStrip_iff _ _ _).mp hf).1.pow 2)).congr fun t _ ↦ by
      rw [spatialL2Norm_def, Real.sq_sqrt (spatialL2Sq_nonneg _), spatialL2Sq_def]; rfl
  rw [isL2InTime_iff, isLinfInTime_iff]
  refine ⟨hg_int.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), spatialL2Norm_def, Real.sq_sqrt (spatialL2Sq_nonneg _)]
    exact hle t ht
  · obtain ⟨M, hM⟩ := (isLinfInTime_iff g).mp hg_inf
    refine ⟨Real.sqrt (max M 0), fun t ht ↦ ?_⟩
    rw [spatialL2Norm_def, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((hle t ht).trans ((le_abs_self _).trans ((hM t ht).trans
      (le_max_left _ _))))

/-- `L² ∩ L∞` regularity in time for the spatial `L²` norms of `u, v, û, v̂`
(`IFAC_TrafficFlow.tex`, Theorem 3, Part A, lines 358–367). -/
theorem state_L2_in_L2_cap_Linf {P : SystemParams} {c : ℝ → ℝ} {KuHat KvHat : ℝ × ℝ → ℝ → ℝ}
    (sol : ClosedLoopSol P c KuHat KvHat) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < approxEpsZero P)
    (happrox : ∀ t ∈ Ici (0 : ℝ), ∀ ξ ∈ Icc (0 : ℝ) 1,
      |KuHat (1, ξ) t - kernelKu P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε ∧
      |KvHat (1, ξ) t - kernelKv P.lam P.mu P.r (fun s ↦ sol.cHat s t) (1, ξ)| ≤ ε) :
    (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.u x t)) ∧
      IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.u x t))) ∧
    (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.v x t)) ∧
      IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.v x t))) ∧
    (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.uHat x t)) ∧
      IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.uHat x t))) ∧
    (IsL2InTime (fun t ↦ spatialL2Norm (fun x ↦ sol.vHat x t)) ∧
      IsLinfInTime (fun t ↦ spatialL2Norm (fun x ↦ sol.vHat x t))) := by
  let V := fun t ↦ lyapV (lyapA P) (lyapDelta P) (lyapK P) sol.uHat (targetZ sol) t
  obtain ⟨⟨hV_L1, hV_Linf, _⟩, _, _⟩ := target_lyapV_properties sol hε0 hε happrox
  obtain ⟨MV, hMV⟩ := (isLinfInTime_iff V).mp hV_Linf
  have hV_int : IntegrableOn V (Ici (0 : ℝ)) volume := (isL1InTime_iff V).mp hV_L1
  have hV_nn : ∀ t, 0 ≤ V t := fun t ↦ by
    dsimp only [V]; rw [lyapV_def]
    exact add_nonneg (lyapV1_nonneg _ _ _) (mul_nonneg (lyapA_pos P).le (lyapV2_nonneg _ _ _))
  set d := lyapDelta P; set LBar := inverseBoundLBar P.lam P.mu P.r P.cBar
  set Cv := 3 * LBar ^ 2 * Real.exp d + (3 + 3 * LBar ^ 2) / lyapA P
  have hCv_nn : 0 ≤ Cv := by have := lyapA_pos P; positivity
  have huH_le : ∀ t ∈ Ici (0 : ℝ), spatialL2Sq (fun x ↦ sol.uHat x t) ≤ Real.exp d * V t :=
    fun t ht ↦ (spatialL2Sq_le_exp_lyapV1 (lyapDelta_pos P).le (slice_cont sol.huHat_c1 ht)).trans
      (mul_le_mul_of_nonneg_left (by
        dsimp only [V]; rw [lyapV_def]
        exact le_add_of_nonneg_right (mul_nonneg (lyapA_pos P).le (lyapV2_nonneg _ _ _)))
        (Real.exp_pos _).le)
  have hvH_le : ∀ t ∈ Ici (0 : ℝ), spatialL2Sq (fun x ↦ sol.vHat x t) ≤ Cv * V t := fun t ht ↦ by
    have ha := lyapA_pos P
    have h1 := mul_le_mul_of_nonneg_left (spatialL2Sq_le_exp_lyapV1 (lyapDelta_pos P).le
      (slice_cont sol.huHat_c1 ht)) (show 0 ≤ 3 * LBar ^ 2 by positivity)
    have h2 : (3 + 3 * LBar ^ 2) * spatialL2Sq (fun x ↦ targetZ sol x t) ≤
        ((3 + 3 * LBar ^ 2) / lyapA P) * (lyapA P * lyapV2 (lyapK P) (targetZ sol) t) :=
      (mul_le_mul_of_nonneg_left (spatialL2Sq_le_lyapV2 (lyapK_pos P).le
        (targetZ_slice_cont sol ht)) (by positivity)).trans_eq (by field_simp [ha.ne'])
    have hVeq : V t = lyapV1 d sol.uHat t + lyapA P * lyapV2 (lyapK P) (targetZ sol) t :=
      lyapV_def _ _ _ _ _ _
    dsimp only [Cv]; rw [hVeq]
    nlinarith [vHat_spatialL2Sq_le sol ht,
      mul_nonneg (show 0 ≤ 3 * LBar ^ 2 * Real.exp d by positivity)
        (mul_nonneg ha.le (lyapV2_nonneg (lyapK P) (targetZ sol) t)),
      mul_nonneg (show 0 ≤ (3 + 3 * LBar ^ 2) / lyapA P by positivity) (lyapV1_nonneg d sol.uHat t)]
  rcases lyapV3_integrals_le sol with ⟨⟨hIe, _⟩, _, ⟨hIeps, _⟩, _⟩
  set V30 := lyapV3 (lyapV3Weight P) P.gamma P.gamma1
    (fun x s ↦ sol.u x s - sol.uHat x s) (fun x s ↦ sol.v x s - sol.vHat x s)
    (fun x s ↦ c x - sol.cHat x s) 0
  have he_inf : ∀ t ∈ Ici (0 : ℝ),
      spatialL2Sq (fun x ↦ sol.u x t - sol.uHat x t) ≤ Real.exp P.gamma * V30 := fun t ht ↦ by
    have hV3 := lyapV3_le_zero sol ht; rw [lyapV3_def] at hV3
    have h1 := exp_neg_mul_spatialL2Sq_le_lyapV1 (w := fun x s ↦ sol.u x s - sol.uHat x s)
      P.hgamma.le (slice_cont (sol.hu_c1.sub sol.huHat_c1) ht)
    rw [lyapV1_def] at h1
    have h2 : (∫ x in (0 : ℝ)..1, Real.exp (-(P.gamma * x)) * (sol.u x t - sol.uHat x t) ^ 2) ≤
        V30 := by
      have ha : 0 ≤ lyapV3Weight P * ∫ x in (0 : ℝ)..1,
          Real.exp (P.gamma * x) * (sol.v x t - sol.vHat x t) ^ 2 :=
        mul_nonneg (lyapV3Weight_pos P).le (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      have hb : 0 ≤ lyapV3Weight P / P.gamma1 * spatialL2Sq (fun x ↦ c x - sol.cHat x t) :=
        mul_nonneg (div_nonneg (lyapV3Weight_pos P).le P.hgamma1.le) (spatialL2Sq_nonneg _)
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos P.gamma).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
  have heps_inf : ∀ t ∈ Ici (0 : ℝ),
      spatialL2Sq (fun x ↦ sol.v x t - sol.vHat x t) ≤ V30 / lyapV3Weight P := fun t ht ↦ by
    have hV3 := lyapV3_le_zero sol ht; have hp := lyapV3Weight_pos P; rw [lyapV3_def] at hV3
    have h1 := spatialL2Sq_le_lyapV2 (z := fun x s ↦ sol.v x s - sol.vHat x s) P.hgamma.le
      (slice_cont (sol.hv_c1.sub sol.hvHat_c1) ht)
    rw [lyapV2_def] at h1
    have h2 : lyapV3Weight P *
        (∫ x in (0 : ℝ)..1, Real.exp (P.gamma * x) * (sol.v x t - sol.vHat x t) ^ 2) ≤ V30 := by
      have ha : 0 ≤ ∫ x in (0 : ℝ)..1,
          Real.exp (-(P.gamma * x)) * (sol.u x t - sol.uHat x t) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hb : 0 ≤ lyapV3Weight P / P.gamma1 * spatialL2Sq (fun x ↦ c x - sol.cHat x t) :=
        mul_nonneg (div_nonneg hp.le P.hgamma1.le) (spatialL2Sq_nonneg _)
      linarith
    exact (le_div_iff₀' hp).mpr ((mul_le_mul_of_nonneg_left h1 hp.le).trans h2)
  refine ⟨isL2_and_isLinf_of_sq_le sol.hu_c1
      ((hV_int.const_mul (2 * Real.exp d)).add (hIe.const_mul 2))
      ((isLinfInTime_iff _).mpr ⟨2 * Real.exp d * MV + 2 * (Real.exp P.gamma * V30), fun t ht ↦ by
        simp only [Pi.add_apply]
        rw [abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (hV_nn t))
          (mul_nonneg two_pos.le (spatialL2Sq_nonneg _)))]
        linarith [mul_le_mul_of_nonneg_left ((le_abs_self (V t)).trans (hMV t ht))
          (show 0 ≤ 2 * Real.exp d by positivity), he_inf t ht]⟩) fun t ht ↦ by
        simp only [Pi.add_apply]
        linarith [spatialL2Sq_decomp_le (slice_cont sol.hu_c1 ht) (slice_cont sol.huHat_c1 ht),
          huH_le t ht],
    isL2_and_isLinf_of_sq_le sol.hv_c1 ((hV_int.const_mul (2 * Cv)).add (hIeps.const_mul 2))
      ((isLinfInTime_iff _).mpr ⟨2 * Cv * MV + 2 * (V30 / lyapV3Weight P), fun t ht ↦ by
        simp only [Pi.add_apply]
        rw [abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (hV_nn t))
          (mul_nonneg two_pos.le (spatialL2Sq_nonneg _)))]
        linarith [mul_le_mul_of_nonneg_left ((le_abs_self (V t)).trans (hMV t ht))
          (show 0 ≤ 2 * Cv by positivity), heps_inf t ht]⟩) fun t ht ↦ by
        simp only [Pi.add_apply]
        linarith [spatialL2Sq_decomp_le (slice_cont sol.hv_c1 ht) (slice_cont sol.hvHat_c1 ht),
          hvH_le t ht],
    isL2_and_isLinf_of_sq_le sol.huHat_c1 (hV_int.const_mul (Real.exp d))
      ((isLinfInTime_iff _).mpr ⟨Real.exp d * MV, fun t ht ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hMV t ht) (Real.exp_pos _).le⟩) huH_le,
    isL2_and_isLinf_of_sq_le sol.hvHat_c1 (hV_int.const_mul Cv)
      ((isLinfInTime_iff _).mpr ⟨Cv * MV, fun t ht ↦ by
        rw [abs_mul, abs_of_nonneg hCv_nn]; exact mul_le_mul_of_nonneg_left (hMV t ht) hCv_nn⟩)
      hvH_le⟩

end

end

end Papers.arxiv_2505_07353
