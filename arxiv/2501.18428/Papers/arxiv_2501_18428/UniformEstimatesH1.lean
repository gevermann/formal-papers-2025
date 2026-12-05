module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.UniformEstimates

/-!
# `(P ≥ 1, M, N, NT)`-Uniform `(H1)` Gradient Entropy, `L log L`, and Modulus Estimates

Formalizes Lemma `\label{lem.fpartial}`, Proposition 2 (`\label{prop.unif}`), and the uniform
space-time modulus of continuity `\label{mod.cont.dis}` for `(H1)` full-space initial data
`v₀` lifted to `periodicInitialData v₀ P` with `P ≥ 1` (`\label{rem.constansMP}`):

1. `integral_entropyF_periodicInitialDeriv_add_le`: uniform initial entropy integral bound on `I_P`.
2. `unifAlpha`, `unifEntropyBoundCdx`, `unifEntropyBoundC2`, `unifCLP`, `unifL1dx`, `unifL1dt`,
   `unifSumDx`, `unifSumDt`, `unifGEBoundDx`, `unifGEBoundDt`, `unifGEBoundC`: explicit
   constants depending only on `(T, K, v₀, dv₀)`.
3. `lemma_fpartial`, `q1Ext_abs_add_entropyF_bounds_of_h1`, `prop_unif`, `q1Ext_modulus_of_h1`,
   and `q1Ext_modulus_signed_of_h1`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{lem.fpartial}`: `unifEntropyBoundC2`, `lemma_fpartial`.
* `\label{prop.unif}`, `\label{estimationLlogLGE}`, `\label{rem.constansMP}`:
  `unifGEBoundDx`, `unifGEBoundDt`, `unifGEBoundC`, `prop_unif`.
* `\label{mod.cont.dis}`: `q1Ext_modulus_of_h1`, `q1Ext_modulus_signed_of_h1`.

## Formalization notes

* For `2 * P < h`, the periodic modulus bound includes `unifAlpha T K v₀ / 6` (uniform over
  `P ≥ 1`) inside `unifGEBoundC`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Uniform `(H1)` Constants Independent of `P ≥ 1, M, N, NT` -/

/-- `(P ≥ 1)`-uniform initial entropy integral bound for `periodicInitialDeriv v₀ dv₀ P + LP`. -/
theorem integral_entropyF_periodicInitialDeriv_add_le {v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) {P : ℝ} (hP : 1 ≤ P) :
    ∫ x in Ico (-P) P, entropyF (periodicInitialDeriv v₀ dv₀ P x + periodicSlopeLP v₀ P) ≤
      initEntropyBoundC0 dv₀ v₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  let μP : Measure ℝ := volume.restrict (Ico (-P) P)
  set LP : ℝ := periodicSlopeLP v₀ P
  set duP : ℝ → ℝ := periodicInitialDeriv v₀ dv₀ P
  let w : ℝ → ℝ := fun x ↦ duP x + LP
  have hLP_nn : 0 ≤ LP := periodicSlopeLP_nonneg hv hP0
  have hdu_llog := periodicInitialData_llogL_bound hv hP
  have hLP_mem : MemLlogL (fun _ : ℝ ↦ LP) μP := memLlogL_const_Ico P LP
  have hw_mem : MemLlogL w μP := memLlogL_iff.2 (MemOrlicz.add isYoungFunction_zygmundYoung
    (memLlogL_iff.1 hdu_llog.1) (memLlogL_iff.1 hLP_mem))
  have h_ent := integral_entropyF_le_llogLNorm hw_mem (ae_restrict_of_ae h4.du_add_ae_nonneg)
  set cL : ℝ := linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹)
  have hP_mul : LP * P ≤ linftyNormReal v₀ := by
    rw [mul_comm]; exact mul_periodicSlopeLP_le hv hP0
  have hLP_norm : llogLNorm (fun _ : ℝ ↦ LP) μP ≤ cL := by
    rw [show (fun _ : ℝ ↦ LP) = LP • (fun _ : ℝ ↦ (1 : ℝ)) from funext fun _ ↦ by simp,
      llogLNorm_const_smul, abs_of_nonneg hLP_nn]
    have h1_le := llogLNorm_const_one_Ico_le hP0.le
    have hP_le : LP ≤ linftyNormReal v₀ :=
      (periodicSlopeLP_le hv hP0).trans (div_le_self (linftyNormReal_nonneg v₀) hP)
    have hmul := mul_le_mul_of_nonneg_left h1_le hLP_nn
    have hc1 : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
    have hc2 : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
    calc LP * llogLNorm (fun _ : ℝ ↦ (1 : ℝ)) μP
        ≤ LP + 2 * (LP * P) * Real.log (1 + Real.exp 2) + 2 * (LP * P) * (Real.exp 1)⁻¹ := by
          linarith
      _ ≤ linftyNormReal v₀ + 2 * linftyNormReal v₀ * Real.log (1 + Real.exp 2) +
            2 * linftyNormReal v₀ * (Real.exp 1)⁻¹ := by gcongr
      _ = cL := by dsimp only [cL]; ring
  have hw_norm : llogLNorm w μP ≤ llogLNorm dv₀ volume + 2 * cL := by
    have htri := llogLNorm_add_le hdu_llog.1 hLP_mem
    change llogLNorm (duP + fun _ : ℝ ↦ LP) μP ≤ _; linarith [htri, hdu_llog.2, hLP_norm]
  have hw_int_le : ∫ x, w x ∂μP ≤ 6 * linftyNormReal v₀ := by
    have hdu_le : ∫ x in Ico (-P) P, duP x ≤ 4 * linftyNormReal v₀ :=
      (setIntegral_mono h4.du_l1 h4.du_l1.abs fun _ ↦ le_abs_self _).trans
        (periodicInitialData_l1_bound hv hP0)
    have hLP_val : ∫ _ in Ico (-P) P, LP = 2 * P * LP := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (by linarith)]; ring
    change ∫ x in Ico (-P) P, (duP x + LP) ≤ 6 * linftyNormReal v₀
    rw [integral_add h4.du_l1 (integrableOn_const (by simp [Real.volume_Ico])), hLP_val]
    linarith [hP_mul]
  have hprod_le : (∫ x, w x ∂μP) * Real.log (1 + llogLNorm w μP) ≤
      6 * linftyNormReal v₀ * Real.log (1 + llogLNorm dv₀ volume + 2 * cL) :=
    mul_le_mul hw_int_le (Real.log_le_log (by linarith [llogLNorm_nonneg w μP]) (by linarith))
      (Real.log_nonneg (by linarith [llogLNorm_nonneg w μP]))
      (by linarith [linftyNormReal_nonneg v₀])
  rw [initEntropyBoundC0_def]; change ∫ x, entropyF (w x) ∂μP ≤ _
  linarith [h_ent, hw_norm, hprod_le]

/-- `(P ≥ 1)`-uniform `L^∞` envelope `2 ‖v₀‖_{L^∞} exp(10 ‖v₀‖_{L^∞} T ‖K‖_{L¹})`. -/
noncomputable def unifAlpha (T : ℝ) (K v₀ : ℝ → ℝ) : ℝ :=
  2 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)

theorem unifAlpha_def (T : ℝ) (K v₀ : ℝ → ℝ) :
    unifAlpha T K v₀ =
      2 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by rfl

theorem unifAlpha_nonneg (T : ℝ) (K v₀ : ℝ → ℝ) : 0 ≤ unifAlpha T K v₀ :=
  mul_nonneg (mul_nonneg zero_le_two (linftyNormReal_nonneg v₀)) (Real.exp_pos _).le

/-- `(P ≥ 1)`-uniform spatial entropy constant `C₀ + ζ₀ * 4 ‖v₀‖_{L^∞}`. -/
noncomputable def unifEntropyBoundCdx (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : ℝ :=
  initEntropyBoundC0 dv₀ v₀ + discreteEntropyZeta0 T K v₀ * (4 * linftyNormReal v₀)

theorem unifEntropyBoundCdx_def (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    unifEntropyBoundCdx T K v₀ dv₀ =
      initEntropyBoundC0 dv₀ v₀ + discreteEntropyZeta0 T K v₀ * (4 * linftyNormReal v₀) := by
  rfl

theorem unifEntropyBoundCdx_pos {T : ℝ} (hT : 0 ≤ T) (K v₀ dv₀ : ℝ → ℝ) :
    0 < unifEntropyBoundCdx T K v₀ dv₀ :=
  add_pos_of_pos_of_nonneg (initEntropyBoundC0_pos dv₀ v₀)
    (mul_nonneg (discreteEntropyZeta0_nonneg hT K v₀)
      (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)))

/-- Explicit `(P ≥ 1, M, N, NT)`-uniform gradient entropy bound `C₂(T, K, v₀, dv₀)` for Lemma
`\label{lem.fpartial}`. -/
noncomputable def unifEntropyBoundC2 (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : ℝ :=
  let Cdx := unifEntropyBoundCdx T K v₀ dv₀
  let Λ := max 1 (5 * unifAlpha T K v₀ * l1NormReal K)
  max (Cdx + (4 * Λ * Cdx + 8 * linftyNormReal v₀ * entropyF Λ)) 1

theorem unifEntropyBoundC2_def (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    unifEntropyBoundC2 T K v₀ dv₀ =
      let Cdx := unifEntropyBoundCdx T K v₀ dv₀
      let Λ := max 1 (5 * unifAlpha T K v₀ * l1NormReal K)
      max (Cdx + (4 * Λ * Cdx + 8 * linftyNormReal v₀ * entropyF Λ)) 1 := by rfl

theorem unifEntropyBoundC2_pos (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    0 < unifEntropyBoundC2 T K v₀ dv₀ := lt_max_of_lt_right zero_lt_one

/-- Uniform upper bound on `cLP = LP * ‖1‖_{L log L(I_P)}` for `P ≥ 1`. -/
noncomputable def unifCLP (v₀ : ℝ → ℝ) : ℝ :=
  linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹)

theorem unifCLP_def (v₀ : ℝ → ℝ) :
    unifCLP v₀ =
      linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹) := by rfl

theorem unifCLP_nonneg (v₀ : ℝ → ℝ) : 0 ≤ unifCLP v₀ := by
  rw [unifCLP_def]
  have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  have heinv : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
  exact mul_nonneg (linftyNormReal_nonneg v₀) (by positivity)

/-- Uniform upper bound on `2 * TV(u^P_0) * exp(10 L^P T ‖K‖_{L¹})` for `P ≥ 1`. -/
noncomputable def unifL1dx (T : ℝ) (K v₀ : ℝ → ℝ) : ℝ :=
  8 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)

theorem unifL1dx_def (T : ℝ) (K v₀ : ℝ → ℝ) :
    unifL1dx T K v₀ =
      8 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by rfl

theorem unifL1dx_nonneg (T : ℝ) (K v₀ : ℝ → ℝ) : 0 ≤ unifL1dx T K v₀ :=
  mul_nonneg (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)) (Real.exp_pos _).le

/-- Uniform upper bound on `‖∂_t u^{P,ε}_M(·, t)‖_{L¹(I_P)}` for `P ≥ 1`. -/
noncomputable def unifL1dt (T : ℝ) (K v₀ : ℝ → ℝ) : ℝ :=
  10 * unifAlpha T K v₀ * l1NormReal K *
    (2 * linftyNormReal v₀ +
      4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K))

theorem unifL1dt_def (T : ℝ) (K v₀ : ℝ → ℝ) :
    unifL1dt T K v₀ =
      10 * unifAlpha T K v₀ * l1NormReal K *
        (2 * linftyNormReal v₀ +
          4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)) := by rfl

theorem unifL1dt_nonneg (T : ℝ) (K v₀ : ℝ → ℝ) : 0 ≤ unifL1dt T K v₀ :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (unifAlpha_nonneg T K v₀))
    (l1NormReal_nonneg K))
    (add_nonneg (mul_nonneg zero_le_two (linftyNormReal_nonneg v₀))
      (mul_nonneg (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)) (Real.exp_pos _).le))

/-- Uniform `L¹ + entropyF` slice bound for `∂_x u^{P,ε}_M + L^P`. -/
noncomputable def unifSumDx (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : ℝ :=
  unifL1dx T K v₀ + 2 * linftyNormReal v₀ + unifEntropyBoundCdx T K v₀ dv₀

theorem unifSumDx_def (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    unifSumDx T K v₀ dv₀ =
      unifL1dx T K v₀ + 2 * linftyNormReal v₀ + unifEntropyBoundCdx T K v₀ dv₀ := by rfl

theorem unifSumDx_nonneg {T : ℝ} (hT : 0 ≤ T) (K v₀ dv₀ : ℝ → ℝ) :
    0 ≤ unifSumDx T K v₀ dv₀ :=
  add_nonneg (add_nonneg (unifL1dx_nonneg T K v₀)
    (mul_nonneg zero_le_two (linftyNormReal_nonneg v₀)))
    (unifEntropyBoundCdx_pos hT K v₀ dv₀).le

/-- Uniform `L¹ + entropyF` slice bound for `∂_t u^{P,ε}_M`. -/
noncomputable def unifSumDt (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : ℝ :=
  let Cdx := unifEntropyBoundCdx T K v₀ dv₀
  let Λ := max 1 (5 * unifAlpha T K v₀ * l1NormReal K)
  let Cdt := 4 * Λ * Cdx + 8 * linftyNormReal v₀ * entropyF Λ
  unifL1dt T K v₀ + Cdt

theorem unifSumDt_def (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    unifSumDt T K v₀ dv₀ =
      let Cdx := unifEntropyBoundCdx T K v₀ dv₀
      let Λ := max 1 (5 * unifAlpha T K v₀ * l1NormReal K)
      let Cdt := 4 * Λ * Cdx + 8 * linftyNormReal v₀ * entropyF Λ
      unifL1dt T K v₀ + Cdt := by rfl

theorem unifSumDt_nonneg {T : ℝ} (hT : 0 ≤ T) (K v₀ dv₀ : ℝ → ℝ) :
    0 ≤ unifSumDt T K v₀ dv₀ := by
  rw [unifSumDt_def]
  have hCdx := (unifEntropyBoundCdx_pos hT K v₀ dv₀).le
  have hΛ : 0 ≤ max 1 (5 * unifAlpha T K v₀ * l1NormReal K) := by positivity
  have hCdt : 0 ≤ 4 * max 1 (5 * unifAlpha T K v₀ * l1NormReal K) *
      unifEntropyBoundCdx T K v₀ dv₀ +
      8 * linftyNormReal v₀ * entropyF (max 1 (5 * unifAlpha T K v₀ * l1NormReal K)) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) hCdx)
      (mul_nonneg (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)) (entropyF_nonneg _))
  exact add_nonneg (unifL1dt_nonneg T K v₀) hCdt

/-- `(P ≥ 1, M, N, NT)`-uniform `L log L(I_P)` bound on `∂_x u` for Proposition 2. -/
noncomputable def unifGEBoundDx (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : ℝ :=
  1 + unifSumDx T K v₀ dv₀ * Real.log (1 + Real.exp 2) + unifCLP v₀

theorem unifGEBoundDx_def (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    unifGEBoundDx T K v₀ dv₀ =
      1 + unifSumDx T K v₀ dv₀ * Real.log (1 + Real.exp 2) + unifCLP v₀ := by rfl

theorem unifGEBoundDx_nonneg {T : ℝ} (hT : 0 ≤ T) (K v₀ dv₀ : ℝ → ℝ) :
    0 ≤ unifGEBoundDx T K v₀ dv₀ := by
  rw [unifGEBoundDx_def]
  have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  exact add_nonneg (add_nonneg zero_le_one (mul_nonneg (unifSumDx_nonneg hT K v₀ dv₀) hlog))
    (unifCLP_nonneg v₀)

/-- `(P ≥ 1, M, N, NT)`-uniform `L log L(I_P)` bound on `∂_t u` for Proposition 2. -/
noncomputable def unifGEBoundDt (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : ℝ :=
  1 + unifSumDt T K v₀ dv₀ * Real.log (1 + Real.exp 2)

theorem unifGEBoundDt_def (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    unifGEBoundDt T K v₀ dv₀ =
      1 + unifSumDt T K v₀ dv₀ * Real.log (1 + Real.exp 2) := by rfl

theorem unifGEBoundDt_nonneg {T : ℝ} (hT : 0 ≤ T) (K v₀ dv₀ : ℝ → ℝ) :
    0 ≤ unifGEBoundDt T K v₀ dv₀ := by
  rw [unifGEBoundDt_def]
  have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  exact add_nonneg zero_le_one (mul_nonneg (unifSumDt_nonneg hT K v₀ dv₀) hlog)

/-- `(P ≥ 1, M, N, NT)`-uniform gradient entropy and modulus constant `C_GE`
(`\label{prop.unif}`, `\label{rem.constansMP}`). -/
noncomputable def unifGEBoundC (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : ℝ :=
  max (max (unifGEBoundDx T K v₀ dv₀ + unifGEBoundDt T K v₀ dv₀) (unifAlpha T K v₀ / 6)) 1

theorem unifGEBoundC_def (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) :
    unifGEBoundC T K v₀ dv₀ =
      max (max (unifGEBoundDx T K v₀ dv₀ + unifGEBoundDt T K v₀ dv₀)
        (unifAlpha T K v₀ / 6)) 1 := by rfl

theorem unifGEBoundC_pos (T : ℝ) (K v₀ dv₀ : ℝ → ℝ) : 0 < unifGEBoundC T K v₀ dv₀ :=
  lt_max_of_lt_right zero_lt_one

/-! ### Comparison Lemmas Between `(H4)` and `(P ≥ 1)`-Uniform `(H1)` Bounds -/

private lemma h4Cdx_le_unif {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hT : 0 ≤ T) :
    (∫ x in Ico (-P) P, entropyF (periodicInitialDeriv v₀ dv₀ P x + periodicSlopeLP v₀ P)) +
        discreteEntropyZeta T (periodicSlopeLP v₀ P) K *
          periodicTV P (periodicInitialData v₀ P) ≤
      unifEntropyBoundCdx T K v₀ dv₀ := by
  have h_ic := integral_entropyF_periodicInitialDeriv_add_le hv hP
  have hzeta := discreteEntropyZeta_le_discreteEntropyZeta0 hv hP hT K
  obtain ⟨_, _, htv⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  have hprod : discreteEntropyZeta T (periodicSlopeLP v₀ P) K *
      periodicTV P (periodicInitialData v₀ P) ≤
      discreteEntropyZeta0 T K v₀ * (4 * linftyNormReal v₀) :=
    mul_le_mul hzeta htv (periodicTV_nonneg _ _) (discreteEntropyZeta0_nonneg hT K v₀)
  rw [unifEntropyBoundCdx_def]
  linarith

private lemma h4Cdt_le_unif {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hT : 0 < T) :
    let LP := periodicSlopeLP v₀ P
    let u₀ := periodicInitialData v₀ P
    let du₀ := periodicInitialDeriv v₀ dv₀ P
    let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
      discreteEntropyZeta T LP K * periodicTV P u₀
    let Λ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
    4 * Λ * Cdx + 8 * P * LP * entropyF Λ ≤
      4 * max 1 (5 * unifAlpha T K v₀ * l1NormReal K) * unifEntropyBoundCdx T K v₀ dv₀ +
        8 * linftyNormReal v₀ * entropyF (max 1 (5 * unifAlpha T K v₀ * l1NormReal K)) := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  set LP := periodicSlopeLP v₀ P
  set u₀ := periodicInitialData v₀ P
  set du₀ := periodicInitialDeriv v₀ dv₀ P
  set Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
    discreteEntropyZeta T LP K * periodicTV P u₀
  set Λ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
  set Λu := max 1 (5 * unifAlpha T K v₀ * l1NormReal K)
  have hCdx_nn : 0 ≤ Cdx :=
    add_nonneg (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)
      (mul_nonneg (discreteEntropyZeta_nonneg hT.le (periodicSlopeLP_nonneg hv hP0) K)
        (periodicTV_nonneg P u₀))
  have hCdx_le := h4Cdx_le_unif (K := K) hv hP hT.le
  obtain ⟨_, hα_le⟩ := linftyAlpha_periodicInitialData_le hv hP hT K
  have hΛ_le : Λ ≤ Λu := by
    refine max_le_max_left 1 ?_
    have hKn := l1NormReal_nonneg K
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le (by norm_num)) hKn
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hΛu_nn : 0 ≤ Λu := by positivity
  have hterm1 : 4 * Λ * Cdx ≤ 4 * Λu * unifEntropyBoundCdx T K v₀ dv₀ := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ_le (by norm_num)) hCdx_le hCdx_nn (by positivity)
  have hPLP_le : P * LP ≤ linftyNormReal v₀ := mul_periodicSlopeLP_le hv hP0
  have hPLP_nn : 0 ≤ P * LP := mul_nonneg hP0.le (periodicSlopeLP_nonneg hv hP0)
  have hterm2 : 8 * P * LP * entropyF Λ ≤ 8 * linftyNormReal v₀ * entropyF Λu := by
    rw [mul_assoc 8 P LP]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hPLP_le (by norm_num))
      (monotone_entropyF hΛ_le) (entropyF_nonneg _)
      (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀))
  linarith

theorem h4GEBoundDx_le_unifGEBoundDx {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hT : 0 < T) :
    h4GEBoundDx P (periodicSlopeLP v₀ P) T K
      (periodicInitialData v₀ P) (periodicInitialDeriv v₀ dv₀ P) ≤
        unifGEBoundDx T K v₀ dv₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨_, _, htv_le⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨hexp_le, _⟩ := linftyAlpha_periodicInitialData_le hv hP hT K
  have hLP_nn := periodicSlopeLP_nonneg hv hP0
  have hLP_le : periodicSlopeLP v₀ P ≤ linftyNormReal v₀ :=
    (periodicSlopeLP_le hv hP0).trans (div_le_self (linftyNormReal_nonneg v₀) hP)
  have hPLP_le : P * periodicSlopeLP v₀ P ≤ linftyNormReal v₀ := mul_periodicSlopeLP_le hv hP0
  have hL1dx : 2 * periodicTV P (periodicInitialData v₀ P) *
      Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤ unifL1dx T K v₀ := by
    rw [unifL1dx_def]
    calc 2 * periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K)
        ≤ 2 * (4 * linftyNormReal v₀) *
            Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left htv_le zero_le_two) hexp_le
            (Real.exp_pos _).le
            (mul_nonneg zero_le_two (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)))
      _ = _ := by ring
  have hcLP : periodicSlopeLP v₀ P *
      (1 + 2 * P * Real.log (1 + Real.exp 2) + 2 * P * (Real.exp 1)⁻¹) ≤ unifCLP v₀ := by
    rw [unifCLP_def]
    have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
    have heinv : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
    calc periodicSlopeLP v₀ P *
          (1 + 2 * P * Real.log (1 + Real.exp 2) + 2 * P * (Real.exp 1)⁻¹)
        = periodicSlopeLP v₀ P + 2 * (P * periodicSlopeLP v₀ P) * Real.log (1 + Real.exp 2) +
            2 * (P * periodicSlopeLP v₀ P) * (Real.exp 1)⁻¹ := by ring
      _ ≤ linftyNormReal v₀ + 2 * linftyNormReal v₀ * Real.log (1 + Real.exp 2) +
            2 * linftyNormReal v₀ * (Real.exp 1)⁻¹ := by gcongr
      _ = _ := by ring
  have hCdx := h4Cdx_le_unif (K := K) hv hP hT.le
  have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  rw [h4GEBoundDx_def, unifGEBoundDx_def, unifSumDx_def]
  have hsum : 2 * periodicTV P (periodicInitialData v₀ P) *
        Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) +
        2 * P * periodicSlopeLP v₀ P +
        ((∫ x in Ico (-P) P,
          entropyF (periodicInitialDeriv v₀ dv₀ P x + periodicSlopeLP v₀ P)) +
          discreteEntropyZeta T (periodicSlopeLP v₀ P) K *
            periodicTV P (periodicInitialData v₀ P)) ≤
      unifL1dx T K v₀ + 2 * linftyNormReal v₀ + unifEntropyBoundCdx T K v₀ dv₀ := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum hlog
  linarith

theorem h4GEBoundDt_le_unifGEBoundDt {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hT : 0 < T) :
    h4GEBoundDt P (periodicSlopeLP v₀ P) T K
      (periodicInitialData v₀ P) (periodicInitialDeriv v₀ dv₀ P) ≤
        unifGEBoundDt T K v₀ dv₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨_, _, htv_le⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨hexp_le, halpha_le⟩ := linftyAlpha_periodicInitialData_le hv hP hT K
  have hPLP_le : P * periodicSlopeLP v₀ P ≤ linftyNormReal v₀ := mul_periodicSlopeLP_le hv hP0
  have hKn := l1NormReal_nonneg K
  have hL1dt : 10 * linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) *
      l1NormReal K * (2 * P * periodicSlopeLP v₀ P +
        periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K)) ≤ unifL1dt T K v₀ := by
    rw [unifL1dt_def, unifAlpha_def]
    have hpre : 10 * linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) *
        l1NormReal K ≤
        10 * (2 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)) *
          l1NormReal K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left halpha_le (by norm_num)) hKn
    have hpost : 2 * P * periodicSlopeLP v₀ P + periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤
        2 * linftyNormReal v₀ +
          4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) :=
      add_le_add (by linarith)
        (mul_le_mul htv_le hexp_le (Real.exp_pos _).le
          (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)))
    exact mul_le_mul hpre hpost
      (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hP0.le)
        (periodicSlopeLP_nonneg hv hP0))
        (mul_nonneg (periodicTV_nonneg _ _) (Real.exp_pos _).le))
      (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg zero_le_two (linftyNormReal_nonneg v₀)) (Real.exp_pos _).le)) hKn)
  have hCdt := h4Cdt_le_unif (K := K) hv hP hT
  have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  rw [h4GEBoundDt_def, unifGEBoundDt_def, unifSumDt_def]
  exact add_le_add (le_refl 1)
    (mul_le_mul_of_nonneg_right (by dsimp only at hCdt ⊢; linarith) hlog)

theorem h4GEBoundC_le_unifGEBoundC {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ}
    (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hT : 0 < T) :
    h4GEBoundC P (periodicSlopeLP v₀ P) T K
      (periodicInitialData v₀ P) (periodicInitialDeriv v₀ dv₀ P) ≤
        unifGEBoundC T K v₀ dv₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨_, hα_le⟩ := linftyAlpha_periodicInitialData_le hv hP hT K
  have hdx := h4GEBoundDx_le_unifGEBoundDx (K := K) hv hP hT
  have hdt := h4GEBoundDt_le_unifGEBoundDt (K := K) hv hP hT
  have hdiv : linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) / (6 * P) ≤
      unifAlpha T K v₀ / 6 := by
    have h1 : linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) / (6 * P) ≤
        linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) / 6 :=
      div_le_div_of_nonneg_left (linftyAlpha_nonneg _ _ _ _ _) (by norm_num) (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by simpa [unifAlpha_def] using hα_le) (by norm_num))
  rw [h4GEBoundC_def, unifGEBoundC_def]
  exact max_le_max_right 1 (max_le_max (add_le_add hdx hdt) hdiv)

/-! ### Main `(P ≥ 1)`-Uniform Theorems (`\label{lem.fpartial}`, `\label{prop.unif}`) -/

/-- **Lemma (`\label{lem.fpartial}`)**: uniform-in-`(P ≥ 1, M, N, NT)` gradient entropy estimate
on `q1ExtDx + LP` and `|q1ExtDt|` for all `t ∈ [0, T]`. -/
theorem lemma_fpartial {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u)
    (hu_linf : ∀ n i,
      |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in Ico (-P) P, entropyF (q1ExtDx P T N NT u x t + periodicSlopeLP v₀ P)) +
        (∫ x in Ico (-P) P, entropyF |q1ExtDt P T N NT u x t|) ≤
      unifEntropyBoundC2 T K v₀ dv₀ := by
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  have hdx := q1ExtDx_entropy_le_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  have hdt := q1ExtDt_entropy_le_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  have hCdx := h4Cdx_le_unif (K := K) hv hP hT.le
  have hCdt := h4Cdt_le_unif (K := K) hv hP hT
  rw [unifEntropyBoundC2_def]; dsimp only at hCdt ⊢
  exact (by linarith : _ ≤ unifEntropyBoundCdx T K v₀ dv₀ +
      (4 * max 1 (5 * unifAlpha T K v₀ * l1NormReal K) * unifEntropyBoundCdx T K v₀ dv₀ +
        8 * linftyNormReal v₀ * entropyF (max 1 (5 * unifAlpha T K v₀ * l1NormReal K)))).trans
    (le_max_left _ _)

/-- Uniform-in-`(P ≥ 1, M, N, NT)` slicewise `L¹ + entropyF` bounds for `q1ExtDx + LP` and
`q1ExtDt`. -/
theorem q1Ext_abs_add_entropyF_bounds_of_h1 {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u)
    (hu_linf : ∀ n i,
      |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (IntegrableOn (fun x ↦ q1ExtDx P T N NT u x t + periodicSlopeLP v₀ P)
        (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |q1ExtDx P T N NT u x t + periodicSlopeLP v₀ P|)
        (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t + periodicSlopeLP v₀ P|) +
        (∫ x in Ico (-P) P, entropyF |q1ExtDx P T N NT u x t + periodicSlopeLP v₀ P|) ≤
          unifSumDx T K v₀ dv₀) ∧
    (IntegrableOn (fun x ↦ q1ExtDt P T N NT u x t) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |q1ExtDt P T N NT u x t|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |q1ExtDt P T N NT u x t|) +
        (∫ x in Ico (-P) P, entropyF |q1ExtDt P T N NT u x t|) ≤ unifSumDt T K v₀ dv₀) := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨h4, _, htv_le⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩⟩ :=
    q1Ext_abs_add_entropyF_bounds_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  obtain ⟨hexp_le, hα_le⟩ := linftyAlpha_periodicInitialData_le hv hP hT K
  have hPLP_le : P * periodicSlopeLP v₀ P ≤ linftyNormReal v₀ := mul_periodicSlopeLP_le hv hP0
  have hL1dx : 2 * periodicTV P (periodicInitialData v₀ P) *
      Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤ unifL1dx T K v₀ := by
    rw [unifL1dx_def]
    calc 2 * periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K)
        ≤ 2 * (4 * linftyNormReal v₀) *
            Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left htv_le zero_le_two) hexp_le
            (Real.exp_pos _).le
            (mul_nonneg zero_le_two (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)))
      _ = _ := by ring
  have hCdx := h4Cdx_le_unif (K := K) hv hP hT.le
  have hKn := l1NormReal_nonneg K
  have hL1dt : 10 * linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) *
      l1NormReal K * (2 * P * periodicSlopeLP v₀ P +
        periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K)) ≤ unifL1dt T K v₀ := by
    rw [unifL1dt_def, unifAlpha_def]
    have hpre : 10 * linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) *
        l1NormReal K ≤
        10 * (2 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)) *
          l1NormReal K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le (by norm_num)) hKn
    have hpost : 2 * P * periodicSlopeLP v₀ P + periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤
        2 * linftyNormReal v₀ +
          4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) :=
      add_le_add (by linarith)
        (mul_le_mul htv_le hexp_le (Real.exp_pos _).le
          (mul_nonneg (by norm_num) (linftyNormReal_nonneg v₀)))
    exact mul_le_mul hpre hpost
      (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hP0.le)
        (periodicSlopeLP_nonneg hv hP0))
        (mul_nonneg (periodicTV_nonneg _ _) (Real.exp_pos _).le))
      (mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg zero_le_two (linftyNormReal_nonneg v₀)) (Real.exp_pos _).le)) hKn)
  have hCdt := h4Cdt_le_unif (K := K) hv hP hT
  rw [unifSumDx_def, unifSumDt_def]
  exact ⟨⟨h1a, h1b, by linarith⟩,
    ⟨h2a, h2b, by dsimp only at h2c hCdt ⊢; linarith⟩⟩

/-- **Proposition 2** (`\label{prop.unif}`, `\label{estimationLlogLGE}`, `\label{rem.constansMP}`):
uniform-in-`(P ≥ 1, M, N, NT)` `L^∞(0, T; L log L(I_P))` bounds on `∂_x u^{P,ε}_M` and
`∂_t u^{P,ε}_M`. -/
theorem prop_unif {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u)
    (hu_linf : ∀ n i,
      |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLlogL (fun x ↦ q1ExtDx P T N NT u x t) (volume.restrict (Ico (-P) P)) ∧
    MemLlogL (fun x ↦ q1ExtDt P T N NT u x t) (volume.restrict (Ico (-P) P)) ∧
    llogLNorm (fun x ↦ q1ExtDx P T N NT u x t) (volume.restrict (Ico (-P) P)) ≤
      unifGEBoundDx T K v₀ dv₀ ∧
    llogLNorm (fun x ↦ q1ExtDt P T N NT u x t) (volume.restrict (Ico (-P) P)) ≤
      unifGEBoundDt T K v₀ dv₀ ∧
    llogLNorm (fun x ↦ q1ExtDx P T N NT u x t) (volume.restrict (Ico (-P) P)) +
      llogLNorm (fun x ↦ q1ExtDt P T N NT u x t) (volume.restrict (Ico (-P) P)) ≤
        unifGEBoundC T K v₀ dv₀ := by
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨hmx, hmt, hnx, hnt, _⟩ :=
    prop_unif_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  have hdx_le := hnx.trans (h4GEBoundDx_le_unifGEBoundDx (K := K) hv hP hT)
  have hdt_le := hnt.trans (h4GEBoundDt_le_unifGEBoundDt (K := K) hv hP hT)
  refine ⟨hmx, hmt, hdx_le, hdt_le, ?_⟩
  rw [unifGEBoundC_def]
  exact (add_le_add hdx_le hdt_le).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Uniform-in-`(P ≥ 1, M, N, NT)` closed-interval space-time modulus of continuity
`\label{mod.cont.dis}` for `q1Ext`. -/
theorem q1Ext_modulus_of_h1 {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u)
    (hu_linf : ∀ n i,
      |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (ht0 : 0 ≤ t) (hth : t + h ≤ T) :
    |q1Ext P T N NT u (x + γ) (t + h) - q1Ext P T N NT u x t| ≤
      6 * unifGEBoundC T K v₀ dv₀ * (logModulus γ + logModulus h) := by
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  have hmod := q1Ext_modulus_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf
    (x := x) (γ := γ) (t := t) (h := h) hγ hh ht0 hth
  have hC := h4GEBoundC_le_unifGEBoundC (K := K) hv hP hT
  have hnn : 0 ≤ logModulus γ + logModulus h :=
    add_nonneg (logModulus_nonneg γ) (logModulus_nonneg h)
  exact hmod.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hnn)

/-- Uniform-in-`(P ≥ 1, M, N, NT)` signed space-time modulus of continuity `\label{mod.cont.dis}`
for `q1Ext`. -/
theorem q1Ext_modulus_signed_of_h1 {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u)
    (hu_linf : ∀ n i,
      |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    {x₁ x₂ t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |q1Ext P T N NT u x₂ t₂ - q1Ext P T N NT u x₁ t₁| ≤
      6 * unifGEBoundC T K v₀ dv₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|) := by
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  have hmod := q1Ext_modulus_signed_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf
    (x₁ := x₁) (x₂ := x₂) (t₁ := t₁) (t₂ := t₂) ht₁ ht₂
  have hC := h4GEBoundC_le_unifGEBoundC (K := K) hv hP hT
  have hnn : 0 ≤ logModulus |x₂ - x₁| + logModulus |t₂ - t₁| :=
    add_nonneg (logModulus_nonneg _) (logModulus_nonneg _)
  exact hmod.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hnn)

end Papers.arxiv_2501_18428
