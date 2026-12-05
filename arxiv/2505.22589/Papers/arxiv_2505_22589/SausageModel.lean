module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.LaxAndMCYBE

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Yang-Baxter Sausage Model, Buscher T-Duality, and Toda Coordinates

This module formalizes Section 2.3 (example: the Yang-Baxter deformed $\\mathrm{O}(3)$ sausage
sigma model) of Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed $\\mathrm{O}(2N)$
sigma models* (`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Rank-one light-like outer products**: `vecOuter` and `rank_vecOuter_eq_one`.
2. **Sausage sigma model and 1-loop flow**: `sausageMetric`, `sausageBField`, `sausageOmega`, and
   `sausageMetric_solves_ricciFlow` (both with closed $B = 0$ and with $B \\neq 0$).
3. **Buscher T-duality**: `buscherTDuality_sausage_BZero`, `sausageTDualBZero_solves_ricciFlow`,
   `buscherTDuality_sausage`, and `sausageTDual_solves_ricciFlow`.
4. **Toda coordinates and UV expansion**: `sausagePerturbMatrix1`, `sausagePerturbMatrix2`,
   `sausageTodaMetric`, `coordDeriv_sausageTodaPhiShift`, `sausageToda_pullback_eq`,
   `sausageUVEpsilon`, and `sausageUV_kappa_expansion`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Asymptotics Filter Matrix Set
open scoped Topology

/-! ### 1. Symmetric Outer Products and Light-Like Graviton Polarizations -/

/-- Symmetric rank-one outer-product matrix $(v \otimes v)_{\mu\nu} = v_\mu v_\nu$. -/
def vecOuter {n : ℕ} {𝕜 : Type*} [Mul 𝕜] (v : Fin n → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.vecMulVec v v
theorem vecOuter_def {n : ℕ} {𝕜 : Type*} [Mul 𝕜] (v : Fin n → 𝕜) :
    vecOuter v = Matrix.vecMulVec v v := by rfl
@[simp] theorem vecOuter_apply {n : ℕ} {𝕜 : Type*} [Mul 𝕜] (v : Fin n → 𝕜) (i j : Fin n) :
    vecOuter v i j = v i * v j := by rfl
theorem vecOuter_isSymm {n : ℕ} {𝕜 : Type*} [CommSemigroup 𝕜] (v : Fin n → 𝕜) :
    (vecOuter v).IsSymm := by ext i j; simp [mul_comm]
theorem rank_vecOuter_eq_one {n : ℕ} {𝕜 : Type*} [Field 𝕜] {v : Fin n → 𝕜} (hv : v ≠ 0) :
    (vecOuter v).rank = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  apply le_antisymm (by rw [vecOuter_def]; exact Matrix.rank_vecMulVec_le v v)
  have h1 : ((vecOuter v).submatrix (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ i₀)).rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero, Fintype.card_fin]
    simpa [Matrix.det_unique, vecOuter_apply] using mul_self_ne_zero.mpr hi₀
  exact h1 ▸ Matrix.rank_submatrix_le (vecOuter v) (fun _ : Fin 1 ↦ i₀) (fun _ : Fin 1 ↦ i₀)

/-! ### 2. Sausage Model ($\mathrm{O}(3)$ YB Sigma Model) and 1-Loop Generalized Ricci Flow -/

private theorem hasDerivAt_ofReal (f : ℝ → ℝ) {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r : ℝ ↦ (f r : ℂ)) (f' : ℂ) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).congr fun _ ↦ by
    simp [Complex.real_smul]
private theorem hd_sin (θ : ℝ) : HasDerivAt (fun s : ℝ ↦ (Real.sin s : ℂ)) (Real.cos θ : ℂ) θ :=
  hasDerivAt_ofReal Real.sin (Real.hasDerivAt_sin θ)
private theorem hd_cos (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cos s : ℂ)) (-(Real.sin θ : ℂ)) θ := by
  simpa using hasDerivAt_ofReal Real.cos (Real.hasDerivAt_cos θ)
private theorem hd_tan {θ : ℝ} (h : Real.cos θ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (Real.tan s : ℂ)) (1 / (Real.cos θ : ℂ) ^ 2) θ := by
  simpa using hasDerivAt_ofReal Real.tan (Real.hasDerivAt_tan h)
private theorem hd_cSq {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r : ℝ ↦ f r ^ 2) (2 * f s * f') s :=
  ((hasDerivAt_pow 2 (f s)).comp s hf).congr_deriv (by norm_num)
private theorem hd_cCube {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r : ℝ ↦ f r ^ 3) (3 * f s ^ 2 * f') s :=
  ((hasDerivAt_pow 3 (f s)).comp s hf).congr_deriv (by norm_num)
private theorem ofReal_cos_sq (θ : ℝ) : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 :=
  by linear_combination (by exact_mod_cast Real.sin_sq_add_cos_sq θ :
    (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1)
private theorem ofReal_cos_pow (θ : ℝ) :
    (Real.cos θ : ℂ) ^ 3 = (Real.cos θ : ℂ) * (1 - (Real.sin θ : ℂ) ^ 2) := by
  linear_combination (Real.cos θ : ℂ) * ofReal_cos_sq θ
private theorem ofReal_tan_eq {θ : ℝ} : (Real.tan θ : ℂ) = (Real.sin θ : ℂ) / (Real.cos θ : ℂ) :=
  by exact_mod_cast Real.tan_eq_sin_div_cos θ
private theorem hd_one_sub_sin_sq (κ : ℂ) (θ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2)
      (-2 * κ ^ 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) θ :=
  ((hasDerivAt_const θ (1 : ℂ)).fun_sub
    ((hd_cSq (hd_sin θ)).const_mul (κ ^ 2))).congr_deriv (by ring)

/-- Target-space metric of the Yang-Baxter deformed $\mathrm{O}(3)$ sausage sigma model. -/
def sausageMetric (hbar t : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(kappaRG 1 hbar t : ℂ) /
      ((hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)),
    (kappaRG 1 hbar t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2 /
      ((hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2))]
theorem sausageMetric_def (hbar t : ℝ) (x : Fin 2 → ℝ) : sausageMetric hbar t x =
    Matrix.diagonal ![(kappaRG 1 hbar t : ℂ) /
        ((hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)),
      (kappaRG 1 hbar t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2 /
        ((hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2))] := by rfl
@[simp] theorem sausageMetric_apply (hbar t : ℝ) (x : Fin 2 → ℝ) (mu nu : Fin 2) :
    sausageMetric hbar t x mu nu = Matrix.diagonal ![(kappaRG 1 hbar t : ℂ) /
        ((hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)),
      (kappaRG 1 hbar t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2 /
        ((hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2))]
      mu nu := by rfl

/-- Kalb-Ramond 2-form $B$-field of the $\mathrm{O}(3)$ sausage model. -/
def sausageBField (hbar t : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(Complex.I * (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (2 * x 0) : ℂ)) /
      (2 * (hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2));
    (Complex.I * (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (2 * x 0) : ℂ)) /
      (2 * (hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)), 0]
theorem sausageBField_def (hbar t : ℝ) (x : Fin 2 → ℝ) : sausageBField hbar t x =
    !![0, -(Complex.I * (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (2 * x 0) : ℂ)) /
        (2 * (hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2));
      (Complex.I * (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (2 * x 0) : ℂ)) /
        (2 * (hbar : ℂ) *
          (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)), 0] := by rfl
@[simp] theorem sausageBField_apply (hbar t : ℝ) (x : Fin 2 → ℝ) (mu nu : Fin 2) :
    sausageBField hbar t x mu nu =
      (!![0, -(Complex.I * (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (2 * x 0) : ℂ)) /
          (2 * (hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2));
        (Complex.I * (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (2 * x 0) : ℂ)) /
          (2 * (hbar : ℂ) * (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)), 0] :
        Matrix (Fin 2) (Fin 2) ℂ) mu nu := by rfl

/-- Gauge 1-form $\omega$ whose exterior derivative $d\omega$ compensates $-\dot{B}$. -/
def sausageOmega (hbar t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ![0, Complex.I * (kappaRG 1 hbar t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2 /
    (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)]
theorem sausageOmega_def (hbar t : ℝ) (x : Fin 2 → ℝ) : sausageOmega hbar t x =
    ![0, Complex.I * (kappaRG 1 hbar t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2 /
      (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)] := by rfl
@[simp] theorem sausageOmega_apply (hbar t : ℝ) (x : Fin 2 → ℝ) (mu : Fin 2) :
    sausageOmega hbar t x mu =
      (![0, Complex.I * (kappaRG 1 hbar t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2 /
        (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)] : Fin 2 → ℂ) mu := by rfl

theorem one_sub_kappaRG_sq_mul_sin_sq_ne_zero (C hbar t θ : ℝ) :
    (1 : ℂ) - (kappaRG C hbar t : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 ≠ 0 := by
  have hb := abs_lt.mp (sqrt_one_sub_kappaRG_sq C hbar t).1
  have hkap : (kappaRG C hbar t) ^ 2 < 1 := by nlinarith
  exact_mod_cast (sub_pos.mpr (by
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (kappaRG C hbar t), sq_nonneg (Real.sin θ)])).ne'
theorem kappaRG_ne_zero {C hbar t : ℝ} (hC : C ≠ 0) (hhbar : hbar ≠ 0) (ht : t ≠ 0) :
    (kappaRG C hbar t : ℂ) ≠ 0 := by
  rw [kappaRG_apply, Real.tanh_eq_sinh_div_cosh]
  exact_mod_cast neg_ne_zero.mpr (div_ne_zero
    (Real.sinh_ne_zero.mpr (mul_ne_zero (mul_ne_zero hC hhbar) ht)) (Real.cosh_pos _).ne')

/-- In target dimension $2$, the Kalb-Ramond flux $H = dB$ of `sausageBField` vanishes. -/
@[simp] theorem hForm_sausageBField (hbar t : ℝ) (x : Fin 2 → ℝ) (lam mu nu : Fin 2) :
    hForm (sausageBField hbar) t x lam mu nu = 0 := by
  have hdiag : ∀ a, coordDeriv 0 (fun y ↦ sausageBField hbar t y a a) x = 0 := fun a ↦ by
    rw [show (fun y ↦ sausageBField hbar t y a a) = fun _ ↦ 0 from funext fun _ ↦ by
      fin_cases a <;> simp, coordDeriv_const]
  have h01 : coordDeriv 0 (fun y ↦ sausageBField hbar t y 0 1) x =
      -coordDeriv 0 (fun y ↦ sausageBField hbar t y 1 0) x := by
    rw [coordDeriv_apply, coordDeriv_apply, show (fun s ↦ sausageBField hbar t
        (Function.update x 0 s) 0 1) =
      -(fun s ↦ sausageBField hbar t (Function.update x 0 s) 1 0) from funext fun s ↦ neg_div _ _,
      deriv.neg]
  have h1 : ∀ a b, coordDeriv 1 (fun y ↦ sausageBField hbar t y a b) x = 0 :=
    fun a b ↦ coordDeriv_of_indep 1 _ x fun s ↦ by simp [sausageBField_apply]
  rw [hForm_apply]; fin_cases lam <;> fin_cases mu <;> fin_cases nu <;>
    simp only [Fin.zero_eta, Fin.mk_one, hdiag 0, hdiag 1, h01, h1] <;> ring

private theorem hd_kappaRG_c (hbar t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (kappaRG 1 hbar s : ℂ))
      ((hbar : ℂ) * ((kappaRG 1 hbar t : ℂ) ^ 2 - 1)) t :=
  (hasDerivAt_ofReal (kappaRG 1 hbar) (hasDerivAt_kappaRG 1 hbar t)).congr_deriv (by
    push_cast; ring)
private theorem deriv_sausage_g0 (κ : ℂ) (θ : ℝ) {h : ℂ} (hh : h ≠ 0)
    (h1s : 1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2 ≠ 0) :
    deriv (fun r : ℝ ↦ κ / (h * (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2))) θ =
      2 * κ ^ 3 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) /
        (h * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 2) := by
  rw [((hasDerivAt_const θ κ).fun_div ((hd_one_sub_sin_sq κ θ).const_mul h)
    (mul_ne_zero hh h1s)).deriv]; field_simp [hh, h1s]; ring
private theorem deriv_sausage_g0_t {hbar t θ : ℝ} (hhbar : hbar ≠ 0) :
    -deriv (fun s : ℝ ↦ (kappaRG 1 hbar s : ℂ) /
        ((hbar : ℂ) * (1 - (kappaRG 1 hbar s : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2))) t =
      (1 - (kappaRG 1 hbar t : ℂ) ^ 2) * (1 + (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) /
        (1 - (kappaRG 1 hbar t : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 2 := by
  have hhbar_c : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar
  have h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 hbar t θ
  have hd_kap := hd_kappaRG_c hbar t
  rw [(hd_kap.fun_div (((hasDerivAt_const t (1 : ℂ)).fun_sub
    ((hd_cSq hd_kap).mul_const ((Real.sin θ : ℂ) ^ 2))).const_mul (hbar : ℂ))
    (mul_ne_zero hhbar_c h1s)).deriv]; field_simp [hhbar_c, h1s]; ring
private theorem deriv_sausage_v0 (c κ : ℂ) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (h1s : 1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2 ≠ 0) :
    deriv (fun r : ℝ ↦ c * (Real.sin r : ℂ) /
        ((Real.cos r : ℂ) * (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2))) θ =
      c * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2 +
          2 * κ ^ 2 * (Real.sin θ : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2) /
        ((Real.cos θ : ℂ) ^ 2 * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 2) := by
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  rw [(((hd_sin θ).const_mul c).fun_div ((hd_cos θ).fun_mul (hd_one_sub_sin_sq κ θ))
    (mul_ne_zero hcos_c h1s)).deriv]
  field_simp [hcos_c, h1s]; ring_nf; simp only [ofReal_cos_sq θ]; ring
private theorem deriv_tdual_g11 (κ : ℂ) (hκ : κ ≠ 0) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    deriv (fun r : ℝ ↦ (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2) / (κ * (Real.cos r : ℂ) ^ 2)) θ =
      2 * (1 - κ ^ 2) * (Real.sin θ : ℂ) / (κ * (Real.cos θ : ℂ) ^ 3) := by
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  rw [((hd_one_sub_sin_sq κ θ).fun_div ((hd_cSq (hd_cos θ)).const_mul κ)
    (mul_ne_zero hκ (pow_ne_zero 2 hcos_c))).deriv]
  field_simp [hκ, hcos_c]; ring_nf; simp only [ofReal_cos_sq θ]; ring
private theorem deriv_tdual_g11_t {t θ : ℝ} (ht : t ≠ 0) (hcos : Real.cos θ ≠ 0) :
    -deriv (fun s : ℝ ↦ (1 - (kappaRG 1 1 s : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) /
        ((kappaRG 1 1 s : ℂ) * (Real.cos θ : ℂ) ^ 2)) t =
      -(1 - (kappaRG 1 1 t : ℂ) ^ 2) * (1 + (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) /
        ((kappaRG 1 1 t : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2) := by
  have hkap : (kappaRG 1 1 t : ℂ) ≠ 0 := kappaRG_ne_zero one_ne_zero one_ne_zero ht
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hd_kap := (hd_kappaRG_c 1 t).congr_deriv (one_mul _)
  rw [(((hasDerivAt_const t (1 : ℂ)).fun_sub
      ((hd_cSq hd_kap).mul_const ((Real.sin θ : ℂ) ^ 2))).fun_div
    (hd_kap.mul_const ((Real.cos θ : ℂ) ^ 2)) (mul_ne_zero hkap (pow_ne_zero 2 hcos_c))).deriv]
  field_simp [hkap, hcos_c]; ring
private theorem deriv_tdual_Γ011 (κ : ℂ) (hκ : κ ≠ 0) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    deriv (fun r : ℝ ↦ -(1 - κ ^ 2) * (Real.sin r : ℂ) *
        (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2) / (κ ^ 2 * (Real.cos r : ℂ) ^ 3)) θ =
      -(1 - κ ^ 2) * (1 + 2 * (Real.sin θ : ℂ) ^ 2 - 3 * κ ^ 2 * (Real.sin θ : ℂ) ^ 2) /
        (κ ^ 2 * (Real.cos θ : ℂ) ^ 4) := by
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hcos
  rw [((((hd_sin θ).const_mul (-(1 - κ ^ 2))).fun_mul (hd_one_sub_sin_sq κ θ)).fun_div
    ((hd_cCube (hd_cos θ)).const_mul (κ ^ 2))
    (mul_ne_zero (pow_ne_zero 2 hκ) (pow_ne_zero 3 hcos_c))).deriv]
  field_simp [hκ, hcos_c]; ring_nf; simp only [ofReal_cos_sq θ]; ring

private theorem ricciFlow_two_diag_indep (g₀ g₁ : ℝ → ℝ → ℂ) (v₀ : ℝ → ℝ → ℂ) {t : ℝ}
    {x : Fin 2 → ℝ} (hne : ∀ᶠ θ in 𝓝 (x 0), g₀ t θ ≠ 0 ∧ g₁ t θ ≠ 0)
    (h00 : -deriv (fun s ↦ g₀ s (x 0)) t =
      -deriv (fun θ ↦ deriv (g₁ t) θ / (2 * g₁ t θ)) (x 0) +
        (deriv (g₁ t) (x 0) / (2 * g₁ t (x 0))) * (deriv (g₀ t) (x 0) / (2 * g₀ t (x 0))) -
        (deriv (g₁ t) (x 0) / (2 * g₁ t (x 0))) ^ 2 +
      2 * (deriv (v₀ t) (x 0) - deriv (g₀ t) (x 0) / (2 * g₀ t (x 0)) * v₀ t (x 0)))
    (h11 : -deriv (fun s ↦ g₁ s (x 0)) t =
      deriv (fun θ ↦ -deriv (g₁ t) θ / (2 * g₀ t θ)) (x 0) +
        (deriv (g₀ t) (x 0) / (2 * g₀ t (x 0))) * (-deriv (g₁ t) (x 0) / (2 * g₀ t (x 0))) -
        (-deriv (g₁ t) (x 0) / (2 * g₀ t (x 0))) * (deriv (g₁ t) (x 0) / (2 * g₁ t (x 0))) +
      2 * (deriv (g₁ t) (x 0) / (2 * g₀ t (x 0)) * v₀ t (x 0))) :
    let G : ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s y ↦ Matrix.diagonal ![g₀ s (y 0), g₁ s (y 0)]
    let V : ℝ → (Fin 2 → ℝ) → Fin 2 → ℂ := fun s y ↦ ![v₀ s (y 0), 0]
    ∀ mu nu, -deriv (fun s ↦ G s x mu nu) t =
      ricciTensorCoord G t x mu nu + covDerivCovector G V t x mu nu +
        covDerivCovector G V t x nu mu := by
  intro G V mu nu
  let d : ℝ → (Fin 2 → ℝ) → Fin 2 → ℂ := fun s y ↦ ![g₀ s (y 0), g₁ s (y 0)]
  have hG : G = fun s y ↦ Matrix.diagonal (d s y) := rfl
  have hev : ∀ᶠ y in 𝓝 x, ∀ i : Fin 2, d t y i ≠ 0 :=
    ((continuous_apply 0).continuousAt.eventually hne).mono fun y hy i ↦ by
      fin_cases i <;> simp [d, hy.1, hy.2]
  have hd_x := hev.self_of_nhds
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hΓ : ∀ᶠ y in 𝓝 x,
      christoffel G t y 0 0 0 = deriv (g₀ t) (y 0) / (2 * g₀ t (y 0)) ∧
      christoffel G t y 0 0 1 = 0 ∧ christoffel G t y 0 1 0 = 0 ∧
      christoffel G t y 0 1 1 = -deriv (g₁ t) (y 0) / (2 * g₀ t (y 0)) ∧
      christoffel G t y 1 0 0 = 0 ∧
      christoffel G t y 1 0 1 = deriv (g₁ t) (y 0) / (2 * g₁ t (y 0)) ∧
      christoffel G t y 1 1 0 = deriv (g₁ t) (y 0) / (2 * g₁ t (y 0)) ∧
      christoffel G t y 1 1 1 = 0 := hev.mono fun y hy ↦ by
    rw [hG]
    refine ⟨by rw [christoffel_diagonal_self d hy 0]; simp [d],
      by rw [christoffel_diagonal_fst d hy h01]; simp [d, coordDeriv_eval_ne h01],
      by rw [christoffel_diagonal_snd d hy h10]; simp [d, coordDeriv_eval_ne h01],
      by rw [christoffel_diagonal_pair d hy h01]; simp [d],
      by rw [christoffel_diagonal_pair d hy h10]; simp [d, coordDeriv_eval_ne h01],
      by rw [christoffel_diagonal_snd d hy h01]; simp [d],
      by rw [christoffel_diagonal_fst d hy h10]; simp [d],
      by rw [christoffel_diagonal_self d hy 1]; simp [d, coordDeriv_eval_ne h01]⟩
  have hΓx := hΓ.self_of_nhds
  have hV_1 : coordDeriv 1 (fun y ↦ V t y 0) x = 0 :=
    coordDeriv_of_indep 1 _ x fun s ↦ by simp [V]
  rw [hG]; fin_cases mu <;> fin_cases nu <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [Matrix.diagonal_apply_eq]
    rw [show (fun s ↦ d s x 0) = fun s ↦ g₀ s (x 0) from rfl, h00, ← hG, ricciTensorCoord_apply,
      Fin.sum_univ_two, riemannTensor_self, zero_add, riemannTensor_apply, Fin.sum_univ_two, hG,
      covDerivCovector_diagonal_self d V hd_x 0, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.sum_singleton, coordDeriv_congr_nhds 1 (hΓ.mono fun _ h ↦ h.2.2.2.2.1),
      coordDeriv_const, coordDeriv_congr_nhds 0 (hΓ.mono fun _ h ↦ h.2.2.2.2.2.2.1),
      coordDeriv_eval_same 0 (fun θ ↦ deriv (g₁ t) θ / (2 * g₁ t θ)) x,
      hΓx.1, hΓx.2.2.2.2.1, hΓx.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.2]
    simp [d, V, coordDeriv_eval_same, coordDeriv_eval_ne h01]; ring
  · simp only [Matrix.diagonal_apply_ne _ h01, deriv_const, neg_zero]
    rw [← hG, ricciTensorCoord_apply, Fin.sum_univ_two, riemannTensor_self, add_zero,
      riemannTensor_apply, Fin.sum_univ_two, hG, covDerivCovector_diagonal_of_ne d V hd_x h01,
      covDerivCovector_diagonal_of_ne d V hd_x h10, coordDeriv_congr_nhds 0 (hΓ.mono fun _ h ↦
        h.2.2.1), coordDeriv_const, coordDeriv_congr_nhds 1 (hΓ.mono fun _ h ↦ h.1),
      coordDeriv_eval_ne h01 (fun θ ↦ deriv (g₀ t) θ / (2 * g₀ t θ)) x, hΓx.1, hΓx.2.1, hΓx.2.2.1,
      hΓx.2.2.2.1, hΓx.2.2.2.2.1, hV_1]
    simp [d, V, coordDeriv_eval_ne h01]
  · simp only [Matrix.diagonal_apply_ne _ h10, deriv_const, neg_zero]
    rw [← hG, ricciTensorCoord_apply, Fin.sum_univ_two, riemannTensor_self, zero_add,
      riemannTensor_apply, Fin.sum_univ_two, hG, covDerivCovector_diagonal_of_ne d V hd_x h10,
      covDerivCovector_diagonal_of_ne d V hd_x h01, coordDeriv_congr_nhds 1 (hΓ.mono fun _ h ↦
        h.2.2.2.2.2.1), coordDeriv_eval_ne h01 (fun θ ↦ deriv (g₁ t) θ / (2 * g₁ t θ)) x,
      coordDeriv_congr_nhds 0 (hΓ.mono fun _ h ↦ h.2.2.2.2.2.2.2), coordDeriv_const, hΓx.2.1,
      hΓx.2.2.2.2.1, hΓx.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.2, hV_1]
    simp [d, V, coordDeriv_eval_ne h01]
  · simp only [Matrix.diagonal_apply_eq]
    rw [show (fun s ↦ d s x 1) = fun s ↦ g₁ s (x 0) from rfl, h11, ← hG, ricciTensorCoord_apply,
      Fin.sum_univ_two, riemannTensor_self, add_zero, riemannTensor_apply, Fin.sum_univ_two, hG,
      covDerivCovector_diagonal_self d V hd_x 1, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
      Finset.sum_singleton, coordDeriv_congr_nhds 0 (hΓ.mono fun _ h ↦ h.2.2.2.1),
      coordDeriv_eval_same 0 (fun θ ↦ -deriv (g₁ t) θ / (2 * g₀ t θ)) x, coordDeriv_congr_nhds 1
        (hΓ.mono fun _ h ↦ h.2.1), coordDeriv_const, hΓx.1, hΓx.2.1, hΓx.2.2.1, hΓx.2.2.2.1,
      hΓx.2.2.2.2.2.1]
    simp [d, V, coordDeriv_eval_same, coordDeriv_eval_ne h01]; ring

private theorem sausage_ricci_and_time_deriv {hbar t : ℝ} (hhbar : hbar ≠ 0) (ht : t ≠ 0)
    {x : Fin 2 → ℝ} (hcos : Real.cos (x 0) ≠ 0) :
    ∀ mu nu, -deriv (fun s ↦ sausageMetric hbar s x mu nu) t =
      ricciTensorCoord (sausageMetric hbar) t x mu nu := by
  let g₀ : ℝ → ℝ → ℂ := fun s θ ↦ (kappaRG 1 hbar s : ℂ) /
    ((hbar : ℂ) * (1 - (kappaRG 1 hbar s : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2))
  let g₁ : ℝ → ℝ → ℂ := fun s θ ↦ g₀ s θ * (Real.cos θ : ℂ) ^ 2
  have hGeq : sausageMetric hbar = fun s y ↦ Matrix.diagonal ![g₀ s (y 0), g₁ s (y 0)] :=
    funext fun s ↦ funext fun y ↦ by simp only [sausageMetric_def, g₀, g₁]; ring_nf
  have hkap_ne : (kappaRG 1 hbar t : ℂ) ≠ 0 := kappaRG_ne_zero one_ne_zero hhbar ht
  have hhbar_c : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar
  have hopen : IsOpen {θ : ℝ | Real.cos θ ≠ 0} := isOpen_ne.preimage Real.continuous_cos
  have hne : ∀ᶠ θ in 𝓝 (x 0), g₀ t θ ≠ 0 ∧ g₁ t θ ≠ 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hcos) fun θ hθ ↦
      let h0 := div_ne_zero hkap_ne
        (mul_ne_zero hhbar_c (one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 hbar t θ))
      ⟨h0, mul_ne_zero h0 (pow_ne_zero 2 (by exact_mod_cast hθ))⟩
  set κ : ℂ := (kappaRG 1 hbar t : ℂ) with hκ_def
  have hdg₁ : ∀ θ : ℝ, deriv (g₁ t) θ = -2 * κ * (1 - κ ^ 2) * (Real.sin θ : ℂ) *
      (Real.cos θ : ℂ) / ((hbar : ℂ) * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 2) := fun θ ↦ by
    have h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 hbar t θ; simp only [g₁, g₀, ← hκ_def]
    rw [show (fun r : ℝ ↦ κ / ((hbar : ℂ) * (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2)) *
        (Real.cos r : ℂ) ^ 2) = fun r ↦ κ * (Real.cos r : ℂ) ^ 2 /
        ((hbar : ℂ) * (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2)) from funext fun _ ↦ by ring,
      (((hd_cSq (hd_cos θ)).const_mul κ).fun_div ((hd_one_sub_sin_sq κ θ).const_mul (hbar : ℂ))
        (mul_ne_zero hhbar_c h1s)).deriv]
    field_simp [hhbar_c, h1s]; ring_nf; simp only [ofReal_cos_pow θ]; ring
  have hq1 : ∀ᶠ θ in 𝓝 (x 0), deriv (g₁ t) θ / (2 * g₁ t θ) = -(1 - κ ^ 2) * (Real.sin θ : ℂ) /
      ((Real.cos θ : ℂ) * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hcos) fun θ hθ ↦ by
      have hθc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hθ
      have h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 hbar t θ
      rw [hdg₁ θ]; simp only [g₁, g₀, ← hκ_def]; field_simp [hhbar_c, hkap_ne, hθc, h1s]
  have hq2 : ∀ᶠ θ in 𝓝 (x 0), -deriv (g₁ t) θ / (2 * g₀ t θ) = (1 - κ ^ 2) * (Real.sin θ : ℂ) *
      (Real.cos θ : ℂ) / (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2) :=
    Filter.Eventually.of_forall fun θ ↦ by
      have h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 hbar t θ
      rw [hdg₁ θ]; simp only [g₀, ← hκ_def]; field_simp [hhbar_c, hkap_ne, h1s]
  have h1s_x : 1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2 ≠ 0 :=
    one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 hbar t (x 0)
  have hcos_c : (Real.cos (x 0) : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hq0 : deriv (g₀ t) (x 0) / (2 * g₀ t (x 0)) = κ ^ 2 * (Real.sin (x 0) : ℂ) *
      (Real.cos (x 0) : ℂ) / (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) := by
    simp only [g₀, ← hκ_def]; rw [deriv_sausage_g0 κ (x 0) hhbar_c h1s_x]
    field_simp [hhbar_c, hkap_ne, h1s_x]
  have hd_hq2 : deriv (fun θ ↦ -deriv (g₁ t) θ / (2 * g₀ t θ)) (x 0) = (1 - κ ^ 2) *
      ((Real.cos (x 0) : ℂ) ^ 2 - (Real.sin (x 0) : ℂ) ^ 2 + κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) /
      (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hq2, ((((hd_sin (x 0)).const_mul (1 - κ ^ 2)).fun_mul
      (hd_cos (x 0))).fun_div (hd_one_sub_sin_sq κ (x 0)) h1s_x).deriv]
    field_simp [h1s_x]; ring_nf; simp only [ofReal_cos_sq (x 0)]; ring
  have hd_g0_t : -deriv (fun s ↦ g₀ s (x 0)) t = (1 - κ ^ 2) *
      (1 + κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) / (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) ^ 2 :=
    deriv_sausage_g0_t hhbar
  have hmain := ricciFlow_two_diag_indep g₀ g₁ (fun _ _ ↦ 0) hne
    (by rw [hd_g0_t, (Filter.EventuallyEq.deriv_eq hq1).trans
          (deriv_sausage_v0 (-(1 - κ ^ 2)) κ hcos h1s_x), hq1.self_of_nhds, hq0]
        simp only [deriv_const, mul_zero, sub_zero, add_zero]
        field_simp [hcos_c, h1s_x]; ring_nf; simp only [ofReal_cos_sq (x 0)]; ring)
    (by rw [show (fun s ↦ g₁ s (x 0)) = fun s ↦ g₀ s (x 0) * (Real.cos (x 0) : ℂ) ^ 2 from rfl,
          deriv_mul_const_field, ← neg_mul, hd_g0_t, hd_hq2, hq2.self_of_nhds, hq1.self_of_nhds,
          hq0]
        simp only [mul_zero, add_zero]; field_simp [hcos_c, h1s_x]; ring)
  intro mu nu; rw [hGeq]; simpa [covDerivCovector_apply] using hmain mu nu

/-- 1-loop generalized Ricci flow for the sausage sigma model. -/
theorem sausageMetric_solves_ricciFlow {hbar : ℝ} (hhbar : hbar ≠ 0) :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t ≠ 0} {x : Fin 2 → ℝ | Real.cos (x 0) ≠ 0}
        (sausageMetric hbar) 0 0 0 ∧
      SolvesGeneralizedRicciFlowOn {t : ℝ | t ≠ 0} {x : Fin 2 → ℝ | Real.cos (x 0) ≠ 0}
        (sausageMetric hbar) (sausageBField hbar) 0 (sausageOmega hbar) := by
  have hhbar_c : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar
  simp only [solvesGeneralizedRicciFlowOn_iff, solvesGeneralizedRicciFlowAt_iff]
  refine ⟨fun t ht x hx ↦ ⟨fun mu nu ↦ by
    simpa using sausage_ricci_and_time_deriv hhbar ht hx mu nu, fun mu nu ↦ by simp⟩,
    fun t ht x hx ↦ ⟨fun mu nu ↦ by
      simp only [hSquared_apply, hForm_sausageBField, covDerivCovector_zero, mul_zero,
        Finset.sum_const_zero, sub_zero, add_zero]
      exact sausage_ricci_and_time_deriv hhbar ht hx mu nu, fun mu nu ↦ ?_⟩⟩
  have hsymm : ∀ᶠ y in 𝓝 x, (sausageMetric hbar t y).IsSymm := Filter.Eventually.of_forall
    fun y ↦ by rw [sausageMetric_def]; exact Matrix.isSymm_diagonal _
  rw [add_sub_assoc, covDerivCovector_sub_symm (sausageOmega hbar) hsymm mu nu]
  simp only [divH_apply, hUpper1_apply, hForm_sausageBField, mul_zero, Finset.sum_const_zero,
    coordDeriv_const, add_zero, sub_zero]
  set κ : ℂ := (kappaRG 1 hbar t : ℂ) with hκ_def
  have h1s : 1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2 ≠ 0 :=
    one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 hbar t (x 0)
  have hsin2 : (Real.sin (2 * x 0) : ℂ) = 2 * (Real.sin (x 0) : ℂ) * (Real.cos (x 0) : ℂ) := by
    exact_mod_cast Real.sin_two_mul (x 0)
  have hd_b : HasDerivAt
      (fun s : ℝ ↦ -(Complex.I * (kappaRG 1 hbar s : ℂ) ^ 2 * (Real.sin (2 * x 0) : ℂ)) /
        (2 * (hbar : ℂ) * (1 - (kappaRG 1 hbar s : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2)))
      (2 * Complex.I * κ * (1 - κ ^ 2) * (Real.sin (x 0) : ℂ) * (Real.cos (x 0) : ℂ) /
        (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) ^ 2) t := by
    have hsq' := hd_cSq (hd_kappaRG_c hbar t)
    refine (((hsq'.const_mul Complex.I).mul_const (Real.sin (2 * x 0) : ℂ)).fun_neg.fun_div
      (((hasDerivAt_const t (1 : ℂ)).fun_sub
        (hsq'.mul_const ((Real.sin (x 0) : ℂ) ^ 2))).const_mul (2 * (hbar : ℂ)))
      (mul_ne_zero (mul_ne_zero two_ne_zero hhbar_c) h1s)).congr_deriv ?_
    simp only [← hκ_def, hsin2]; field_simp [hhbar_c, h1s]; ring
  have hd_om : coordDeriv 0 (fun y ↦ sausageOmega hbar t y 1) x =
      -2 * Complex.I * κ * (1 - κ ^ 2) * (Real.sin (x 0) : ℂ) * (Real.cos (x 0) : ℂ) /
        (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) ^ 2 := by
    simp only [sausageOmega_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ← hκ_def]
    rw [coordDeriv_eval_same 0 (fun r ↦ Complex.I * κ * (Real.cos r : ℂ) ^ 2 /
      (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2)) x,
      (((hd_cSq (hd_cos (x 0))).const_mul (Complex.I * κ)).fun_div
        (hd_one_sub_sin_sq κ (x 0)) h1s).deriv]
    field_simp [h1s]; ring_nf; simp only [ofReal_cos_pow (x 0)]; ring
  have hcd1 : coordDeriv 1 (fun y ↦ sausageOmega hbar t y 0) x = 0 := by simp [sausageOmega_apply]
  fin_cases mu <;> fin_cases nu <;> simp only [Fin.zero_eta, Fin.mk_one, sausageBField_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, deriv_const, neg_zero, sub_self,
    add_zero]
  · rw [hd_b.deriv, hd_om, hcd1]; ring
  · rw [(hd_b.fun_neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)).deriv, hd_om, hcd1]; ring

/-! ### 3. Buscher T-Duality of the Sausage Model ($B = 0$ and $B \neq 0$) -/

/-- Buscher T-dual sausage metric at $\hbar = 1$ when the closed $B$-field is omitted. -/
def sausageTDualMetricBZero (t : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(kappaRG 1 1 t : ℂ) / (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2),
    (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) /
      ((kappaRG 1 1 t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2)]
theorem sausageTDualMetricBZero_def (t : ℝ) (x : Fin 2 → ℝ) : sausageTDualMetricBZero t x =
    Matrix.diagonal ![(kappaRG 1 1 t : ℂ) /
        (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2),
      (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) /
        ((kappaRG 1 1 t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2)] := by rfl
@[simp] theorem sausageTDualMetricBZero_apply (t : ℝ) (x : Fin 2 → ℝ) (mu nu : Fin 2) :
    sausageTDualMetricBZero t x mu nu = Matrix.diagonal ![(kappaRG 1 1 t : ℂ) /
        (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2),
      (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) /
        ((kappaRG 1 1 t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2)] mu nu := by rfl

/-- Dilaton 1-form for the $B = 0$ Buscher T-dual sausage metric. -/
def sausageTDualVBZero (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ![(1 - (kappaRG 1 1 t : ℂ) ^ 2) * (Real.tan (x 0) : ℂ) /
      (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2), 0]
theorem sausageTDualVBZero_def (t : ℝ) (x : Fin 2 → ℝ) : sausageTDualVBZero t x =
    ![(1 - (kappaRG 1 1 t : ℂ) ^ 2) * (Real.tan (x 0) : ℂ) /
        (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2), 0] := by rfl
@[simp] theorem sausageTDualVBZero_apply (t : ℝ) (x : Fin 2 → ℝ) (mu : Fin 2) :
    sausageTDualVBZero t x mu = (![(1 - (kappaRG 1 1 t : ℂ) ^ 2) * (Real.tan (x 0) : ℂ) /
      (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2), 0] : Fin 2 → ℂ) mu := by rfl

/-- Buscher T-duality of `(sausageMetric 1 t x, 0)` yields `(sausageTDualMetricBZero, 0)`. -/
@[simp] theorem buscherTDuality_sausage_BZero (t : ℝ) (x : Fin 2 → ℝ) :
    buscherTDuality 1 (sausageMetric 1 t x) 0 = (sausageTDualMetricBZero t x, 0) := by
  refine Prod.ext ?_ ?_ <;> (ext mu nu; fin_cases mu <;> fin_cases nu <;>
    simp [buscherMetric_apply, buscherBField_apply, sausageMetric_apply,
      sausageTDualMetricBZero_apply])

/-- `(sausageTDualMetricBZero, 0, sausageTDualVBZero, 0)` solves the 1-loop Ricci flow. -/
theorem sausageTDualBZero_solves_ricciFlow :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t ≠ 0} {x : Fin 2 → ℝ | Real.cos (x 0) ≠ 0}
      sausageTDualMetricBZero 0 sausageTDualVBZero 0 := by
  rw [solvesGeneralizedRicciFlowOn_iff]; intro t ht x hcos; rw [solvesGeneralizedRicciFlowAt_iff]
  refine ⟨fun mu nu ↦ ?_, fun mu nu ↦ by simp⟩; simp only [hSquared_zero, mul_zero, sub_zero]
  let g₀ : ℝ → ℝ → ℂ := fun s θ ↦ (kappaRG 1 1 s : ℂ) /
    (1 - (kappaRG 1 1 s : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2)
  let g₁ : ℝ → ℝ → ℂ := fun s θ ↦ (1 - (kappaRG 1 1 s : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) /
    ((kappaRG 1 1 s : ℂ) * (Real.cos θ : ℂ) ^ 2)
  let v₀ : ℝ → ℝ → ℂ := fun s θ ↦ (1 - (kappaRG 1 1 s : ℂ) ^ 2) * (Real.tan θ : ℂ) /
    (1 - (kappaRG 1 1 s : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2)
  set κ : ℂ := (kappaRG 1 1 t : ℂ) with hκ_def
  have hkap_ne : κ ≠ 0 := kappaRG_ne_zero one_ne_zero one_ne_zero ht
  have hcos_c : (Real.cos (x 0) : ℂ) ≠ 0 := by exact_mod_cast hcos
  have h1s_x : 1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2 ≠ 0 :=
    one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 1 t (x 0)
  have hopen : IsOpen {θ : ℝ | Real.cos θ ≠ 0} := isOpen_ne.preimage Real.continuous_cos
  have hne : ∀ᶠ θ in 𝓝 (x 0), g₀ t θ ≠ 0 ∧ g₁ t θ ≠ 0 :=
    Filter.eventually_of_mem (hopen.mem_nhds hcos) fun θ hθ ↦
      let h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 1 t θ
      ⟨div_ne_zero hkap_ne h1s,
        div_ne_zero h1s (mul_ne_zero hkap_ne (pow_ne_zero 2 (by exact_mod_cast hθ)))⟩
  have hdg₀ : ∀ θ : ℝ, deriv (g₀ t) θ = 2 * κ ^ 3 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) /
      (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ 2 := fun θ ↦ by
    simpa only [g₀, ← hκ_def, one_mul] using
      deriv_sausage_g0 κ θ one_ne_zero (one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 1 t θ)
  have hdg₁ : ∀ᶠ θ in 𝓝 (x 0), deriv (g₁ t) θ =
      2 * (1 - κ ^ 2) * (Real.sin θ : ℂ) / (κ * (Real.cos θ : ℂ) ^ 3) :=
    Filter.eventually_of_mem (hopen.mem_nhds hcos) fun θ hθ ↦ deriv_tdual_g11 κ hkap_ne hθ
  have hq1 : ∀ᶠ θ in 𝓝 (x 0), deriv (g₁ t) θ / (2 * g₁ t θ) = (1 - κ ^ 2) * (Real.sin θ : ℂ) /
      ((Real.cos θ : ℂ) * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2)) := by
    filter_upwards [hopen.mem_nhds hcos, hdg₁] with θ hθ hdg₁_θ
    have hθc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hθ
    have h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 1 t θ
    rw [hdg₁_θ]; simp only [g₁, ← hκ_def]; field_simp [hkap_ne, hθc, h1s]
  have hq2 : ∀ᶠ θ in 𝓝 (x 0), -deriv (g₁ t) θ / (2 * g₀ t θ) = -(1 - κ ^ 2) *
      (Real.sin θ : ℂ) * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2) / (κ ^ 2 * (Real.cos θ : ℂ) ^ 3) := by
    filter_upwards [hopen.mem_nhds hcos, hdg₁] with θ hθ hdg₁_θ
    have hθc : (Real.cos θ : ℂ) ≠ 0 := by exact_mod_cast hθ
    have h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 1 t θ
    rw [hdg₁_θ]; simp only [g₀, ← hκ_def]; field_simp [hkap_ne, hθc, h1s]
  have hq0 : deriv (g₀ t) (x 0) / (2 * g₀ t (x 0)) = κ ^ 2 * (Real.sin (x 0) : ℂ) *
      (Real.cos (x 0) : ℂ) / (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) := by
    rw [hdg₀ (x 0)]; simp only [g₀, ← hκ_def]; field_simp [hkap_ne, h1s_x]
  have hv0_eq : v₀ t = fun θ ↦ (1 - κ ^ 2) * (Real.sin θ : ℂ) /
      ((Real.cos θ : ℂ) * (1 - κ ^ 2 * (Real.sin θ : ℂ) ^ 2)) := funext fun θ ↦ by
    simp only [v₀, ofReal_tan_eq, ← hκ_def]; rw [← mul_div_assoc, div_div]
  have hd_v0 : deriv (v₀ t) (x 0) = (1 - κ ^ 2) * (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2 +
        2 * κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2 * (Real.cos (x 0) : ℂ) ^ 2) /
      ((Real.cos (x 0) : ℂ) ^ 2 * (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) ^ 2) := by
    rw [hv0_eq]; exact deriv_sausage_v0 (1 - κ ^ 2) κ hcos h1s_x
  have hd_g0_t : -deriv (fun s ↦ g₀ s (x 0)) t = (1 - κ ^ 2) *
      (1 + κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) / (1 - κ ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) ^ 2 := by
    simpa only [g₀, ← hκ_def, Complex.ofReal_one, one_mul] using
      deriv_sausage_g0_t (hbar := 1) (t := t) (θ := x 0) one_ne_zero
  rw [show sausageTDualMetricBZero = fun s y ↦ Matrix.diagonal ![g₀ s (y 0), g₁ s (y 0)] from
      funext fun s ↦ funext fun y ↦ sausageTDualMetricBZero_def s y,
    show sausageTDualVBZero = fun s y ↦ ![v₀ s (y 0), 0] from
      funext fun s ↦ funext fun y ↦ sausageTDualVBZero_def s y]
  exact ricciFlow_two_diag_indep g₀ g₁ v₀ hne
    (by rw [hd_g0_t, (Filter.EventuallyEq.deriv_eq hq1).trans (deriv_sausage_v0 (1 - κ ^ 2) κ hcos
          h1s_x), hd_v0, hq1.self_of_nhds, hq0, hv0_eq]
        field_simp [hcos_c, h1s_x]; ring_nf; simp only [ofReal_cos_sq (x 0)]; ring)
    (by rw [deriv_tdual_g11_t ht hcos, (Filter.EventuallyEq.deriv_eq hq2).trans
          (deriv_tdual_Γ011 κ hkap_ne hcos), hq2.self_of_nhds, hq1.self_of_nhds, hq0, hv0_eq,
          show deriv (g₁ t) (x 0) / (2 * g₀ t (x 0)) = -(-deriv (g₁ t) (x 0) / (2 * g₀ t (x 0)))
            by ring, hq2.self_of_nhds]
        simp only [← hκ_def]; field_simp [hkap_ne, hcos_c, h1s_x]
        ring_nf; simp only [ofReal_cos_sq (x 0)]; ring)
    mu nu

/-- Full Buscher T-dual sausage metric at $\hbar = 1$ (including the closed $B$-field). -/
def sausageTDualMetric (t : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(kappaRG 1 1 t : ℂ), Complex.I * (kappaRG 1 1 t : ℂ) * (Real.tan (x 0) : ℂ);
    Complex.I * (kappaRG 1 1 t : ℂ) * (Real.tan (x 0) : ℂ),
    (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) /
      ((kappaRG 1 1 t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2)]
theorem sausageTDualMetric_def (t : ℝ) (x : Fin 2 → ℝ) : sausageTDualMetric t x =
    !![(kappaRG 1 1 t : ℂ), Complex.I * (kappaRG 1 1 t : ℂ) * (Real.tan (x 0) : ℂ);
      Complex.I * (kappaRG 1 1 t : ℂ) * (Real.tan (x 0) : ℂ),
      (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) /
        ((kappaRG 1 1 t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2)] := by rfl
@[simp] theorem sausageTDualMetric_apply (t : ℝ) (x : Fin 2 → ℝ) (mu nu : Fin 2) :
    sausageTDualMetric t x mu nu =
      (!![(kappaRG 1 1 t : ℂ), Complex.I * (kappaRG 1 1 t : ℂ) * (Real.tan (x 0) : ℂ);
        Complex.I * (kappaRG 1 1 t : ℂ) * (Real.tan (x 0) : ℂ),
        (1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (x 0) : ℂ) ^ 2) /
          ((kappaRG 1 1 t : ℂ) * (Real.cos (x 0) : ℂ) ^ 2)] :
        Matrix (Fin 2) (Fin 2) ℂ) mu nu := by rfl

/-- Dilaton 1-form $V_{\text{T-dual}} = \frac{i(1-\kappa^2)}{\kappa^2\cos^2\theta}\,d\phi$. -/
def sausageTDualV (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℂ :=
  ![0, Complex.I * (1 - (kappaRG 1 1 t : ℂ) ^ 2) /
    ((kappaRG 1 1 t : ℂ) ^ 2 * (Real.cos (x 0) : ℂ) ^ 2)]
theorem sausageTDualV_def (t : ℝ) (x : Fin 2 → ℝ) : sausageTDualV t x =
    ![0, Complex.I * (1 - (kappaRG 1 1 t : ℂ) ^ 2) /
      ((kappaRG 1 1 t : ℂ) ^ 2 * (Real.cos (x 0) : ℂ) ^ 2)] := by rfl
@[simp] theorem sausageTDualV_apply (t : ℝ) (x : Fin 2 → ℝ) (mu : Fin 2) :
    sausageTDualV t x mu = (![0, Complex.I * (1 - (kappaRG 1 1 t : ℂ) ^ 2) /
      ((kappaRG 1 1 t : ℂ) ^ 2 * (Real.cos (x 0) : ℂ) ^ 2)] : Fin 2 → ℂ) mu := by rfl

/-- Buscher T-duality of `(sausageMetric 1 t x, sausageBField 1 t x)`. -/
theorem buscherTDuality_sausage {t : ℝ} (ht : t ≠ 0) {x : Fin 2 → ℝ}
    (hcos : Real.cos (x 0) ≠ 0) :
    buscherTDuality 1 (sausageMetric 1 t x) (sausageBField 1 t x) =
      (sausageTDualMetric t x, 0) := by
  have hkap : (kappaRG 1 1 t : ℂ) ≠ 0 := kappaRG_ne_zero one_ne_zero one_ne_zero ht
  have hcos_c : (Real.cos (x 0) : ℂ) ≠ 0 := by exact_mod_cast hcos
  have h1s := one_sub_kappaRG_sq_mul_sin_sq_ne_zero 1 1 t (x 0)
  have hsin2 : (Real.sin (2 * x 0) : ℂ) = 2 * (Real.sin (x 0) : ℂ) * (Real.cos (x 0) : ℂ) := by
    exact_mod_cast Real.sin_two_mul (x 0)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine Prod.ext ?_ (by ext mu nu; fin_cases mu <;> fin_cases nu <;>
    simp [buscherTDuality_snd, buscherBField_apply, sausageMetric_apply, sausageBField_apply])
  ext mu nu; fin_cases mu <;> fin_cases nu <;>
    simp only [Fin.zero_eta, Fin.mk_one, buscherTDuality_fst, buscherMetric_apply,
      sausageMetric_apply, sausageBField_apply, sausageTDualMetric_apply, ofReal_tan_eq, hsin2,
      h01, false_and, and_false, ↓reduceIte, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ h01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      Complex.ofReal_one, one_mul]
  · field_simp [hkap, hcos_c, h1s]; ring_nf; simp only [Complex.I_sq]; ring
  · field_simp [hkap, hcos_c, h1s]
  · field_simp [hkap, hcos_c, h1s]
  · simp

private theorem inv_sausageTDualMetric {t : ℝ} (ht : t ≠ 0) {y : Fin 2 → ℝ}
    (hcos : Real.cos (y 0) ≠ 0) : (sausageTDualMetric t y)⁻¹ =
      !![(1 - (kappaRG 1 1 t : ℂ) ^ 2 * (Real.sin (y 0) : ℂ) ^ 2) / (kappaRG 1 1 t : ℂ),
          -Complex.I * (kappaRG 1 1 t : ℂ) * (Real.sin (y 0) : ℂ) * (Real.cos (y 0) : ℂ);
        -Complex.I * (kappaRG 1 1 t : ℂ) * (Real.sin (y 0) : ℂ) * (Real.cos (y 0) : ℂ),
          (kappaRG 1 1 t : ℂ) * (Real.cos (y 0) : ℂ) ^ 2] := by
  have hkap : (kappaRG 1 1 t : ℂ) ≠ 0 := kappaRG_ne_zero one_ne_zero one_ne_zero ht
  have hcos_c : (Real.cos (y 0) : ℂ) ≠ 0 := by exact_mod_cast hcos
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sausageTDualMetric_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, h01, h10, ↓reduceIte, ofReal_tan_eq] <;>
    field_simp [hkap, hcos_c] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem christoffel_sausageTDualMetric {t : ℝ} (ht : t ≠ 0) {y : Fin 2 → ℝ}
    (hcos : Real.cos (y 0) ≠ 0) :
    let κ : ℂ := (kappaRG 1 1 t : ℂ)
    christoffel sausageTDualMetric t y 0 0 0 = κ ^ 2 * (Real.tan (y 0) : ℂ) ∧
      christoffel sausageTDualMetric t y 1 0 0 = Complex.I * κ ^ 2 ∧
      christoffel sausageTDualMetric t y 0 0 1 =
        -Complex.I * (1 - κ ^ 2) * (Real.tan (y 0) : ℂ) ^ 2 ∧
      christoffel sausageTDualMetric t y 0 1 0 =
        -Complex.I * (1 - κ ^ 2) * (Real.tan (y 0) : ℂ) ^ 2 ∧
      christoffel sausageTDualMetric t y 1 0 1 = (1 - κ ^ 2) * (Real.tan (y 0) : ℂ) ∧
      christoffel sausageTDualMetric t y 1 1 0 = (1 - κ ^ 2) * (Real.tan (y 0) : ℂ) ∧
      christoffel sausageTDualMetric t y 0 1 1 = -(1 - κ ^ 2) * (Real.sin (y 0) : ℂ) *
        (1 - κ ^ 2 * (Real.sin (y 0) : ℂ) ^ 2) / (κ ^ 2 * (Real.cos (y 0) : ℂ) ^ 3) ∧
      christoffel sausageTDualMetric t y 1 1 1 =
        Complex.I * (1 - κ ^ 2) * (Real.tan (y 0) : ℂ) ^ 2 := by
  intro κ; have hκ_eq : (kappaRG 1 1 t : ℂ) = κ := rfl
  have hkap : κ ≠ 0 := kappaRG_ne_zero one_ne_zero one_ne_zero ht
  have hcos_c : (Real.cos (y 0) : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hd00_0 : coordDeriv 0 (fun z ↦ sausageTDualMetric t z 0 0) y = 0 := by
    simp [sausageTDualMetric_apply]
  have hd01_0 : coordDeriv 0 (fun z ↦ sausageTDualMetric t z 0 1) y =
      Complex.I * κ / (Real.cos (y 0) : ℂ) ^ 2 := by
    simp only [sausageTDualMetric_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hκ_eq]
    rw [coordDeriv_eval_same 0 (fun r ↦ Complex.I * κ * (Real.tan r : ℂ)) y,
      ((hd_tan hcos).const_mul (Complex.I * κ)).deriv]; ring
  have hd10_0 : coordDeriv 0 (fun z ↦ sausageTDualMetric t z 1 0) y =
      Complex.I * κ / (Real.cos (y 0) : ℂ) ^ 2 := by
    simp only [sausageTDualMetric_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, hκ_eq]
    rw [coordDeriv_eval_same 0 (fun r ↦ Complex.I * κ * (Real.tan r : ℂ)) y,
      ((hd_tan hcos).const_mul (Complex.I * κ)).deriv]; ring
  have hd11_0 : coordDeriv 0 (fun z ↦ sausageTDualMetric t z 1 1) y =
      2 * (1 - κ ^ 2) * (Real.sin (y 0) : ℂ) / (κ * (Real.cos (y 0) : ℂ) ^ 3) := by
    simp only [sausageTDualMetric_apply, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, hκ_eq]
    rw [coordDeriv_eval_same 0
      (fun r ↦ (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2) / (κ * (Real.cos r : ℂ) ^ 2)) y]
    exact deriv_tdual_g11 κ hkap hcos
  have hd_indep : ∀ a b : Fin 2, coordDeriv 1 (fun z ↦ sausageTDualMetric t z a b) y = 0 :=
    fun a b ↦ coordDeriv_of_indep 1 _ y fun s ↦ by simp [sausageTDualMetric_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [christoffel_apply, inv_sausageTDualMetric ht hcos, Fin.sum_univ_two];
     simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       hd00_0, hd01_0, hd10_0, hd11_0, hd_indep, ofReal_tan_eq, hκ_eq]; field_simp [hkap, hcos_c])
  · ring_nf; simp only [Complex.I_sq]; ring
  all_goals ring

/-- 1-loop generalized Ricci flow for the full Buscher T-dual sausage metric. -/
theorem sausageTDual_solves_ricciFlow :
    SolvesGeneralizedRicciFlowOn {t : ℝ | t ≠ 0} {x : Fin 2 → ℝ | Real.cos (x 0) ≠ 0}
      sausageTDualMetric 0 sausageTDualV 0 := by
  rw [solvesGeneralizedRicciFlowOn_iff]; intro t ht x hcos; rw [solvesGeneralizedRicciFlowAt_iff]
  refine ⟨fun mu nu ↦ ?_, fun mu nu ↦ by simp⟩; simp only [hSquared_zero, mul_zero, sub_zero]
  set κ : ℂ := (kappaRG 1 1 t : ℂ) with hκ_def
  have hkap : κ ≠ 0 := kappaRG_ne_zero one_ne_zero one_ne_zero ht
  have hcos_c : (Real.cos (x 0) : ℂ) ≠ 0 := by exact_mod_cast hcos
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hev : ∀ᶠ y in 𝓝 x, Real.cos (y 0) ≠ 0 :=
    (isOpen_ne.preimage (Real.continuous_cos.comp (continuous_apply 0))).mem_nhds hcos
  have hΓx := christoffel_sausageTDualMetric ht hcos
  have hd_tan_x : deriv (fun r : ℝ ↦ (Real.tan r : ℂ)) (x 0) = 1 / (Real.cos (x 0) : ℂ) ^ 2 :=
    (hd_tan hcos).deriv
  have hd_tan2 : deriv (fun r : ℝ ↦ (Real.tan r : ℂ) ^ 2) (x 0) =
      2 * (Real.sin (x 0) : ℂ) / (Real.cos (x 0) : ℂ) ^ 3 := by
    rw [(hd_cSq (hd_tan hcos)).deriv, ofReal_tan_eq]; field_simp [hcos_c]
  have hd_kap : HasDerivAt (fun s : ℝ ↦ (kappaRG 1 1 s : ℂ)) (κ ^ 2 - 1) t :=
    (hd_kappaRG_c 1 t).congr_deriv (by rw [← hκ_def, Complex.ofReal_one, one_mul])
  have hd_V1 : coordDeriv 0 (fun y ↦ sausageTDualV t y 1) x =
      2 * Complex.I * (1 - κ ^ 2) * (Real.sin (x 0) : ℂ) / (κ ^ 2 * (Real.cos (x 0) : ℂ) ^ 3) := by
    simp only [sausageTDualV_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ← hκ_def]
    rw [coordDeriv_eval_same 0 (fun r ↦ Complex.I * (1 - κ ^ 2) / (κ ^ 2 * (Real.cos r : ℂ) ^ 2))
        x, ((hasDerivAt_const (x 0) (Complex.I * (1 - κ ^ 2))).fun_div
        ((hd_cSq (hd_cos (x 0))).const_mul (κ ^ 2))
        (mul_ne_zero (pow_ne_zero 2 hkap) (pow_ne_zero 2 hcos_c))).deriv]
    field_simp [hkap, hcos_c]; ring
  have hd_V1_1 : coordDeriv 1 (fun y ↦ sausageTDualV t y 1) x = 0 :=
    coordDeriv_of_indep 1 _ x fun s ↦ by simp [sausageTDualV_apply]
  fin_cases mu <;> fin_cases nu <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [sausageTDualMetric_apply, Matrix.of_apply, Matrix.cons_val_zero]
    rw [hd_kap.deriv, ricciTensorCoord_apply, Fin.sum_univ_two, riemannTensor_self, zero_add,
      riemannTensor_apply, Fin.sum_univ_two, covDerivCovector_apply, Fin.sum_univ_two,
      coordDeriv_congr_nhds 1 (hev.mono fun y hy ↦ (christoffel_sausageTDualMetric ht hy).2.1),
      coordDeriv_const, coordDeriv_congr_nhds 0 (hev.mono fun y hy ↦
        (christoffel_sausageTDualMetric ht hy).2.2.2.2.2.1),
      coordDeriv_eval_same 0 (fun r ↦ (1 - κ ^ 2) * (Real.tan r : ℂ)) x, deriv_const_mul_field,
      hd_tan_x, hΓx.1, hΓx.2.1, hΓx.2.2.2.1, hΓx.2.2.2.2.1, hΓx.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.2]
    simp only [sausageTDualV_apply, Matrix.cons_val_zero, Matrix.cons_val_one, coordDeriv_const,
      ofReal_tan_eq, ← hκ_def]
    field_simp [hkap, hcos_c]; ring_nf; simp only [ofReal_cos_sq (x 0), Complex.I_sq]; ring
  · rw [show (fun s ↦ sausageTDualMetric s x 0 1) =
        fun s ↦ Complex.I * (kappaRG 1 1 s : ℂ) * (Real.tan (x 0) : ℂ) from rfl,
      ((hd_kap.const_mul Complex.I).mul_const (Real.tan (x 0) : ℂ)).deriv,
      ricciTensorCoord_apply, Fin.sum_univ_two, riemannTensor_self, add_zero, riemannTensor_apply,
      Fin.sum_univ_two, covDerivCovector_apply, covDerivCovector_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, coordDeriv_congr_nhds 0 (hev.mono fun y hy ↦
        (christoffel_sausageTDualMetric ht hy).2.2.2.1),
      coordDeriv_eval_same 0 (fun r ↦ -Complex.I * (1 - κ ^ 2) * (Real.tan r : ℂ) ^ 2) x,
      deriv_const_mul_field, hd_tan2, coordDeriv_congr_nhds 1 (hev.mono fun y hy ↦
        (christoffel_sausageTDualMetric ht hy).1),
      coordDeriv_eval_ne h01 (fun r ↦ κ ^ 2 * (Real.tan r : ℂ)) x, hd_V1,
      hΓx.1, hΓx.2.1, hΓx.2.2.1, hΓx.2.2.2.1, hΓx.2.2.2.2.1, hΓx.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.1]
    simp only [sausageTDualV_apply, Matrix.cons_val_zero, Matrix.cons_val_one, coordDeriv_const,
      ofReal_tan_eq, ← hκ_def]
    field_simp [hkap, hcos_c]; ring_nf; simp only [ofReal_cos_sq (x 0)]; ring
  · rw [show (fun s ↦ sausageTDualMetric s x 1 0) =
        fun s ↦ Complex.I * (kappaRG 1 1 s : ℂ) * (Real.tan (x 0) : ℂ) from rfl,
      ((hd_kap.const_mul Complex.I).mul_const (Real.tan (x 0) : ℂ)).deriv,
      ricciTensorCoord_apply, Fin.sum_univ_two, riemannTensor_self, zero_add, riemannTensor_apply,
      Fin.sum_univ_two, covDerivCovector_apply, covDerivCovector_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, coordDeriv_congr_nhds 1 (hev.mono fun y hy ↦
        (christoffel_sausageTDualMetric ht hy).2.2.2.2.1),
      coordDeriv_eval_ne h01 (fun r ↦ (1 - κ ^ 2) * (Real.tan r : ℂ)) x,
      coordDeriv_congr_nhds 0 (hev.mono fun y hy ↦
        (christoffel_sausageTDualMetric ht hy).2.2.2.2.2.2.2),
      coordDeriv_eval_same 0 (fun r ↦ Complex.I * (1 - κ ^ 2) * (Real.tan r : ℂ) ^ 2) x,
      deriv_const_mul_field, hd_tan2, hd_V1,
      hΓx.2.1, hΓx.2.2.1, hΓx.2.2.2.2.1, hΓx.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.1, hΓx.2.2.2.2.2.2.2]
    simp only [sausageTDualV_apply, Matrix.cons_val_zero, Matrix.cons_val_one, coordDeriv_const,
      ofReal_tan_eq, ← hκ_def]
    field_simp [hkap, hcos_c]; ring_nf; simp only [ofReal_cos_sq (x 0)]; ring
  · rw [show (fun s ↦ sausageTDualMetric s x 1 1) = fun s ↦ (1 - (kappaRG 1 1 s : ℂ) ^ 2 *
          (Real.sin (x 0) : ℂ) ^ 2) / ((kappaRG 1 1 s : ℂ) * (Real.cos (x 0) : ℂ) ^ 2) from rfl,
      deriv_tdual_g11_t ht hcos, ricciTensorCoord_apply, Fin.sum_univ_two, riemannTensor_self,
      add_zero, riemannTensor_apply, Fin.sum_univ_two, covDerivCovector_apply, Fin.sum_univ_two,
      coordDeriv_congr_nhds 0 (hev.mono fun y hy ↦
        (christoffel_sausageTDualMetric ht hy).2.2.2.2.2.2.1),
      coordDeriv_eval_same 0 (fun r ↦ -(1 - κ ^ 2) * (Real.sin r : ℂ) *
        (1 - κ ^ 2 * (Real.sin r : ℂ) ^ 2) / (κ ^ 2 * (Real.cos r : ℂ) ^ 3)) x,
      deriv_tdual_Γ011 κ hkap hcos, coordDeriv_congr_nhds 1 (hev.mono fun y hy ↦
        (christoffel_sausageTDualMetric ht hy).2.2.1),
      coordDeriv_eval_ne h01 (fun r ↦ -Complex.I * (1 - κ ^ 2) * (Real.tan r : ℂ) ^ 2) x,
      hd_V1_1, hΓx.1, hΓx.2.2.1, hΓx.2.2.2.1, hΓx.2.2.2.2.1, hΓx.2.2.2.2.2.2.1,
      hΓx.2.2.2.2.2.2.2]
    simp only [sausageTDualV_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_tan_eq,
      ← hκ_def]
    field_simp [hkap, hcos_c]; ring_nf; simp only [ofReal_cos_sq (x 0), Complex.I_sq]; ring

/-! ### 4. Toda Coordinates, UV Expansion, and Light-Like Graviton Operators -/

/-- First light-like Toda graviton polarization matrix $A^{(1)} = (1, i)^{\otimes 2}$. -/
def sausagePerturbMatrix1 : Matrix (Fin 2) (Fin 2) ℂ := vecOuter ![1, Complex.I]
theorem sausagePerturbMatrix1_def : sausagePerturbMatrix1 = vecOuter ![1, Complex.I] := by rfl
@[simp] theorem sausagePerturbMatrix1_apply (mu nu : Fin 2) :
    sausagePerturbMatrix1 mu nu = vecOuter (![1, Complex.I] : Fin 2 → ℂ) mu nu := by rfl
/-- Second light-like Toda graviton polarization matrix $A^{(2)} = (1, -i)^{\otimes 2}$. -/
def sausagePerturbMatrix2 : Matrix (Fin 2) (Fin 2) ℂ := vecOuter ![1, -Complex.I]
theorem sausagePerturbMatrix2_def : sausagePerturbMatrix2 = vecOuter ![1, -Complex.I] := by rfl
@[simp] theorem sausagePerturbMatrix2_apply (mu nu : Fin 2) :
    sausagePerturbMatrix2 mu nu = vecOuter (![1, -Complex.I] : Fin 2 → ℂ) mu nu := by rfl

/-- Symmetry, light-like polarization, and rank-one properties of $A^{(1)}$ and $A^{(2)}$. -/
theorem sausagePerturbMatrix_properties :
    sausagePerturbMatrix1 = !![1, Complex.I; Complex.I, -1] ∧
      sausagePerturbMatrix2 = !![1, -Complex.I; -Complex.I, -1] ∧
      sausagePerturbMatrix1.IsSymm ∧ sausagePerturbMatrix2.IsSymm ∧
      (∑ i : Fin 2, (![1, Complex.I] i : ℂ) ^ 2) = 0 ∧
      (∑ i : Fin 2, (![1, -Complex.I] i : ℂ) ^ 2) = 0 ∧
      sausagePerturbMatrix1.rank = 1 ∧ sausagePerturbMatrix2.rank = 1 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [sausagePerturbMatrix1_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sausagePerturbMatrix2_apply],
    sausagePerturbMatrix1_def ▸ vecOuter_isSymm _, sausagePerturbMatrix2_def ▸ vecOuter_isSymm _,
    by simp [Fin.sum_univ_two], by simp [Fin.sum_univ_two],
    sausagePerturbMatrix1_def ▸ rank_vecOuter_eq_one fun h ↦ by simpa using congr_fun h 0,
    sausagePerturbMatrix2_def ▸ rank_vecOuter_eq_one fun h ↦ by simpa using congr_fun h 0⟩

/-- T-dual sausage metric written in Toda coordinates $X = (y, \phi)$. -/
def sausageTodaMetric (κ : ℂ) (X : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 + κ ^ 2) / (2 * κ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 - κ ^ 2) / (4 * κ)) •
    ((Real.exp (2 * X 0) : ℂ) • sausagePerturbMatrix1 +
      (Real.exp (-2 * X 0) : ℂ) • sausagePerturbMatrix2)
theorem sausageTodaMetric_def (κ : ℂ) (X : Fin 2 → ℝ) : sausageTodaMetric κ X =
    ((1 + κ ^ 2) / (2 * κ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 - κ ^ 2) / (4 * κ)) •
      ((Real.exp (2 * X 0) : ℂ) • sausagePerturbMatrix1 +
        (Real.exp (-2 * X 0) : ℂ) • sausagePerturbMatrix2) := by rfl
@[simp] theorem sausageTodaMetric_apply (κ : ℂ) (X : Fin 2 → ℝ) (mu nu : Fin 2) :
    sausageTodaMetric κ X mu nu = (((1 + κ ^ 2) / (2 * κ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((1 - κ ^ 2) / (4 * κ)) • ((Real.exp (2 * X 0) : ℂ) • sausagePerturbMatrix1 +
        (Real.exp (-2 * X 0) : ℂ) • sausagePerturbMatrix2)) mu nu := by rfl

/-- Coordinate derivatives of the Toda shift $\phi \mapsto \phi - \frac{i}{2}\log\sinh^2 y$. -/
theorem coordDeriv_sausageTodaPhiShift {X : Fin 2 → ℝ} (hy : X 0 ≠ 0) :
    coordDeriv 0 (fun Y : Fin 2 → ℝ ↦
        (Y 1 : ℂ) - (Complex.I / 2) * (Real.log (Real.sinh (Y 0) ^ 2) : ℂ)) X =
      -Complex.I * ((Real.cosh (X 0) : ℂ) / (Real.sinh (X 0) : ℂ)) ∧
    coordDeriv 1 (fun Y : Fin 2 → ℝ ↦
        (Y 1 : ℂ) - (Complex.I / 2) * (Real.log (Real.sinh (Y 0) ^ 2) : ℂ)) X = 1 := by
  have hsh : Real.sinh (X 0) ≠ 0 := Real.sinh_eq_zero.not.mpr hy
  constructor
  · have hd_real := ((Real.hasDerivAt_log (pow_ne_zero 2 hsh)).comp (X 0)
      ((hasDerivAt_pow 2 (Real.sinh (X 0))).comp (X 0) (Real.hasDerivAt_sinh (X 0)))).congr_deriv
      (show (Real.sinh (X 0) ^ 2)⁻¹ * (↑(2 : ℕ) * Real.sinh (X 0) ^ (2 - 1) * Real.cosh (X 0)) =
        2 * Real.cosh (X 0) / Real.sinh (X 0) by norm_num; field_simp [hsh])
    rw [coordDeriv_apply, show (fun s : ℝ ↦ (Function.update X 0 s 1 : ℂ) -
        (Complex.I / 2) * (Real.log (Real.sinh (Function.update X 0 s 0) ^ 2) : ℂ)) =
      fun s : ℝ ↦ (X 1 : ℂ) - (Complex.I / 2) *
        ((Real.log ∘ (fun x ↦ x ^ 2) ∘ Real.sinh) s : ℂ) from
      funext fun _ ↦ by simp [Function.comp_apply],
      ((hasDerivAt_const (X 0) (X 1 : ℂ)).fun_sub
        ((hasDerivAt_ofReal _ hd_real).const_mul (Complex.I / 2))).deriv]
    push_cast; ring
  · rw [coordDeriv_apply, show (fun s : ℝ ↦ (Function.update X 1 s 1 : ℂ) -
        (Complex.I / 2) * (Real.log (Real.sinh (Function.update X 1 s 0) ^ 2) : ℂ)) =
      fun s : ℝ ↦ (s : ℂ) - (Complex.I / 2) * (Real.log (Real.sinh (X 0) ^ 2) : ℂ) from
      funext fun _ ↦ by simp]
    exact (((hasDerivAt_ofReal id (hasDerivAt_id (X 1))).fun_sub
      (hasDerivAt_const (X 1) _)).congr_deriv (by simp)).deriv

/-- Toda coordinate pullback identity for the complexified T-dual sausage metric. -/
theorem sausageToda_pullback_eq {κ cθ : ℂ} (hκ : κ ≠ 0) {X : Fin 2 → ℝ} (hy : X 0 ≠ 0)
    (hcθ : cθ ^ 2 = -1 / (Real.sinh (X 0) : ℂ) ^ 2) :
    let sθ : ℂ := (Real.cosh (X 0) : ℂ) / (Real.sinh (X 0) : ℂ)
    let GT : Matrix (Fin 2) (Fin 2) ℂ := !![κ, Complex.I * κ * (sθ / cθ);
      Complex.I * κ * (sθ / cθ), (1 - κ ^ 2 * sθ ^ 2) / (κ * cθ ^ 2)]
    let Jminus : Matrix (Fin 2) (Fin 2) ℂ :=
      !![-1 / (cθ * (Real.sinh (X 0) : ℂ) ^ 2), 0; -Complex.I * sθ, 1]
    let Jplus : Matrix (Fin 2) (Fin 2) ℂ :=
      !![-1 / (cθ * (Real.sinh (X 0) : ℂ) ^ 2), 0; Complex.I * sθ, 1]
    sθ ^ 2 + cθ ^ 2 = 1 ∧ Jminusᵀ * GT * Jminus = sausageTodaMetric κ X ∧
      (κ = 1 → (Jplusᵀ * GT * Jplus) 0 1 ≠ sausageTodaMetric κ X 0 1) := by
  intro sθ GT Jminus Jplus
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsh : (Real.sinh (X 0) : ℂ) ≠ 0 := by exact_mod_cast Real.sinh_eq_zero.not.mpr hy
  have hcθ_ne : cθ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hcθ
    exact (div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 2 hsh)) hcθ.symm
  have hch_sh : (Real.cosh (X 0) : ℂ) ^ 2 - (Real.sinh (X 0) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq (X 0)
  have hch_sq : (Real.cosh (X 0) : ℂ) ^ 2 = 1 + (Real.sinh (X 0) : ℂ) ^ 2 := by
    linear_combination hch_sh
  have hch_p3 : (Real.cosh (X 0) : ℂ) ^ 3 = (Real.cosh (X 0) : ℂ) *
      (1 + (Real.sinh (X 0) : ℂ) ^ 2) := by linear_combination (Real.cosh (X 0) : ℂ) * hch_sq
  have hch_p4 : (Real.cosh (X 0) : ℂ) ^ 4 = (1 + (Real.sinh (X 0) : ℂ) ^ 2) ^ 2 := by
    linear_combination ((Real.cosh (X 0) : ℂ) ^ 2 + 1 + (Real.sinh (X 0) : ℂ) ^ 2) * hch_sq
  have hexp_pos : (Real.exp (2 * X 0) : ℂ) =
      ((Real.cosh (X 0) : ℂ) + (Real.sinh (X 0) : ℂ)) ^ 2 := by
    exact_mod_cast (by rw [Real.cosh_add_sinh (X 0), two_mul, Real.exp_add, sq] :
      Real.exp (2 * X 0) = (Real.cosh (X 0) + Real.sinh (X 0)) ^ 2)
  have hexp_neg : (Real.exp (-2 * X 0) : ℂ) =
      ((Real.cosh (X 0) : ℂ) - (Real.sinh (X 0) : ℂ)) ^ 2 := by
    have hsub : Real.cosh (X 0) - Real.sinh (X 0) = Real.exp (-X 0) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    exact_mod_cast (by rw [hsub, show -2 * X 0 = -X 0 + -X 0 by ring, Real.exp_add, sq] :
      Real.exp (-2 * X 0) = (Real.cosh (X 0) - Real.sinh (X 0)) ^ 2)
  refine ⟨by simp only [sθ]; rw [hcθ]; field_simp [hsh]; linear_combination hch_sh, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Jminus, GT, sθ, sausageTodaMetric_apply,
        sausagePerturbMatrix1_apply, sausagePerturbMatrix2_apply, vecOuter_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, h01, h10,
        ↓reduceIte, smul_eq_mul, hexp_pos, hexp_neg] <;>
      field_simp [hκ, hcθ_ne, hsh] <;> ring_nf <;>
      simp only [hcθ, hch_p4, hch_p3, hch_sq, Complex.I_sq] <;> field_simp [hsh] <;> ring
  · rintro rfl
    have hch_ne : (Real.cosh (X 0) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos (X 0)).ne'
    have hlhs : (Jplusᵀ * GT * Jplus) 0 1 =
        2 * Complex.I * (Real.cosh (X 0) : ℂ) / (Real.sinh (X 0) : ℂ) := by
      simp only [Jplus, GT, sθ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hcθ_ne, hsh]; ring_nf; simp only [hcθ, hch_p3]; field_simp [hsh]; ring
    rw [hlhs, show sausageTodaMetric 1 X 0 1 = 0 by simp [sausageTodaMetric_apply]]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hch_ne) hsh

/-- Ultraviolet expansion parameter $\epsilon(t) = 2 e^{2t}$ around $t \to -\infty$. -/
def sausageUVEpsilon (t : ℝ) : ℝ := 2 * Real.exp (2 * t)
theorem sausageUVEpsilon_def : sausageUVEpsilon = fun t : ℝ ↦ 2 * Real.exp (2 * t) := by rfl
@[simp] theorem sausageUVEpsilon_apply (t : ℝ) : sausageUVEpsilon t = 2 * Real.exp (2 * t) := by rfl

/-- Ultraviolet expansion of $\kappa(t) = -\tanh t$ and Toda metric coefficients at $-\infty$. -/
theorem sausageUV_kappa_expansion :
    (∀ t : ℝ, kappaRG 1 1 t = (1 - Real.exp (2 * t)) / (1 + Real.exp (2 * t)) ∧
      kappaRG 1 1 t = 1 - sausageUVEpsilon t / (1 + Real.exp (2 * t))) ∧
    (∀ t : ℝ, t ≠ 0 →
      (1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1 =
        sausageUVEpsilon t ^ 2 / (2 * (1 - Real.exp (4 * t))) ∧
      (1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) - sausageUVEpsilon t / 2 =
        sausageUVEpsilon t ^ 3 / (8 * (1 - Real.exp (4 * t)))) ∧
    ((fun t : ℝ ↦ kappaRG 1 1 t - (1 - sausageUVEpsilon t)) =O[atBot]
      fun t : ℝ ↦ sausageUVEpsilon t ^ 2) ∧
    ((fun t : ℝ ↦ (1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1) =O[atBot]
      fun t : ℝ ↦ sausageUVEpsilon t ^ 2) ∧
    ((fun t : ℝ ↦ (1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) - sausageUVEpsilon t / 2) =O[atBot]
      fun t : ℝ ↦ sausageUVEpsilon t ^ 2) := by
  have h1 : ∀ t : ℝ, kappaRG 1 1 t = (1 - Real.exp (2 * t)) / (1 + Real.exp (2 * t)) ∧
      kappaRG 1 1 t = 1 - sausageUVEpsilon t / (1 + Real.exp (2 * t)) := fun t ↦ by
    have hk := kappaRG_eq_one_sub_exp 1 1 t; simp only [mul_one] at hk
    have hpos : 1 + Real.exp (2 * t) ≠ 0 := by linarith [Real.exp_pos (2 * t)]
    exact ⟨by rw [hk]; field_simp [hpos]; ring, by rw [hk, sausageUVEpsilon_apply]⟩
  have h2 : ∀ t : ℝ, t ≠ 0 →
      (1 + kappaRG 1 1 t ^ 2) / (2 * kappaRG 1 1 t) - 1 =
        sausageUVEpsilon t ^ 2 / (2 * (1 - Real.exp (4 * t))) ∧
      (1 - kappaRG 1 1 t ^ 2) / (4 * kappaRG 1 1 t) - sausageUVEpsilon t / 2 =
        sausageUVEpsilon t ^ 3 / (8 * (1 - Real.exp (4 * t))) := fun t ht ↦ by
    have hpos : 1 + Real.exp (2 * t) ≠ 0 := by linarith [Real.exp_pos (2 * t)]
    have he2 : 1 - Real.exp (2 * t) ≠ 0 := fun h0 ↦ ht (by
      have h0' : Real.exp (2 * t) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      linarith [Real.exp_injective h0'])
    have he4 : Real.exp (4 * t) = Real.exp (2 * t) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have he4_ne : 1 - Real.exp (2 * t) ^ 2 ≠ 0 := by
      rw [show 1 - Real.exp (2 * t) ^ 2 = (1 - Real.exp (2 * t)) * (1 + Real.exp (2 * t)) by ring]
      exact mul_ne_zero he2 hpos
    rw [(h1 t).1, sausageUVEpsilon_apply, he4]
    exact ⟨by field_simp [hpos, he2, he4_ne]; ring, by field_simp [hpos, he2, he4_ne]; ring⟩
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := (Real.exp_neg 1).symm ▸
    (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  refine ⟨h1, h2,
    Asymptotics.IsBigOWith.isBigO (c := 1 / 2) <| Asymptotics.isBigOWith_iff.mpr <|
      Filter.Eventually.of_forall fun t ↦ by
        have hpos : 0 < 1 + Real.exp (2 * t) := by linarith [Real.exp_pos (2 * t)]
        rw [show kappaRG 1 1 t - (1 - sausageUVEpsilon t) =
            sausageUVEpsilon t ^ 2 / (2 * (1 + Real.exp (2 * t))) by
            rw [(h1 t).2, sausageUVEpsilon_apply]; field_simp [hpos.ne']; ring,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _),
          abs_of_pos (mul_pos two_pos hpos), div_le_iff₀ (mul_pos two_pos hpos)]
        nlinarith [sq_nonneg (sausageUVEpsilon t), Real.exp_pos (2 * t)],
    Asymptotics.IsBigOWith.isBigO (c := 1) <| Asymptotics.isBigOWith_iff.mpr ?_,
    Asymptotics.IsBigOWith.isBigO (c := 1) <| Asymptotics.isBigOWith_iff.mpr ?_⟩
  · filter_upwards [Filter.eventually_lt_atBot (-1 : ℝ)] with t ht
    have he4_lt : Real.exp (4 * t) ≤ 1 / 2 := le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_neg1
    rw [(h2 t (by linarith)).1, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (by linarith), one_mul]
    exact div_le_self (sq_nonneg _) (by linarith)
  · filter_upwards [Filter.eventually_lt_atBot (-1 : ℝ)] with t ht
    have he4_lt : Real.exp (4 * t) ≤ 1 / 2 := le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_neg1
    have heps_le : sausageUVEpsilon t ≤ 1 := by
      rw [sausageUVEpsilon_apply]
      linarith [le_trans (Real.exp_le_exp.mpr (by linarith : 2 * t ≤ -1)) hexp_neg1]
    rw [(h2 t (by linarith)).2, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos (by rw [sausageUVEpsilon_apply]; positivity) 3),
      abs_of_pos (by linarith), abs_of_nonneg (sq_nonneg _), one_mul, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (sausageUVEpsilon t)]


end Papers.arxiv_2505_22589
