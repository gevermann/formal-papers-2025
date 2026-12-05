module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.FaddeevInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Faddeev Modular Boltzmann Weights $V_\mu(x, y)$ and $\overline{V}_\mu(x, y)$ (Section 6.4)

Formalization of the second half of Section 6.4 of Sergey Sergeev, *On algebraic structures
underlying the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean
axioms:

- Scalar multiplier $\Phi(\mu)$ (`modPhi`, eq. 6.23) and regular vanishing of $\Phi(\mu)^{-1}$
  at $\mu \to 0$.
- Boltzmann weights $V_\mu(x, y)$ (`modV`, eq. 6.21) and $\overline{V}_\mu(x, y) =
  V_{\eta-\mu}(x, y)$ (`modVBar`, eq. 6.28), with off-diagonal vanishing as $\mu \to 0$
  (matching eq. 6.25).
- Full $(x, y)$ dihedral symmetry $V_\mu(x, y) = V_\mu(\pm x, \pm y) = V_\mu(\pm y, \pm x)$
  (eq. 6.26).
- Primary and dual difference recursions (`modV_shift_req1`, `modV_shift_req2`,
  `modV_shift_bar_req1`, `modV_shift_bar_req2`) realizing `SatisfiesVReq` and `VIntertwines`
  along the lattices `modLattice` and `modLatticeBar`.
- Non-vacuity witness `modV_modPhi_nonvacuous` at $b = 1 + i$, $\mu = \eta / 2$.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti Filter Topology

/-! ### Normalization $\Phi(\mu)$, Weights $V_\mu(x, y)$, and $i 0$ Regular Limit -/

section Weights

/-- Scalar constant $\gamma = \exp(i \pi / 4)$ in $\Phi(\mu)$ (Section 6.4, eq. 6.24). -/
noncomputable def modGamma : ℂ := exp (I * Real.pi / 4)

theorem modGamma_def : modGamma = exp (I * Real.pi / 4) := by rfl

theorem modGamma_ne_zero : modGamma ≠ 0 := exp_ne_zero _

/-- Scalar normalizing factor $\Phi(\mu) = 2 \gamma \phi_0^2 \exp(-2 i \pi \mu^2 - 2 \pi b \mu)
\varphi(\eta - 2\mu)$ (Section 6.4, eq. 6.23). -/
noncomputable def modPhi (b μ : ℂ) : ℂ :=
  2 * modGamma * modPhiZeroSq b * exp (-2 * I * Real.pi * μ ^ 2 - 2 * Real.pi * b * μ) *
    faddeevDilog b (modEta b - 2 * μ)

theorem modPhi_def (b μ : ℂ) :
    modPhi b μ =
      2 * modGamma * modPhiZeroSq b * exp (-2 * I * Real.pi * μ ^ 2 - 2 * Real.pi * b * μ) *
        faddeevDilog b (modEta b - 2 * μ) := by rfl

/-- Regularized inverse factor $\Phi(\mu)^{-1}$ written with the denominator/numerator of
$\varphi(\eta - 2\mu)$ swapped so it evaluates continuously to $0$ at $\mu = 0$. -/
noncomputable def modPhiInv (b μ : ℂ) : ℂ :=
  (2 * modGamma * modPhiZeroSq b)⁻¹ * exp (2 * I * Real.pi * μ ^ 2 + 2 * Real.pi * b * μ) *
    (faddeevDilogDen b (modEta b - 2 * μ) / faddeevDilogNum b (modEta b - 2 * μ))

theorem modPhiInv_def (b μ : ℂ) :
    modPhiInv b μ =
      (2 * modGamma * modPhiZeroSq b)⁻¹ * exp (2 * I * Real.pi * μ ^ 2 + 2 * Real.pi * b * μ) *
        (faddeevDilogDen b (modEta b - 2 * μ) / faddeevDilogNum b (modEta b - 2 * μ)) := by rfl

theorem modPhi_inv_eq_modPhiInv (b μ : ℂ) : (modPhi b μ)⁻¹ = modPhiInv b μ := by
  rw [modPhi_def, modPhiInv_def, faddeevDilog_def, mul_inv, mul_inv, inv_div, ← exp_neg,
    show -(-2 * I * Real.pi * μ ^ 2 - 2 * Real.pi * b * μ) =
      2 * I * Real.pi * μ ^ 2 + 2 * Real.pi * b * μ by ring]

private lemma faddeevDilogNum_eta_ne_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    faddeevDilogNum b (modEta b) ≠ 0 := by
  have hb0 := mod_b_ne_zero_of_pos hbre
  rw [faddeevDilogNum_def]
  have hexp : exp (2 * Real.pi * (modEta b + modEta b) * b) = modQ b ^ 2 := by
    rw [modQ_def, ← exp_nat_mul]
    rw [show 2 * Real.pi * (modEta b + modEta b) * b =
        ((2 : ℕ) : ℂ) * (I * Real.pi * b ^ 2) + 2 * Real.pi * I by
      rw [modEta_def]; push_cast; field_simp [hb0]; ring]
    rw [exp_add, exp_two_pi_mul_I, mul_one]
  rw [hexp]
  exact qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQ_sq_lt_one hbre hbim)
    (norm_modQ_sq_lt_one hbre hbim)

theorem modPhiInv_zero (b : ℂ) : modPhiInv b 0 = 0 := by
  simp [modPhiInv_def, faddeevDilogDen_eta_eq_zero]

/-- As $\mu \to 0$, $\Phi(\mu)^{-1} \to 0$ whenever $\mathrm{Re}(b) > 0, \mathrm{Im}(b) > 0$. -/
theorem modPhiInv_tendsto_zero {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) :
    Tendsto (fun μ => (modPhi b μ)⁻¹) (𝓝 0) (𝓝 0) := by
  simp only [modPhi_inv_eq_modPhiInv]
  have hnum0 := faddeevDilogNum_eta_ne_zero hbre hbim
  have hden_cont : Continuous fun μ : ℂ => faddeevDilogDen b (modEta b - 2 * μ) :=
    (faddeevDilogDen_differentiable hbre hbim).continuous.comp (by fun_prop)
  have hnum_cont : Continuous fun μ : ℂ => faddeevDilogNum b (modEta b - 2 * μ) :=
    (faddeevDilogNum_differentiable hbre hbim).continuous.comp (by fun_prop)
  have hexp_cont : Continuous fun μ : ℂ =>
      exp (2 * I * Real.pi * μ ^ 2 + 2 * Real.pi * b * μ) := by fun_prop
  have hcont : ContinuousAt (modPhiInv b) 0 := by
    refine ((continuousAt_const.mul hexp_cont.continuousAt).mul ?_)
    exact hden_cont.continuousAt.div hnum_cont.continuousAt (by simpa using hnum0)
  simpa [modPhiInv_zero] using hcont.tendsto

/-- Modular Boltzmann weight $V_\mu(x, y)$ (Section 6.4, eq. 6.21). -/
noncomputable def modV (b μ x y : ℂ) : ℂ :=
  (modPhi b μ)⁻¹ * exp (2 * Real.pi * I * (μ - modEta b) * x) *
    (faddeevDilog b ((x - y) / 2 - μ + modEta b) /
      faddeevDilog b ((x - y) / 2 + μ - modEta b)) *
    (faddeevDilog b ((x + y) / 2 - μ + modEta b) /
      faddeevDilog b ((x + y) / 2 + μ - modEta b))

theorem modV_def (b μ x y : ℂ) :
    modV b μ x y =
      (modPhi b μ)⁻¹ * exp (2 * Real.pi * I * (μ - modEta b) * x) *
        (faddeevDilog b ((x - y) / 2 - μ + modEta b) /
          faddeevDilog b ((x - y) / 2 + μ - modEta b)) *
        (faddeevDilog b ((x + y) / 2 - μ + modEta b) /
          faddeevDilog b ((x + y) / 2 + μ - modEta b)) := by rfl

/-- Partner modular Boltzmann weight $\overline{V}_\mu(x, y) = V_{\eta - \mu}(x, y)$
(Section 6.4, eq. 6.28). -/
noncomputable def modVBar (b μ x y : ℂ) : ℂ :=
  modV b (modEta b - μ) x y

theorem modVBar_def (b μ x y : ℂ) : modVBar b μ x y = modV b (modEta b - μ) x y := by rfl

private lemma faddeevDilog_continuousAt_affine {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (c₀ c₁ : ℂ) (hd : faddeevDilogDen b c₀ ≠ 0) :
    ContinuousAt (fun μ : ℂ => faddeevDilog b (c₀ + c₁ * μ)) 0 := by
  have h1 : ContinuousAt (fun μ : ℂ => faddeevDilogNum b (c₀ + c₁ * μ)) 0 :=
    ((faddeevDilogNum_differentiable hbre hbim).continuous.comp (by fun_prop)).continuousAt
  have h2 : ContinuousAt (fun μ : ℂ => faddeevDilogDen b (c₀ + c₁ * μ)) 0 :=
    ((faddeevDilogDen_differentiable hbre hbim).continuous.comp (by fun_prop)).continuousAt
  simp_rw [faddeevDilog_def]
  exact h1.div h2 (by simpa using hd)

/-- Off-diagonal normalization limit (matching eq. 6.25, $V_{i0}(x,y) = 0$ away from
$x = \pm y$): wherever the numerator and denominator factors at $(x \pm y)/2 \pm \eta$ are
regular and nonvanishing, $V_\mu(x, y) \to 0$ as $\mu \to 0$. -/
theorem modV_tendsto_zero_of_regular {b x y : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im)
    (hd1 : faddeevDilogDen b ((x - y) / 2 + modEta b) ≠ 0)
    (hd2 : faddeevDilogDen b ((x - y) / 2 - modEta b) ≠ 0)
    (hn2 : faddeevDilogNum b ((x - y) / 2 - modEta b) ≠ 0)
    (hd3 : faddeevDilogDen b ((x + y) / 2 + modEta b) ≠ 0)
    (hd4 : faddeevDilogDen b ((x + y) / 2 - modEta b) ≠ 0)
    (hn4 : faddeevDilogNum b ((x + y) / 2 - modEta b) ≠ 0) :
    Tendsto (fun μ => modV b μ x y) (𝓝 0) (𝓝 0) := by
  have hc1 : ContinuousAt (fun μ : ℂ => faddeevDilog b ((x - y) / 2 - μ + modEta b)) 0 := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      faddeevDilog_continuousAt_affine hbre hbim ((x - y) / 2 + modEta b) (-1) hd1
  have hc2 : ContinuousAt (fun μ : ℂ => faddeevDilog b ((x - y) / 2 + μ - modEta b)) 0 := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      faddeevDilog_continuousAt_affine hbre hbim ((x - y) / 2 - modEta b) 1 hd2
  have hc3 : ContinuousAt (fun μ : ℂ => faddeevDilog b ((x + y) / 2 - μ + modEta b)) 0 := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      faddeevDilog_continuousAt_affine hbre hbim ((x + y) / 2 + modEta b) (-1) hd3
  have hc4 : ContinuousAt (fun μ : ℂ => faddeevDilog b ((x + y) / 2 + μ - modEta b)) 0 := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      faddeevDilog_continuousAt_affine hbre hbim ((x + y) / 2 - modEta b) 1 hd4
  have hr1 : ContinuousAt (fun μ : ℂ =>
      faddeevDilog b ((x - y) / 2 - μ + modEta b) /
        faddeevDilog b ((x - y) / 2 + μ - modEta b)) 0 :=
    hc1.div hc2 (by simpa [faddeevDilog_def] using div_ne_zero hn2 hd2)
  have hr2 : ContinuousAt (fun μ : ℂ =>
      faddeevDilog b ((x + y) / 2 - μ + modEta b) /
        faddeevDilog b ((x + y) / 2 + μ - modEta b)) 0 :=
    hc3.div hc4 (by simpa [faddeevDilog_def] using div_ne_zero hn4 hd4)
  have hexp : ContinuousAt (fun μ : ℂ => exp (2 * Real.pi * I * (μ - modEta b) * x)) 0 :=
    (by fun_prop : Continuous fun μ : ℂ =>
      exp (2 * Real.pi * I * (μ - modEta b) * x)).continuousAt
  have hlim : Tendsto (fun μ => exp (2 * Real.pi * I * (μ - modEta b) * x) *
      (faddeevDilog b ((x - y) / 2 - μ + modEta b) /
        faddeevDilog b ((x - y) / 2 + μ - modEta b)) *
      (faddeevDilog b ((x + y) / 2 - μ + modEta b) /
        faddeevDilog b ((x + y) / 2 + μ - modEta b))) (𝓝 0)
      (𝓝 ((exp (2 * Real.pi * I * (0 - modEta b) * x) *
        (faddeevDilog b ((x - y) / 2 - 0 + modEta b) /
          faddeevDilog b ((x - y) / 2 + 0 - modEta b))) *
        (faddeevDilog b ((x + y) / 2 - 0 + modEta b) /
          faddeevDilog b ((x + y) / 2 + 0 - modEta b)))) :=
    (hexp.mul hr1).mul hr2
  have hprod := (modPhiInv_tendsto_zero hbre hbim).mul hlim
  rw [zero_mul] at hprod
  refine hprod.congr fun μ => ?_
  dsimp only [modV]
  ring

end Weights

/-! ### Symmetry $V_\mu(x, y) = V_\mu(\pm x, \pm y) = V_\mu(\pm y, \pm x)$ (eq. 6.26) -/

section Symmetry

/-- Ratio inversion identity for Faddeev's dilogarithm:
$\varphi(w - a) / \varphi(w + a) = e^{-4 i \pi w a} \varphi(-w - a) / \varphi(-w + a)$. -/
theorem faddeevDilog_ratio_neg {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (w a : ℂ)
    (h1 : faddeevDilogDen b (w - a) ≠ 0) (h2 : faddeevDilogDen b (-(w - a)) ≠ 0)
    (h3 : faddeevDilogDen b (w + a) ≠ 0) (h4 : faddeevDilogDen b (-(w + a)) ≠ 0) :
    faddeevDilog b (w - a) / faddeevDilog b (w + a) =
      exp (-4 * I * Real.pi * w * a) *
        (faddeevDilog b (-w - a) / faddeevDilog b (-w + a)) := by
  have hi1 := faddeevDilog_inversion hbre hbim (w - a) h1 h2
  have hi2 := faddeevDilog_inversion hbre hbim (w + a) h3 h4
  have hne1 : faddeevDilog b (-(w - a)) ≠ 0 :=
    right_ne_zero_of_mul (by rw [hi1]; exact exp_ne_zero _)
  have hne2 : faddeevDilog b (w + a) ≠ 0 := left_ne_zero_of_mul (by rw [hi2]; exact exp_ne_zero _)
  have ha1 : -(w - a) = -w + a := by ring
  have ha2 : -(w + a) = -w - a := by ring
  rw [ha1] at hi1 hne1
  rw [ha2] at hi2
  rw [← mul_div_assoc, div_eq_div_iff hne2 hne1]
  have hL : faddeevDilog b (w - a) * faddeevDilog b (-w + a) =
      exp (I * Real.pi * (w - a) ^ 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) := hi1
  have hR : exp (-4 * I * Real.pi * w * a) * faddeevDilog b (-w - a) * faddeevDilog b (w + a) =
      exp (-4 * I * Real.pi * w * a) *
        exp (I * Real.pi * (w + a) ^ 2 + I * Real.pi * (b ^ 2 + b⁻¹ ^ 2) / 12) := by
    rw [mul_assoc, mul_comm (faddeevDilog b (-w - a)), hi2]
  rw [hL, hR, ← exp_add]
  congr 1; ring

/-- Sign invariance $V_\mu(x, -y) = V_\mu(x, y)$ (eq. 6.26). -/
theorem modV_neg_right (b μ x y : ℂ) : modV b μ x (-y) = modV b μ x y := by
  simp only [modV_def, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Variable exchange symmetry $V_\mu(y, x) = V_\mu(x, y)$ (eq. 6.26). -/
theorem modV_swap {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (h1 : faddeevDilogDen b ((x - y) / 2 - (μ - modEta b)) ≠ 0)
    (h2 : faddeevDilogDen b (-((x - y) / 2 - (μ - modEta b))) ≠ 0)
    (h3 : faddeevDilogDen b ((x - y) / 2 + (μ - modEta b)) ≠ 0)
    (h4 : faddeevDilogDen b (-((x - y) / 2 + (μ - modEta b))) ≠ 0) :
    modV b μ y x = modV b μ x y := by
  have hr := faddeevDilog_ratio_neg hbre hbim ((x - y) / 2) (μ - modEta b) h1 h2 h3 h4
  have harg1 : (x - y) / 2 - (μ - modEta b) = (x - y) / 2 - μ + modEta b := by ring
  have harg2 : (x - y) / 2 + (μ - modEta b) = (x - y) / 2 + μ - modEta b := by ring
  have harg3 : -((x - y) / 2) - (μ - modEta b) = (y - x) / 2 - μ + modEta b := by ring
  have harg4 : -((x - y) / 2) + (μ - modEta b) = (y - x) / 2 + μ - modEta b := by ring
  rw [harg1, harg2, harg3, harg4] at hr
  simp only [modV_def, hr, show (y + x) / 2 = (x + y) / 2 by ring]
  have hexp : exp (2 * Real.pi * I * (μ - modEta b) * x) *
      exp (-4 * I * Real.pi * ((x - y) / 2) * (μ - modEta b)) =
      exp (2 * Real.pi * I * (μ - modEta b) * y) := by
    rw [← exp_add]; congr 1; ring
  calc (modPhi b μ)⁻¹ * exp (2 * Real.pi * I * (μ - modEta b) * y) *
        (faddeevDilog b ((y - x) / 2 - μ + modEta b) /
          faddeevDilog b ((y - x) / 2 + μ - modEta b)) *
        (faddeevDilog b ((x + y) / 2 - μ + modEta b) /
          faddeevDilog b ((x + y) / 2 + μ - modEta b))
      = (modPhi b μ)⁻¹ * (exp (2 * Real.pi * I * (μ - modEta b) * x) *
          exp (-4 * I * Real.pi * ((x - y) / 2) * (μ - modEta b))) *
          (faddeevDilog b ((y - x) / 2 - μ + modEta b) /
            faddeevDilog b ((y - x) / 2 + μ - modEta b)) *
          (faddeevDilog b ((x + y) / 2 - μ + modEta b) /
            faddeevDilog b ((x + y) / 2 + μ - modEta b)) := by rw [hexp]
    _ = _ := by ring

/-- Left sign invariance $V_\mu(-x, y) = V_\mu(x, y)$ (eq. 6.26). -/
theorem modV_neg_left {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hm1 : faddeevDilogDen b ((x - y) / 2 - (μ - modEta b)) ≠ 0)
    (hm2 : faddeevDilogDen b (-((x - y) / 2 - (μ - modEta b))) ≠ 0)
    (hm3 : faddeevDilogDen b ((x - y) / 2 + (μ - modEta b)) ≠ 0)
    (hm4 : faddeevDilogDen b (-((x - y) / 2 + (μ - modEta b))) ≠ 0)
    (hp1 : faddeevDilogDen b ((x + y) / 2 - (μ - modEta b)) ≠ 0)
    (hp2 : faddeevDilogDen b (-((x + y) / 2 - (μ - modEta b))) ≠ 0)
    (hp3 : faddeevDilogDen b ((x + y) / 2 + (μ - modEta b)) ≠ 0)
    (hp4 : faddeevDilogDen b (-((x + y) / 2 + (μ - modEta b))) ≠ 0) :
    modV b μ (-x) y = modV b μ x y := by
  have hp1' : faddeevDilogDen b ((y - (-x)) / 2 - (μ - modEta b)) ≠ 0 := by
    simpa [sub_neg_eq_add, add_comm] using hp1
  have hp2' : faddeevDilogDen b (-((y - (-x)) / 2 - (μ - modEta b))) ≠ 0 := by
    simpa [sub_neg_eq_add, add_comm] using hp2
  have hp3' : faddeevDilogDen b ((y - (-x)) / 2 + (μ - modEta b)) ≠ 0 := by
    simpa [sub_neg_eq_add, add_comm] using hp3
  have hp4' : faddeevDilogDen b (-((y - (-x)) / 2 + (μ - modEta b))) ≠ 0 := by
    simpa [sub_neg_eq_add, add_comm] using hp4
  rw [modV_swap hbre hbim μ y (-x) hp1' hp2' hp3' hp4', modV_neg_right,
    modV_swap hbre hbim μ x y hm1 hm2 hm3 hm4]

/-- Joint sign invariance $V_\mu(-x, -y) = V_\mu(x, y)$ (eq. 6.26). -/
theorem modV_neg_both {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hm1 : faddeevDilogDen b ((x - y) / 2 - (μ - modEta b)) ≠ 0)
    (hm2 : faddeevDilogDen b (-((x - y) / 2 - (μ - modEta b))) ≠ 0)
    (hm3 : faddeevDilogDen b ((x - y) / 2 + (μ - modEta b)) ≠ 0)
    (hm4 : faddeevDilogDen b (-((x - y) / 2 + (μ - modEta b))) ≠ 0)
    (hp1 : faddeevDilogDen b ((x + y) / 2 - (μ - modEta b)) ≠ 0)
    (hp2 : faddeevDilogDen b (-((x + y) / 2 - (μ - modEta b))) ≠ 0)
    (hp3 : faddeevDilogDen b ((x + y) / 2 + (μ - modEta b)) ≠ 0)
    (hp4 : faddeevDilogDen b (-((x + y) / 2 + (μ - modEta b))) ≠ 0) :
    modV b μ (-x) (-y) = modV b μ x y := by
  rw [modV_neg_right, modV_neg_left hbre hbim μ x y hm1 hm2 hm3 hm4 hp1 hp2 hp3 hp4]

/-- Combined dihedral symmetry $V_\mu(x, y) = V_\mu(x, -y) = V_\mu(-x, y) = V_\mu(-x, -y) =
V_\mu(y, x) = V_\mu(y, -x) = V_\mu(-y, x) = V_\mu(-y, -x)$ (eq. 6.26). -/
theorem modV_symm {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hm1 : faddeevDilogDen b ((x - y) / 2 - (μ - modEta b)) ≠ 0)
    (hm2 : faddeevDilogDen b (-((x - y) / 2 - (μ - modEta b))) ≠ 0)
    (hm3 : faddeevDilogDen b ((x - y) / 2 + (μ - modEta b)) ≠ 0)
    (hm4 : faddeevDilogDen b (-((x - y) / 2 + (μ - modEta b))) ≠ 0)
    (hp1 : faddeevDilogDen b ((x + y) / 2 - (μ - modEta b)) ≠ 0)
    (hp2 : faddeevDilogDen b (-((x + y) / 2 - (μ - modEta b))) ≠ 0)
    (hp3 : faddeevDilogDen b ((x + y) / 2 + (μ - modEta b)) ≠ 0)
    (hp4 : faddeevDilogDen b (-((x + y) / 2 + (μ - modEta b))) ≠ 0) :
    modV b μ x (-y) = modV b μ x y ∧
    modV b μ (-x) y = modV b μ x y ∧
    modV b μ (-x) (-y) = modV b μ x y ∧
    modV b μ y x = modV b μ x y ∧
    modV b μ y (-x) = modV b μ x y ∧
    modV b μ (-y) x = modV b μ x y ∧
    modV b μ (-y) (-x) = modV b μ x y := by
  have hxy := modV_swap hbre hbim μ x y hm1 hm2 hm3 hm4
  have hnx := modV_neg_left hbre hbim μ x y hm1 hm2 hm3 hm4 hp1 hp2 hp3 hp4
  have hnb := modV_neg_both hbre hbim μ x y hm1 hm2 hm3 hm4 hp1 hp2 hp3 hp4
  have hp1' : faddeevDilogDen b ((x - (-y)) / 2 - (μ - modEta b)) ≠ 0 := by
    simpa [sub_neg_eq_add] using hp1
  have hp2' : faddeevDilogDen b (-((x - (-y)) / 2 - (μ - modEta b))) ≠ 0 := by
    simpa [sub_neg_eq_add] using hp2
  have hp3' : faddeevDilogDen b ((x - (-y)) / 2 + (μ - modEta b)) ≠ 0 := by
    simpa [sub_neg_eq_add] using hp3
  have hp4' : faddeevDilogDen b (-((x - (-y)) / 2 + (μ - modEta b))) ≠ 0 := by
    simpa [sub_neg_eq_add] using hp4
  refine ⟨modV_neg_right b μ x y, hnx, hnb, hxy, ?_, ?_, ?_⟩
  · rw [modV_neg_right, hxy]
  · rw [modV_swap hbre hbim μ x (-y) hp1' hp2' hp3' hp4', modV_neg_right]
  · rw [modV_neg_right, modV_swap hbre hbim μ x (-y) hp1' hp2' hp3' hp4', modV_neg_right]

end Symmetry

/-! ### Difference Equations, `SatisfiesVReq`, and Modular Partners (eq. 6.20–6.21) -/

section ShiftEquations

private lemma exp_two_pi_b_eta {b : ℂ} (hb0 : b ≠ 0) :
    exp (2 * Real.pi * b * modEta b) = -modQ b := by
  rw [modEta_def, modQ_def]
  rw [show 2 * Real.pi * b * (I * (b + b⁻¹) / 2) = I * Real.pi * b ^ 2 + Real.pi * I by
    field_simp [hb0]]
  rw [exp_add, exp_pi_mul_I, mul_neg_one]

private lemma exp_neg_two_pi_b_eta {b : ℂ} (hb0 : b ≠ 0) :
    exp (-2 * Real.pi * b * modEta b) = -(modQ b)⁻¹ := by
  rw [modEta_def, modQ_def, ← exp_neg]
  rw [show -2 * Real.pi * b * (I * (b + b⁻¹) / 2) = -(I * Real.pi * b ^ 2) + -(Real.pi * I) by
    field_simp [hb0]; ring]
  rw [exp_add, exp_neg, exp_neg, exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]

private lemma exp_two_pi_bInv_eta {b : ℂ} (hb0 : b ≠ 0) :
    exp (2 * Real.pi * b⁻¹ * modEta b) = -(modQBar b)⁻¹ := by
  rw [modEta_def, modQBar_def, ← exp_neg]
  rw [show 2 * Real.pi * b⁻¹ * (I * (b + b⁻¹) / 2) = -(-I * Real.pi * b⁻¹ ^ 2) + Real.pi * I by
    field_simp [hb0]; ring]
  rw [exp_add, exp_pi_mul_I, mul_neg_one]

private lemma exp_neg_two_pi_bInv_eta {b : ℂ} (hb0 : b ≠ 0) :
    exp (-2 * Real.pi * b⁻¹ * modEta b) = -modQBar b := by
  rw [modEta_def, modQBar_def]
  rw [show -2 * Real.pi * b⁻¹ * (I * (b + b⁻¹) / 2) = -I * Real.pi * b⁻¹ ^ 2 + -(Real.pi * I) by
    field_simp [hb0]; ring]
  rw [exp_add, exp_neg, exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]

private lemma exp_two_pi_b_w_sub (b x y : ℂ) :
    exp (2 * Real.pi * b * ((x - y) / 2)) = modU b x * (modU b y)⁻¹ := by
  rw [modU_def, modU_def, ← exp_neg, ← exp_add]; congr 1; ring

private lemma exp_two_pi_b_w_add (b x y : ℂ) :
    exp (2 * Real.pi * b * ((x + y) / 2)) = modU b x * modU b y := by
  rw [modU_def, modU_def, ← exp_add]; congr 1; ring

private lemma exp_two_pi_bInv_w_sub (b x y : ℂ) :
    exp (2 * Real.pi * b⁻¹ * ((x - y) / 2)) = modUBar b x * (modUBar b y)⁻¹ := by
  rw [modUBar_def, modUBar_def, ← exp_neg, ← exp_add]; congr 1; ring

private lemma exp_two_pi_bInv_w_add (b x y : ℂ) :
    exp (2 * Real.pi * b⁻¹ * ((x + y) / 2)) = modUBar b x * modUBar b y := by
  rw [modUBar_def, modUBar_def, ← exp_add]; congr 1; ring

/-- First primary shift recursion (`req1`) for $V_\mu(x, y)$:
$(u_x - u_y \lambda) V_\mu(x - ib, y) = (u_y - u_x \lambda) V_\mu(x, y - ib)$ with
$\lambda = q e^{-2\pi b \mu}$. -/
theorem modV_shift_req1 {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hden : modU b x - modU b y * (modQ b * exp (-2 * Real.pi * b * μ)) ≠ 0) :
    let lam := modQ b * exp (-2 * Real.pi * b * μ)
    (modU b x - modU b y * lam) * modV b μ (x - I * b) y =
      (modU b y - modU b x * lam) * modV b μ x (y - I * b) := by
  intro lam
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hq0 := modQ_ne_zero b
  have huy0 := modU_ne_zero b y
  have hpre : exp (2 * Real.pi * I * (μ - modEta b) * (x - I * b)) =
      (-lam⁻¹) * exp (2 * Real.pi * I * (μ - modEta b) * x) := by
    have hlam : (-lam⁻¹) = exp (2 * Real.pi * b * μ + (-2 * Real.pi * b * modEta b)) := by
      rw [exp_add, exp_neg_two_pi_b_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [hlam, ← exp_add]; congr 1; ring_nf; simp only [I_sq]; ring
  have harg_m1 : (x - I * b - y) / 2 - μ + modEta b = ((x - y) / 2 - μ + modEta b) - I * b / 2 := by
    ring
  have harg_m2 : (x - y) / 2 - μ + modEta b + I * b / 2 = (x - (y - I * b)) / 2 - μ + modEta b := by
    ring
  have harg_p1 : (x - I * b - y) / 2 + μ - modEta b = ((x - y) / 2 + μ - modEta b) - I * b / 2 := by
    ring
  have harg_p2 : (x - y) / 2 + μ - modEta b + I * b / 2 = (x - (y - I * b)) / 2 + μ - modEta b := by
    ring
  have hd1 := faddeevDilog_diff_b_mul hbre hbim ((x - y) / 2 - μ + modEta b)
  have hd2 := faddeevDilog_diff_b_mul hbre hbim ((x - y) / 2 + μ - modEta b)
  rw [← harg_m1, harg_m2] at hd1
  rw [← harg_p1, harg_p2] at hd2
  have hc1 : 1 + exp (2 * Real.pi * b * ((x - y) / 2 - μ + modEta b)) =
      1 - modU b x * (modU b y)⁻¹ * lam := by
    have ha : exp (2 * Real.pi * b * ((x - y) / 2 - μ + modEta b)) =
        -(modU b x * (modU b y)⁻¹ * lam) := by
      rw [show 2 * Real.pi * b * ((x - y) / 2 - μ + modEta b) =
          2 * Real.pi * b * ((x - y) / 2) + (-2 * Real.pi * b * μ) + 2 * Real.pi * b * modEta b by
          ring,
        exp_add, exp_add, exp_two_pi_b_w_sub, exp_two_pi_b_eta hb0]
      simp only [lam]; ring
    rw [ha]; ring
  have hc2 : 1 + exp (2 * Real.pi * b * ((x - y) / 2 + μ - modEta b)) =
      1 - modU b x * (modU b y)⁻¹ * lam⁻¹ := by
    have ha : exp (2 * Real.pi * b * ((x - y) / 2 + μ - modEta b)) =
        -(modU b x * (modU b y)⁻¹ * lam⁻¹) := by
      rw [show 2 * Real.pi * b * ((x - y) / 2 + μ - modEta b) =
          2 * Real.pi * b * ((x - y) / 2) + (2 * Real.pi * b * μ) + (-2 * Real.pi * b * modEta b) by
          ring,
        exp_add, exp_add, exp_two_pi_b_w_sub, exp_neg_two_pi_b_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [ha]; ring
  have hc2_ne : 1 - modU b x * (modU b y)⁻¹ * lam⁻¹ ≠ 0 := by
    intro h0
    apply hden
    have hm := congrArg (· * (modU b y * lam)) h0
    rw [zero_mul] at hm
    have hlam0 : lam ≠ 0 := mul_ne_zero hq0 (exp_ne_zero _)
    calc modU b x - modU b y * lam =
          -((1 - modU b x * (modU b y)⁻¹ * lam⁻¹) * (modU b y * lam)) := by
          field_simp [huy0, hlam0]; ring
      _ = 0 := by rw [hm, neg_zero]
  have hmul : (modU b x - modU b y * lam) *
      ((-lam⁻¹) * ((1 - modU b x * (modU b y)⁻¹ * lam) / (1 - modU b x * (modU b y)⁻¹ * lam⁻¹))) =
      modU b y - modU b x * lam := by
    have hlam0 : lam ≠ 0 := mul_ne_zero hq0 (exp_ne_zero _)
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hc2_ne]
    field_simp [huy0, hlam0]; ring
  rw [modV_def, modV_def, hpre, hd1, hd2, hc1, hc2,
    show (x - I * b + y) / 2 = (x + (y - I * b)) / 2 by ring,
    mul_left_comm (modPhi b μ)⁻¹ (-lam⁻¹)]
  set P := (modPhi b μ)⁻¹ * exp (2 * Real.pi * I * (μ - modEta b) * x)
  set F := faddeevDilog b ((x - (y - I * b)) / 2 - μ + modEta b) /
    faddeevDilog b ((x - (y - I * b)) / 2 + μ - modEta b)
  set G := faddeevDilog b ((x + (y - I * b)) / 2 - μ + modEta b) /
    faddeevDilog b ((x + (y - I * b)) / 2 + μ - modEta b)
  have hdiv :
      ((1 - modU b x * (modU b y)⁻¹ * lam) *
          faddeevDilog b ((x - (y - I * b)) / 2 - μ + modEta b)) /
        ((1 - modU b x * (modU b y)⁻¹ * lam⁻¹) *
          faddeevDilog b ((x - (y - I * b)) / 2 + μ - modEta b)) =
      ((1 - modU b x * (modU b y)⁻¹ * lam) / (1 - modU b x * (modU b y)⁻¹ * lam⁻¹)) * F := by
    exact (div_mul_div_comm _ _ _ _).symm
  rw [hdiv]
  calc (modU b x - modU b y * lam) *
        (-lam⁻¹ * P * ((1 - modU b x * (modU b y)⁻¹ * lam) /
          (1 - modU b x * (modU b y)⁻¹ * lam⁻¹) * F) * G)
      = ((modU b x - modU b y * lam) *
          ((-lam⁻¹) * ((1 - modU b x * (modU b y)⁻¹ * lam) /
            (1 - modU b x * (modU b y)⁻¹ * lam⁻¹)))) * (P * F * G) := by ring
    _ = (modU b y - modU b x * lam) * (P * F * G) := by rw [hmul]
    _ = _ := by ring

/-- Second primary shift recursion (`req2`) for $V_\mu(x, y)$:
$(1 - u_x u_y \lambda) V_\mu(x, y + ib) = (u_x u_y - \lambda) V_\mu(x - ib, y)$ with
$\lambda = q e^{-2\pi b \mu}$. -/
theorem modV_shift_req2 {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hden : modU b x * modU b y - modQ b * exp (-2 * Real.pi * b * μ) ≠ 0) :
    let lam := modQ b * exp (-2 * Real.pi * b * μ)
    (1 - modU b x * modU b y * lam) * modV b μ x (y + I * b) =
      (modU b x * modU b y - lam) * modV b μ (x - I * b) y := by
  intro lam
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hq0 := modQ_ne_zero b
  have hpre : exp (2 * Real.pi * I * (μ - modEta b) * (x - I * b)) =
      (-lam⁻¹) * exp (2 * Real.pi * I * (μ - modEta b) * x) := by
    have hlam : (-lam⁻¹) = exp (2 * Real.pi * b * μ + (-2 * Real.pi * b * modEta b)) := by
      rw [exp_add, exp_neg_two_pi_b_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [hlam, ← exp_add]; congr 1; ring_nf; simp only [I_sq]; ring
  have harg_m1 : (x - I * b + y) / 2 - μ + modEta b = ((x + y) / 2 - μ + modEta b) - I * b / 2 := by
    ring
  have harg_m2 : (x + y) / 2 - μ + modEta b + I * b / 2 = (x + (y + I * b)) / 2 - μ + modEta b := by
    ring
  have harg_p1 : (x - I * b + y) / 2 + μ - modEta b = ((x + y) / 2 + μ - modEta b) - I * b / 2 := by
    ring
  have harg_p2 : (x + y) / 2 + μ - modEta b + I * b / 2 = (x + (y + I * b)) / 2 + μ - modEta b := by
    ring
  have hd1 := faddeevDilog_diff_b_mul hbre hbim ((x + y) / 2 - μ + modEta b)
  have hd2 := faddeevDilog_diff_b_mul hbre hbim ((x + y) / 2 + μ - modEta b)
  rw [← harg_m1, harg_m2] at hd1
  rw [← harg_p1, harg_p2] at hd2
  have hc1 : 1 + exp (2 * Real.pi * b * ((x + y) / 2 - μ + modEta b)) =
      1 - modU b x * modU b y * lam := by
    have ha : exp (2 * Real.pi * b * ((x + y) / 2 - μ + modEta b)) =
        -(modU b x * modU b y * lam) := by
      rw [show 2 * Real.pi * b * ((x + y) / 2 - μ + modEta b) =
          2 * Real.pi * b * ((x + y) / 2) + (-2 * Real.pi * b * μ) + 2 * Real.pi * b * modEta b by
          ring,
        exp_add, exp_add, exp_two_pi_b_w_add, exp_two_pi_b_eta hb0]
      simp only [lam]; ring
    rw [ha]; ring
  have hc2 : 1 + exp (2 * Real.pi * b * ((x + y) / 2 + μ - modEta b)) =
      1 - modU b x * modU b y * lam⁻¹ := by
    have ha : exp (2 * Real.pi * b * ((x + y) / 2 + μ - modEta b)) =
        -(modU b x * modU b y * lam⁻¹) := by
      rw [show 2 * Real.pi * b * ((x + y) / 2 + μ - modEta b) =
          2 * Real.pi * b * ((x + y) / 2) + (2 * Real.pi * b * μ) + (-2 * Real.pi * b * modEta b) by
          ring,
        exp_add, exp_add, exp_two_pi_b_w_add, exp_neg_two_pi_b_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [ha]; ring
  have hc2_ne : 1 - modU b x * modU b y * lam⁻¹ ≠ 0 := by
    intro h0
    apply hden
    have hlam0 : lam ≠ 0 := mul_ne_zero hq0 (exp_ne_zero _)
    have hm := congrArg (· * lam) h0
    rw [zero_mul] at hm
    calc modU b x * modU b y - lam = -((1 - modU b x * modU b y * lam⁻¹) * lam) := by
          field_simp [hlam0]; ring
      _ = 0 := by rw [hm, neg_zero]
  have hmul : (modU b x * modU b y - lam) *
      ((-lam⁻¹) * ((1 - modU b x * modU b y * lam) / (1 - modU b x * modU b y * lam⁻¹))) =
      1 - modU b x * modU b y * lam := by
    have hlam0 : lam ≠ 0 := mul_ne_zero hq0 (exp_ne_zero _)
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_iff hc2_ne]
    field_simp [hlam0]; ring
  rw [modV_def, modV_def, hpre, hd1, hd2, hc1, hc2,
    show (x - I * b - y) / 2 = (x - (y + I * b)) / 2 by ring]
  set P := (modPhi b μ)⁻¹ * exp (2 * Real.pi * I * (μ - modEta b) * x)
  set F := faddeevDilog b ((x - (y + I * b)) / 2 - μ + modEta b) /
    faddeevDilog b ((x - (y + I * b)) / 2 + μ - modEta b)
  set G := faddeevDilog b ((x + (y + I * b)) / 2 - μ + modEta b) /
    faddeevDilog b ((x + (y + I * b)) / 2 + μ - modEta b)
  have hdiv :
      ((1 - modU b x * modU b y * lam) *
          faddeevDilog b ((x + (y + I * b)) / 2 - μ + modEta b)) /
        ((1 - modU b x * modU b y * lam⁻¹) *
          faddeevDilog b ((x + (y + I * b)) / 2 + μ - modEta b)) =
      ((1 - modU b x * modU b y * lam) / (1 - modU b x * modU b y * lam⁻¹)) * G := by
    exact (div_mul_div_comm _ _ _ _).symm
  rw [hdiv]
  calc (1 - modU b x * modU b y * lam) * (P * F * G)
      = ((modU b x * modU b y - lam) *
          ((-lam⁻¹) * ((1 - modU b x * modU b y * lam) /
            (1 - modU b x * modU b y * lam⁻¹)))) * (P * F * G) := by rw [hmul]
    _ = _ := by ring

/-- `modV` satisfies `SatisfiesVReq` on the primary modular lattice `modLattice b x₀` with
$(A, B) = (1, -1)$ and unit parameters $\mu_1 = e^{2\pi b \mu}$, $\mu_2 = 1$
(so $\lambda = q \mu_2 / \mu_1 = q e^{-2\pi b \mu}$). -/
theorem modV_satisfiesVReq {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x₀ : ℂ)
    (hd1 : ∀ m n : ℤ,
      (modLattice b x₀ m : ℂ) - (modLattice b x₀ n : ℂ) * (modQ b * exp (-2 * Real.pi * b * μ)) ≠ 0)
    (hd2 : ∀ m n : ℤ,
      (modLattice b x₀ m : ℂ) * (modLattice b x₀ n : ℂ) - modQ b * exp (-2 * Real.pi * b * μ) ≠ 0) :
    SatisfiesVReq (Units.mk0 (modQ b) (modQ_ne_zero b))
      (Units.mk0 (exp (2 * Real.pi * b * μ)) (exp_ne_zero _)) 1 (modLattice b x₀)
      (fun _ => 1) (fun _ => -1)
      (fun m n => modV b μ (x₀ + (m : ℂ) * I * b) (x₀ + (n : ℂ) * I * b)) := by
  have hlam : (Units.mk0 (modQ b) (modQ_ne_zero b) : ℂ) * ((1 : ℂˣ) : ℂ) /
      ((Units.mk0 (exp (2 * Real.pi * b * μ)) (exp_ne_zero _) : ℂˣ) : ℂ) =
      modQ b * exp (-2 * Real.pi * b * μ) := by
    rw [Units.val_mk0, Units.val_mk0, Units.val_one, mul_one, div_eq_mul_inv, ← exp_neg]
    congr 2; ring
  refine ⟨fun m n => ?_, fun m n => ?_⟩
  · have h := modV_shift_req1 hbre hbim μ (x₀ + (m : ℂ) * I * b) (x₀ + (n : ℂ) * I * b)
      (by simpa only [modLattice_val] using hd1 m n)
    simp only [hlam, modLattice_val]
    rw [show x₀ + ((m - 1 : ℤ) : ℂ) * I * b = (x₀ + (m : ℂ) * I * b) - I * b by push_cast; ring,
      show x₀ + ((n - 1 : ℤ) : ℂ) * I * b = (x₀ + (n : ℂ) * I * b) - I * b by push_cast; ring]
    simpa [sub_eq_add_neg] using h
  · have h := modV_shift_req2 hbre hbim μ (x₀ + (m : ℂ) * I * b) (x₀ + (n : ℂ) * I * b)
      (by simpa only [modLattice_val] using hd2 m n)
    simp only [hlam, modLattice_val]
    rw [show x₀ + ((m - 1 : ℤ) : ℂ) * I * b = (x₀ + (m : ℂ) * I * b) - I * b by push_cast; ring,
      show x₀ + ((n + 1 : ℤ) : ℂ) * I * b = (x₀ + (n : ℂ) * I * b) + I * b by push_cast; ring]
    linear_combination -h

/-- Matrix-element intertwining `VIntertwines` (Section 6.3–6.4, eq. `Vpi2`) for `modV` on
`modLattice b x₀`. -/
theorem modV_vIntertwines {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x₀ : ℂ)
    (hbr : ∀ m : ℤ, qBracket (modLattice b x₀ m : ℂ) ≠ 0)
    (hd1 : ∀ m n : ℤ,
      (modLattice b x₀ n : ℂ) - (modLattice b x₀ m : ℂ) * (modQ b * exp (-2 * Real.pi * b * μ)) ≠ 0)
    (hd2 : ∀ m n : ℤ,
      1 - (modLattice b x₀ m : ℂ) * (modLattice b x₀ n : ℂ) *
        (modQ b * exp (-2 * Real.pi * b * μ)) ≠ 0)
    (hs1 : ∀ m n : ℤ,
      (modLattice b x₀ m : ℂ) - (modLattice b x₀ n : ℂ) * (modQ b * exp (-2 * Real.pi * b * μ)) ≠ 0)
    (hs2 : ∀ m n : ℤ,
      (modLattice b x₀ m : ℂ) * (modLattice b x₀ n : ℂ) - modQ b * exp (-2 * Real.pi * b * μ) ≠ 0) :
    VIntertwines (Units.mk0 (modQ b) (modQ_ne_zero b))
      (Units.mk0 (exp (2 * Real.pi * b * μ)) (exp_ne_zero _)) 1 (modLattice b x₀)
      (fun _ => 1) (fun _ => -1)
      (fun m n => modV b μ (x₀ + (m : ℂ) * I * b) (x₀ + (n : ℂ) * I * b)) := by
  have hlam : (modQ b : ℂ) * ((1 : ℂˣ) : ℂ) /
      ((Units.mk0 (exp (2 * Real.pi * b * μ)) (exp_ne_zero _) : ℂˣ) : ℂ) =
      modQ b * exp (-2 * Real.pi * b * μ) := by
    rw [Units.val_mk0, Units.val_one, mul_one, div_eq_mul_inv, ← exp_neg]
    congr 2; ring
  exact mod_coprod_vIntertwines hbr
    (fun m n => by rw [hlam]; simpa only [modLattice_val] using hd1 m n)
    (fun m n => by rw [hlam]; simpa only [modLattice_val] using hd2 m n)
    (modV_satisfiesVReq hbre hbim μ x₀ hs1 hs2)

/-- Dual $b^{-1}$-step modular lattice $\overline{\xi}_m = \exp(\pi b^{-1} (x_0 - m i b^{-1}))$. -/
noncomputable def modLatticeBar (b x₀ : ℂ) (m : ℤ) : ℂˣ :=
  Units.mk0 (modUBar b (x₀ - (m : ℂ) * I * b⁻¹)) (modUBar_ne_zero _ _)

@[simp] theorem modLatticeBar_val (b x₀ : ℂ) (m : ℤ) :
    (modLatticeBar b x₀ m : ℂ) = modUBar b (x₀ - (m : ℂ) * I * b⁻¹) := by rfl

theorem modLatticeBar_step (b x₀ : ℂ) (m : ℤ) :
    modLatticeBar b x₀ (m + 1) =
      Units.mk0 (modQBar b) (modQBar_ne_zero b) * modLatticeBar b x₀ m := by
  ext
  simp only [modLatticeBar_val, Units.val_mul, Units.val_mk0]
  rw [show x₀ - ((m + 1 : ℤ) : ℂ) * I * b⁻¹ = (x₀ - (m : ℂ) * I * b⁻¹) - I * b⁻¹ by
      push_cast; ring,
    modUBar_sub_I_div]

/-- First dual shift recursion (`req1` for $b^{-1}$, Section 6.4):
$(\overline{u}_x - \overline{u}_y \overline{\lambda}) V_\mu(x + i b^{-1}, y) =
(\overline{u}_y - \overline{u}_x \overline{\lambda}) V_\mu(x, y + i b^{-1})$ with
$\overline{\lambda} = \overline{q} e^{2\pi b^{-1} \mu}$. -/
theorem modV_shift_bar_req1 {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hd1 : modUBar b x - modUBar b y * (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0)
    (hd2 : modUBar b y - modUBar b x * (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0) :
    let lam := modQBar b * exp (2 * Real.pi * b⁻¹ * μ)
    (modUBar b x - modUBar b y * lam) * modV b μ (x + I * b⁻¹) y =
      (modUBar b y - modUBar b x * lam) * modV b μ x (y + I * b⁻¹) := by
  intro lam
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hqb0 := modQBar_ne_zero b
  have huy0 := modUBar_ne_zero b y
  have hlam0 : lam ≠ 0 := mul_ne_zero hqb0 (exp_ne_zero _)
  have hpre : exp (2 * Real.pi * I * (μ - modEta b) * (x + I * b⁻¹)) =
      (-lam⁻¹) * exp (2 * Real.pi * I * (μ - modEta b) * x) := by
    have hlam : (-lam⁻¹) = exp (-2 * Real.pi * b⁻¹ * μ + 2 * Real.pi * b⁻¹ * modEta b) := by
      rw [exp_add, exp_two_pi_bInv_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [hlam, ← exp_add]; congr 1
    ring_nf; simp only [I_sq]; ring
  have harg_m1 : (x - (y + I * b⁻¹)) / 2 - μ + modEta b =
      ((x - y) / 2 - μ + modEta b) - I * b⁻¹ / 2 := by ring
  have harg_m2 : ((x - y) / 2 - μ + modEta b) + I * b⁻¹ / 2 =
      (x + I * b⁻¹ - y) / 2 - μ + modEta b := by ring
  have harg_p1 : (x - (y + I * b⁻¹)) / 2 + μ - modEta b =
      ((x - y) / 2 + μ - modEta b) - I * b⁻¹ / 2 := by ring
  have harg_p2 : ((x - y) / 2 + μ - modEta b) + I * b⁻¹ / 2 =
      (x + I * b⁻¹ - y) / 2 + μ - modEta b := by ring
  have hc1 : 1 + exp (2 * Real.pi * b⁻¹ * ((x - y) / 2 - μ + modEta b)) =
      1 - modUBar b x * (modUBar b y)⁻¹ * lam⁻¹ := by
    have ha : exp (2 * Real.pi * b⁻¹ * ((x - y) / 2 - μ + modEta b)) =
        -(modUBar b x * (modUBar b y)⁻¹ * lam⁻¹) := by
      rw [show 2 * Real.pi * b⁻¹ * ((x - y) / 2 - μ + modEta b) =
          2 * Real.pi * b⁻¹ * ((x - y) / 2) + (-2 * Real.pi * b⁻¹ * μ) +
            2 * Real.pi * b⁻¹ * modEta b by ring,
        exp_add, exp_add, exp_two_pi_bInv_w_sub, exp_two_pi_bInv_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [ha]; ring
  have hc2 : 1 + exp (2 * Real.pi * b⁻¹ * ((x - y) / 2 + μ - modEta b)) =
      1 - modUBar b x * (modUBar b y)⁻¹ * lam := by
    have ha : exp (2 * Real.pi * b⁻¹ * ((x - y) / 2 + μ - modEta b)) =
        -(modUBar b x * (modUBar b y)⁻¹ * lam) := by
      rw [show 2 * Real.pi * b⁻¹ * ((x - y) / 2 + μ - modEta b) =
          2 * Real.pi * b⁻¹ * ((x - y) / 2) + (2 * Real.pi * b⁻¹ * μ) +
            (-2 * Real.pi * b⁻¹ * modEta b) by ring,
        exp_add, exp_add, exp_two_pi_bInv_w_sub, exp_neg_two_pi_bInv_eta hb0]
      simp only [lam]; ring
    rw [ha]; ring
  have hne1 : 1 + exp (2 * Real.pi * b⁻¹ * ((x - y) / 2 - μ + modEta b)) ≠ 0 := by
    rw [hc1]; intro h0; apply hd1
    have hm := congrArg (· * (modUBar b y * lam)) h0
    rw [zero_mul] at hm
    calc modUBar b x - modUBar b y * lam =
          -((1 - modUBar b x * (modUBar b y)⁻¹ * lam⁻¹) * (modUBar b y * lam)) := by
          field_simp [huy0, hlam0]; ring
      _ = 0 := by rw [hm, neg_zero]
  have hne2 : 1 + exp (2 * Real.pi * b⁻¹ * ((x - y) / 2 + μ - modEta b)) ≠ 0 := by
    rw [hc2]; intro h0; apply hd2
    have hm := congrArg (· * modUBar b y) h0
    rw [zero_mul] at hm
    calc modUBar b y - modUBar b x * lam =
          (1 - modUBar b x * (modUBar b y)⁻¹ * lam) * modUBar b y := by
          field_simp [huy0]
      _ = 0 := by rw [hm]
  have hne2' : 1 - modUBar b x * (modUBar b y)⁻¹ * lam ≠ 0 := by rwa [← hc2]
  have hf1 := faddeevDilog_diff_bInv_mul hbre hbim ((x - y) / 2 - μ + modEta b) hne1
  have hf2 := faddeevDilog_diff_bInv_mul hbre hbim ((x - y) / 2 + μ - modEta b) hne2
  rw [← harg_m1, harg_m2] at hf1
  rw [← harg_p1, harg_p2] at hf2
  rw [hc1] at hf1
  rw [hc2] at hf2
  have hmul : (modUBar b y - modUBar b x * lam) *
      ((1 - modUBar b x * (modUBar b y)⁻¹ * lam⁻¹) / (1 - modUBar b x * (modUBar b y)⁻¹ * lam)) =
      (modUBar b x - modUBar b y * lam) * (-lam⁻¹) := by
    rw [← mul_div_assoc, div_eq_iff hne2']
    field_simp [huy0, hlam0]; ring
  rw [modV_def, modV_def, hpre, hf1, hf2,
    show (x + (y + I * b⁻¹)) / 2 = (x + I * b⁻¹ + y) / 2 by ring,
    mul_left_comm (modPhi b μ)⁻¹ (-lam⁻¹)]
  set P := (modPhi b μ)⁻¹ * exp (2 * Real.pi * I * (μ - modEta b) * x)
  set F := faddeevDilog b ((x + I * b⁻¹ - y) / 2 - μ + modEta b) /
    faddeevDilog b ((x + I * b⁻¹ - y) / 2 + μ - modEta b)
  set G := faddeevDilog b ((x + I * b⁻¹ + y) / 2 - μ + modEta b) /
    faddeevDilog b ((x + I * b⁻¹ + y) / 2 + μ - modEta b)
  have hdiv :
      ((1 - modUBar b x * (modUBar b y)⁻¹ * lam⁻¹) *
          faddeevDilog b ((x + I * b⁻¹ - y) / 2 - μ + modEta b)) /
        ((1 - modUBar b x * (modUBar b y)⁻¹ * lam) *
          faddeevDilog b ((x + I * b⁻¹ - y) / 2 + μ - modEta b)) =
      ((1 - modUBar b x * (modUBar b y)⁻¹ * lam⁻¹) /
        (1 - modUBar b x * (modUBar b y)⁻¹ * lam)) * F := (div_mul_div_comm _ _ _ _).symm
  rw [hdiv]
  calc (modUBar b x - modUBar b y * lam) * (-lam⁻¹ * P * F * G)
      = ((modUBar b x - modUBar b y * lam) * (-lam⁻¹)) * (P * F * G) := by ring
    _ = ((modUBar b y - modUBar b x * lam) *
          ((1 - modUBar b x * (modUBar b y)⁻¹ * lam⁻¹) /
            (1 - modUBar b x * (modUBar b y)⁻¹ * lam))) * (P * F * G) := by rw [← hmul]
    _ = _ := by ring

/-- Second dual shift recursion (`req2` for $b^{-1}$, Section 6.4):
$(1 - \overline{u}_x \overline{u}_y \overline{\lambda}) V_\mu(x, y - i b^{-1}) =
(\overline{u}_x \overline{u}_y - \overline{\lambda}) V_\mu(x + i b^{-1}, y)$ with
$\overline{\lambda} = \overline{q} e^{2\pi b^{-1} \mu}$. -/
theorem modV_shift_bar_req2 {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x y : ℂ)
    (hd1 : modUBar b x * modUBar b y - modQBar b * exp (2 * Real.pi * b⁻¹ * μ) ≠ 0)
    (hd2 : 1 - modUBar b x * modUBar b y * (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0) :
    let lam := modQBar b * exp (2 * Real.pi * b⁻¹ * μ)
    (1 - modUBar b x * modUBar b y * lam) * modV b μ x (y - I * b⁻¹) =
      (modUBar b x * modUBar b y - lam) * modV b μ (x + I * b⁻¹) y := by
  intro lam
  have hb0 := mod_b_ne_zero_of_pos hbre
  have hqb0 := modQBar_ne_zero b
  have hlam0 : lam ≠ 0 := mul_ne_zero hqb0 (exp_ne_zero _)
  have hpre : exp (2 * Real.pi * I * (μ - modEta b) * (x + I * b⁻¹)) =
      (-lam⁻¹) * exp (2 * Real.pi * I * (μ - modEta b) * x) := by
    have hlam : (-lam⁻¹) = exp (-2 * Real.pi * b⁻¹ * μ + 2 * Real.pi * b⁻¹ * modEta b) := by
      rw [exp_add, exp_two_pi_bInv_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [hlam, ← exp_add]; congr 1
    ring_nf; simp only [I_sq]; ring
  have harg_m1 : (x + (y - I * b⁻¹)) / 2 - μ + modEta b =
      ((x + y) / 2 - μ + modEta b) - I * b⁻¹ / 2 := by ring
  have harg_m2 : ((x + y) / 2 - μ + modEta b) + I * b⁻¹ / 2 =
      (x + I * b⁻¹ + y) / 2 - μ + modEta b := by ring
  have harg_p1 : (x + (y - I * b⁻¹)) / 2 + μ - modEta b =
      ((x + y) / 2 + μ - modEta b) - I * b⁻¹ / 2 := by ring
  have harg_p2 : ((x + y) / 2 + μ - modEta b) + I * b⁻¹ / 2 =
      (x + I * b⁻¹ + y) / 2 + μ - modEta b := by ring
  have hc1 : 1 + exp (2 * Real.pi * b⁻¹ * ((x + y) / 2 - μ + modEta b)) =
      1 - modUBar b x * modUBar b y * lam⁻¹ := by
    have ha : exp (2 * Real.pi * b⁻¹ * ((x + y) / 2 - μ + modEta b)) =
        -(modUBar b x * modUBar b y * lam⁻¹) := by
      rw [show 2 * Real.pi * b⁻¹ * ((x + y) / 2 - μ + modEta b) =
          2 * Real.pi * b⁻¹ * ((x + y) / 2) + (-2 * Real.pi * b⁻¹ * μ) +
            2 * Real.pi * b⁻¹ * modEta b by ring,
        exp_add, exp_add, exp_two_pi_bInv_w_add, exp_two_pi_bInv_eta hb0]
      simp only [lam, mul_inv, ← exp_neg]; ring
    rw [ha]; ring
  have hc2 : 1 + exp (2 * Real.pi * b⁻¹ * ((x + y) / 2 + μ - modEta b)) =
      1 - modUBar b x * modUBar b y * lam := by
    have ha : exp (2 * Real.pi * b⁻¹ * ((x + y) / 2 + μ - modEta b)) =
        -(modUBar b x * modUBar b y * lam) := by
      rw [show 2 * Real.pi * b⁻¹ * ((x + y) / 2 + μ - modEta b) =
          2 * Real.pi * b⁻¹ * ((x + y) / 2) + (2 * Real.pi * b⁻¹ * μ) +
            (-2 * Real.pi * b⁻¹ * modEta b) by ring,
        exp_add, exp_add, exp_two_pi_bInv_w_add, exp_neg_two_pi_bInv_eta hb0]
      simp only [lam]; ring
    rw [ha]; ring
  have hne1 : 1 + exp (2 * Real.pi * b⁻¹ * ((x + y) / 2 - μ + modEta b)) ≠ 0 := by
    rw [hc1]; intro h0; apply hd1
    have hm := congrArg (· * lam) h0
    rw [zero_mul] at hm
    calc modUBar b x * modUBar b y - lam =
          -((1 - modUBar b x * modUBar b y * lam⁻¹) * lam) := by
          field_simp [hlam0]; ring
      _ = 0 := by rw [hm, neg_zero]
  have hne2 : 1 + exp (2 * Real.pi * b⁻¹ * ((x + y) / 2 + μ - modEta b)) ≠ 0 := by
    rwa [hc2]
  have hf1 := faddeevDilog_diff_bInv_mul hbre hbim ((x + y) / 2 - μ + modEta b) hne1
  have hf2 := faddeevDilog_diff_bInv_mul hbre hbim ((x + y) / 2 + μ - modEta b) hne2
  rw [← harg_m1, harg_m2] at hf1
  rw [← harg_p1, harg_p2] at hf2
  rw [hc1] at hf1
  rw [hc2] at hf2
  have hmul : (1 - modUBar b x * modUBar b y * lam) *
      ((1 - modUBar b x * modUBar b y * lam⁻¹) / (1 - modUBar b x * modUBar b y * lam)) =
      (modUBar b x * modUBar b y - lam) * (-lam⁻¹) := by
    rw [← mul_div_assoc, div_eq_iff hd2]
    field_simp [hlam0]; dsimp only [lam]; ring
  rw [modV_def, modV_def, hpre, hf1, hf2,
    show (x - (y - I * b⁻¹)) / 2 = (x + I * b⁻¹ - y) / 2 by ring]
  set P := (modPhi b μ)⁻¹ * exp (2 * Real.pi * I * (μ - modEta b) * x)
  set F := faddeevDilog b ((x + I * b⁻¹ - y) / 2 - μ + modEta b) /
    faddeevDilog b ((x + I * b⁻¹ - y) / 2 + μ - modEta b)
  set G := faddeevDilog b ((x + I * b⁻¹ + y) / 2 - μ + modEta b) /
    faddeevDilog b ((x + I * b⁻¹ + y) / 2 + μ - modEta b)
  have hdiv :
      ((1 - modUBar b x * modUBar b y * lam⁻¹) *
          faddeevDilog b ((x + I * b⁻¹ + y) / 2 - μ + modEta b)) /
        ((1 - modUBar b x * modUBar b y * lam) *
          faddeevDilog b ((x + I * b⁻¹ + y) / 2 + μ - modEta b)) =
      ((1 - modUBar b x * modUBar b y * lam⁻¹) / (1 - modUBar b x * modUBar b y * lam)) * G :=
    (div_mul_div_comm _ _ _ _).symm
  rw [hdiv]
  calc (1 - modUBar b x * modUBar b y * lam) *
        (P * F * ((1 - modUBar b x * modUBar b y * lam⁻¹) /
          (1 - modUBar b x * modUBar b y * lam) * G))
      = ((1 - modUBar b x * modUBar b y * lam) *
          ((1 - modUBar b x * modUBar b y * lam⁻¹) /
            (1 - modUBar b x * modUBar b y * lam))) * (P * F * G) := by ring
    _ = ((modUBar b x * modUBar b y - lam) * (-lam⁻¹)) * (P * F * G) := by rw [hmul]
    _ = _ := by ring

/-- Dual `SatisfiesVReq` on `modLatticeBar b x₀` with parameters $\overline{q} =
\exp(-i\pi b^{-2})$, $\mu_1 = e^{-2\pi b^{-1} \mu}$, $\mu_2 = 1$, $(A, B) = (1, -1)$. -/
theorem modV_satisfiesVReqBar {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x₀ : ℂ)
    (hd1 : ∀ m n : ℤ,
      (modLatticeBar b x₀ m : ℂ) -
        (modLatticeBar b x₀ n : ℂ) * (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0)
    (hd1' : ∀ m n : ℤ,
      (modLatticeBar b x₀ n : ℂ) -
        (modLatticeBar b x₀ m : ℂ) * (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0)
    (hd2 : ∀ m n : ℤ,
      (modLatticeBar b x₀ m : ℂ) * (modLatticeBar b x₀ n : ℂ) -
        modQBar b * exp (2 * Real.pi * b⁻¹ * μ) ≠ 0)
    (hd2' : ∀ m n : ℤ,
      1 - (modLatticeBar b x₀ m : ℂ) * (modLatticeBar b x₀ n : ℂ) *
        (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0) :
    SatisfiesVReq (Units.mk0 (modQBar b) (modQBar_ne_zero b))
      (Units.mk0 (exp (-2 * Real.pi * b⁻¹ * μ)) (exp_ne_zero _)) 1 (modLatticeBar b x₀)
      (fun _ => 1) (fun _ => -1)
      (fun m n => modV b μ (x₀ - (m : ℂ) * I * b⁻¹) (x₀ - (n : ℂ) * I * b⁻¹)) := by
  have hlam : (Units.mk0 (modQBar b) (modQBar_ne_zero b) : ℂ) * ((1 : ℂˣ) : ℂ) /
      ((Units.mk0 (exp (-2 * Real.pi * b⁻¹ * μ)) (exp_ne_zero _) : ℂˣ) : ℂ) =
      modQBar b * exp (2 * Real.pi * b⁻¹ * μ) := by
    rw [Units.val_mk0, Units.val_mk0, Units.val_one, mul_one, div_eq_mul_inv, ← exp_neg]
    congr 2; ring
  refine ⟨fun m n => ?_, fun m n => ?_⟩
  · have h := modV_shift_bar_req1 hbre hbim μ (x₀ - (m : ℂ) * I * b⁻¹)
      (x₀ - (n : ℂ) * I * b⁻¹) (by simpa only [modLatticeBar_val] using hd1 m n)
      (by simpa only [modLatticeBar_val] using hd1' m n)
    simp only [hlam, modLatticeBar_val]
    rw [show x₀ - ((m - 1 : ℤ) : ℂ) * I * b⁻¹ = (x₀ - (m : ℂ) * I * b⁻¹) + I * b⁻¹ by
        push_cast; ring,
      show x₀ - ((n - 1 : ℤ) : ℂ) * I * b⁻¹ = (x₀ - (n : ℂ) * I * b⁻¹) + I * b⁻¹ by
        push_cast; ring]
    simpa [sub_eq_add_neg] using h
  · have h := modV_shift_bar_req2 hbre hbim μ (x₀ - (m : ℂ) * I * b⁻¹)
      (x₀ - (n : ℂ) * I * b⁻¹) (by simpa only [modLatticeBar_val] using hd2 m n)
      (by simpa only [modLatticeBar_val] using hd2' m n)
    simp only [hlam, modLatticeBar_val]
    rw [show x₀ - ((m - 1 : ℤ) : ℂ) * I * b⁻¹ = (x₀ - (m : ℂ) * I * b⁻¹) + I * b⁻¹ by
        push_cast; ring,
      show x₀ - ((n + 1 : ℤ) : ℂ) * I * b⁻¹ = (x₀ - (n : ℂ) * I * b⁻¹) - I * b⁻¹ by
        push_cast; ring]
    linear_combination -h

/-- Dual matrix-element intertwining `VIntertwines` for `modV` on `modLatticeBar b x₀`. -/
theorem modV_vIntertwines_bar {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x₀ : ℂ)
    (hbr : ∀ m : ℤ, qBracket (modLatticeBar b x₀ m : ℂ) ≠ 0)
    (hd1 : ∀ m n : ℤ,
      (modLatticeBar b x₀ m : ℂ) -
        (modLatticeBar b x₀ n : ℂ) * (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0)
    (hd1' : ∀ m n : ℤ,
      (modLatticeBar b x₀ n : ℂ) -
        (modLatticeBar b x₀ m : ℂ) * (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0)
    (hd2 : ∀ m n : ℤ,
      (modLatticeBar b x₀ m : ℂ) * (modLatticeBar b x₀ n : ℂ) -
        modQBar b * exp (2 * Real.pi * b⁻¹ * μ) ≠ 0)
    (hd2' : ∀ m n : ℤ,
      1 - (modLatticeBar b x₀ m : ℂ) * (modLatticeBar b x₀ n : ℂ) *
        (modQBar b * exp (2 * Real.pi * b⁻¹ * μ)) ≠ 0) :
    VIntertwines (Units.mk0 (modQBar b) (modQBar_ne_zero b))
      (Units.mk0 (exp (-2 * Real.pi * b⁻¹ * μ)) (exp_ne_zero _)) 1 (modLatticeBar b x₀)
      (fun _ => 1) (fun _ => -1)
      (fun m n => modV b μ (x₀ - (m : ℂ) * I * b⁻¹) (x₀ - (n : ℂ) * I * b⁻¹)) := by
  have hlam : (Units.mk0 (modQBar b) (modQBar_ne_zero b) : ℂ) * ((1 : ℂˣ) : ℂ) /
      ((Units.mk0 (exp (-2 * Real.pi * b⁻¹ * μ)) (exp_ne_zero _) : ℂˣ) : ℂ) =
      modQBar b * exp (2 * Real.pi * b⁻¹ * μ) := by
    rw [Units.val_mk0, Units.val_mk0, Units.val_one, mul_one, div_eq_mul_inv, ← exp_neg]
    congr 2; ring
  exact vIntertwines_of_req (modLatticeBar_step b x₀) hbr (fun _ => one_ne_zero)
    (fun _ => neg_ne_zero.mpr one_ne_zero)
    (fun m n => by rw [hlam]; simpa only [modLatticeBar_val] using hd1' m n)
    (fun m n => by rw [hlam]; simpa only [modLatticeBar_val] using hd2' m n)
    (modV_satisfiesVReqBar hbre hbim μ x₀ hd1 hd1' hd2 hd2')

/-- Partner weight $\overline{V}_\mu(x, y) = V_{\eta - \mu}(x, y)$ (eq. 6.28) inherits the
primary shift recursion `SatisfiesVReq` along `modLattice b x₀`. -/
theorem modVBar_satisfiesVReq {b : ℂ} (hbre : 0 < b.re) (hbim : 0 < b.im) (μ x₀ : ℂ)
    (hd1 : ∀ m n : ℤ,
      (modLattice b x₀ m : ℂ) -
        (modLattice b x₀ n : ℂ) * (modQ b * exp (-2 * Real.pi * b * (modEta b - μ))) ≠ 0)
    (hd2 : ∀ m n : ℤ,
      (modLattice b x₀ m : ℂ) * (modLattice b x₀ n : ℂ) -
        modQ b * exp (-2 * Real.pi * b * (modEta b - μ)) ≠ 0) :
    SatisfiesVReq (Units.mk0 (modQ b) (modQ_ne_zero b))
      (Units.mk0 (exp (2 * Real.pi * b * (modEta b - μ))) (exp_ne_zero _)) 1 (modLattice b x₀)
      (fun _ => 1) (fun _ => -1)
      (fun m n => modVBar b μ (x₀ + (m : ℂ) * I * b) (x₀ + (n : ℂ) * I * b)) :=
  modV_satisfiesVReq hbre hbim (modEta b - μ) x₀ hd1 hd2

private lemma faddeevDilog_half_eta_ne_zero (s : ℝ) (hs : s = 1 ∨ s = -1) :
    faddeevDilog (1 + I) ((s : ℂ) * modEta (1 + I) / 2) ≠ 0 := by
  have hb : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hbre : (0 : ℝ) < (1 + I : ℂ).re := by simp
  have hbim : (0 : ℝ) < (1 + I : ℂ).im := by simp
  have hbinv : (1 + I : ℂ)⁻¹ = (1 - I) / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff hb two_ne_zero]; linear_combination I_sq
  have heta : modEta (1 + I) = (-1 + 3 * I) / 4 := by
    rw [modEta_def, hbinv]; ring_nf; simp only [I_sq]; ring
  have heta_b : modEta (1 + I) * (1 + I) = (-2 + I) / 2 := by
    rw [heta]; ring_nf; simp only [I_sq]; ring
  have heta_bi : modEta (1 + I) / (1 + I) = (1 + 2 * I) / 4 := by
    rw [div_eq_mul_inv, heta, hbinv]; ring_nf; simp only [I_sq]; ring
  have hnum_lt : ‖exp (2 * Real.pi * ((s : ℂ) * modEta (1 + I) / 2 + modEta (1 + I)) *
      (1 + I))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (2 * Real.pi * ((s : ℂ) * modEta (1 + I) / 2 + modEta (1 + I)) *
        (1 + I)).re = -(2 + s) * Real.pi := by
      have hm : 2 * Real.pi * ((s : ℂ) * modEta (1 + I) / 2 + modEta (1 + I)) * (1 + I) =
          ((s + 2 : ℝ) : ℂ) * (Real.pi : ℂ) * (modEta (1 + I) * (1 + I)) := by
        push_cast; ring
      rw [hm, heta_b, show ((s + 2 : ℝ) : ℂ) * (Real.pi : ℂ) * ((-2 + I) / 2) =
          ((((s + 2) * Real.pi * (-1 : ℝ)) : ℝ) : ℂ) +
            ((((s + 2) * Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
        add_re, ofReal_re, mul_I_re, ofReal_im]
      ring
    rw [hre]
    rcases hs with rfl | rfl <;> linarith [Real.pi_pos]
  have hden_lt : ‖exp (2 * Real.pi * ((s : ℂ) * modEta (1 + I) / 2 - modEta (1 + I)) /
      (1 + I))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have hre : (2 * Real.pi * ((s : ℂ) * modEta (1 + I) / 2 - modEta (1 + I)) /
        (1 + I)).re = (s - 2) * Real.pi / 4 := by
      have hm : 2 * Real.pi * ((s : ℂ) * modEta (1 + I) / 2 - modEta (1 + I)) / (1 + I) =
          ((s - 2 : ℝ) : ℂ) * (Real.pi : ℂ) * (modEta (1 + I) / (1 + I)) := by
        push_cast; ring
      rw [hm, heta_bi, show ((s - 2 : ℝ) : ℂ) * (Real.pi : ℂ) * ((1 + 2 * I) / 4) =
          ((((s - 2) * Real.pi / 4 : ℝ) : ℂ)) +
            ((((s - 2) * Real.pi / 2 : ℝ) : ℂ)) * I by push_cast; ring,
        add_re, ofReal_re, mul_I_re, ofReal_im]
      ring
    rw [hre]
    rcases hs with rfl | rfl <;> linarith [Real.pi_pos]
  rw [faddeevDilog_def, faddeevDilogNum_def, faddeevDilogDen_def]
  exact div_ne_zero
    (qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQ_sq_lt_one hbre hbim) hnum_lt)
    (qPochhammerInf_ne_zero_of_norm_lt_one (norm_modQBar_sq_lt_one hbre hbim) hden_lt)

/-- Non-vacuity of `modPhi` and `modV`: at $b = 1 + i$ and $\mu = \eta / 2$, both
$\Phi(\mu) \neq 0$ and $V_\mu(0, 0) \neq 0$. -/
theorem modV_modPhi_nonvacuous :
    let b : ℂ := 1 + I
    let μ : ℂ := modEta b / 2
    0 < b.re ∧ 0 < b.im ∧ modPhi b μ ≠ 0 ∧ modV b μ 0 0 ≠ 0 := by
  intro b μ
  have hbre : 0 < b.re := by simp [b]
  have hbim : 0 < b.im := by simp [b]
  have hphi0 : modPhi b μ ≠ 0 := by
    rw [modPhi_def]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero modGamma_ne_zero)
      (modPhiZeroSq_ne_zero b)) (exp_ne_zero _)) ?_
    rw [show modEta b - 2 * μ = 0 by dsimp [μ]; ring]
    exact faddeevDilog_zero_ne_zero hbre hbim
  have hp := faddeevDilog_half_eta_ne_zero 1 (Or.inl rfl)
  have hm := faddeevDilog_half_eta_ne_zero (-1) (Or.inr rfl)
  have hv0 : modV b μ 0 0 ≠ 0 := by
    rw [modV_def]
    have ha1 : (0 - 0 : ℂ) / 2 - μ + modEta b = ((1 : ℝ) : ℂ) * modEta (1 + I) / 2 := by
      dsimp only [μ, b]; push_cast; ring
    have ha2 : (0 - 0 : ℂ) / 2 + μ - modEta b = ((-1 : ℝ) : ℂ) * modEta (1 + I) / 2 := by
      dsimp only [μ, b]; push_cast; ring
    have ha3 : (0 + 0 : ℂ) / 2 - μ + modEta b = ((1 : ℝ) : ℂ) * modEta (1 + I) / 2 := by
      dsimp only [μ, b]; push_cast; ring
    have ha4 : (0 + 0 : ℂ) / 2 + μ - modEta b = ((-1 : ℝ) : ℂ) * modEta (1 + I) / 2 := by
      dsimp only [μ, b]; push_cast; ring
    rw [ha1, ha2, ha3, ha4]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hphi0) (exp_ne_zero _))
      (div_ne_zero hp hm)) (div_ne_zero hp hm)
  exact ⟨hbre, hbim, hphi0, hv0⟩

end ShiftEquations

end Papers.arxiv_2508_12537
