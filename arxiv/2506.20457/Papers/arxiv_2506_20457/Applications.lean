module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Jalili, "A Novel Homotopy
   Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and
   Comparative Analysis", arXiv:2506.20457, https://arxiv.org/abs/2506.20457. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20457.Polynomials
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonlinear Fractional PDE Applications of HPSTM and ADM

Formalization of Section 3 (`Numerical Results`, Examples 1–3) of Maryam Jalili, *A Novel Homotopy
Perturbation Sumudu Transform Method for Nonlinear Fractional PDEs: Applications and Comparative
Analysis*, `arXiv:2506.20457v2`. Each HPSTM / ADM recurrence step
$u_{n+1}(x, t) = S^{-1}\{u^\alpha S[H_n(u)]\}$ is formalized via
`MeasureTheory.riemannLiouvilleIntegral` and linked to `adomianPoly` from
`Papers.arxiv_2506_20457.Polynomials`.

## Main declarations

* **Example 1 — Nonlinear Fractional Porous Medium PDE** (Section 3, Example 1):
  `porousMediumInit`, `porousMediumTerm1`, `porousMediumApprox`,
  `riemannLiouvilleIntegral_porousMedium_H0`, `riemannLiouvilleIntegral_porousMedium_H1`,
  `porousMediumApprox_zero`, `porousMediumApprox_solves_caputoPDE`, `porousMediumApprox_one`,
  `porousMediumApprox_one_solves_classicalPDE`.
* **Example 2 — Nonlinear Fractional Heat Transfer PDE** (Section 3, Example 2):
  `heatTransferDenom`, `heatTransferDenom_pos`, `heatTransferInit`,
  `heatTransferCoeff0`–`heatTransferCoeff3`, `heatTransferApprox3`, `heatTransfer_step1`–
  `heatTransfer_step3`, `heatTransferApprox3_one`.
* **Example 3 — Nonlinear Fractional Fisher PDE** (Section 3, Example 3):
  `fisherInit`, `fisherExactWave`, `fisherCoeff0`–`fisherCoeff3`, `fisherApprox3`,
  `fisher_step1`–`fisher_step3`, `fisherApprox3_one`, `fisherExactWave_solves_classicalPDE`.
-/

@[expose] public section

open scoped ContDiff Topology

namespace Papers.arxiv_2506_20457

/-! ### Private Calculus and Fractional Integration Helpers -/

private lemma hasDerivAt_num {f : ℝ → ℝ} {f' : ℝ} (x : ℝ) (h : HasDerivAt f f' x) (g' : ℝ)
    (hd : f' = g') : HasDerivAt f g' x := hd ▸ h

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x)
    (hf : ∀ y, g y = f y) (hd : f' = g') : HasDerivAt g g' x := by
  rw [show g = f from funext hf, ← hd]; exact h

private lemma hasDerivAt_div_pow {f g : ℝ → ℝ} {f' g' h' : ℝ} (k : ℕ) (x : ℝ)
    (hf : HasDerivAt f f' x) (hg : HasDerivAt (fun y ↦ g y ^ k) g' x) (hne : g x ≠ 0)
    (heq : (f' * g x ^ k - f x * g') / (g x ^ k) ^ 2 = h') :
    HasDerivAt (fun y ↦ f y / g y ^ k) h' x :=
  (hf.div hg (pow_ne_zero k hne)).congr_deriv heq

private lemma deriv2_mul_const_right {f f' : ℝ → ℝ} (hf1 : ∀ y, HasDerivAt f (f' y) y)
    {f'' : ℝ} (x c : ℝ) (hf2 : HasDerivAt (deriv f) f'' x) :
    deriv (deriv fun y ↦ f y * c) x = deriv (deriv f) x * c := by
  have h1 : (deriv fun y ↦ f y * c) = fun y ↦ deriv f y * c :=
    funext fun y ↦ by rw [((hf1 y).mul_const c).deriv, (hf1 y).deriv]
  rw [h1, (hf2.mul_const c).deriv, hf2.deriv]

private lemma gamma_two : Real.Gamma (1 + 1) = 1 := by
  rw [show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private lemma gamma_three : Real.Gamma (2 * 1 + 1) = 2 := by
  rw [show (2 : ℝ) * 1 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private lemma gamma_four : Real.Gamma (3 * 1 + 1) = 6 := by
  rw [show (3 : ℝ) * 1 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

private lemma riemannLiouvilleIntegrable_rpow_div_gamma {α t : ℝ} (hα : 0 < α) (k : ℕ) (c : ℝ) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0
      (fun s ↦ c * (s ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1))) t :=
  MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα <| continuousOn_const.mul
    ((continuousOn_id.rpow_const fun _ _ ↦
      Or.inr (mul_nonneg (Nat.cast_nonneg k) hα.le)).div_const _)

private lemma riemannLiouvilleIntegrable_rpow_div_gamma_sq {α t : ℝ} (hα : 0 < α) (c : ℝ) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0
      (fun s ↦ c * (s ^ α / Real.Gamma (α + 1)) ^ 2) t :=
  MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα <| continuousOn_const.mul
    (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le).div_const _).pow 2)

private lemma riemannLiouvilleIntegral_rpow_div_gamma {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (k : ℕ) (c : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ c * (s ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1))) t =
      c * (t ^ (((k + 1 : ℕ) : ℝ) * α) / Real.Gamma (((k + 1 : ℕ) : ℝ) * α + 1)) := by
  have hk0 : 0 ≤ (k : ℝ) * α := mul_nonneg (Nat.cast_nonneg k) hα.le
  have hGk : Real.Gamma ((k : ℝ) * α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hfun : (fun s : ℝ ↦ c * (s ^ ((k : ℝ) * α) / Real.Gamma ((k : ℝ) * α + 1))) =
      (c / Real.Gamma ((k : ℝ) * α + 1)) • fun s : ℝ ↦ (s - 0) ^ ((k : ℝ) * α) := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, sub_zero]; ring
  rw [hfun, MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα (by linarith) ht, sub_zero, smul_eq_mul,
    show α + (k : ℝ) * α = ((k + 1 : ℕ) : ℝ) * α by push_cast; ring]
  field_simp [hGk]

private lemma riemannLiouvilleIntegral_rpow_div_gamma_sq {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (c : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ c * (s ^ α / Real.Gamma (α + 1)) ^ 2) t =
      c * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1) ^ 2) *
        (t ^ (3 * α) / Real.Gamma (3 * α + 1)) := by
  have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ c * (s ^ α / Real.Gamma (α + 1)) ^ 2) t =
      MeasureTheory.riemannLiouvilleIntegral α 0
        ((c / Real.Gamma (α + 1) ^ 2) • fun s : ℝ ↦ (s - 0) ^ (2 * α)) t :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, sub_zero, show 2 * α = α + α by ring,
        Real.rpow_add hs.1]
      ring
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα (by linarith) ht, sub_zero, smul_eq_mul,
    show α + 2 * α = 3 * α by ring]
  field_simp [hG1]

private lemma riemannLiouvilleIntegral_step3_combo {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (a b : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      ((fun s : ℝ ↦ a * (s ^ ((2 : ℕ) * α) / Real.Gamma ((2 : ℕ) * α + 1))) +
        (fun s : ℝ ↦ b * (s ^ α / Real.Gamma (α + 1)) ^ 2)) t =
      (a + b * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1) ^ 2)) *
        (t ^ (3 * α) / Real.Gamma (3 * α + 1)) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_add (riemannLiouvilleIntegrable_rpow_div_gamma hα 2 a)
      (riemannLiouvilleIntegrable_rpow_div_gamma_sq hα b),
    riemannLiouvilleIntegral_rpow_div_gamma hα ht 2 a,
    riemannLiouvilleIntegral_rpow_div_gamma_sq hα ht b]
  norm_num; ring

/-! ### Example 1: Nonlinear Fractional Porous Medium PDE -/

section PorousMedium

/-- Initial condition $u(x, 0) = x$ for the nonlinear fractional porous medium PDE
(Section 3, Example 1). -/
def porousMediumInit (x : ℝ) : ℝ := x

/-- First-order HPSTM / ADM correction $u_1(x, t) = t^\alpha / \Gamma(\alpha + 1)$ for the
nonlinear fractional porous medium PDE. -/
noncomputable def porousMediumTerm1 (α _x t : ℝ) : ℝ := t ^ α / Real.Gamma (α + 1)

/-- Closed-form HPSTM / ADM solution $u(x, t) = x + t^\alpha / \Gamma(\alpha + 1)$ of the
nonlinear fractional porous medium PDE $D_t^\alpha u = (u u_x)_x$ with $u(x, 0) = x$. -/
noncomputable def porousMediumApprox (α x t : ℝ) : ℝ := x + t ^ α / Real.Gamma (α + 1)

theorem porousMediumInit_def (x : ℝ) : porousMediumInit x = x := rfl
theorem porousMediumTerm1_def (α x t : ℝ) : porousMediumTerm1 α x t = t ^ α / Real.Gamma (α + 1) :=
  rfl
theorem porousMediumApprox_def (α x t : ℝ) :
    porousMediumApprox α x t = x + t ^ α / Real.Gamma (α + 1) := rfl

/-- Initial condition check: for $\alpha > 0$, `porousMediumApprox α x 0 = x`. -/
@[simp]
theorem porousMediumApprox_zero {α : ℝ} (hα : 0 < α) (x : ℝ) : porousMediumApprox α x 0 = x := by
  simp [porousMediumApprox_def, Real.zero_rpow hα.ne']

/-- He's polynomials $H_0(u) = u_0 u_{0x}$ and $H_1(u) = u_0 u_{1x} + u_1 u_{0x}$ from
Section 3, Example 1 expressed via `adomianPoly` on spatial jets. -/
theorem porousMedium_hePoly_zero_one (u : ℕ → ℝ → ℝ) (x : ℝ) :
    adomianPoly (fun p : ℝ × ℝ ↦ p.1 * p.2) (fun k ↦ (u k x, deriv (u k) x)) 0 =
      u 0 x * deriv (u 0) x ∧
    adomianPoly (fun p : ℝ × ℝ ↦ p.1 * p.2) (fun k ↦ (u k x, deriv (u k) x)) 1 =
      u 0 x * deriv (u 1) x + u 1 x * deriv (u 0) x :=
  ⟨adomianPoly_mul_zero _ _, adomianPoly_mul_one _ _⟩

/-- Zeroth HPSTM / ADM recurrence step for Example 1 (Section 3):
since $\partial_x(u_0 u_{0x}) = 1$, applying $J_{0^+}^\alpha$ yields
$u_1(x, t) = t^\alpha / \Gamma(\alpha + 1)$. -/
theorem riemannLiouvilleIntegral_porousMedium_H0 {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (x : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun _ ↦ deriv (fun y ↦ porousMediumInit y * deriv porousMediumInit y) x) t =
      porousMediumTerm1 α x t := by
  have hd0 : deriv porousMediumInit = fun _ : ℝ ↦ (1 : ℝ) := funext fun y ↦ (hasDerivAt_id y).deriv
  have hd1 : deriv (fun y : ℝ ↦ porousMediumInit y * deriv porousMediumInit y) x = 1 := by
    rw [hd0]; simp [porousMediumInit_def]
  simp_rw [hd1]
  rw [MeasureTheory.riemannLiouvilleIntegral_const hα ht, sub_zero, smul_eq_mul, mul_one,
    porousMediumTerm1_def]

/-- First-order HPSTM / ADM recurrence step for Example 1 (Section 3): since $u_1(x, s)$ is
spatially constant, $\partial_x(u_0 u_{1x} + u_1 u_{0x}) = 0$, so $u_2(x, t) = 0$. -/
theorem riemannLiouvilleIntegral_porousMedium_H1 (α x t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ deriv (fun y ↦
        porousMediumInit y * deriv (fun z ↦ porousMediumTerm1 α z s) y +
          porousMediumTerm1 α y s * deriv porousMediumInit y) x) t = 0 := by
  have hd0 : deriv porousMediumInit = fun _ : ℝ ↦ (1 : ℝ) := funext fun y ↦ (hasDerivAt_id y).deriv
  have hd1 : ∀ s : ℝ, deriv (fun z : ℝ ↦ porousMediumTerm1 α z s) = fun _ : ℝ ↦ (0 : ℝ) :=
    fun s ↦ funext fun y ↦ deriv_const y _
  have hzero : (fun s : ℝ ↦ deriv (fun y ↦
      porousMediumInit y * deriv (fun z ↦ porousMediumTerm1 α z s) y +
        porousMediumTerm1 α y s * deriv porousMediumInit y) x) = 0 := by
    ext s; rw [hd0, hd1 s]; simp only [Pi.zero_apply, mul_zero, zero_add, mul_one]
    exact deriv_const x _
  rw [hzero, MeasureTheory.riemannLiouvilleIntegral_zero]

/-- Exact Caputo PDE verification for Example 1 (Section 3): for every
$0 < \alpha < 1$, $x \in \mathbb{R}$, and $t > 0$, `porousMediumApprox α x t` satisfies both
${}^C D_{0^+}^\alpha u(x, t) = 1$ and $\partial_x(u(x, t) u_x(x, t)) = 1$. -/
theorem porousMediumApprox_solves_caputoPDE {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : ℝ) (ht : 0 < t) :
    MeasureTheory.caputoDeriv α 0 (porousMediumApprox α x) t = 1 ∧
      deriv (fun y ↦ porousMediumApprox α y t * deriv (fun z ↦ porousMediumApprox α z t) y) x =
        1 := by
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.caputoDeriv_def]
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (deriv (porousMediumApprox α x)) t =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          ((Real.Gamma α)⁻¹ • fun s : ℝ ↦ (s - 0) ^ (α - 1)) t := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hd : HasDerivAt (porousMediumApprox α x)
          (0 + 1 * α * s ^ (α - 1) / Real.Gamma (α + 1)) s :=
        (hasDerivAt_const s x).add (((hasDerivAt_id' s).rpow_const (Or.inl hs.1.ne')).div_const _)
      simp only [hd.deriv, Pi.smul_apply, smul_eq_mul, sub_zero, Real.Gamma_add_one hα0.ne']
      field_simp [hα0.ne', hGα]; ring
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul,
      MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht,
      sub_zero, smul_eq_mul, show α - 1 + 1 = α by ring,
      show 1 - α + (α - 1) + 1 = 1 by ring, show 1 - α + (α - 1) = 0 by ring,
      Real.Gamma_one, div_one, Real.rpow_zero, mul_one, inv_mul_cancel₀ hGα]
  · set c : ℝ := t ^ α / Real.Gamma (α + 1)
    have hdx : ∀ y : ℝ, deriv (fun z ↦ porousMediumApprox α z t) y = 1 := fun y ↦
      (((hasDerivAt_id y).add (hasDerivAt_const y c)).congr_deriv (by ring)).deriv
    simp_rw [hdx]
    exact (hasDerivAt_of_eq ((hasDerivAt_id x).add (hasDerivAt_const x c))
      (fun y ↦ by simp [porousMediumApprox_def, c]) (by ring)).deriv

/-- At $\alpha = 1$, `porousMediumApprox 1 x t` reduces to the exact classical linear traveling
profile $x + t$ (Section 3, Example 1). -/
theorem porousMediumApprox_one (x t : ℝ) : porousMediumApprox 1 x t = x + t := by
  rw [porousMediumApprox_def, Real.rpow_one, gamma_two, div_one]

/-- At $\alpha = 1$, $u(x, t) = x + t$ solves the classical porous medium PDE
$u_t = (u u_x)_x$. -/
theorem porousMediumApprox_one_solves_classicalPDE (x t : ℝ) :
    deriv (porousMediumApprox 1 x) t =
      deriv (fun y ↦ porousMediumApprox 1 y t * deriv (fun z ↦ porousMediumApprox 1 z t) y) x := by
  have hdt : deriv (porousMediumApprox 1 x) t = 1 :=
    (hasDerivAt_of_eq ((hasDerivAt_const t x).add (hasDerivAt_id t))
      (fun s ↦ porousMediumApprox_one x s) (by ring)).deriv
  have hdx : ∀ y : ℝ, deriv (fun z ↦ porousMediumApprox 1 z t) y = 1 := fun y ↦
    (hasDerivAt_of_eq ((hasDerivAt_id y).add (hasDerivAt_const y t))
      (fun z ↦ by simp [porousMediumApprox_one]) (by ring)).deriv
  rw [hdt]; simp_rw [hdx]; symm
  exact (hasDerivAt_of_eq ((hasDerivAt_id x).add (hasDerivAt_const x t))
    (fun y ↦ by simp [porousMediumApprox_one]) (by ring)).deriv

end PorousMedium

/-! ### Example 2: Nonlinear Fractional Heat Transfer PDE -/

section HeatTransfer

/-- Quadratic denominator $D(x) = x^2 + x + 1$ in Example 2. -/
noncomputable def heatTransferDenom (x : ℝ) : ℝ := x ^ 2 + x + 1

/-- Strict positivity $x^2 + x + 1 > 0$ for all $x \in \mathbb{R}$. -/
theorem heatTransferDenom_pos (x : ℝ) : 0 < heatTransferDenom x := by
  unfold heatTransferDenom; nlinarith [sq_nonneg (x + 1 / 2)]

theorem heatTransferDenom_ne_zero (x : ℝ) : heatTransferDenom x ≠ 0 := (heatTransferDenom_pos x).ne'

/-- Initial condition $u(x, 0) = (1 + 2x)/(x^2 + x + 1)$ for the nonlinear fractional heat
transfer PDE (Section 3, Example 2). -/
noncomputable def heatTransferInit (x : ℝ) : ℝ := (1 + 2 * x) / heatTransferDenom x

/-- Zeroth spatial coefficient $c_0(x) = (1 + 2x)/(x^2 + x + 1)$ in Example 2. -/
noncomputable def heatTransferCoeff0 (x : ℝ) : ℝ := (1 + 2 * x) / heatTransferDenom x

/-- First spatial coefficient $c_1(x) = -6(1 + 2x)/(x^2 + x + 1)^2$ in Example 2. -/
noncomputable def heatTransferCoeff1 (x : ℝ) : ℝ := -6 * (1 + 2 * x) / heatTransferDenom x ^ 2

/-- Second spatial coefficient $c_2(x) = 72(1 + 2x)/(x^2 + x + 1)^3$ in Example 2. -/
noncomputable def heatTransferCoeff2 (x : ℝ) : ℝ := 72 * (1 + 2 * x) / heatTransferDenom x ^ 3

/-- Third spatial coefficient $c_3(\alpha, x)$ in Example 2, retaining the exact
$\Gamma(2\alpha + 1)/\Gamma(\alpha + 1)^2$ fractional integral factor from $u_0 u_1^2$. -/
noncomputable def heatTransferCoeff3 (α x : ℝ) : ℝ :=
  (432 * (1 + 2 * x) * (x ^ 2 + x - 2) -
      216 * (1 + 2 * x) ^ 3 * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1) ^ 2)) /
    heatTransferDenom x ^ 5

/-- Four-term HPSTM / ADM series approximation for the nonlinear fractional heat transfer PDE
$D_t^\alpha u = u_{xx} - 2 u^3$ (Section 3, Example 2). -/
noncomputable def heatTransferApprox3 (α x t : ℝ) : ℝ :=
  heatTransferCoeff0 x + heatTransferCoeff1 x * (t ^ α / Real.Gamma (α + 1)) +
    heatTransferCoeff2 x * (t ^ (2 * α) / Real.Gamma (2 * α + 1)) +
    heatTransferCoeff3 α x * (t ^ (3 * α) / Real.Gamma (3 * α + 1))

private lemma hasDerivAt_heatTransferDenom_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ heatTransferDenom y ^ k)
      (k * heatTransferDenom x ^ (k - 1) * (2 * x + 1)) x := by
  have hd : HasDerivAt heatTransferDenom (2 * x + 1) x :=
    hasDerivAt_num x (((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).add (hasDerivAt_const x 1))
      (2 * x + 1) (by dsimp; ring)
  exact hasDerivAt_num x (hd.pow k) _ (by ring)

private lemma hasDerivAt_heatTransferInit (x : ℝ) :
    HasDerivAt heatTransferInit ((-2 * x ^ 2 - 2 * x + 1) / heatTransferDenom x ^ 2) x := by
  have hnum := hasDerivAt_num x ((hasDerivAt_const x (1 : ℝ)).add
    ((hasDerivAt_id x).const_mul (2 : ℝ))) (2 : ℝ) (by ring)
  refine hasDerivAt_of_eq (hasDerivAt_div_pow 1 x hnum (hasDerivAt_heatTransferDenom_pow 1 x)
    (heatTransferDenom_ne_zero x) ?_) (fun y ↦ by simp [heatTransferInit]) rfl
  have hD := heatTransferDenom_ne_zero x
  simp only [Pi.add_apply, id_eq, Nat.cast_one, Nat.sub_self]
  dsimp only [heatTransferDenom] at hD ⊢; field_simp [hD]; ring

private lemma hasDerivAt_deriv_heatTransferInit (x : ℝ) :
    HasDerivAt (deriv heatTransferInit)
      (2 * (1 + 2 * x) * (x ^ 2 + x - 2) / heatTransferDenom x ^ 3) x := by
  have hnum := hasDerivAt_num x ((((hasDerivAt_pow 2 x).const_mul (-2 : ℝ)).sub
    ((hasDerivAt_id x).const_mul (2 : ℝ))).add (hasDerivAt_const x (1 : ℝ))) (-4 * x - 2)
    (by simp; ring)
  refine hasDerivAt_of_eq (hasDerivAt_div_pow 2 x hnum (hasDerivAt_heatTransferDenom_pow 2 x)
    (heatTransferDenom_ne_zero x) ?_) (fun y ↦ (hasDerivAt_heatTransferInit y).deriv) rfl
  have hD := heatTransferDenom_ne_zero x
  simp only [Pi.add_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
  dsimp only [heatTransferDenom] at hD ⊢; field_simp [hD]; ring

private lemma hasDerivAt_heatTransferCoeff1 (x : ℝ) :
    HasDerivAt heatTransferCoeff1 (36 * x * (x + 1) / heatTransferDenom x ^ 3) x := by
  have hnum := hasDerivAt_num x (((hasDerivAt_const x (1 : ℝ)).add
    ((hasDerivAt_id x).const_mul (2 : ℝ))).const_mul (-6 : ℝ)) (-12 : ℝ) (by ring)
  refine hasDerivAt_div_pow 2 x hnum (hasDerivAt_heatTransferDenom_pow 2 x)
    (heatTransferDenom_ne_zero x) ?_
  have hD := heatTransferDenom_ne_zero x
  simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [heatTransferDenom] at hD ⊢
  field_simp [hD]; ring

private lemma hasDerivAt_deriv_heatTransferCoeff1 (x : ℝ) :
    HasDerivAt (deriv heatTransferCoeff1)
      ((1 + 2 * x) * (-72 * x ^ 2 - 72 * x + 36) / heatTransferDenom x ^ 4) x := by
  have hnum := hasDerivAt_num x (((hasDerivAt_id x).const_mul (36 : ℝ)).mul
    ((hasDerivAt_id x).add (hasDerivAt_const x (1 : ℝ)))) (72 * x + 36) (by simp; ring)
  refine hasDerivAt_of_eq (hasDerivAt_div_pow 3 x hnum (hasDerivAt_heatTransferDenom_pow 3 x)
    (heatTransferDenom_ne_zero x) ?_) (fun y ↦ (hasDerivAt_heatTransferCoeff1 y).deriv) rfl
  have hD := heatTransferDenom_ne_zero x
  simp only [Pi.mul_apply, Pi.add_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
  dsimp only [heatTransferDenom] at hD ⊢; field_simp [hD]; ring

private lemma hasDerivAt_heatTransferCoeff2 (x : ℝ) :
    HasDerivAt heatTransferCoeff2
      (72 * (-10 * x ^ 2 - 10 * x - 1) / heatTransferDenom x ^ 4) x := by
  have hnum := hasDerivAt_num x (((hasDerivAt_const x (1 : ℝ)).add
    ((hasDerivAt_id x).const_mul (2 : ℝ))).const_mul (72 : ℝ)) (144 : ℝ) (by ring)
  refine hasDerivAt_div_pow 3 x hnum (hasDerivAt_heatTransferDenom_pow 3 x)
    (heatTransferDenom_ne_zero x) ?_
  have hD := heatTransferDenom_ne_zero x
  simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [heatTransferDenom] at hD ⊢
  field_simp [hD]; ring

private lemma hasDerivAt_deriv_heatTransferCoeff2 (x : ℝ) :
    HasDerivAt (deriv heatTransferCoeff2)
      (432 * (1 + 2 * x) * (5 * x ^ 2 + 5 * x - 1) / heatTransferDenom x ^ 5) x := by
  have hnum := hasDerivAt_num x (((((hasDerivAt_pow 2 x).const_mul (-10 : ℝ)).sub
    ((hasDerivAt_id x).const_mul (10 : ℝ))).sub (hasDerivAt_const x (1 : ℝ))).const_mul
    (72 : ℝ)) (72 * (-20 * x - 10)) (by simp; ring)
  refine hasDerivAt_of_eq (hasDerivAt_div_pow 4 x hnum (hasDerivAt_heatTransferDenom_pow 4 x)
    (heatTransferDenom_ne_zero x) ?_) (fun y ↦ (hasDerivAt_heatTransferCoeff2 y).deriv) rfl
  have hD := heatTransferDenom_ne_zero x
  simp only [Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
  dsimp only [heatTransferDenom] at hD ⊢; field_simp [hD]; ring

/-- Initial condition check for Example 2: for $\alpha > 0$,
`heatTransferApprox3 α x 0 = heatTransferInit x`. -/
@[simp]
theorem heatTransferApprox3_zero {α : ℝ} (hα : 0 < α) (x : ℝ) :
    heatTransferApprox3 α x 0 = heatTransferInit x := by
  simp [heatTransferApprox3, heatTransferCoeff0, heatTransferInit, Real.zero_rpow hα.ne',
    Real.zero_rpow (mul_ne_zero two_ne_zero hα.ne'),
    Real.zero_rpow (mul_ne_zero three_ne_zero hα.ne')]

/-- Cubic Adomian / He polynomials $-2 A_1(u^3) = -6 u_0^2 u_1$ and
$-2 A_2(u^3) = -6 (u_0^2 u_2 + u_0 u_1^2)$ for Example 2. -/
theorem heatTransfer_hePoly_one_two (u : ℕ → ℝ) :
    -2 * adomianPoly (fun z : ℝ ↦ z ^ 3) u 1 = -6 * (u 0 ^ 2 * u 1) ∧
    -2 * adomianPoly (fun z : ℝ ↦ z ^ 3) u 2 = -6 * (u 0 ^ 2 * u 2 + u 0 * u 1 ^ 2) := by
  rw [adomianPoly_cube_one, adomianPoly_cube_two, smul_eq_mul, smul_eq_mul]; constructor <;> ring

/-- First HPSTM / ADM recurrence step for Example 2 (Section 3):
$J_{0^+}^\alpha(u_{0,xx} - 2 u_0^3)(t) = c_1(x)\, t^\alpha / \Gamma(\alpha + 1)$. -/
theorem heatTransfer_step1 {α t : ℝ} (hα : 0 < α) (x : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun _ ↦ deriv (deriv heatTransferInit) x - 2 * heatTransferInit x ^ 3) t =
      heatTransferCoeff1 x * (t ^ α / Real.Gamma (α + 1)) := by
  have hD := heatTransferDenom_ne_zero x
  have hH0 : deriv (deriv heatTransferInit) x - 2 * heatTransferInit x ^ 3 =
      heatTransferCoeff1 x := by
    rw [(hasDerivAt_deriv_heatTransferInit x).deriv]
    unfold heatTransferInit heatTransferCoeff1; field_simp [hD]; dsimp [heatTransferDenom]; ring
  simp_rw [hH0]
  rw [MeasureTheory.riemannLiouvilleIntegral_const hα ht.le, sub_zero, smul_eq_mul, mul_comm]

/-- Second HPSTM / ADM recurrence step for Example 2 (Section 3):
$J_{0^+}^\alpha(u_{1,xx} - 6 u_0^2 u_1)(t) = c_2(x)\, t^{2\alpha} / \Gamma(2\alpha + 1)$. -/
theorem heatTransfer_step2 {α t : ℝ} (hα : 0 < α) (x : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ deriv (deriv (fun y ↦ heatTransferCoeff1 y * (s ^ α / Real.Gamma (α + 1)))) x -
        6 * heatTransferInit x ^ 2 * (heatTransferCoeff1 x * (s ^ α / Real.Gamma (α + 1)))) t =
      heatTransferCoeff2 x * (t ^ (2 * α) / Real.Gamma (2 * α + 1)) := by
  have hD := heatTransferDenom_ne_zero x
  have hH1 : ∀ s : ℝ,
      deriv (deriv (fun y ↦ heatTransferCoeff1 y * (s ^ α / Real.Gamma (α + 1)))) x -
        6 * heatTransferInit x ^ 2 * (heatTransferCoeff1 x * (s ^ α / Real.Gamma (α + 1))) =
      heatTransferCoeff2 x * (s ^ ((1 : ℕ) * α) / Real.Gamma ((1 : ℕ) * α + 1)) := fun s ↦ by
    rw [deriv2_mul_const_right hasDerivAt_heatTransferCoeff1 x _
        (hasDerivAt_deriv_heatTransferCoeff1 x), Nat.cast_one, one_mul, ← mul_assoc (6 * _),
      ← sub_mul]
    congr 1; rw [(hasDerivAt_deriv_heatTransferCoeff1 x).deriv]
    unfold heatTransferInit heatTransferCoeff1 heatTransferCoeff2
    field_simp [hD]; dsimp only [heatTransferDenom]; ring
  simp_rw [hH1]
  simpa using riemannLiouvilleIntegral_rpow_div_gamma hα ht 1 (heatTransferCoeff2 x)

/-- Third HPSTM / ADM recurrence step for Example 2 (Section 3):
$J_{0^+}^\alpha(u_{2,xx} - 6(u_0^2 u_2 + u_0 u_1^2))(t) =
c_3(\alpha, x)\, t^{3\alpha} / \Gamma(3\alpha + 1)$. -/
theorem heatTransfer_step3 {α t : ℝ} (hα : 0 < α) (x : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ deriv (deriv (fun y ↦
          heatTransferCoeff2 y * (s ^ (2 * α) / Real.Gamma (2 * α + 1)))) x -
        6 * (heatTransferInit x ^ 2 *
            (heatTransferCoeff2 x * (s ^ (2 * α) / Real.Gamma (2 * α + 1))) +
          heatTransferInit x * (heatTransferCoeff1 x * (s ^ α / Real.Gamma (α + 1))) ^ 2)) t =
      heatTransferCoeff3 α x * (t ^ (3 * α) / Real.Gamma (3 * α + 1)) := by
  have hD := heatTransferDenom_ne_zero x
  let a : ℝ := 432 * (1 + 2 * x) * (x ^ 2 + x - 2) / heatTransferDenom x ^ 5
  let b : ℝ := -216 * (1 + 2 * x) ^ 3 / heatTransferDenom x ^ 5
  have h1 : deriv (deriv heatTransferCoeff2) x -
      6 * heatTransferInit x ^ 2 * heatTransferCoeff2 x = a := by
    rw [(hasDerivAt_deriv_heatTransferCoeff2 x).deriv]
    simp only [a]; unfold heatTransferInit heatTransferCoeff2; field_simp [hD]; ring
  have h2 : -6 * heatTransferInit x * heatTransferCoeff1 x ^ 2 = b := by
    simp only [b]; unfold heatTransferInit heatTransferCoeff1; field_simp [hD]; ring
  have hsplit : (fun s : ℝ ↦
      deriv (deriv (fun y ↦ heatTransferCoeff2 y * (s ^ (2 * α) / Real.Gamma (2 * α + 1)))) x -
        6 * (heatTransferInit x ^ 2 *
            (heatTransferCoeff2 x * (s ^ (2 * α) / Real.Gamma (2 * α + 1))) +
          heatTransferInit x * (heatTransferCoeff1 x * (s ^ α / Real.Gamma (α + 1))) ^ 2)) =
      (fun s : ℝ ↦ a * (s ^ ((2 : ℕ) * α) / Real.Gamma ((2 : ℕ) * α + 1))) +
        (fun s : ℝ ↦ b * (s ^ α / Real.Gamma (α + 1)) ^ 2) := by
    ext s; rw [Pi.add_apply, deriv2_mul_const_right hasDerivAt_heatTransferCoeff2 x _
      (hasDerivAt_deriv_heatTransferCoeff2 x), ← h1, ← h2]; norm_num; ring
  rw [hsplit, riemannLiouvilleIntegral_step3_combo hα ht a b]; congr 1
  simp only [a, b, heatTransferCoeff3]; ring

/-- Classical specialization at $\alpha = 1$ for Example 2 (Section 3):
`heatTransferApprox3 1 x t` reduces to the exact four-term Taylor polynomial
$\frac{1+2x}{D} - \frac{6(1+2x)}{D^2} t + \frac{36(1+2x)}{D^3} t^2 - \frac{216(1+2x)}{D^4} t^3$
of $(1 + 2x)/(x^2 + x + 1 + 6t)$. -/
theorem heatTransferApprox3_one (x t : ℝ) :
    heatTransferApprox3 1 x t =
      (1 + 2 * x) / heatTransferDenom x - 6 * (1 + 2 * x) / heatTransferDenom x ^ 2 * t +
        36 * (1 + 2 * x) / heatTransferDenom x ^ 3 * t ^ 2 -
        216 * (1 + 2 * x) / heatTransferDenom x ^ 4 * t ^ 3 := by
  have hD := heatTransferDenom_ne_zero x
  unfold heatTransferApprox3 heatTransferCoeff0 heatTransferCoeff1 heatTransferCoeff2
    heatTransferCoeff3
  rw [gamma_two, gamma_three, gamma_four, Real.rpow_one, show (2 : ℝ) * 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast, show (3 : ℝ) * 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hD]; dsimp only [heatTransferDenom]; ring

end HeatTransfer

/-! ### Example 3: Nonlinear Fractional Fisher PDE -/

section Fisher

/-- Initial condition $u(x, 0) = (e^x + 1)^{-2}$ for the nonlinear fractional Fisher PDE
(Section 3, Example 3). -/
noncomputable def fisherInit (x : ℝ) : ℝ := 1 / (Real.exp x + 1) ^ 2

/-- Exact classical traveling-wave solution $u(x, t) = (e^{x - 5t} + 1)^{-2}$ of Fisher's
equation $u_t = u_{xx} + 6 u (1 - u)$ at $\alpha = 1$. -/
noncomputable def fisherExactWave (x t : ℝ) : ℝ := 1 / (Real.exp (x - 5 * t) + 1) ^ 2

/-- Zeroth spatial coefficient $c_0(x) = (e^x + 1)^{-2}$ in Example 3. -/
noncomputable def fisherCoeff0 (x : ℝ) : ℝ := 1 / (Real.exp x + 1) ^ 2

/-- First spatial coefficient $c_1(x) = 10 e^x / (e^x + 1)^3$ in Example 3. -/
noncomputable def fisherCoeff1 (x : ℝ) : ℝ := 10 * Real.exp x / (Real.exp x + 1) ^ 3

/-- Second spatial coefficient $c_2(x) = 50 e^x (-1 + 2 e^x) / (1 + e^x)^4$ in Example 3. -/
noncomputable def fisherCoeff2 (x : ℝ) : ℝ :=
  50 * Real.exp x * (-1 + 2 * Real.exp x) / (1 + Real.exp x) ^ 4

/-- Third spatial coefficient $c_3(\alpha, x)$ in Example 3, retaining the exact
$\Gamma(2\alpha + 1)/\Gamma(\alpha + 1)^2$ fractional integral factor from $-6 u_1^2$. -/
noncomputable def fisherCoeff3 (α x : ℝ) : ℝ :=
  50 * Real.exp x * (5 - 6 * Real.exp x - 15 * Real.exp x ^ 2 + 20 * Real.exp x ^ 3 -
    12 * Real.exp x * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1) ^ 2)) / (1 + Real.exp x) ^ 6

/-- Four-term HPSTM / ADM series approximation for the nonlinear fractional Fisher PDE
$D_t^\alpha u = u_{xx} + 6 u(1 - u)$ (Section 3, Example 3). -/
noncomputable def fisherApprox3 (α x t : ℝ) : ℝ :=
  fisherCoeff0 x + fisherCoeff1 x * (t ^ α / Real.Gamma (α + 1)) +
    fisherCoeff2 x * (t ^ (2 * α) / Real.Gamma (2 * α + 1)) +
    fisherCoeff3 α x * (t ^ (3 * α) / Real.Gamma (3 * α + 1))

private lemma exp_add_one_ne_zero (x : ℝ) : Real.exp x + 1 ≠ 0 := by linarith [Real.exp_pos x]
private lemma one_add_exp_ne_zero (x : ℝ) : 1 + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]

private lemma hasDerivAt_exp_sub_add_one_pow (k : ℕ) (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.exp (y - c) + 1) ^ k)
      (k * (Real.exp (x - c) + 1) ^ (k - 1) * Real.exp (x - c)) x := by
  have harg := hasDerivAt_num x ((hasDerivAt_id x).sub (hasDerivAt_const x c)) (1 : ℝ) (by ring)
  exact hasDerivAt_of_eq ((((Real.hasDerivAt_exp (x - c)).comp x harg).add
    (hasDerivAt_const x (1 : ℝ))).pow k) (fun y ↦ by simp) (by dsimp; ring)

private lemma hasDerivAt_exp_add_one_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.exp y + 1) ^ k)
      (k * (Real.exp x + 1) ^ (k - 1) * Real.exp x) x :=
  hasDerivAt_of_eq (hasDerivAt_exp_sub_add_one_pow k 0 x) (fun y ↦ by simp) (by simp)

private lemma hasDerivAt_one_add_exp_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 + Real.exp y) ^ k)
      (k * (1 + Real.exp x) ^ (k - 1) * Real.exp x) x :=
  hasDerivAt_of_eq (hasDerivAt_exp_add_one_pow k x) (fun y ↦ by ring_nf) (by ring)

private lemma hasDerivAt_fisherInit (x : ℝ) :
    HasDerivAt fisherInit (-2 * Real.exp x / (Real.exp x + 1) ^ 3) x := by
  refine hasDerivAt_div_pow 2 x (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_exp_add_one_pow 2 x)
    (exp_add_one_ne_zero x) ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [exp_add_one_ne_zero x]; ring

private lemma hasDerivAt_deriv_fisherInit (x : ℝ) :
    HasDerivAt (deriv fisherInit) (Real.exp x * (4 * Real.exp x - 2) / (Real.exp x + 1) ^ 4) x := by
  refine hasDerivAt_of_eq (hasDerivAt_div_pow 3 x ((Real.hasDerivAt_exp x).const_mul (-2 : ℝ))
    (hasDerivAt_exp_add_one_pow 3 x) (exp_add_one_ne_zero x) ?_)
    (fun y ↦ (hasDerivAt_fisherInit y).deriv) rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [exp_add_one_ne_zero x]; ring

private lemma hasDerivAt_fisherCoeff1 (x : ℝ) :
    HasDerivAt fisherCoeff1 (10 * Real.exp x * (1 - 2 * Real.exp x) / (Real.exp x + 1) ^ 4) x := by
  refine hasDerivAt_div_pow 3 x ((Real.hasDerivAt_exp x).const_mul (10 : ℝ))
    (hasDerivAt_exp_add_one_pow 3 x) (exp_add_one_ne_zero x) ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [exp_add_one_ne_zero x]; ring

private lemma hasDerivAt_deriv_fisherCoeff1 (x : ℝ) :
    HasDerivAt (deriv fisherCoeff1)
      (10 * Real.exp x * (1 - 7 * Real.exp x + 4 * Real.exp x ^ 2) / (Real.exp x + 1) ^ 5) x := by
  have hnum := hasDerivAt_num x (((Real.hasDerivAt_exp x).const_mul (10 : ℝ)).mul
    ((hasDerivAt_const x (1 : ℝ)).sub ((Real.hasDerivAt_exp x).const_mul (2 : ℝ))))
    (10 * Real.exp x * (1 - 4 * Real.exp x)) (by simp; ring)
  refine hasDerivAt_of_eq (hasDerivAt_div_pow 4 x hnum (hasDerivAt_exp_add_one_pow 4 x)
    (exp_add_one_ne_zero x) ?_) (fun y ↦ (hasDerivAt_fisherCoeff1 y).deriv) rfl
  simp only [Pi.mul_apply, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [exp_add_one_ne_zero x]; ring

private lemma hasDerivAt_fisherCoeff2 (x : ℝ) :
    HasDerivAt fisherCoeff2
      (50 * Real.exp x * (-1 + 7 * Real.exp x - 4 * Real.exp x ^ 2) / (1 + Real.exp x) ^ 5) x := by
  have hnum := hasDerivAt_num x (((Real.hasDerivAt_exp x).const_mul (50 : ℝ)).mul
    ((hasDerivAt_const x (-1 : ℝ)).add ((Real.hasDerivAt_exp x).const_mul (2 : ℝ))))
    (50 * Real.exp x * (-1 + 4 * Real.exp x)) (by simp; ring)
  refine hasDerivAt_div_pow 4 x hnum (hasDerivAt_one_add_exp_pow 4 x) (one_add_exp_ne_zero x) ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [one_add_exp_ne_zero x]; ring

private lemma hasDerivAt_deriv_fisherCoeff2 (x : ℝ) :
    HasDerivAt (deriv fisherCoeff2)
      (50 * Real.exp x * (-1 + 18 * Real.exp x - 33 * Real.exp x ^ 2 + 8 * Real.exp x ^ 3) /
        (1 + Real.exp x) ^ 6) x := by
  have hpoly := hasDerivAt_num x (((hasDerivAt_const x (-1 : ℝ)).add
    ((Real.hasDerivAt_exp x).const_mul (7 : ℝ))).sub
      (((Real.hasDerivAt_exp x).pow 2).const_mul (4 : ℝ)))
    (7 * Real.exp x - 8 * Real.exp x ^ 2) (by simp; ring)
  have hnum := hasDerivAt_num x (((Real.hasDerivAt_exp x).const_mul (50 : ℝ)).mul hpoly)
    (50 * Real.exp x * (-1 + 14 * Real.exp x - 12 * Real.exp x ^ 2)) (by simp; ring)
  refine hasDerivAt_of_eq (hasDerivAt_div_pow 5 x hnum (hasDerivAt_one_add_exp_pow 5 x)
    (one_add_exp_ne_zero x) ?_) (fun y ↦ (hasDerivAt_fisherCoeff2 y).deriv) rfl
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [one_add_exp_ne_zero x]; ring

/-- Initial condition check for Example 3: for $\alpha > 0$,
`fisherApprox3 α x 0 = fisherInit x`. -/
@[simp]
theorem fisherApprox3_zero {α : ℝ} (hα : 0 < α) (x : ℝ) : fisherApprox3 α x 0 = fisherInit x := by
  simp [fisherApprox3, fisherCoeff0, fisherInit, Real.zero_rpow hα.ne',
    Real.zero_rpow (mul_ne_zero two_ne_zero hα.ne'),
    Real.zero_rpow (mul_ne_zero three_ne_zero hα.ne')]

/-- Logistic Adomian / He polynomials $A_1(6u(1-u)) = 6(u_1 - 2 u_0 u_1)$ and
$A_2(6u(1-u)) = 6(u_2 - 2 u_0 u_2 - u_1^2)$ for Example 3. -/
theorem fisher_hePoly_one_two (u : ℕ → ℝ) :
    adomianPoly (fun z : ℝ ↦ (6 : ℝ) • (z * (1 - z))) u 1 = 6 * (u 1 - 2 * u 0 * u 1) ∧
    adomianPoly (fun z : ℝ ↦ (6 : ℝ) • (z * (1 - z))) u 2 =
      6 * (u 2 - 2 * u 0 * u 2 - u 1 ^ 2) := by
  rw [adomianPoly_fisher_one, adomianPoly_fisher_two]; simp only [smul_eq_mul]; constructor <;> ring

/-- First HPSTM / ADM recurrence step for Example 3 (Section 3):
$J_{0^+}^\alpha(u_{0,xx} + 6 u_0(1 - u_0))(t) =
\frac{10 e^x}{(e^x + 1)^3} \frac{t^\alpha}{\Gamma(\alpha + 1)}$. -/
theorem fisher_step1 {α t : ℝ} (hα : 0 < α) (x : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun _ ↦ deriv (deriv fisherInit) x + 6 * fisherInit x * (1 - fisherInit x)) t =
      10 * Real.exp x / (Real.exp x + 1) ^ 3 * (t ^ α / Real.Gamma (α + 1)) := by
  have hE := exp_add_one_ne_zero x
  have hH0 : deriv (deriv fisherInit) x + 6 * fisherInit x * (1 - fisherInit x) =
      fisherCoeff1 x := by
    rw [(hasDerivAt_deriv_fisherInit x).deriv]
    unfold fisherInit fisherCoeff1; field_simp [hE]; ring
  simp_rw [hH0]
  rw [MeasureTheory.riemannLiouvilleIntegral_const hα ht.le, sub_zero, smul_eq_mul, mul_comm,
    fisherCoeff1]

/-- Second HPSTM / ADM recurrence step for Example 3 (Section 3):
$J_{0^+}^\alpha(u_{1,xx} + 6(u_1 - 2 u_0 u_1))(t) =
\frac{50 e^x (-1 + 2 e^x)}{(1 + e^x)^4} \frac{t^{2\alpha}}{\Gamma(2\alpha + 1)}$. -/
theorem fisher_step2 {α t : ℝ} (hα : 0 < α) (x : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ deriv (deriv (fun y ↦ fisherCoeff1 y * (s ^ α / Real.Gamma (α + 1)))) x +
        6 * (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1)) -
          2 * fisherInit x * (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1))))) t =
      50 * Real.exp x * (-1 + 2 * Real.exp x) / (1 + Real.exp x) ^ 4 *
        (t ^ (2 * α) / Real.Gamma (2 * α + 1)) := by
  have hE1 := exp_add_one_ne_zero x; have hE2 := one_add_exp_ne_zero x
  have hH1 : ∀ s : ℝ,
      deriv (deriv (fun y ↦ fisherCoeff1 y * (s ^ α / Real.Gamma (α + 1)))) x +
        6 * (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1)) -
          2 * fisherInit x * (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1)))) =
      fisherCoeff2 x * (s ^ ((1 : ℕ) * α) / Real.Gamma ((1 : ℕ) * α + 1)) := fun s ↦ by
    rw [deriv2_mul_const_right hasDerivAt_fisherCoeff1 x _
        (hasDerivAt_deriv_fisherCoeff1 x), Nat.cast_one, one_mul,
      show deriv (deriv fisherCoeff1) x * (s ^ α / Real.Gamma (α + 1)) +
          6 * (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1)) -
            2 * fisherInit x * (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1)))) =
        (deriv (deriv fisherCoeff1) x + 6 * (fisherCoeff1 x - 2 * fisherInit x * fisherCoeff1 x)) *
          (s ^ α / Real.Gamma (α + 1)) by ring]
    congr 1; rw [(hasDerivAt_deriv_fisherCoeff1 x).deriv]
    unfold fisherInit fisherCoeff1 fisherCoeff2; field_simp [hE1, hE2]; ring
  simp_rw [hH1]
  simpa [fisherCoeff2] using riemannLiouvilleIntegral_rpow_div_gamma hα ht 1 (fisherCoeff2 x)

/-- Third HPSTM / ADM recurrence step for Example 3 (Section 3):
$J_{0^+}^\alpha(u_{2,xx} + 6(u_2 - 2 u_0 u_2 - u_1^2))(t) =
c_3(\alpha, x)\, t^{3\alpha} / \Gamma(3\alpha + 1)$. -/
theorem fisher_step3 {α t : ℝ} (hα : 0 < α) (x : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral α 0
      (fun s ↦ deriv (deriv (fun y ↦
          fisherCoeff2 y * (s ^ (2 * α) / Real.Gamma (2 * α + 1)))) x +
        6 * (fisherCoeff2 x * (s ^ (2 * α) / Real.Gamma (2 * α + 1)) -
          2 * fisherInit x * (fisherCoeff2 x * (s ^ (2 * α) / Real.Gamma (2 * α + 1))) -
          (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1))) ^ 2)) t =
      fisherCoeff3 α x * (t ^ (3 * α) / Real.Gamma (3 * α + 1)) := by
  have hE1 := exp_add_one_ne_zero x; have hE2 := one_add_exp_ne_zero x
  let a : ℝ := 50 * Real.exp x *
    (5 - 6 * Real.exp x - 15 * Real.exp x ^ 2 + 20 * Real.exp x ^ 3) / (1 + Real.exp x) ^ 6
  let b : ℝ := -600 * Real.exp x ^ 2 / (1 + Real.exp x) ^ 6
  have h1 : deriv (deriv fisherCoeff2) x +
      6 * (fisherCoeff2 x - 2 * fisherInit x * fisherCoeff2 x) = a := by
    rw [(hasDerivAt_deriv_fisherCoeff2 x).deriv]
    simp only [a]; unfold fisherInit fisherCoeff2; field_simp [hE1, hE2]; ring
  have h2 : -6 * fisherCoeff1 x ^ 2 = b := by
    simp only [b]; unfold fisherCoeff1; field_simp [hE1, hE2]; ring
  have hsplit : (fun s : ℝ ↦
      deriv (deriv (fun y ↦ fisherCoeff2 y * (s ^ (2 * α) / Real.Gamma (2 * α + 1)))) x +
        6 * (fisherCoeff2 x * (s ^ (2 * α) / Real.Gamma (2 * α + 1)) -
          2 * fisherInit x * (fisherCoeff2 x * (s ^ (2 * α) / Real.Gamma (2 * α + 1))) -
          (fisherCoeff1 x * (s ^ α / Real.Gamma (α + 1))) ^ 2)) =
      (fun s : ℝ ↦ a * (s ^ ((2 : ℕ) * α) / Real.Gamma ((2 : ℕ) * α + 1))) +
        (fun s : ℝ ↦ b * (s ^ α / Real.Gamma (α + 1)) ^ 2) := by
    ext s; rw [Pi.add_apply, deriv2_mul_const_right hasDerivAt_fisherCoeff2 x _
      (hasDerivAt_deriv_fisherCoeff2 x), ← h1, ← h2]; norm_num; ring
  rw [hsplit, riemannLiouvilleIntegral_step3_combo hα ht a b]; congr 1
  simp only [a, b, fisherCoeff3]; ring

/-- Classical specialization at $\alpha = 1$ for Example 3 (Section 3):
`fisherApprox3 1 x t` reduces to the exact four-term Taylor polynomial in $t$ of the traveling
wave $(e^{x - 5t} + 1)^{-2}$. -/
theorem fisherApprox3_one (x t : ℝ) :
    fisherApprox3 1 x t = 1 / (Real.exp x + 1) ^ 2 + 10 * Real.exp x / (Real.exp x + 1) ^ 3 * t +
      25 * Real.exp x * (-1 + 2 * Real.exp x) / (1 + Real.exp x) ^ 4 * t ^ 2 +
      125 * Real.exp x * (1 - 7 * Real.exp x + 4 * Real.exp x ^ 2) /
        (3 * (1 + Real.exp x) ^ 5) * t ^ 3 := by
  have hE1 := exp_add_one_ne_zero x; have hE2 := one_add_exp_ne_zero x
  unfold fisherApprox3 fisherCoeff0 fisherCoeff1 fisherCoeff2 fisherCoeff3
  rw [gamma_two, gamma_three, gamma_four, Real.rpow_one, show (2 : ℝ) * 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast, show (3 : ℝ) * 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp [hE1, hE2]; ring

/-- Exact traveling-wave verification at $\alpha = 1$ for Example 3:
$u(x, t) = (e^{x - 5t} + 1)^{-2}$ satisfies the initial condition $u(x, 0) = (e^x + 1)^{-2}$ and
solves the classical Fisher PDE $u_t = u_{xx} + 6 u(1 - u)$ for all $x, t \in \mathbb{R}$. -/
theorem fisherExactWave_solves_classicalPDE (x t : ℝ) :
    fisherExactWave x 0 = fisherInit x ∧ deriv (fisherExactWave x) t =
      deriv (deriv (fun y ↦ fisherExactWave y t)) x +
        6 * fisherExactWave x t * (1 - fisherExactWave x t) := by
  refine ⟨by simp [fisherExactWave, fisherInit], ?_⟩
  have hE := exp_add_one_ne_zero (x - 5 * t)
  have hdt : HasDerivAt (fisherExactWave x)
      (10 * Real.exp (x - 5 * t) / (Real.exp (x - 5 * t) + 1) ^ 3) t := by
    have harg := hasDerivAt_num t
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul (5 : ℝ))) (-5 : ℝ) (by ring)
    have hden := hasDerivAt_num t ((((Real.hasDerivAt_exp (x - 5 * t)).comp t harg).add
      (hasDerivAt_const t (1 : ℝ))).pow 2)
      (2 * (Real.exp (x - 5 * t) + 1) ^ 1 * (-5 * Real.exp (x - 5 * t))) (by dsimp; ring)
    refine ((hasDerivAt_const t (1 : ℝ)).div hden (pow_ne_zero 2 hE)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, id_eq]
    field_simp [hE]; ring
  have hdx : ∀ y : ℝ, deriv (fun z ↦ fisherExactWave z t) y =
      -2 * Real.exp (y - 5 * t) / (Real.exp (y - 5 * t) + 1) ^ 3 := fun y ↦ by
    have hyE := exp_add_one_ne_zero (y - 5 * t)
    refine (((hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_exp_sub_add_one_pow 2 (5 * t) y)
      (pow_ne_zero 2 hyE)).congr_deriv ?_).deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [hyE]; ring
  have hdxx : deriv (deriv (fun y ↦ fisherExactWave y t)) x =
      Real.exp (x - 5 * t) * (4 * Real.exp (x - 5 * t) - 2) / (Real.exp (x - 5 * t) + 1) ^ 4 := by
    have harg := hasDerivAt_num x ((hasDerivAt_id x).sub (hasDerivAt_const x (5 * t))) (1 : ℝ)
      (by ring)
    have hnum := hasDerivAt_num x
      (((Real.hasDerivAt_exp (x - 5 * t)).comp x harg).const_mul (-2 : ℝ))
      (-2 * Real.exp (x - 5 * t)) (by ring)
    refine (hasDerivAt_of_eq (hnum.div (hasDerivAt_exp_sub_add_one_pow 3 (5 * t) x)
      (pow_ne_zero 3 hE)) (fun y ↦ hdx y) ?_).deriv
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
    field_simp [hE]; ring
  rw [hdt.deriv, hdxx]; unfold fisherExactWave; field_simp [hE]; ring

end Fisher

end Papers.arxiv_2506_20457
