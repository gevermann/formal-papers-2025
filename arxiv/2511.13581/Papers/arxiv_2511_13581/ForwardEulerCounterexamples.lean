module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.TwoStepBoltzmann

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Sharp Finite-$k$ Forward-Euler Gaussian Non-Integrability Counterexamples

Formalizes the sharp finite-step Gaussian non-integrability counterexamples for the forward-Euler
discretized Boltzmann weights in Detlef Lehmann, *"Thermodynamics of the Fermi-Hubbard Model
through Stochastic Calculus and Girsanov Transformation"* (`arXiv:2511.13581v1`), under standard
Lean axioms:

- Extends non-integrability of `w1BoltzmannWeight` and `w2BoltzmannWeight` under
  `reducedGaussianMeasure Γ k` to arbitrary nonempty finite lattices `Γ` and arbitrary real
  hopping matrices `ε` at $k = 2$ whenever $|u|\,dt \ge \sqrt{8}$
  (`not_integrable_w1BoltzmannWeight_k2`, `not_integrable_w2BoltzmannWeight_k2`) and at every
  $k \ge 3$ whenever $u \ne 0$ and $dt > 0$ (`not_integrable_w1BoltzmannWeight`,
  `not_integrable_w2BoltzmannWeight`).
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Finset MeasureTheory ProbabilityTheory Topology Matrix
open scoped Matrix ENNReal NNReal

local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ

section ImportedDefAPI
variable {Γ : Type*}

private lemma finExtend_eq {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    finExtend φ n = if h : n < k then φ ⟨n, h⟩ else 0 := rfl

private lemma siteGaussianMeasure_eq [Fintype Γ] :
    siteGaussianMeasure Γ = Measure.pi fun _ : Γ ↦ gaussianReal 0 1 := rfl

private lemma w1HalfFillingEnergyW_eq [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingEnergyW ε u ρUp =
      Matrix.trace (ε * ρUp) - (|u| / 4) * ∑ j : Γ, (ρUp j j) ^ 2 := rfl

private lemma w1Traj_zero [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    {k : ℕ} (φ : Fin k → Γ → ℝ) : w1Traj ε u dt φ 0 = ⟨0, 0⟩ := rfl

private lemma w1Traj_succ_rhoUp [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    (w1Traj ε u dt φ (n + 1)).rhoUp =
      let S := w1Traj ε u dt φ n
      let dh := -(dt • ε) + ((|u| * dt / 2) • diagExtract S.rhoUp) -
        Real.sqrt |u| • Matrix.diagonal (Real.sqrt dt • finExtend φ n)
      S.rhoUp + (1 / 2 : ℝ) • ((1 - S.fUp) * dh * (1 + S.fUp) - S.rhoUp * dh * S.rhoUp) := rfl

private lemma w1Traj_succ_fUp [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    (w1Traj ε u dt φ (n + 1)).fUp =
      let S := w1Traj ε u dt φ n
      let dh := -(dt • ε) + ((|u| * dt / 2) • diagExtract S.rhoUp) -
        Real.sqrt |u| • Matrix.diagonal (Real.sqrt dt • finExtend φ n)
      S.fUp + (1 / 2 : ℝ) • ((1 - S.fUp) * dh * S.rhoUp - ((1 - S.fUp) * dh * S.rhoUp)ᵀ) := rfl

private lemma w2HalfFillingEnergyW_eq [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    (ρUpUp ρUpDown : Matrix Γ Γ ℝ) :
    w2HalfFillingEnergyW ε u ρUpUp ρUpDown =
      Matrix.trace (ε * ρUpUp) - (|u| / 4) * ∑ j : Γ, (ρUpDown j j) ^ 2 := rfl

private lemma w2Traj_zero [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ)
    {k : ℕ} (ξ : Fin k → Γ → ℝ) : w2Traj ε u εu dt ξ 0 = ⟨0, 0⟩ := rfl

private lemma w2Traj_succ_rho [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ)
    {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    (w2Traj ε u εu dt ξ (n + 1)).rho =
      let S := w2Traj ε u εu dt ξ n
      let d := diagExtract (spinBlock S.rho .up .down)
      let y := Matrix.diagonal (Real.sqrt dt • finExtend ξ n)
      let dh := -(dt • ofSpinBlocks ε 0 0 ε) + ((|u| * dt / 2) • ofSpinBlocks 0 d (εu • d) 0) -
        Real.sqrt |u| • ofSpinBlocks 0 y (εu • y) 0
      S.rho + (1 / 2 : ℝ) • ((1 - S.f) * dh * (1 + swapP * S.f * swapP) - S.rho * dhᵀ * S.rho) :=
  rfl

private lemma w2Traj_succ_f [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ)
    {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    (w2Traj ε u εu dt ξ (n + 1)).f =
      let S := w2Traj ε u εu dt ξ n
      let d := diagExtract (spinBlock S.rho .up .down)
      let y := Matrix.diagonal (Real.sqrt dt • finExtend ξ n)
      let dh := -(dt • ofSpinBlocks ε 0 0 ε) + ((|u| * dt / 2) • ofSpinBlocks 0 d (εu • d) 0) -
        Real.sqrt |u| • ofSpinBlocks 0 y (εu • y) 0
      S.f + (1 / 2 : ℝ) • ((1 - S.f) * dh * S.rhoᵀ - ((1 - S.f) * dh * S.rhoᵀ)ᵀ) := rfl

end ImportedDefAPI

section SharpNonIntegrability

@[simp] private lemma spinBlock_ofSpinBlocks_uu {Γ R : Type*} (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .up .up = A := by ext i j; simp
@[simp] private lemma spinBlock_ofSpinBlocks_ud {Γ R : Type*} (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .up .down = B := by ext i j; simp
@[simp] private lemma spinBlock_ofSpinBlocks_du {Γ R : Type*} (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .down .up = C := by ext i j; simp
@[simp] private lemma spinBlock_ofSpinBlocks_dd {Γ R : Type*} (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .down .down = D := by ext i j; simp

private lemma unitDiag_mul_unitDiag {Γ : Type*} [DecidableEq Γ] [Fintype Γ] (j₀ : Γ) :
    (unitDiag j₀ : Matrix Γ Γ ℝ) * unitDiag j₀ = unitDiag j₀ := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
  · by_cases hi : i = j₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj, unitDiag_apply]
  · intro m _ hm; simp [unitDiag_apply, hm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

private lemma diagExtract_smul_add {Γ : Type*} [DecidableEq Γ]
    (c : ℝ) (j₀ : Γ) (R : Matrix Γ Γ ℝ) :
    diagExtract ((c • unitDiag j₀ : Matrix Γ Γ ℝ) + R) = c • unitDiag j₀ + diagExtract R := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, diagExtract_apply, unitDiag_apply,
    smul_eq_mul]; split_ifs <;> simp_all

private lemma lintegral_gaussianReal_eq (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : ℝ, f x ∂(gaussianReal 0 1) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) * f x
        ∂volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
      hf.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]

private lemma not_integrable_of_k2_quad_lower_bound {Γ : Type*} [Fintype Γ] [Nonempty Γ]
    (c₀ : ℝ) (b : Γ → ℝ) (W : (Fin 2 → Γ → ℝ) → ℝ)
    (hlow : ∀ φ : Fin 2 → Γ → ℝ,
      Real.exp (c₀ + ∑ j : Γ, ((1 / 2 : ℝ) * (φ ⟨0, Nat.zero_lt_two⟩ j) ^ 2 +
        b j * φ ⟨0, Nat.zero_lt_two⟩ j)) ≤ W φ) :
    ¬ Integrable W (reducedGaussianMeasure Γ 2) := by
  classical
  let j₀ : Γ := Classical.arbitrary Γ
  let crest : ℝ := Real.exp (c₀ - ∑ j ∈ Finset.univ.erase j₀, (b j) ^ 2 / 2)
  have hpt : ∀ φ : Fin 2 → Γ → ℝ, ENNReal.ofReal crest * ENNReal.ofReal (Real.exp
      ((1 / 2 : ℝ) * (φ ⟨0, Nat.zero_lt_two⟩ j₀) ^ 2 + b j₀ * φ ⟨0, Nat.zero_lt_two⟩ j₀)) ≤
      ENNReal.ofReal (W φ) := fun φ ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr ?_).trans (hlow φ))
    have hsum_erase : -(∑ j ∈ Finset.univ.erase j₀, (b j) ^ 2 / 2) ≤
        ∑ j ∈ Finset.univ.erase j₀,
          ((1 / 2 : ℝ) * (φ ⟨0, Nat.zero_lt_two⟩ j) ^ 2 + b j * φ ⟨0, Nat.zero_lt_two⟩ j) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg (φ ⟨0, Nat.zero_lt_two⟩ j + b j)]
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ (1 / 2 : ℝ) * (φ ⟨0, Nat.zero_lt_two⟩ j) ^ 2 + b j * φ ⟨0, Nat.zero_lt_two⟩ j)
      (Finset.mem_univ j₀)]; linarith
  have hmp : MeasurePreserving (fun φ : Fin 2 → Γ → ℝ ↦ φ ⟨0, Nat.zero_lt_two⟩ j₀)
      (reducedGaussianMeasure Γ 2) (gaussianReal 0 1) :=
    (siteGaussianMeasure_eq (Γ := Γ) ▸
      measurePreserving_eval (fun _ : Γ ↦ gaussianReal 0 1) j₀).comp
      (reducedGaussianMeasure_def Γ 2 ▸
        measurePreserving_eval (fun _ : Fin 2 ↦ siteGaussianMeasure Γ) ⟨0, Nat.zero_lt_two⟩)
  have hgauss_top : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * x ^ 2 + b j₀ * x))
      ∂(gaussianReal 0 1) = ⊤ := by
    have hexp : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (b j₀ * x)) ∂volume = ⊤ := by
      by_cases hb : 0 ≤ b j₀
      · have hle : ∫⁻ _ in Set.Ici (0 : ℝ), (1 : ℝ≥0∞) ∂volume ≤
            ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (b j₀ * x)) ∂volume :=
          (setLIntegral_mono' measurableSet_Ici fun x hx ↦ ENNReal.ofReal_one ▸
            ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hb hx))).trans
            (setLIntegral_le_lintegral _ _)
        rwa [setLIntegral_one, Real.volume_Ici, top_le_iff] at hle
      · have hle : ∫⁻ _ in Set.Iic (0 : ℝ), (1 : ℝ≥0∞) ∂volume ≤
            ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (b j₀ * x)) ∂volume :=
          (setLIntegral_mono' measurableSet_Iic fun x hx ↦ ENNReal.ofReal_one ▸
            ENNReal.ofReal_le_ofReal
              (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hb) hx))).trans
            (setLIntegral_le_lintegral _ _)
        rwa [setLIntegral_one, Real.volume_Iic, top_le_iff] at hle
    rw [lintegral_gaussianReal_eq _ (by fun_prop)]
    have hcongr : (∫⁻ x : ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * x ^ 2 + b j₀ * x)) ∂volume) =
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ *
          ENNReal.ofReal (Real.exp (b j₀ * x)) ∂volume := lintegral_congr fun x ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    rw [hcongr, lintegral_const_mul _ (by fun_prop), hexp, ENNReal.mul_top hc_pos.ne']
  have htop : ∫⁻ φ : Fin 2 → Γ → ℝ, ENNReal.ofReal (W φ) ∂(reducedGaussianMeasure Γ 2) = ⊤ := by
    have hmono := lintegral_mono (μ := reducedGaussianMeasure Γ 2) hpt
    rw [lintegral_const_mul _ (by fun_prop)] at hmono
    have hcomp : (∫⁻ φ : Fin 2 → Γ → ℝ, ENNReal.ofReal (Real.exp
        ((1 / 2 : ℝ) * (φ ⟨0, Nat.zero_lt_two⟩ j₀) ^ 2 + b j₀ * φ ⟨0, Nat.zero_lt_two⟩ j₀))
        ∂(reducedGaussianMeasure Γ 2)) =
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * x ^ 2 + b j₀ * x))
          ∂(gaussianReal 0 1) := by
      simpa [Function.comp_def] using hmp.lintegral_comp'
        (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * x ^ 2 + b j₀ * x))) (by fun_prop)
    rwa [hcomp, hgauss_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne', top_le_iff] at hmono
  intro hf; have hfin : (∫⁻ φ, ‖W φ‖ₑ ∂(reducedGaussianMeasure Γ 2)) < ⊤ := hf.2
  rw [lintegral_congr fun φ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ((Real.exp_pos _).le.trans (hlow φ))],
    htop] at hfin
  exact lt_irrefl ⊤ hfin

/-- For any nonempty finite lattice `Γ` and any real hopping matrix `ε`, at $k = 2$ steps
`w1BoltzmannWeight` fails to be integrable under `reducedGaussianMeasure Γ 2` whenever
$|u|\,dt \ge \sqrt{8}$ and $dt \ge 0$. -/
theorem not_integrable_w1BoltzmannWeight_k2 {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
    (ε : Matrix Γ Γ ℝ) {u dt : ℝ} (hdt : 0 ≤ dt) (hge : Real.sqrt 8 ≤ |u| * dt) :
    ¬ Integrable (w1BoltzmannWeight ε u dt : (Fin 2 → Γ → ℝ) → ℝ)
      (reducedGaussianMeasure Γ 2) := by
  have hhalf : (1 / 2 : ℝ) ≤ (|u| * dt) ^ 2 / 16 := by
    have hsq : (8 : ℝ) ≤ (|u| * dt) ^ 2 :=
      (Real.sq_sqrt (by norm_num)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2)
    linarith
  let c₀ := (dt ^ 2 / 2) * Matrix.trace (ε * ε) + (|u| * dt ^ 3 / 16) * ∑ j : Γ, (ε j j) ^ 2
  let b : Γ → ℝ := fun j ↦ dt * (Real.sqrt |u| * Real.sqrt dt / 2) * (1 + |u| * dt / 4) * ε j j
  refine not_integrable_of_k2_quad_lower_bound c₀ b (w1BoltzmannWeight ε u dt) fun φ ↦ ?_
  have hw1 : w1BoltzmannWeight ε u dt φ = Real.exp
      (c₀ + ∑ j : Γ, ((|u| * dt) ^ 2 / 16 * (φ ⟨0, Nat.zero_lt_two⟩ j) ^ 2 +
        b j * φ ⟨0, Nat.zero_lt_two⟩ j)) := by
    set y := φ ⟨0, Nat.zero_lt_two⟩
    rw [w1BoltzmannWeight_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    have h0 : w1Traj ε u dt φ 0 = ⟨0, 0⟩ := w1Traj_zero ε u dt φ
    have h1 : (w1Traj ε u dt φ 1).rhoUp =
        -((Real.sqrt |u| * Real.sqrt dt / 2) • Matrix.diagonal y) - (dt / 2) • ε := by
      rw [w1Traj_succ_rhoUp, h0]; dsimp only
      rw [show (Real.sqrt dt • finExtend φ 0) = fun m ↦ Real.sqrt dt * y m by
        ext m; simp [finExtend_eq, y],
        show diagExtract (0 : Matrix Γ Γ ℝ) = 0 by ext a b; simp [diagExtract_apply],
        smul_zero, add_zero]
      ext i j; simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, one_mul, mul_one,
        Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring
    rw [show w1HalfFillingEnergyW ε u (w1Traj ε u dt φ 0).rhoUp = 0 by
      rw [h0, w1HalfFillingEnergyW_eq]; simp, zero_mul, zero_add, h1, w1HalfFillingEnergyW_eq]
    set s := Real.sqrt |u| * Real.sqrt dt / 2; have hs2 : s ^ 2 = |u| * dt / 4 := by
      dsimp [s]; rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg u), Real.sq_sqrt hdt]; norm_num
    have htr : Matrix.trace (ε * (-(s • Matrix.diagonal y) - (dt / 2) • ε)) =
        -s * (∑ j : Γ, ε j j * y j) - (dt / 2) * Matrix.trace (ε * ε) := by
      rw [Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub,
        Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        show Matrix.trace (ε * Matrix.diagonal y) = ∑ j : Γ, ε j j * y j by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]]; ring
    have hdiag_sq : ∑ j : Γ, ((-(s • Matrix.diagonal y) - (dt / 2) • ε) j j) ^ 2 =
        (|u| * dt / 4) * (∑ j : Γ, (y j) ^ 2) + s * dt * (∑ j : Γ, ε j j * y j) +
          (dt ^ 2 / 4) * ∑ j : Γ, (ε j j) ^ 2 := by
      have hterm (j : Γ) : ((-(s • Matrix.diagonal y) - (dt / 2) • ε) j j) ^ 2 =
          (|u| * dt / 4) * (y j) ^ 2 + s * dt * (ε j j * y j) + (dt ^ 2 / 4) * (ε j j) ^ 2 := by
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          ↓reduceIte, smul_eq_mul]; linear_combination (y j) ^ 2 * hs2
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htr, hdiag_sq]; congr 1; dsimp [c₀, b, s]
    simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hw1, Real.exp_le_exp]; dsimp only [c₀, b]; gcongr

/-- For any nonempty finite lattice `Γ`, any real hopping matrix `ε`, and any auxiliary sign/scale
`εu`, at $k = 2$ steps `w2BoltzmannWeight` fails to be integrable under `reducedGaussianMeasure Γ 2`
whenever $|u|\,dt \ge \sqrt{8}$ and $dt \ge 0$. -/
theorem not_integrable_w2BoltzmannWeight_k2 {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ]
    (ε : Matrix Γ Γ ℝ) {u dt : ℝ} (εu : ℝ) (hdt : 0 ≤ dt) (hge : Real.sqrt 8 ≤ |u| * dt) :
    ¬ Integrable (w2BoltzmannWeight ε u εu dt : (Fin 2 → Γ → ℝ) → ℝ)
      (reducedGaussianMeasure Γ 2) := by
  have hhalf : (1 / 2 : ℝ) ≤ (|u| * dt) ^ 2 / 16 := by
    have hsq : (8 : ℝ) ≤ (|u| * dt) ^ 2 :=
      (Real.sq_sqrt (by norm_num)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2)
    linarith
  refine not_integrable_of_k2_quad_lower_bound ((dt ^ 2 / 2) * Matrix.trace (ε * ε))
    (fun _ ↦ 0) (w2BoltzmannWeight ε u εu dt) fun ξ ↦ ?_
  have hw2 : w2BoltzmannWeight ε u εu dt ξ = Real.exp ((dt ^ 2 / 2) * Matrix.trace (ε * ε) +
      ∑ j : Γ, ((|u| * dt) ^ 2 / 16) * (ξ ⟨0, Nat.zero_lt_two⟩ j) ^ 2) := by
    set y := ξ ⟨0, Nat.zero_lt_two⟩
    rw [w2BoltzmannWeight_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; dsimp only
    have h0 : w2Traj ε u εu dt ξ 0 = ⟨0, 0⟩ := w2Traj_zero ε u εu dt ξ
    have h1 : (w2Traj ε u εu dt ξ 1).rho =
        (1 / 2 : ℝ) • (-(dt • ofSpinBlocks ε 0 0 ε) - Real.sqrt |u| •
          ofSpinBlocks 0 (Matrix.diagonal (Real.sqrt dt • y))
            (εu • Matrix.diagonal (Real.sqrt dt • y)) 0) := by
      rw [w2Traj_succ_rho, h0]; dsimp only
      rw [show (Real.sqrt dt • finExtend ξ 0) = Real.sqrt dt • y by ext m; simp [finExtend_eq, y],
        spinBlock_zero,
        show diagExtract (0 : Matrix Γ Γ ℝ) = 0 by ext i j; simp [diagExtract_apply],
        smul_zero, show (ofSpinBlocks (0 : Matrix Γ Γ ℝ) 0 0 0 : RMat Γ) = 0 by
          ext ⟨σ, a⟩ ⟨τ, b⟩; cases σ <;> cases τ <;> rfl,
        smul_zero, add_zero, sub_zero]
      simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, one_mul, mul_one, zero_add]
    rw [show w2HalfFillingEnergyW ε u (spinBlock (w2Traj ε u εu dt ξ 0).rho .up .up)
        (spinBlock (w2Traj ε u εu dt ξ 0).rho .up .down) = 0 by
      rw [h0, spinBlock_zero, w2HalfFillingEnergyW_eq]; simp, zero_mul, zero_add]
    have huu : spinBlock (w2Traj ε u εu dt ξ 1).rho .up .up = -(dt / 2) • ε := by
      rw [h1]; simp only [spinBlock_smul, spinBlock_sub, spinBlock_neg, spinBlock_ofSpinBlocks_uu,
        smul_zero, sub_zero]; ext i j; simp; ring
    have hud : spinBlock (w2Traj ε u εu dt ξ 1).rho .up .down =
        -((Real.sqrt |u| * Real.sqrt dt / 2) • Matrix.diagonal y) := by
      rw [h1]; simp only [spinBlock_smul, spinBlock_sub, spinBlock_neg, spinBlock_ofSpinBlocks_ud,
        smul_zero, neg_zero, zero_sub]
      ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply, Pi.smul_apply,
        smul_eq_mul]; split_ifs <;> ring
    rw [huu, hud, w2HalfFillingEnergyW_eq, neg_smul, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    have hs2 : (Real.sqrt |u| * Real.sqrt dt / 2) ^ 2 = |u| * dt / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg u), Real.sq_sqrt hdt]; norm_num
    have hsum : ∑ j : Γ, ((-((Real.sqrt |u| * Real.sqrt dt / 2) • Matrix.diagonal y)) j j) ^ 2 =
        (|u| * dt / 4) * ∑ j : Γ, (y j) ^ 2 := by
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        smul_eq_mul, neg_sq, mul_pow, hs2, ← Finset.mul_sum]
    rw [hsum]; congr 1; simp only [← Finset.mul_sum]; ring
  rw [hw2, Real.exp_le_exp]; refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  rw [zero_mul, add_zero]; exact mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)

private def OffUnit {k : ℕ} {Γ : Type*} (φ : Fin k → Γ → ℝ) (ℓ₀ : Fin k) (j₀ : Γ) : Prop :=
  ∀ ℓ j, (ℓ, j) ≠ (ℓ₀, j₀) → |φ ℓ j| ≤ 1
private def coordUpdate {k : ℕ} {Γ : Type*} [DecidableEq Γ] (φ : Fin k → Γ → ℝ)
    (ℓ₀ : Fin k) (j₀ : Γ) (t : ℝ) : Fin k → Γ → ℝ :=
  fun ℓ j ↦ if ℓ = ℓ₀ ∧ j = j₀ then t else φ ℓ j
private lemma coordUpdate_self {k : ℕ} {Γ : Type*} [DecidableEq Γ]
    (φ : Fin k → Γ → ℝ) (ℓ₀ : Fin k) (j₀ : Γ) : coordUpdate φ ℓ₀ j₀ (φ ℓ₀ j₀) = φ := by
  ext ℓ j; dsimp [coordUpdate]; split_ifs with h <;> simp [h]
private lemma finExtend_coordUpdate_pos {k : ℕ} {Γ : Type*} [DecidableEq Γ] (hk : 0 < k)
    (φ : Fin k → Γ → ℝ) (j₀ : Γ) (t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    finExtend (coordUpdate φ ⟨0, hk⟩ j₀ t) m = finExtend φ m := by
  ext j; by_cases hmk : m < k
  · have hne : (⟨m, hmk⟩ : Fin k) ≠ ⟨0, hk⟩ := fun heq ↦ by
      have hval : m = 0 := congrArg Fin.val heq; omega
    simp [finExtend_eq, hmk, coordUpdate, hne]
  · simp [finExtend_eq, hmk]

private def ScalarPolyBound {k : ℕ} {Γ : Type*} (ℓ₀ : Fin k) (j₀ : Γ)
    (f : (Fin k → Γ → ℝ) → ℝ → ℝ) (d : ℕ) : Prop :=
  ∃ C ≥ 0, ∀ φ, OffUnit φ ℓ₀ j₀ → ∀ t, |f φ t| ≤ C * (1 + |t|) ^ d
private abbrev PolyBound {k : ℕ} {Γ ι : Type*} (ℓ₀ : Fin k) (j₀ : Γ)
    (M : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ) (d : ℕ) : Prop :=
  ∀ a b : ι, ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ M φ t a b) d

private lemma scalarPolyBound_const {k : ℕ} {Γ : Type*} (ℓ₀ : Fin k) (j₀ : Γ) (c : ℝ) :
    ScalarPolyBound ℓ₀ j₀ (fun _ _ ↦ c) 0 := ⟨|c|, abs_nonneg c, fun _ _ _ ↦ by simp⟩
private lemma scalarPolyBound_mono {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {f : (Fin k → Γ → ℝ) → ℝ → ℝ} {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) (hf : ScalarPolyBound ℓ₀ j₀ f d₁) : ScalarPolyBound ℓ₀ j₀ f d₂ :=
  let ⟨C, hC, hf⟩ := hf; ⟨C, hC, fun φ hφ t ↦ (hf φ hφ t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg t]) h) hC)⟩
private lemma scalarPolyBound_add {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {f g : (Fin k → Γ → ℝ) → ℝ → ℝ} {d : ℕ}
    (hf : ScalarPolyBound ℓ₀ j₀ f d) (hg : ScalarPolyBound ℓ₀ j₀ g d) :
    ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ f φ t + g φ t) d :=
  let ⟨C₁, hC₁, hf⟩ := hf; let ⟨C₂, hC₂, hg⟩ := hg; ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun φ hφ t ↦ by
    simpa [add_mul] using (abs_add_le (f φ t) (g φ t)).trans (add_le_add (hf φ hφ t) (hg φ hφ t))⟩
private lemma scalarPolyBound_smul {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    (c : ℝ) {f : (Fin k → Γ → ℝ) → ℝ → ℝ} {d : ℕ}
    (hf : ScalarPolyBound ℓ₀ j₀ f d) : ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ c * f φ t) d :=
  let ⟨C, hC, hf⟩ := hf; ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun φ hφ t ↦ by
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_left (hf φ hφ t) (abs_nonneg c)⟩
private lemma scalarPolyBound_sub {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {f g : (Fin k → Γ → ℝ) → ℝ → ℝ} {d : ℕ}
    (hf : ScalarPolyBound ℓ₀ j₀ f d) (hg : ScalarPolyBound ℓ₀ j₀ g d) :
    ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ f φ t - g φ t) d := by
  simpa [sub_eq_add_neg] using
    scalarPolyBound_add hf (by simpa [neg_one_mul] using scalarPolyBound_smul (-1) hg)
private lemma scalarPolyBound_pow_mul {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    (c : ℝ) (p : ℕ) {f : (Fin k → Γ → ℝ) → ℝ → ℝ} {d : ℕ}
    (hf : ScalarPolyBound ℓ₀ j₀ f d) :
    ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ c * (t ^ p * f φ t)) (p + d) := by
  rcases hf with ⟨C, hC, hf⟩; refine ⟨|c| * C, mul_nonneg (abs_nonneg c) hC, fun φ hφ t ↦ ?_⟩
  have hpow : |t| ^ p ≤ (1 + |t|) ^ p := pow_le_pow_left₀ (abs_nonneg t) (by linarith) p
  rw [pow_add, abs_mul, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hpow (hf φ hφ t) (abs_nonneg _) (by positivity))
    (abs_nonneg c)).trans_eq (by ring)
private lemma scalarPolyBound_mul {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {f g : (Fin k → Γ → ℝ) → ℝ → ℝ} {d₁ d₂ : ℕ}
    (hf : ScalarPolyBound ℓ₀ j₀ f d₁) (hg : ScalarPolyBound ℓ₀ j₀ g d₂) :
    ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ f φ t * g φ t) (d₁ + d₂) := by
  rcases hf with ⟨C₁, hC₁, hf⟩; rcases hg with ⟨C₂, hC₂, hg⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun φ hφ t ↦ ?_⟩; dsimp only; rw [pow_add, abs_mul]
  exact (mul_le_mul (hf φ hφ t) (hg φ hφ t) (abs_nonneg _) (by positivity)).trans_eq (by ring)
private lemma scalarPolyBound_sum {k : ℕ} {Γ ι : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    (s : Finset ι) {f : ι → (Fin k → Γ → ℝ) → ℝ → ℝ} {d : ℕ}
    (hf : ∀ i ∈ s, ScalarPolyBound ℓ₀ j₀ (f i) d) :
    ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ ∑ i ∈ s, f i φ t) d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun _ _ t ↦ by simp⟩
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using scalarPolyBound_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma polyBound_const {k : ℕ} {Γ ι : Type*} (ℓ₀ : Fin k) (j₀ : Γ) (A : Matrix ι ι ℝ) :
    PolyBound ℓ₀ j₀ (fun _ _ ↦ A) 0 := fun a b ↦ scalarPolyBound_const ℓ₀ j₀ (A a b)
private lemma polyBound_mono {k : ℕ} {Γ ι : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {M : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) (hM : PolyBound ℓ₀ j₀ M d₁) : PolyBound ℓ₀ j₀ M d₂ :=
  fun a b ↦ scalarPolyBound_mono h (hM a b)
private lemma polyBound_one {k : ℕ} {Γ ι : Type*} [DecidableEq ι]
    (ℓ₀ : Fin k) (j₀ : Γ) (d : ℕ) : PolyBound ℓ₀ j₀ (fun _ _ ↦ (1 : Matrix ι ι ℝ)) d :=
  polyBound_mono (Nat.zero_le d) (polyBound_const ℓ₀ j₀ 1)
private lemma polyBound_add {k : ℕ} {Γ ι : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {M N : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d) (hN : PolyBound ℓ₀ j₀ N d) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ M φ t + N φ t) d := fun a b ↦ scalarPolyBound_add (hM a b) (hN a b)
private lemma polyBound_sub {k : ℕ} {Γ ι : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {M N : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d) (hN : PolyBound ℓ₀ j₀ N d) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ M φ t - N φ t) d := fun a b ↦ scalarPolyBound_sub (hM a b) (hN a b)
private lemma polyBound_smul {k : ℕ} {Γ ι : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    (c : ℝ) {M : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d) : PolyBound ℓ₀ j₀ (fun φ t ↦ c • M φ t) d :=
  fun a b ↦ scalarPolyBound_smul c (hM a b)
private lemma polyBound_smul_pow {k : ℕ} {Γ ι : Type*}
    (ℓ₀ : Fin k) (j₀ : Γ) (c : ℝ) (p : ℕ) (A : Matrix ι ι ℝ) :
    PolyBound ℓ₀ j₀ (fun (_ : Fin k → Γ → ℝ) t ↦ (c * t ^ p) • A) p := fun a b ↦ by
  simpa [mul_assoc] using scalarPolyBound_pow_mul c p (scalarPolyBound_const ℓ₀ j₀ (A a b))
private lemma polyBound_transpose {k : ℕ} {Γ ι : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {M : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d) : PolyBound ℓ₀ j₀ (fun φ t ↦ (M φ t)ᵀ) d := fun a b ↦ hM b a
private lemma polyBound_diagExtract {k : ℕ} {Γ ι : Type*} [DecidableEq ι]
    {ℓ₀ : Fin k} {j₀ : Γ} {M : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d) : PolyBound ℓ₀ j₀ (fun φ t ↦ diagExtract (M φ t)) d := by
  intro a b; by_cases hab : a = b
  · subst hab; simpa [diagExtract_apply] using hM a a
  · simpa [diagExtract_apply, hab] using
      scalarPolyBound_mono (Nat.zero_le d) (scalarPolyBound_const ℓ₀ j₀ 0)
private lemma polyBound_mul {k : ℕ} {Γ ι : Type*} [Fintype ι] {ℓ₀ : Fin k} {j₀ : Γ}
    {M N : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d₁ d₂ : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d₁) (hN : PolyBound ℓ₀ j₀ N d₂) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ M φ t * N φ t) (d₁ + d₂) := fun a b ↦ by
  simpa only [Matrix.mul_apply] using
    scalarPolyBound_sum Finset.univ fun m _ ↦ scalarPolyBound_mul (hM a m) (hN m b)
private lemma polyBound_triple {k : ℕ} {Γ ι : Type*} [Fintype ι] {ℓ₀ : Fin k} {j₀ : Γ}
    (D : ℕ) {X Y Z : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {dx dy dz : ℕ}
    (hX : PolyBound ℓ₀ j₀ X dx) (hY : PolyBound ℓ₀ j₀ Y dy) (hZ : PolyBound ℓ₀ j₀ Z dz)
    (hsum : dx + dy + dz ≤ D) : PolyBound ℓ₀ j₀ (fun φ t ↦ X φ t * Y φ t * Z φ t) D :=
  polyBound_mono hsum (polyBound_mul (polyBound_mul hX hY) hZ)

private def cubicErr {ι : Type*} [Fintype ι] (A B R D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A * B * R + A * D * A + A * D * R + R * B * A + R * B * R + R * D * A + R * D * R
private lemma cubicErr_eq {ι : Type*} [Fintype ι] (A B R D : Matrix ι ι ℝ) :
    (A + R) * (B + D) * (A + R) = A * B * A + cubicErr A B R D := by dsimp [cubicErr]; noncomm_ring
private lemma polyBound_cubicErr {k : ℕ} {Γ ι : Type*} [Fintype ι] {ℓ₀ : Fin k} {j₀ : Γ}
    {A B R D : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hA : PolyBound ℓ₀ j₀ A d) (hB : PolyBound ℓ₀ j₀ B d)
    (hR : PolyBound ℓ₀ j₀ R (d - 1)) (hD : PolyBound ℓ₀ j₀ D (d - 1)) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ cubicErr (A φ t) (B φ t) (R φ t) (D φ t)) (3 * d - 1) := by
  dsimp only [cubicErr]; have t1 := polyBound_triple (3 * d - 1) hA hB hR (by omega)
  have t2 := polyBound_triple (3 * d - 1) hA hD hA (by omega)
  have t3 := polyBound_triple (3 * d - 1) hA hD hR (by omega)
  have t4 := polyBound_triple (3 * d - 1) hR hB hA (by omega)
  have t5 := polyBound_triple (3 * d - 1) hR hB hR (by omega)
  have t6 := polyBound_triple (3 * d - 1) hR hD hA (by omega)
  have t7 := polyBound_triple (3 * d - 1) hR hD hR (by omega)
  exact polyBound_add (polyBound_add (polyBound_add (polyBound_add
    (polyBound_add (polyBound_add t1 t2) t3) t4) t5) t6) t7
private lemma polyBound_antisym_step {k : ℕ} {Γ ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℓ₀ : Fin k} {j₀ : Γ} {F dh K : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d D : ℕ}
    (hd : 1 ≤ d) (hD : 3 * d ≤ D) (hF : PolyBound ℓ₀ j₀ F (d - 1))
    (hdh : PolyBound ℓ₀ j₀ dh d) (hK : PolyBound ℓ₀ j₀ K d) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ F φ t + (1 / 2 : ℝ) •
      ((1 - F φ t) * dh φ t * K φ t - ((1 - F φ t) * dh φ t * K φ t)ᵀ)) (D - 1) := by
  have h1mF := polyBound_sub (polyBound_one ℓ₀ j₀ (d - 1)) hF
  have htrp := polyBound_triple (D - 1) h1mF hdh hK (by omega)
  exact polyBound_add (polyBound_mono (by omega) hF)
    (polyBound_smul _ (polyBound_sub htrp (polyBound_transpose htrp)))
private lemma polyBound_trace {k : ℕ} {Γ ι : Type*} [Fintype ι] {ℓ₀ : Fin k} {j₀ : Γ}
    {M : (Fin k → Γ → ℝ) → ℝ → Matrix ι ι ℝ} {d : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d) : ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ Matrix.trace (M φ t)) d :=
  scalarPolyBound_sum Finset.univ fun a _ ↦ hM a a
private lemma polyBound_spinBlock {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {M : (Fin k → Γ → ℝ) → ℝ → RMat Γ} {d : ℕ}
    (hM : PolyBound ℓ₀ j₀ M d) (σ τ : Spin) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ spinBlock (M φ t) σ τ) d := fun a b ↦ hM (σ, a) (τ, b)
private lemma polyBound_ofSpinBlocks {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {A B C D : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ} {d : ℕ}
    (hA : PolyBound ℓ₀ j₀ A d) (hB : PolyBound ℓ₀ j₀ B d)
    (hC : PolyBound ℓ₀ j₀ C d) (hD : PolyBound ℓ₀ j₀ D d) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ ofSpinBlocks (A φ t) (B φ t) (C φ t) (D φ t)) d := by
  rintro ⟨σ, a⟩ ⟨τ, b⟩; cases σ <;> cases τ <;> simp only [ofSpinBlocks_up_up,
    ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down]
  · exact hA a b
  · exact hB a b
  · exact hC a b
  · exact hD a b

private lemma ennreal_prod_eq_top {α : Type*} (s : Finset α) (f : α → ℝ≥0∞)
    {a₀ : α} (ha₀ : a₀ ∈ s) (htop : f a₀ = ⊤) (hne0 : ∀ a ∈ s, f a ≠ 0) :
    (∏ a ∈ s, f a) = ⊤ := by
  classical
  rw [← Finset.mul_prod_erase s f ha₀, htop,
    ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr fun a ha ↦ hne0 a (Finset.mem_of_mem_erase ha))]

private lemma gaussianReal_Icc_neg_one_one_pos :
    (0 : ℝ≥0∞) < gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) := by
  have hle : ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 / 2)) ≤
      gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
    refine le_trans ?_ (lintegral_mono_set
      (Set.Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (1 : ℝ) ≤ 1)))
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 / 2)) ≤
          gaussianPDF 0 1 x := fun x hx ↦ by
      simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hmono : ∫⁻ _ in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1 / 2)) ∂volume ≤
        ∫⁻ x in Set.Icc (0 : ℝ) 1, gaussianPDF 0 1 x ∂volume :=
      setLIntegral_mono' measurableSet_Icc hpt
    rwa [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hmono
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _))) hle

private lemma not_integrable_of_k_ge_3_exp_sq_lower_bound {k : ℕ} {Γ : Type*}
    [Fintype Γ] [DecidableEq Γ] (ℓ₀ : Fin k) (j₀ : Γ) (W : (Fin k → Γ → ℝ) → ℝ)
    (hnonneg : ∀ φ, 0 ≤ W φ) (hlow : ∃ T : ℝ, ∀ φ, OffUnit φ ℓ₀ j₀ → ∀ t ≥ T,
      Real.exp (t ^ 2) ≤ W (coordUpdate φ ℓ₀ j₀ t)) :
    ¬ Integrable W (reducedGaussianMeasure Γ k) := by
  rcases hlow with ⟨T, hlow⟩
  let indU : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ 1)
  let indT : ℝ → ℝ≥0∞ := Set.indicator (Set.Ici T) (fun t ↦ ENNReal.ofReal (Real.exp (t ^ 2)))
  let F : Fin k → (Γ → ℝ) → ℝ≥0∞ := fun ℓ ψ ↦
    ∏ j : Γ, if (ℓ, j) = (ℓ₀, j₀) then indT (ψ j) else indU (ψ j)
  have hmU : Measurable indU := Measurable.indicator measurable_const measurableSet_Icc
  have hmT : Measurable indT := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hg_meas : ∀ ℓ j, Measurable (fun y : ℝ ↦ if (ℓ, j) = (ℓ₀, j₀) then indT y else indU y) :=
    fun ℓ j ↦ by split_ifs <;> assumption
  have hmF : ∀ ℓ : Fin k, Measurable (F ℓ) := fun ℓ ↦
    Finset.measurable_prod Finset.univ fun j _ ↦ (hg_meas ℓ j).comp (measurable_pi_apply j)
  have hgauss_T : ∫⁻ x : ℝ, indT x ∂(gaussianReal 0 1) = ⊤ := by
    rw [lintegral_gaussianReal_eq _ hmT]
    have hlow' : ∫⁻ _ in Set.Ici (max T 0), ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ ∂volume ≤
        ∫⁻ x : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) * indT x
            ∂volume := by
      refine (setLIntegral_mono' measurableSet_Ici fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      dsimp only [indT]
      rw [Set.indicator_of_mem (Set.Ici_subset_Ici.mpr (le_max_left T 0) hx),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) * Real.exp (x ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((1 / 2 : ℝ) * x ^ 2) by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
      exact le_mul_of_one_le_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.one_le_exp (by positivity))
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    rwa [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top hc_pos.ne', top_le_iff] at hlow'
  have hpt : ∀ φ : Fin k → Γ → ℝ, (∏ ℓ : Fin k, F ℓ (φ ℓ)) ≤ ENNReal.ofReal (W φ) := fun φ ↦ by
    by_cases hφ : OffUnit φ ℓ₀ j₀
    · have hprod : (∏ ℓ : Fin k, F ℓ (φ ℓ)) = indT (φ ℓ₀ j₀) := by
        have hℓ (ℓ : Fin k) : F ℓ (φ ℓ) = if ℓ = ℓ₀ then indT (φ ℓ₀ j₀) else 1 := by
          dsimp only [F]; split_ifs with hℓ0
          · subst hℓ0; rw [Finset.prod_eq_single j₀]
            · simp
            · intro j _ hj
              have hne : (ℓ, j) ≠ (ℓ, j₀) := fun heq ↦ hj (Prod.ext_iff.mp heq).2
              simp [hne, indU, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp (hφ ℓ j hne)))]
            · intro h; exact False.elim (h (Finset.mem_univ j₀))
          · refine Finset.prod_eq_one fun j _ ↦ ?_
            have hne : (ℓ, j) ≠ (ℓ₀, j₀) := fun heq ↦ hℓ0 (Prod.ext_iff.mp heq).1
            simp [hne, indU, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp (hφ ℓ j hne)))]
        simp [hℓ]
      rw [hprod]; dsimp only [indT]; by_cases ht : T ≤ φ ℓ₀ j₀
      · rw [Set.indicator_of_mem ht]; refine ENNReal.ofReal_le_ofReal ?_
        simpa only [coordUpdate_self] using hlow φ hφ (φ ℓ₀ j₀) ht
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    · simp only [OffUnit, not_forall, not_le] at hφ
      rcases hφ with ⟨ℓ₁, j₁, hne, hgt⟩; have hnot : φ ℓ₁ j₁ ∉ Set.Icc (-1 : ℝ) 1 := fun hm ↦
        not_le_of_gt hgt (abs_le.mpr (Set.mem_Icc.mp hm))
      have h0 : F ℓ₁ (φ ℓ₁) = 0 := Finset.prod_eq_zero (Finset.mem_univ j₁)
        (by simp [hne, indU, Set.indicator_of_notMem hnot])
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₁) h0]; exact bot_le
  have htop : ∫⁻ φ : Fin k → Γ → ℝ, ENNReal.ofReal (W φ) ∂(reducedGaussianMeasure Γ k) = ⊤ := by
    have hmono := lintegral_mono (μ := reducedGaussianMeasure Γ k) hpt
    rw [reducedGaussianMeasure_def, TauCeti.lintegral_fintype_prod_eq_prod _ hmF] at hmono
    have hfac : ∀ ℓ : Fin k, (∫⁻ ψ : Γ → ℝ, F ℓ ψ ∂(siteGaussianMeasure Γ)) =
        if ℓ = ℓ₀ then ⊤ else (gaussianReal 0 1 (Set.Icc (-1) 1)) ^ Fintype.card Γ := fun ℓ ↦ by
      rw [siteGaussianMeasure_eq]
      rw [show F ℓ = fun ψ : Γ → ℝ ↦
          ∏ j, (fun j y ↦ if (ℓ, j) = (ℓ₀, j₀) then indT y else indU y) j (ψ j) from rfl,
        TauCeti.lintegral_fintype_prod_eq_prod _ (hg_meas ℓ)]
      split_ifs with hℓ0
      · rw [hℓ0]
        refine ennreal_prod_eq_top Finset.univ _ (Finset.mem_univ j₀) (by simp [hgauss_T])
          fun j _ ↦ ?_
        by_cases hj : j = j₀
        · subst hj; simp [hgauss_T]
        · have hne : (ℓ₀, j) ≠ (ℓ₀, j₀) := fun heq ↦ hj (Prod.ext_iff.mp heq).2
          simp [hne, indU, lintegral_indicator measurableSet_Icc,
            gaussianReal_Icc_neg_one_one_pos.ne']
      · have hc : ∀ j : Γ,
            (∫⁻ y : ℝ, (if (ℓ, j) = (ℓ₀, j₀) then indT y else indU y) ∂(gaussianReal 0 1)) =
              gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1) := fun j ↦ by
          have hne : (ℓ, j) ≠ (ℓ₀, j₀) := fun heq ↦ hℓ0 (Prod.ext_iff.mp heq).1
          simp [hne, indU, lintegral_indicator measurableSet_Icc]
        simp_rw [Prod.mk.injEq] at hc ⊢; simp [hc]
    have hprod_top : (∏ ℓ : Fin k, ∫⁻ ψ : Γ → ℝ, F ℓ ψ ∂(siteGaussianMeasure Γ)) = ⊤ :=
      ennreal_prod_eq_top Finset.univ _ (Finset.mem_univ ℓ₀) (by simp [hfac]) fun ℓ _ ↦ by
        by_cases hℓ0 : ℓ = ℓ₀ <;>
          simp [hfac, hℓ0, pow_ne_zero _ gaussianReal_Icc_neg_one_one_pos.ne']
    rw [← reducedGaussianMeasure_def] at hmono; rwa [hprod_top, top_le_iff] at hmono
  intro hf; have hfin : (∫⁻ φ, ‖W φ‖ₑ ∂(reducedGaussianMeasure Γ k)) < ⊤ := hf.2
  rw [lintegral_congr fun φ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg φ)], htop] at hfin
  exact lt_irrefl ⊤ hfin

private lemma polyBound_diagonal_finExtend_pos {k : ℕ} {Γ : Type*} [DecidableEq Γ]
    (hk : 0 < k) (j₀ : Γ) (c : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    PolyBound ⟨0, hk⟩ j₀
      (fun φ t ↦ Matrix.diagonal (c • finExtend (coordUpdate φ ⟨0, hk⟩ j₀ t) m)) 0 := by
  intro a b; refine ⟨|c|, abs_nonneg c, fun φ hφ t ↦ ?_⟩
  dsimp only; rw [finExtend_coordUpdate_pos hk φ j₀ t hm, pow_zero, mul_one]
  by_cases hab : a = b
  · subst hab; simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, abs_mul]
    have hle : |finExtend φ m a| ≤ 1 := by
      by_cases hmk : m < k
      · have hne : (⟨m, hmk⟩ : Fin k) ≠ ⟨0, hk⟩ := fun heq ↦ by
          have hval : m = 0 := congrArg Fin.val heq; omega
        simpa [finExtend_eq, hmk] using hφ ⟨m, hmk⟩ a (by simp [hne])
      · simp [finExtend_eq, hmk]
    exact mul_le_of_le_one_right (abs_nonneg c) hle
  · simp [hab]

private lemma polyBound_diagOff {k : ℕ} {Γ : Type*} [DecidableEq Γ]
    (hk : 0 < k) (j₀ : Γ) (c : ℝ) :
    PolyBound ⟨0, hk⟩ j₀
      (fun φ _ ↦ Matrix.diagonal fun j ↦ if j = j₀ then 0 else c * φ ⟨0, hk⟩ j) 0 := by
  intro a b; refine ⟨|c|, abs_nonneg c, fun φ hφ t ↦ ?_⟩
  dsimp only; rw [pow_zero, mul_one]; by_cases hab : a = b
  · subst hab; simp only [Matrix.diagonal_apply_eq]; split_ifs with ha
    · simp
    · simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg c) (hφ ⟨0, hk⟩ a (by simp [ha]))
  · simp [hab]

private def w1LeadCoeff (u dt : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => Real.sqrt |u| * Real.sqrt dt / 2
  | m + 2 => (|u| * dt / 4) * (w1LeadCoeff u dt (m + 1)) ^ 3
private lemma w1LeadCoeff_succ {u dt : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    w1LeadCoeff u dt (m + 1) = (|u| * dt / 4) * (w1LeadCoeff u dt m) ^ 3 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rfl
private lemma w1LeadCoeff_pos {u dt : ℝ} (hu : u ≠ 0) (hdt : 0 < dt) :
    ∀ {m : ℕ}, 1 ≤ m → 0 < w1LeadCoeff u dt m
  | 0, hm => by omega
  | 1, _ => by dsimp [w1LeadCoeff]; positivity
  | m + 2, _ => by
    rw [w1LeadCoeff_succ (by omega)]
    exact mul_pos (by positivity) (pow_pos (w1LeadCoeff_pos hu hdt (by omega)) 3)
private lemma w1LeadCoeff_step_scalar (u dt t : ℝ) (m d : ℕ) (hm : 1 ≤ m) :
    -(1 / 2 : ℝ) * ((((-1 : ℝ) ^ m * w1LeadCoeff u dt m) * t ^ d) *
      ((|u| * dt / 2 * ((-1 : ℝ) ^ m * w1LeadCoeff u dt m)) * t ^ d) *
      (((-1 : ℝ) ^ m * w1LeadCoeff u dt m) * t ^ d)) =
    (-1 : ℝ) ^ (m + 1) * w1LeadCoeff u dt (m + 1) * t ^ (3 * d) := by
  have h13 : ((-1 : ℝ) ^ m) ^ 3 = (-1 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have ht3 : (t ^ d) ^ 3 = t ^ (3 * d) := by rw [← pow_mul, mul_comm]
  have hsign : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by ring
  calc _ = -((|u| * dt / 4) * w1LeadCoeff u dt m ^ 3 * ((-1 : ℝ) ^ m) ^ 3 * (t ^ d) ^ 3) := by ring
    _ = _ := by rw [h13, ht3, hsign, w1LeadCoeff_succ hm]; ring

private lemma poly_step_sub_smul {ι : Type*} (X Y Z : Matrix ι ι ℝ) :
    (1 / 2 : ℝ) • (X - (Y + Z)) = (1 / 2 : ℝ) • X + (-(1 / 2 : ℝ) • Y) - (1 / 2 : ℝ) • Z := by
  simp only [smul_sub, smul_add, neg_smul]; abel

private lemma w1Traj_poly_asymptotics {k : ℕ} {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (hk : 0 < k) (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (j₀ : Γ) :
    ∀ {m : ℕ}, 1 ≤ m →
      let d := 3 ^ (m - 1)
      (∃ R : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ, PolyBound ⟨0, hk⟩ j₀ R (d - 1) ∧
        ∀ φ t, (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) m).rhoUp =
          (((-1 : ℝ) ^ m * w1LeadCoeff u dt m * t ^ d) • unitDiag j₀) + R φ t) ∧
      PolyBound ⟨0, hk⟩ j₀
        (fun φ t ↦ (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) m).fUp) (d - 1)
  | 0, hm => by omega
  | 1, _ => by
    dsimp only; norm_num
    let R₁ : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ := fun φ _ ↦ -(dt / 2) • ε -
      (Real.sqrt |u| / 2) • Matrix.diagonal
        (fun j ↦ if j = j₀ then 0 else Real.sqrt dt * φ ⟨0, hk⟩ j)
    have hR₁ : PolyBound ⟨0, hk⟩ j₀ R₁ 0 := polyBound_sub
      (polyBound_const ⟨0, hk⟩ j₀ (-(dt / 2) • ε))
      (polyBound_smul _ (polyBound_diagOff hk j₀ (Real.sqrt dt)))
    refine ⟨⟨R₁, hR₁, fun φ t ↦ ?_⟩, fun a b ↦ ?_⟩
    · rw [w1Traj_succ_rhoUp, w1Traj_zero]; dsimp only
      rw [show diagExtract (0 : Matrix Γ Γ ℝ) = 0 by ext a b; simp [diagExtract_apply],
        smul_zero, add_zero]
      ext i j
      simp only [R₁, Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, one_mul, mul_one,
        Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, unitDiag_apply, finExtend_eq, hk,
        ↓reduceDIte, coordUpdate, w1LeadCoeff]
      by_cases hij : i = j <;> by_cases hi : i = j₀ <;> by_cases hj : j = j₀ <;>
        simp [hij, hi, hj, Ne.symm] <;> ring
    · have hf0 : ∀ φ t, (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) 1).fUp a b = 0 := fun φ t ↦ by
        rw [w1Traj_succ_fUp, w1Traj_zero]; simp
      simpa only [hf0] using scalarPolyBound_const ⟨0, hk⟩ j₀ 0
  | m + 2, _ => by
    obtain ⟨⟨R, hR, hrho⟩, hf⟩ := w1Traj_poly_asymptotics hk ε u dt j₀ (m := m + 1) (by omega)
    set d := 3 ^ (m + 1 - 1); have hd_pos : 1 ≤ d := Nat.one_le_pow _ 3 (by omega)
    have hd_next : 3 ^ (m + 2 - 1) = 3 * d := by
      have hidx : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
      rw [hidx, pow_succ']
    rw [hd_next]; let α : ℝ := (-1 : ℝ) ^ (m + 1) * w1LeadCoeff u dt (m + 1)
    let β : ℝ := (|u| * dt / 2) * α
    let rhoN := fun φ t ↦ (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 1)).rhoUp
    let fN := fun φ t ↦ (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 1)).fUp
    let dhN := fun φ t ↦ -(dt • ε) + ((|u| * dt / 2) • diagExtract (rhoN φ t)) -
      Real.sqrt |u| • Matrix.diagonal
        (Real.sqrt dt • finExtend (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 1))
    let A : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ := fun _ t ↦ (α * t ^ d) • unitDiag j₀
    let B : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ := fun _ t ↦ (β * t ^ d) • unitDiag j₀
    let D := fun φ t ↦ -(dt • ε) + (|u| * dt / 2) • diagExtract (R φ t) -
      Real.sqrt |u| • Matrix.diagonal
        (Real.sqrt dt • finExtend (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 1))
    have hA : PolyBound ⟨0, hk⟩ j₀ A d := polyBound_smul_pow ⟨0, hk⟩ j₀ α d (unitDiag j₀)
    have hB : PolyBound ⟨0, hk⟩ j₀ B d := polyBound_smul_pow ⟨0, hk⟩ j₀ β d (unitDiag j₀)
    have hrho_d : PolyBound ⟨0, hk⟩ j₀ rhoN d := by
      rw [show rhoN = fun φ t ↦ A φ t + R φ t from funext fun φ ↦ funext fun t ↦ hrho φ t]
      exact polyBound_add hA (polyBound_mono (by omega) hR)
    have hD : PolyBound ⟨0, hk⟩ j₀ D (d - 1) := polyBound_sub
      (polyBound_add (polyBound_mono (Nat.zero_le (d - 1))
          (polyBound_const ⟨0, hk⟩ j₀ (-(dt • ε))))
        (polyBound_smul _ (polyBound_diagExtract hR)))
      (polyBound_mono (Nat.zero_le (d - 1)) (polyBound_smul (Real.sqrt |u|)
        (polyBound_diagonal_finExtend_pos hk j₀ (Real.sqrt dt) (m + 1) (by omega))))
    have hdh_eq : ∀ φ t, dhN φ t = B φ t + D φ t := fun φ t ↦ by
      have hsc : (|u| * dt / 2) • ((α * t ^ d) • unitDiag j₀ : Matrix Γ Γ ℝ) =
          (β * t ^ d) • unitDiag j₀ := by
        dsimp only [β]; rw [smul_smul]; congr 1; ring
      dsimp only [dhN, B, D, rhoN]; rw [hrho φ t, diagExtract_smul_add, smul_add, hsc]; abel
    have hdh_d : PolyBound ⟨0, hk⟩ j₀ dhN d := by
      rw [show dhN = fun φ t ↦ B φ t + D φ t from funext fun φ ↦ funext fun t ↦ hdh_eq φ t]
      exact polyBound_add hB (polyBound_mono (by omega) hD)
    have h1mF := polyBound_sub (polyBound_one (ι := Γ) ⟨0, hk⟩ j₀ (d - 1)) hf
    have h1pF := polyBound_add (polyBound_one (ι := Γ) ⟨0, hk⟩ j₀ (d - 1)) hf
    refine ⟨⟨fun φ t ↦ rhoN φ t + (1 / 2 : ℝ) • ((1 - fN φ t) * dhN φ t * (1 + fN φ t) -
        cubicErr (A φ t) (B φ t) (R φ t) (D φ t)), ?_, fun φ t ↦ ?_⟩, ?_⟩
    · exact polyBound_add (polyBound_mono (by omega) hrho_d) (polyBound_smul _ (polyBound_sub
        (polyBound_triple (3 * d - 1) h1mF hdh_d h1pF (by omega))
        (polyBound_cubicErr hd_pos hA hB hR hD)))
    · rw [w1Traj_succ_rhoUp]
      change rhoN φ t + (1 / 2 : ℝ) • ((1 - fN φ t) * dhN φ t * (1 + fN φ t) -
        rhoN φ t * dhN φ t * rhoN φ t) = _
      have hlead : -(1 / 2 : ℝ) • (A φ t * B φ t * A φ t) =
          ((-1 : ℝ) ^ (m + 2) * w1LeadCoeff u dt (m + 2) * t ^ (3 * d)) • unitDiag j₀ := by
        calc -(1 / 2 : ℝ) • (A φ t * B φ t * A φ t)
            = (-(1 / 2 : ℝ) * (((α * t ^ d) * (β * t ^ d)) * (α * t ^ d))) • unitDiag j₀ := by
              dsimp only [A, B]
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_mul, unitDiag_mul_unitDiag, unitDiag_mul_unitDiag,
                smul_smul, smul_smul, smul_smul]; congr 1; ring
          _ = _ := by rw [w1LeadCoeff_step_scalar u dt t (m + 1) d (by omega)]
      have hrho' : rhoN φ t = A φ t + R φ t := hrho φ t; dsimp only
      rw [hrho', hdh_eq φ t, cubicErr_eq, poly_step_sub_smul, hlead, smul_sub, ← hrho']; abel
    · have hf_eq : ∀ φ t, (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 2)).fUp =
          fN φ t + (1 / 2 : ℝ) • ((1 - fN φ t) * dhN φ t * rhoN φ t -
            ((1 - fN φ t) * dhN φ t * rhoN φ t)ᵀ) := fun φ t ↦ by rw [w1Traj_succ_fUp]
      simp only [hf_eq]; exact polyBound_antisym_step hd_pos le_rfl hf hdh_d hrho_d

private def w2LeadMat {Γ : Type*} [DecidableEq Γ] (j₀ : Γ) (e : ℝ) : RMat Γ :=
  ofSpinBlocks 0 (unitDiag j₀) (e • unitDiag j₀) 0
private def w2SpinExponent (εu : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => εu
  | m + 2 => (w2SpinExponent εu (m + 1)) ^ 2 * εu
private lemma w2SpinExponent_succ (εu : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    w2SpinExponent εu (m + 1) = (w2SpinExponent εu m) ^ 2 * εu := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rfl
private lemma w2LeadMat_mul_transpose_mul {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (j₀ : Γ) (e εu : ℝ) :
    w2LeadMat j₀ e * (w2LeadMat j₀ εu)ᵀ * w2LeadMat j₀ e = w2LeadMat j₀ (e ^ 2 * εu) := by
  have htr : (unitDiag j₀ : Matrix Γ Γ ℝ)ᵀ = unitDiag j₀ := by
    ext i j; by_cases hi : i = j₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj, unitDiag_apply]
  rw [← ofSpinBlocks_spinBlock (w2LeadMat j₀ e * (w2LeadMat j₀ εu)ᵀ * w2LeadMat j₀ e)]
  simp only [w2LeadMat, spinBlock_mul, spinBlock_transpose, spinBlock_ofSpinBlocks_uu,
    spinBlock_ofSpinBlocks_ud, spinBlock_ofSpinBlocks_du, spinBlock_ofSpinBlocks_dd,
    Matrix.transpose_zero, Matrix.transpose_smul, Matrix.zero_mul, Matrix.mul_zero, smul_zero,
    add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, htr, unitDiag_mul_unitDiag]
  congr 2; ring
private lemma polyBound_offDiag {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ} (εu : ℝ)
    {M : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ} {d : ℕ} (hM : PolyBound ℓ₀ j₀ M d) :
    PolyBound ℓ₀ j₀ (fun φ t ↦ ofSpinBlocks 0 (M φ t) (εu • M φ t) 0) d :=
  have h0 : PolyBound ℓ₀ j₀ (fun _ _ ↦ (0 : Matrix Γ Γ ℝ)) d :=
    polyBound_mono (Nat.zero_le d) (polyBound_const ℓ₀ j₀ 0)
  polyBound_ofSpinBlocks h0 hM (polyBound_smul εu hM) h0

private lemma w2Traj_poly_asymptotics {k : ℕ} {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (hk : 0 < k) (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (j₀ : Γ) :
    ∀ {m : ℕ}, 1 ≤ m →
      let d := 3 ^ (m - 1)
      (∃ R : (Fin k → Γ → ℝ) → ℝ → RMat Γ, PolyBound ⟨0, hk⟩ j₀ R (d - 1) ∧
        ∀ φ t, (w2Traj ε u εu dt (coordUpdate φ ⟨0, hk⟩ j₀ t) m).rho =
          (((-1 : ℝ) ^ m * w1LeadCoeff u dt m * t ^ d) •
            w2LeadMat j₀ (w2SpinExponent εu m)) + R φ t) ∧
      PolyBound ⟨0, hk⟩ j₀
        (fun φ t ↦ (w2Traj ε u εu dt (coordUpdate φ ⟨0, hk⟩ j₀ t) m).f) (d - 1)
  | 0, hm => by omega
  | 1, _ => by
    dsimp only; norm_num; let diagOff : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ := fun φ _ ↦
      Matrix.diagonal fun j ↦ if j = j₀ then 0 else Real.sqrt dt * φ ⟨0, hk⟩ j
    let R₁ : (Fin k → Γ → ℝ) → ℝ → RMat Γ := fun φ t ↦ -(dt / 2) • ofSpinBlocks ε 0 0 ε -
        (Real.sqrt |u| / 2) • ofSpinBlocks 0 (diagOff φ t) (εu • diagOff φ t) 0
    have hR₁ : PolyBound ⟨0, hk⟩ j₀ R₁ 0 := polyBound_sub
      (polyBound_const ⟨0, hk⟩ j₀ (-(dt / 2) • ofSpinBlocks ε 0 0 ε))
      (polyBound_smul _ (polyBound_offDiag εu (polyBound_diagOff hk j₀ (Real.sqrt dt))))
    have hR₁' : ∀ (σ : Spin) (a : Γ) (τ : Spin) (b : Γ),
        ScalarPolyBound ⟨0, hk⟩ j₀ (fun φ t ↦ R₁ φ t (σ, a) (τ, b)) 0 :=
      fun σ a τ b ↦ hR₁ (σ, a) (τ, b)
    refine ⟨⟨R₁, hR₁', fun φ t ↦ ?_⟩, fun σ a τ b ↦ ?_⟩
    · rw [w2Traj_succ_rho, w2Traj_zero]; dsimp only
      rw [spinBlock_zero, show diagExtract (0 : Matrix Γ Γ ℝ) =
        0 by ext a b; simp [diagExtract_apply],
        smul_zero, show (ofSpinBlocks (0 : Matrix Γ Γ ℝ) 0 0 0 : RMat Γ) = 0 by
          ext ⟨σ, a⟩ ⟨τ, b⟩; cases σ <;> cases τ <;> rfl,
        smul_zero, add_zero, sub_zero]
      simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero, one_mul, mul_one, zero_add]
      ext ⟨σ, i⟩ ⟨τ, j⟩
      cases σ <;> cases τ <;> simp only [R₁, diagOff, w2LeadMat, w2SpinExponent, w1LeadCoeff,
        ofSpinBlocks_up_up, ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply,
        Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, unitDiag_apply, finExtend_eq, hk,
        ↓reduceDIte, coordUpdate]
      · by_cases hij : i = j <;> simp [hij] <;> ring
      · by_cases hij : i = j <;> by_cases hi : i = j₀ <;> by_cases hj : j = j₀ <;>
          simp [hij, hi, hj, Ne.symm] <;> ring
      · by_cases hij : i = j <;> by_cases hi : i = j₀ <;> by_cases hj : j = j₀ <;>
          simp [hij, hi, hj, Ne.symm] <;> ring
      · by_cases hij : i = j <;> simp [hij] <;> ring
    · have hf0 : ∀ φ t, (w2Traj ε u εu dt (coordUpdate φ ⟨0, hk⟩ j₀ t) 1).f (σ, a) (τ, b) = 0 :=
        fun φ t ↦ by rw [w2Traj_succ_f, w2Traj_zero]; simp
      simpa only [hf0] using scalarPolyBound_const ⟨0, hk⟩ j₀ 0
  | m + 2, _ => by
    obtain ⟨⟨R, hR, hrho⟩, hf⟩ := w2Traj_poly_asymptotics hk ε u εu dt j₀ (m := m + 1) (by omega)
    set d := 3 ^ (m + 1 - 1); have hd_pos : 1 ≤ d := Nat.one_le_pow _ 3 (by omega)
    have hd_next : 3 ^ (m + 2 - 1) = 3 * d := by
      have hidx : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
      rw [hidx, pow_succ']
    rw [hd_next]; let α : ℝ := (-1 : ℝ) ^ (m + 1) * w1LeadCoeff u dt (m + 1)
    let β : ℝ := (|u| * dt / 2) * α; let eN : ℝ := w2SpinExponent εu (m + 1)
    let rhoN := fun φ t ↦ (w2Traj ε u εu dt (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 1)).rho
    let fN := fun φ t ↦ (w2Traj ε u εu dt (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 1)).f
    let dyN := fun φ t ↦
      Matrix.diagonal (Real.sqrt dt • finExtend (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 1))
    let dhN := fun φ t ↦ -(dt • ofSpinBlocks ε 0 0 ε) +
      ((|u| * dt / 2) • ofSpinBlocks 0 (diagExtract (spinBlock (rhoN φ t) .up .down))
        (εu • diagExtract (spinBlock (rhoN φ t) .up .down)) 0) -
      Real.sqrt |u| • ofSpinBlocks 0 (dyN φ t) (εu • dyN φ t) 0
    let A : (Fin k → Γ → ℝ) → ℝ → RMat Γ := fun _ t ↦ (α * t ^ d) • w2LeadMat j₀ eN
    let B : (Fin k → Γ → ℝ) → ℝ → RMat Γ := fun _ t ↦ (β * t ^ d) • w2LeadMat j₀ εu
    let Rud := fun φ t ↦ diagExtract (spinBlock (R φ t) .up .down)
    let D := fun φ t ↦ -(dt • ofSpinBlocks ε 0 0 ε) +
      ((|u| * dt / 2) • ofSpinBlocks 0 (Rud φ t) (εu • Rud φ t) 0) -
      Real.sqrt |u| • ofSpinBlocks 0 (dyN φ t) (εu • dyN φ t) 0
    have hA : PolyBound ⟨0, hk⟩ j₀ A d := polyBound_smul_pow ⟨0, hk⟩ j₀ α d (w2LeadMat j₀ eN)
    have hB : PolyBound ⟨0, hk⟩ j₀ B d := polyBound_smul_pow ⟨0, hk⟩ j₀ β d (w2LeadMat j₀ εu)
    have hrho_d : PolyBound ⟨0, hk⟩ j₀ rhoN d := by
      rw [show rhoN = fun φ t ↦ A φ t + R φ t from funext fun φ ↦ funext fun t ↦ hrho φ t]
      exact polyBound_add hA (polyBound_mono (by omega) hR)
    have hRud : PolyBound ⟨0, hk⟩ j₀ Rud (d - 1) :=
      polyBound_diagExtract (polyBound_spinBlock hR .up .down)
    have hdy_b : PolyBound ⟨0, hk⟩ j₀ dyN 0 :=
      polyBound_diagonal_finExtend_pos hk j₀ (Real.sqrt dt) (m + 1) (by omega)
    have hD : PolyBound ⟨0, hk⟩ j₀ D (d - 1) := polyBound_sub
      (polyBound_add (polyBound_mono (Nat.zero_le (d - 1))
          (polyBound_const ⟨0, hk⟩ j₀ (-(dt • ofSpinBlocks ε 0 0 ε))))
        (polyBound_smul _ (polyBound_offDiag εu hRud)))
      (polyBound_mono (Nat.zero_le (d - 1))
        (polyBound_smul (Real.sqrt |u|) (polyBound_offDiag εu hdy_b)))
    have hdh_eq : ∀ φ t, dhN φ t = B φ t + D φ t := fun φ t ↦ by
      have hsp : spinBlock (rhoN φ t) .up .down =
          (α * t ^ d) • unitDiag j₀ + spinBlock (R φ t) .up .down := by
        dsimp only [rhoN]; rw [hrho φ t, spinBlock_add, spinBlock_smul, w2LeadMat,
          spinBlock_ofSpinBlocks_ud]
      have hdiag : diagExtract (spinBlock (rhoN φ t) .up .down) =
          (α * t ^ d) • unitDiag j₀ + Rud φ t := by rw [hsp, diagExtract_smul_add]
      have hof : (|u| * dt / 2) • ofSpinBlocks 0 (diagExtract (spinBlock (rhoN φ t) .up .down))
            (εu • diagExtract (spinBlock (rhoN φ t) .up .down)) 0 =
          B φ t + (|u| * dt / 2) • ofSpinBlocks 0 (Rud φ t) (εu • Rud φ t) 0 := by
        rw [hdiag]; ext ⟨σ, a⟩ ⟨τ, b⟩
        cases σ <;> cases τ <;> simp [B, β, w2LeadMat] <;> split_ifs <;> ring
      dsimp only [dhN, D]; rw [hof]; abel
    have hdh_d : PolyBound ⟨0, hk⟩ j₀ dhN d := by
      rw [show dhN = fun φ t ↦ B φ t + D φ t from funext fun φ ↦ funext fun t ↦ hdh_eq φ t]
      exact polyBound_add hB (polyBound_mono (by omega) hD)
    have h1mF := polyBound_sub (polyBound_one (ι := SpinSite Γ) ⟨0, hk⟩ j₀ (d - 1)) hf
    have h1pFt := polyBound_add (polyBound_one (ι := SpinSite Γ) ⟨0, hk⟩ j₀ (d - 1))
      (polyBound_triple (d - 1) (polyBound_const ⟨0, hk⟩ j₀ swapP) hf
        (polyBound_const ⟨0, hk⟩ j₀ swapP) (by omega))
    refine ⟨⟨fun φ t ↦ rhoN φ t + (1 / 2 : ℝ) • ((1 - fN φ t) * dhN φ t *
        (1 + swapP * fN φ t * swapP) -
        cubicErr (A φ t) (B φ t)ᵀ (R φ t) (D φ t)ᵀ), ?_, fun φ t ↦ ?_⟩, ?_⟩
    · exact polyBound_add (polyBound_mono (by omega) hrho_d) (polyBound_smul _ (polyBound_sub
        (polyBound_triple (3 * d - 1) h1mF hdh_d h1pFt (by omega))
        (polyBound_cubicErr hd_pos hA (polyBound_transpose hB) hR (polyBound_transpose hD))))
    · rw [w2Traj_succ_rho]
      change rhoN φ t + (1 / 2 : ℝ) • ((1 - fN φ t) * dhN φ t * (1 + swapP * fN φ t * swapP) -
        rhoN φ t * (dhN φ t)ᵀ * rhoN φ t) = _
      have hlead : -(1 / 2 : ℝ) • (A φ t * (B φ t)ᵀ * A φ t) =
          ((-1 : ℝ) ^ (m + 2) * w1LeadCoeff u dt (m + 2) * t ^ (3 * d)) •
            w2LeadMat j₀ (w2SpinExponent εu (m + 2)) := by
        calc -(1 / 2 : ℝ) • (A φ t * (B φ t)ᵀ * A φ t)
            = (-(1 / 2 : ℝ) * (((α * t ^ d) * (β * t ^ d)) * (α * t ^ d))) •
                w2LeadMat j₀ (eN ^ 2 * εu) := by
              dsimp only [A, B]
              rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_smul, Matrix.smul_mul, w2LeadMat_mul_transpose_mul,
                smul_smul, smul_smul, smul_smul]; congr 1; ring
          _ = _ := by
              rw [w1LeadCoeff_step_scalar u dt t (m + 1) d (by omega),
                ← w2SpinExponent_succ εu (by omega)]
      have hrho' : rhoN φ t = A φ t + R φ t := hrho φ t; dsimp only
      rw [hrho', hdh_eq φ t, Matrix.transpose_add, cubicErr_eq, poly_step_sub_smul, hlead,
        smul_sub, ← hrho']; abel
    · have hf_eq : ∀ φ t, (w2Traj ε u εu dt (coordUpdate φ ⟨0, hk⟩ j₀ t) (m + 2)).f =
          fN φ t + (1 / 2 : ℝ) • ((1 - fN φ t) * dhN φ t * (rhoN φ t)ᵀ -
            ((1 - fN φ t) * dhN φ t * (rhoN φ t)ᵀ)ᵀ) := fun φ t ↦ by rw [w2Traj_succ_f]
      simp only [hf_eq]
      exact polyBound_antisym_step hd_pos le_rfl hf hdh_d (polyBound_transpose hrho_d)

private def stepEnergy {Γ : Type*} [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    (K M : Matrix Γ Γ ℝ) : ℝ := Matrix.trace (ε * K) - (|u| / 4) * ∑ j : Γ, (M j j) ^ 2

private lemma exists_poly_domination_threshold {k : ℕ} {Γ : Type*} {ℓ₀ : Fin k} {j₀ : Γ}
    {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 3 ≤ m)
    {Err : (Fin k → Γ → ℝ) → ℝ → ℝ} (hErr : ScalarPolyBound ℓ₀ j₀ Err (m - 1)) :
    ∃ T : ℝ, ∀ φ, OffUnit φ ℓ₀ j₀ → ∀ t ≥ T, t ^ 2 ≤ a * t ^ m + Err φ t := by
  rcases hErr with ⟨C, hC, hErr⟩; let B : ℝ := C * 2 ^ (m - 1)
  refine ⟨max 1 ((B + 1) / a), fun φ hφ t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have herr_abs : |Err φ t| ≤ B * t ^ (m - 1) := by
    have h1t : 1 + |t| ≤ 2 * t := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |Err φ t| ≤ C * (1 + |t|) ^ (m - 1) := hErr φ hφ t
      _ ≤ C * (2 * t) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1t _) hC
      _ = B * t ^ (m - 1) := by dsimp [B]; rw [mul_pow]; ring
  have herr_low : -(B * t ^ (m - 1)) ≤ Err φ t := (abs_le.mp herr_abs).1
  have hpow2 : t ^ 2 ≤ t ^ (m - 1) := pow_le_pow_right₀ ht1 (by omega)
  have hlead : (B + 1) * t ^ (m - 1) ≤ a * t ^ m := by
    have hat : B + 1 ≤ a * t := mul_comm t a ▸ (div_le_iff₀ ha).mp ((le_max_right _ _).trans ht)
    calc (B + 1) * t ^ (m - 1) ≤ (a * t) * t ^ (m - 1) :=
          mul_le_mul_of_nonneg_right hat (by positivity)
      _ = a * t ^ m := by rw [mul_assoc, ← pow_succ']; congr 2; omega
  linarith

private lemma not_integrable_of_stepEnergy_asymptotics {k : ℕ} (hk3 : 3 ≤ k)
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] (ε : Matrix Γ Γ ℝ)
    {u dt : ℝ} (hu : u ≠ 0) (hdt : 0 < dt) (W : (Fin k → Γ → ℝ) → ℝ)
    (K M : ℕ → (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ)
    (hW : ∀ φ t, W (coordUpdate φ ⟨0, by omega⟩ (Classical.arbitrary Γ) t) =
      Real.exp (-dt * ∑ ℓ : Fin k, stepEnergy ε u (K ℓ.val φ t) (M ℓ.val φ t)))
    (hKM0 : ∀ φ t, K 0 φ t = 0 ∧ M 0 φ t = 0)
    (hKM : ∀ m, 1 ≤ m → m ≤ k - 1 →
      PolyBound ⟨0, by omega⟩ (Classical.arbitrary Γ) (K m) (3 ^ (m - 1)) ∧
      PolyBound ⟨0, by omega⟩ (Classical.arbitrary Γ) (M m) (3 ^ (m - 1)))
    (hMlast : ∃ (α : ℝ) (R : (Fin k → Γ → ℝ) → ℝ → Matrix Γ Γ ℝ),
      α ≠ 0 ∧ PolyBound ⟨0, by omega⟩ (Classical.arbitrary Γ) R (3 ^ (k - 2) - 1) ∧
      ∀ φ t, M (k - 1) φ t = (α * t ^ (3 ^ (k - 2))) • unitDiag (Classical.arbitrary Γ) + R φ t) :
    ¬ Integrable W (reducedGaussianMeasure Γ k) := by
  let hk : 0 < k := by omega
  let ℓ₀ : Fin k := ⟨0, hk⟩; set j₀ : Γ := Classical.arbitrary Γ
  have hnonneg : ∀ φ, 0 ≤ W φ := fun φ ↦ by
    have h := hW φ (φ ℓ₀ j₀); rw [coordUpdate_self] at h; rw [h]; exact (Real.exp_pos _).le
  set D : ℕ := 3 ^ (k - 2); have hD3 : 3 ≤ D := le_self_pow₀ (by norm_num) (by omega)
  have hD_eq : D = 3 * 3 ^ (k - 3) := by
    have hk23 : k - 2 = (k - 3) + 1 := by omega
    change 3 ^ (k - 2) = 3 * 3 ^ (k - 3); rw [hk23, pow_succ']
  let ℓ_last : Fin k := ⟨k - 1, by omega⟩; have hrest_step : ∀ ℓ ∈ Finset.univ.erase ℓ_last,
      ScalarPolyBound ℓ₀ j₀ (fun φ t ↦ stepEnergy ε u (K ℓ.val φ t) (M ℓ.val φ t)) (2 * D - 1) := by
    intro ℓ hℓ; have hne : ℓ ≠ ℓ_last := Finset.ne_of_mem_erase hℓ
    by_cases h0 : ℓ.val = 0
    · rw [show (fun φ t ↦ stepEnergy ε u (K ℓ.val φ t) (M ℓ.val φ t)) = fun _ _ ↦ 0 by
        ext φ t; simp [stepEnergy, h0, (hKM0 φ t).1, (hKM0 φ t).2]]
      exact scalarPolyBound_mono (Nat.zero_le _) (scalarPolyBound_const ℓ₀ j₀ 0)
    · have h1 : 1 ≤ ℓ.val := by omega
      have hle : ℓ.val ≤ k - 2 := by
        have hlt : ℓ.val ≠ k - 1 := fun heq ↦ hne (Fin.ext heq); omega
      set dℓ := 3 ^ (ℓ.val - 1)
      have hdℓ_le : dℓ ≤ 3 ^ (k - 3) := Nat.pow_le_pow_right (Nat.succ_pos 2) (by omega)
      rcases hKM ℓ.val h1 (by omega) with ⟨hKℓ, hMℓ⟩; exact scalarPolyBound_sub
        (scalarPolyBound_mono (by omega : dℓ ≤ 2 * D - 1) (polyBound_trace
          (polyBound_mono (by omega) (polyBound_mul (polyBound_const ℓ₀ j₀ ε) hKℓ))))
        (scalarPolyBound_smul _ (scalarPolyBound_sum Finset.univ fun j _ ↦ by
          simpa only [sq] using
            scalarPolyBound_mono (by omega : dℓ + dℓ ≤ 2 * D - 1)
              (scalarPolyBound_mul (hMℓ j j) (hMℓ j j))))
  have hrest_sum : ScalarPolyBound ℓ₀ j₀
      (fun φ t ↦ ∑ ℓ ∈ Finset.univ.erase ℓ_last, stepEnergy ε u (K ℓ.val φ t) (M ℓ.val φ t))
      (2 * D - 1) := scalarPolyBound_sum _ hrest_step
  rcases hMlast with ⟨α, R, hα, hR, hMlast_eq⟩
  have hkm2 : 3 ^ (k - 1 - 1) = D := congrArg (3 ^ ·) (by omega)
  have hKlast : ScalarPolyBound ℓ₀ j₀
      (fun φ t ↦ Matrix.trace (ε * K (k - 1) φ t)) (2 * D - 1) :=
    scalarPolyBound_mono (by omega : D ≤ 2 * D - 1) (polyBound_trace
      (polyBound_mono (by omega) (polyBound_mul (polyBound_const ℓ₀ j₀ ε)
        (hkm2 ▸ (hKM (k - 1) (by omega) le_rfl).1))))
  let err_j0 : (Fin k → Γ → ℝ) → ℝ → ℝ := fun φ t ↦
    2 * α * (t ^ D * R φ t j₀ j₀) + R φ t j₀ j₀ * R φ t j₀ j₀
  have herr_j0 : ScalarPolyBound ℓ₀ j₀ err_j0 (2 * D - 1) :=
    scalarPolyBound_add
      (scalarPolyBound_mono (by omega : D + (D - 1) ≤ 2 * D - 1)
        (scalarPolyBound_pow_mul (2 * α) D (hR j₀ j₀)))
      (scalarPolyBound_mono (by omega : (D - 1) + (D - 1) ≤ 2 * D - 1)
        (scalarPolyBound_mul (hR j₀ j₀) (hR j₀ j₀)))
  let err_diag : (Fin k → Γ → ℝ) → ℝ → ℝ := fun φ t ↦
    err_j0 φ t + ∑ j ∈ Finset.univ.erase j₀, (M (k - 1) φ t j j) ^ 2
  have herr_diag : ScalarPolyBound ℓ₀ j₀ err_diag (2 * D - 1) :=
    scalarPolyBound_add herr_j0 (scalarPolyBound_sum _ fun j hj ↦ by
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      rw [show (fun φ t ↦ (M (k - 1) φ t j j) ^ 2) = fun φ t ↦ R φ t j j * R φ t j j by
        ext φ t; simp [hMlast_eq φ t, unitDiag_apply, hne, sq]]
      exact scalarPolyBound_mono (by omega : (D - 1) + (D - 1) ≤ 2 * D - 1)
        (scalarPolyBound_mul (hR j j) (hR j j)))
  have hdiag_split : ∀ φ t, ∑ j : Γ, (M (k - 1) φ t j j) ^ 2 =
      α ^ 2 * t ^ (2 * D) + err_diag φ t := by
    intro φ t
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (M (k - 1) φ t j j) ^ 2) (Finset.mem_univ j₀),
      show (M (k - 1) φ t j₀ j₀) ^ 2 = α ^ 2 * t ^ (2 * D) + err_j0 φ t by
        simp only [hMlast_eq φ t, Matrix.add_apply, Matrix.smul_apply, unitDiag_apply,
          and_self, ↓reduceIte, smul_eq_mul, err_j0]
        rw [show 2 * D = D + D by omega, pow_add]; ring]
    dsimp only [err_diag]; ring
  let Err : (Fin k → Γ → ℝ) → ℝ → ℝ := fun φ t ↦
    -dt * (Matrix.trace (ε * K (k - 1) φ t) - (|u| / 4) * err_diag φ t +
      ∑ ℓ ∈ Finset.univ.erase ℓ_last, stepEnergy ε u (K ℓ.val φ t) (M ℓ.val φ t))
  have hErr : ScalarPolyBound ℓ₀ j₀ Err (2 * D - 1) := scalarPolyBound_smul (-dt)
    (scalarPolyBound_add (scalarPolyBound_sub hKlast (scalarPolyBound_smul _ herr_diag)) hrest_sum)
  rcases exists_poly_domination_threshold (by positivity : 0 < (|u| * dt / 4) * α ^ 2)
      (by omega : 3 ≤ 2 * D) hErr with ⟨T, hT⟩
  refine not_integrable_of_k_ge_3_exp_sq_lower_bound ℓ₀ j₀ W hnonneg ⟨T, fun φ hφ t ht ↦ ?_⟩
  rw [hW φ t, Real.exp_le_exp, ← Finset.add_sum_erase Finset.univ
    (fun ℓ : Fin k ↦ stepEnergy ε u (K ℓ.val φ t) (M ℓ.val φ t)) (Finset.mem_univ ℓ_last)]
  have hlast_val : ℓ_last.val = k - 1 := rfl
  rw [hlast_val, stepEnergy, hdiag_split φ t, show -dt * (Matrix.trace (ε * K (k - 1) φ t) -
      (|u| / 4) * (α ^ 2 * t ^ (2 * D) + err_diag φ t) +
      ∑ ℓ ∈ Finset.univ.erase ℓ_last, stepEnergy ε u (K ℓ.val φ t) (M ℓ.val φ t)) =
      ((|u| * dt / 4) * α ^ 2) * t ^ (2 * D) + Err φ t by dsimp only [Err]; ring]
  exact hT φ hφ t ht

/-- For any nonempty finite lattice `Γ` and any real hopping matrix `ε`, at any $k \ge 3$ steps
`w1BoltzmannWeight` fails to be integrable under `reducedGaussianMeasure Γ k` whenever $u \ne 0$
and $dt > 0$. -/
theorem not_integrable_w1BoltzmannWeight {k : ℕ} (hk3 : 3 ≤ k) {Γ : Type*}
    [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] (ε : Matrix Γ Γ ℝ) {u dt : ℝ}
    (hu : u ≠ 0) (hdt : 0 < dt) :
    ¬ Integrable (w1BoltzmannWeight ε u dt : (Fin k → Γ → ℝ) → ℝ)
      (reducedGaussianMeasure Γ k) := by
  have hk : 0 < k := by omega
  let j₀ : Γ := Classical.arbitrary Γ
  have hW : ∀ φ t, w1BoltzmannWeight ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) =
      Real.exp (-dt * ∑ ℓ : Fin k, stepEnergy ε u
        (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) ℓ.val).rhoUp
        (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) ℓ.val).rhoUp) := fun φ t ↦ by
    rw [w1BoltzmannWeight_def]; congr 1
    simp_rw [w1HalfFillingEnergyW_eq, stepEnergy]; rw [← Finset.sum_mul]; ring
  refine not_integrable_of_stepEnergy_asymptotics hk3 ε hu hdt (w1BoltzmannWeight ε u dt)
    (fun m φ t ↦ (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) m).rhoUp)
    (fun m φ t ↦ (w1Traj ε u dt (coordUpdate φ ⟨0, hk⟩ j₀ t) m).rhoUp) hW
    (fun φ t ↦ ⟨by rw [w1Traj_zero], by rw [w1Traj_zero]⟩)
    (fun m hm1 _ ↦ by
      obtain ⟨R, hR, hrho⟩ := (w1Traj_poly_asymptotics hk ε u dt j₀ hm1).1
      have hrho_d := (funext fun φ ↦ funext fun t ↦ hrho φ t) ▸
        polyBound_add (polyBound_smul_pow ⟨0, hk⟩ j₀ _ _ (unitDiag j₀))
          (polyBound_mono (Nat.sub_le _ _) hR)
      exact ⟨hrho_d, hrho_d⟩)
    (by
      obtain ⟨R, hR, hrho⟩ := (w1Traj_poly_asymptotics hk ε u dt j₀ (m := k - 1) (by omega)).1
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hk2] at hR hrho
      exact ⟨(-1 : ℝ) ^ (k - 1) * w1LeadCoeff u dt (k - 1), R,
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (w1LeadCoeff_pos hu hdt (by omega)).ne',
        hR, hrho⟩)

/-- For any nonempty finite lattice `Γ`, any real hopping matrix `ε`, and any auxiliary sign/scale
`εu`, at any $k \ge 3$ steps `w2BoltzmannWeight` fails to be integrable under
`reducedGaussianMeasure Γ k` whenever $u \ne 0$ and $dt > 0$. -/
theorem not_integrable_w2BoltzmannWeight {k : ℕ} (hk3 : 3 ≤ k) {Γ : Type*}
    [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] (ε : Matrix Γ Γ ℝ) {u dt : ℝ} (εu : ℝ)
    (hu : u ≠ 0) (hdt : 0 < dt) :
    ¬ Integrable (w2BoltzmannWeight ε u εu dt : (Fin k → Γ → ℝ) → ℝ)
      (reducedGaussianMeasure Γ k) := by
  have hk : 0 < k := by omega
  let j₀ : Γ := Classical.arbitrary Γ
  have hW : ∀ ξ t, w2BoltzmannWeight ε u εu dt (coordUpdate ξ ⟨0, hk⟩ j₀ t) =
      Real.exp (-dt * ∑ ℓ : Fin k, stepEnergy ε u
        (spinBlock (w2Traj ε u εu dt (coordUpdate ξ ⟨0, hk⟩ j₀ t) ℓ.val).rho .up .up)
        (spinBlock (w2Traj ε u εu dt (coordUpdate ξ ⟨0, hk⟩ j₀ t) ℓ.val).rho .up .down)) :=
    fun ξ t ↦ by
      rw [w2BoltzmannWeight_def]; congr 1
      simp_rw [w2HalfFillingEnergyW_eq, stepEnergy]; rw [← Finset.sum_mul]; ring
  refine not_integrable_of_stepEnergy_asymptotics hk3 ε hu hdt (w2BoltzmannWeight ε u εu dt)
    (fun m ξ t ↦ spinBlock (w2Traj ε u εu dt (coordUpdate ξ ⟨0, hk⟩ j₀ t) m).rho .up .up)
    (fun m ξ t ↦ spinBlock (w2Traj ε u εu dt (coordUpdate ξ ⟨0, hk⟩ j₀ t) m).rho .up .down) hW
    (fun ξ t ↦ ⟨by rw [w2Traj_zero, spinBlock_zero], by rw [w2Traj_zero, spinBlock_zero]⟩)
    (fun m hm1 _ ↦ by
      obtain ⟨R, hR, hrho⟩ := (w2Traj_poly_asymptotics hk ε u εu dt j₀ hm1).1
      have hrho_d := (funext fun ξ ↦ funext fun t ↦ hrho ξ t) ▸
        polyBound_add (polyBound_smul_pow ⟨0, hk⟩ j₀ _ _ _) (polyBound_mono (Nat.sub_le _ _) hR)
      exact ⟨polyBound_spinBlock hrho_d .up .up, polyBound_spinBlock hrho_d .up .down⟩)
    (by
      obtain ⟨R, hR, hrho⟩ :=
        (w2Traj_poly_asymptotics hk ε u εu dt j₀ (m := k - 1) (by omega)).1
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hk2] at hR hrho
      refine ⟨(-1 : ℝ) ^ (k - 1) * w1LeadCoeff u dt (k - 1),
        fun ξ t ↦ spinBlock (R ξ t) .up .down,
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (w1LeadCoeff_pos hu hdt (by omega)).ne',
        polyBound_spinBlock hR .up .down, fun ξ t ↦ ?_⟩
      rw [hrho ξ t, spinBlock_add, spinBlock_smul, w2LeadMat, spinBlock_ofSpinBlocks_ud])

end SharpNonIntegrability

end Papers.arxiv_2511_13581
