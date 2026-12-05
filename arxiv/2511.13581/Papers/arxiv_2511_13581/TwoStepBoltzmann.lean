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

public import Papers.arxiv_2511_13581.BoltzmannCutoff

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Two-Step Gaussian Integrability and Sharp Forward-Euler Thresholds

Formalizes the $k = 2$ Gaussian integrability regime ($|u|\,dt < \sqrt{8}$) and sharp
non-integrability counterexamples ($k = 2$ with $|u|\,dt \ge \sqrt{8}$, and $k \ge 3$ with
$u \ne 0$, $dt > 0$) for Detlef Lehmann, *Thermodynamics of the Fermi-Hubbard Model through
Stochastic Calculus and Girsanov Transformation* (`arXiv:2511.13581v1`), under standard Lean
axioms:

1. **Unregularized two-step Gaussian integrability ($k = 2$, $|u|\,dt < \sqrt{8}$)**: establishes
   polynomial-exponential domination and Gaussian integrability/positivity for `w1BoltzmannWeight`
   and `w2BoltzmannWeight`, together with the unregularized $k = 2$ Theorems 4.3–4.4 expectation
   identities and Section 4.4 rescaling ratios.
2. **Sharp forward-Euler non-integrability counterexamples**: proves failure of Gaussian
   integrability of `w1BoltzmannWeight` on $\Gamma = \mathrm{Fin}\,1$, $\varepsilon = 0$ at $k = 2$
   whenever $|u|\,dt \ge \sqrt{8}$ (`not_integrable_w1BoltzmannWeight_k2_ge`), and at every
   $k \ge 3$ whenever $u \ne 0$ and $dt > 0$ (`not_integrable_w1BoltzmannWeight_k_ge_3`).

## Formalization notes

See `README.md` for finite-$k$ forward-Euler counterexample and repair notes.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_13581

open Filter Topology MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ENNReal NNReal

local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ

section ImportedDefAPI
variable {Γ : Type*}

private lemma finExtend_eq {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    finExtend φ n = if h : n < k then φ ⟨n, h⟩ else 0 := rfl

private lemma siteGaussianMeasure_eq [Fintype Γ] :
    siteGaussianMeasure Γ = Measure.pi fun _ : Γ ↦ gaussianReal 0 1 := rfl

private lemma w1HalfFillingDh_eq [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    (dx : Γ → ℝ) (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingDh ε u dt dx ρUp =
      -(dt • ε) + ((|u| * dt / 2) • diagExtract ρUp) -
        Real.sqrt |u| • Matrix.diagonal dx := rfl

private lemma w1HalfFillingStepRho_eq [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) :
    w1HalfFillingStepRho dh ρUp FUp =
      (1 / 2 : ℝ) • ((1 - FUp) * dh * (1 + FUp) - ρUp * dh * ρUp) := rfl

private lemma w1HalfFillingStepF_eq [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) :
    w1HalfFillingStepF dh ρUp FUp =
      (1 / 2 : ℝ) • ((1 - FUp) * dh * ρUp - ((1 - FUp) * dh * ρUp)ᵀ) := rfl

private lemma w1HalfFillingStep_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : Γ → ℝ) (S : W1UpPair Γ) :
    w1HalfFillingStep ε u dt dx S =
      let dh := w1HalfFillingDh ε u dt dx S.rhoUp
      ⟨S.rhoUp + w1HalfFillingStepRho dh S.rhoUp S.fUp,
        S.fUp + w1HalfFillingStepF dh S.rhoUp S.fUp⟩ := rfl

private lemma w1HalfFillingSeq_zero [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : ℕ → Γ → ℝ) :
    w1HalfFillingSeq ε u dt dx 0 = ⟨0, 0⟩ := rfl

private lemma w1HalfFillingSeq_succ [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : ℕ → Γ → ℝ) (n : ℕ) :
    w1HalfFillingSeq ε u dt dx (n + 1) =
      w1HalfFillingStep ε u dt (dx n) (w1HalfFillingSeq ε u dt dx n) := rfl

private lemma w1HalfFillingEnergyW_eq [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingEnergyW ε u ρUp =
      Matrix.trace (ε * ρUp) - (|u| / 4) * ∑ j : Γ, (ρUp j j) ^ 2 := rfl

private lemma w1Traj_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ} (φ : Fin k → Γ → ℝ) (n : ℕ) :
    w1Traj ε u dt φ n =
      w1HalfFillingSeq ε u dt (fun m ↦ Real.sqrt dt • finExtend φ m) n := rfl

private lemma w2HalfFillingZeroRSDh_eq [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ)
    (dy : Γ → ℝ) (ρ : RMat Γ) :
    w2HalfFillingZeroRSDh ε u εu dt dy ρ =
      -(dt • ofSpinBlocks ε 0 0 ε) +
        ((|u| * dt / 2) • ofSpinBlocks 0 (diagExtract (spinBlock ρ .up .down))
          (εu • diagExtract (spinBlock ρ .up .down)) 0) -
        Real.sqrt |u| • ofSpinBlocks 0 (Matrix.diagonal dy) (εu • Matrix.diagonal dy) 0 := rfl

private lemma w2HalfFillingStepRho_eq [DecidableEq Γ] [Fintype Γ] (dh ρ F : RMat Γ) :
    w2HalfFillingStepRho dh ρ F =
      let Ft := swapP * F * swapP
      (1 / 2 : ℝ) • ((1 - F) * dh * (1 + Ft) - ρ * dhᵀ * ρ) := rfl

private lemma w2HalfFillingZeroRSStepF_eq [DecidableEq Γ] [Fintype Γ] (dh ρ F : RMat Γ) :
    w2HalfFillingZeroRSStepF dh ρ F =
      (1 / 2 : ℝ) • ((1 - F) * dh * ρᵀ - ((1 - F) * dh * ρᵀ)ᵀ) := rfl

private lemma w2HalfFillingZeroRSStep_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : Γ → ℝ) (S : W2SpinPair Γ) :
    w2HalfFillingZeroRSStep ε u εu dt dy S =
      let dh := w2HalfFillingZeroRSDh ε u εu dt dy S.rho
      ⟨S.rho + w2HalfFillingStepRho dh S.rho S.f,
        S.f + w2HalfFillingZeroRSStepF dh S.rho S.f⟩ := rfl

private lemma w2HalfFillingZeroRSSeq_zero [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) :
    w2HalfFillingZeroRSSeq ε u εu dt dy 0 = ⟨0, 0⟩ := rfl

private lemma w2HalfFillingZeroRSSeq_succ [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (n : ℕ) :
    w2HalfFillingZeroRSSeq ε u εu dt dy (n + 1) =
      w2HalfFillingZeroRSStep ε u εu dt (dy n)
        (w2HalfFillingZeroRSSeq ε u εu dt dy n) := rfl

private lemma w2HalfFillingEnergyW_eq [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    (ρUpUp ρUpDown : Matrix Γ Γ ℝ) :
    w2HalfFillingEnergyW ε u ρUpUp ρUpDown =
      Matrix.trace (ε * ρUpUp) - (|u| / 4) * ∑ j : Γ, (ρUpDown j j) ^ 2 := rfl

private lemma w2Traj_eq [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ} (ξ : Fin k → Γ → ℝ) (n : ℕ) :
    w2Traj ε u εu dt ξ n =
      w2HalfFillingZeroRSSeq ε u εu dt (fun m ↦ Real.sqrt dt • finExtend ξ m) n := rfl

end ImportedDefAPI

/-! ### 1. Unregularized Two-Step Gaussian Integrability ($k = 2$, $|u|\,dt < \sqrt{8}$) -/

section TwoStepGaussianIntegrability

section PolyAndGaussianHelpers

private lemma integrable_one_add_abs_pow_mul_exp_quad_gaussianReal {c : ℝ} (hc : c < 1 / 2)
    (b : ℝ) (N : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ N * Real.exp (c * x ^ 2 + b * x)) (gaussianReal 0 1) := by
  have hvpos : 0 < 1 - 2 * c := by linarith
  let v : ℝ≥0 := ⟨(1 - 2 * c)⁻¹, (inv_pos.mpr hvpos).le⟩
  have hv : (v : ℝ) = (1 - 2 * c)⁻¹ := rfl
  have hvne : v ≠ 0 := Subtype.ext_iff.ne.mpr (inv_pos.mpr hvpos).ne'
  have hmem : b ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; exact Set.mem_univ b
  have hsum : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ N * (1 + |x| ^ N) * Real.exp (b * x))
      (gaussianReal 0 v) := by
    simpa only [Pi.add_apply, id_eq, pow_zero, one_mul, add_mul, mul_add, mul_assoc] using
      ((integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hmem 0).add
        (integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hmem N)).const_mul _
  have hbound : Integrable (fun x : ℝ ↦ (1 + |x|) ^ N * Real.exp (b * x)) (gaussianReal 0 v) :=
    hsum.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      by_cases h : |x| ≤ 1
      · exact (pow_le_pow_left₀ (by positivity) (by linarith) N).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg x) N]))
      · have hx1 : 1 < |x| := not_le.mp h
        have hle : 1 + |x| ≤ 2 * |x| := by linarith
        exact (pow_le_pow_left₀ (by positivity) hle N).trans <| by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
            (by positivity))
  rw [gaussianReal_of_var_ne_zero 0 hvne, integrable_withDensity_iff (measurable_gaussianPDF 0 v)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hbound
  let κ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi * (v : ℝ))
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := by positivity
  have hexp (x : ℝ) : c * x ^ 2 + b * x + -x ^ 2 / 2 = b * x + -x ^ 2 / (2 * (v : ℝ)) := by
    rw [hv]; simp_rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have h_id : (fun x : ℝ ↦ (1 + |x|) ^ N * Real.exp (c * x ^ 2 + b * x) *
        (gaussianPDF 0 1 x).toReal) =
      fun x ↦ κ * ((1 + |x|) ^ N * Real.exp (b * x) * (gaussianPDF 0 v x).toReal) :=
    funext fun x ↦ by
      simp only [toReal_gaussianPDF, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, κ]
      rw [show (1 + |x|) ^ N * Real.exp (c * x ^ 2 + b * x) * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-x ^ 2 / 2)) = (Real.sqrt (2 * Real.pi))⁻¹ * (1 + |x|) ^ N *
            (Real.exp (c * x ^ 2 + b * x) * Real.exp (-x ^ 2 / 2)) by ring,
        ← Real.exp_add, hexp, Real.exp_add]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * (1 + |x|) ^ N * (Real.exp (b * x) *
            Real.exp (-x ^ 2 / (2 * ↑v))) = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 *
              Real.pi * ↑v) * (Real.sqrt (2 * Real.pi * ↑v))⁻¹) * (1 + |x|) ^ N *
                (Real.exp (b * x) * Real.exp (-x ^ 2 / (2 * ↑v))) := by
            rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
        _ = _ := by ring
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top), h_id]
  exact hbound.const_mul κ

private def polyDom {Γ : Type*} [Fintype Γ] (k N : ℕ) (φ : Fin k → Γ → ℝ) : ℝ :=
  ∏ ℓ : Fin k, ∏ j : Γ, (1 + |φ ℓ j|) ^ N

private lemma polyDom_ge_one {Γ : Type*} [Fintype Γ] {k N : ℕ} (φ : Fin k → Γ → ℝ) :
    1 ≤ polyDom k N φ :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun ℓ _ ↦
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun j _ ↦
      one_le_pow₀ (by linarith [abs_nonneg (φ ℓ j)])

private lemma polyDom_mono {Γ : Type*} [Fintype Γ] {k M N : ℕ} (h : M ≤ N) (φ : Fin k → Γ → ℝ) :
    polyDom k M φ ≤ polyDom k N φ :=
  Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun ℓ _ ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      pow_le_pow_right₀ (by linarith [abs_nonneg (φ ℓ j)]) h

private lemma single_le_prod_one {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 1 ≤ u i) {i : ι} (hi : i ∈ s) : u i ≤ ∏ x ∈ s, u x := by
  classical
  rw [← Finset.mul_prod_erase s u hi]
  exact le_mul_of_one_le_right (by linarith [hu i hi]) (Finset.prod_induction _ (1 ≤ ·)
    (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun x hx ↦ hu x (Finset.mem_of_mem_erase hx))

private def ContPoly {Γ : Type*} [Fintype Γ] (k : ℕ) (f : (Fin k → Γ → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ C N, 0 ≤ C ∧ ∀ φ, |f φ| ≤ C * polyDom k N φ

section PolyCombinators
variable {Γ : Type*} [Fintype Γ] {k : ℕ} {f g : (Fin k → Γ → ℝ) → ℝ}

private lemma cpConst (c : ℝ) : ContPoly (Γ := Γ) k (fun _ ↦ c) :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun _ ↦ by simp [polyDom]⟩

private lemma cpEval (ℓ : Fin k) (j : Γ) :
    ContPoly (Γ := Γ) k (fun φ ↦ φ ℓ j) := by
  refine ⟨(continuous_apply j).comp (continuous_apply ℓ), 1, 1, zero_le_one, fun φ ↦ ?_⟩
  have h1 (a : ℝ) : 1 ≤ (1 + |a|) ^ 1 := one_le_pow₀ (by linarith [abs_nonneg a])
  have h2 := single_le_prod_one Finset.univ (fun j' : Γ ↦ (1 + |φ ℓ j'|) ^ 1)
    (fun j' _ ↦ h1 _) (Finset.mem_univ j)
  have h3 := single_le_prod_one Finset.univ (fun ℓ' : Fin k ↦ ∏ j' : Γ, (1 + |φ ℓ' j'|) ^ 1)
    (fun ℓ' _ ↦ Finset.prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le)
      le_rfl fun j' _ ↦ h1 _) (Finset.mem_univ ℓ)
  rw [one_mul]; exact (by simp : |φ ℓ j| ≤ (1 + |φ ℓ j|) ^ 1).trans (h2.trans h3)

private lemma cpAdd (hf : ContPoly k f) (hg : ContPoly k g) : ContPoly k (fun φ ↦ f φ + g φ) := by
  rcases hf with ⟨hfc, C₁, N₁, hC₁, hf⟩; rcases hg with ⟨hgc, C₂, N₂, hC₂, hg⟩
  refine ⟨hfc.add hgc, C₁ + C₂, max N₁ N₂, add_nonneg hC₁ hC₂, fun φ ↦ ?_⟩
  linarith [abs_add_le (f φ) (g φ), hf φ, hg φ,
    mul_le_mul_of_nonneg_left (polyDom_mono (k := k) (le_max_left N₁ N₂) φ) hC₁,
    mul_le_mul_of_nonneg_left (polyDom_mono (k := k) (le_max_right N₁ N₂) φ) hC₂]

private lemma cpMul (hf : ContPoly k f) (hg : ContPoly k g) : ContPoly k (fun φ ↦ f φ * g φ) := by
  rcases hf with ⟨hfc, C₁, N₁, hC₁, hf⟩; rcases hg with ⟨hgc, C₂, N₂, hC₂, hg⟩
  refine ⟨hfc.mul hgc, C₁ * C₂, N₁ + N₂, mul_nonneg hC₁ hC₂, fun φ ↦ ?_⟩
  rw [abs_mul, show polyDom k (N₁ + N₂) φ = polyDom k N₁ φ * polyDom k N₂ φ by
    simp only [polyDom, ← Finset.prod_mul_distrib, pow_add]]
  exact (mul_le_mul (hf φ) (hg φ) (abs_nonneg _) (mul_nonneg hC₁
    (le_trans zero_le_one (polyDom_ge_one (k := k) φ)))).trans_eq (by ring)

private lemma cpCmul (c : ℝ) (hf : ContPoly k f) : ContPoly k (fun φ ↦ c * f φ) :=
  cpMul (cpConst c) hf

private lemma cpSub (hf : ContPoly k f) (hg : ContPoly k g) : ContPoly k (fun φ ↦ f φ - g φ) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using cpAdd hf (cpCmul (-1) hg)

private lemma cpSq (hf : ContPoly k f) : ContPoly k (fun φ ↦ f φ ^ 2) := by
  simpa only [pow_two] using cpMul hf hf

private lemma cpSum {ι : Type*} (s : Finset ι) {h : ι → (Fin k → Γ → ℝ) → ℝ}
    (hh : ∀ i ∈ s, ContPoly k (h i)) : ContPoly k (fun φ ↦ ∑ i ∈ s, h i φ) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using cpConst 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact cpAdd (hh a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))

private def ContPolyMat {ι : Type*} (M : (Fin k → Γ → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∀ i j, ContPoly k (fun φ ↦ M φ i j)

private lemma cpMatConst {ι : Type*} (M : Matrix ι ι ℝ) :
    ContPolyMat (Γ := Γ) (k := k) (fun _ ↦ M) := fun i j ↦ cpConst (M i j)

private lemma cpMatAdd {ι : Type*} {A B : (Fin k → Γ → ℝ) → Matrix ι ι ℝ} (hA : ContPolyMat A)
    (hB : ContPolyMat B) : ContPolyMat (fun φ ↦ A φ + B φ) := fun i j ↦ cpAdd (hA i j) (hB i j)

private lemma cpMatSub {ι : Type*} {A B : (Fin k → Γ → ℝ) → Matrix ι ι ℝ} (hA : ContPolyMat A)
    (hB : ContPolyMat B) : ContPolyMat (fun φ ↦ A φ - B φ) := fun i j ↦ cpSub (hA i j) (hB i j)

private lemma cpMatSmul {ι : Type*} (c : ℝ) {A : (Fin k → Γ → ℝ) → Matrix ι ι ℝ}
    (hA : ContPolyMat A) : ContPolyMat (fun φ ↦ c • A φ) := fun i j ↦ cpCmul c (hA i j)

private lemma cpMatMul {ι : Type*} [Fintype ι] {A B : (Fin k → Γ → ℝ) → Matrix ι ι ℝ}
    (hA : ContPolyMat A) (hB : ContPolyMat B) : ContPolyMat (fun φ ↦ A φ * B φ) := fun i j ↦ by
  simp only [Matrix.mul_apply]; exact cpSum _ fun x _ ↦ cpMul (hA i x) (hB x j)

private lemma cpMatDiagExtract [DecidableEq Γ] {A : (Fin k → Γ → ℝ) → Matrix Γ Γ ℝ}
    (hA : ContPolyMat A) : ContPolyMat (fun φ ↦ diagExtract (A φ)) := fun i j ↦ by
  by_cases h : i = j
  · subst h; simpa [diagExtract_apply] using hA i i
  · simpa [diagExtract_apply, h] using cpConst 0

private lemma cpMatDiagonal [DecidableEq Γ] {d : (Fin k → Γ → ℝ) → Γ → ℝ}
    (hd : ∀ j, ContPoly k (fun φ ↦ d φ j)) : ContPolyMat (fun φ ↦ Matrix.diagonal (d φ)) :=
  fun i j ↦ by
    by_cases h : i = j
    · subst h; simpa using hd i
    · simpa [h] using cpConst 0

private lemma cpMatOfSpin {A B C D : (Fin k → Γ → ℝ) → Matrix Γ Γ ℝ} (hA : ContPolyMat A)
    (hB : ContPolyMat B) (hC : ContPolyMat C) (hD : ContPolyMat D) :
    ContPolyMat (fun φ ↦ ofSpinBlocks (A φ) (B φ) (C φ) (D φ)) := fun ⟨σ, i⟩ ⟨τ, j⟩ ↦ by
  cases σ <;> cases τ
  · exact hA i j
  · exact hB i j
  · exact hC i j
  · exact hD i j

private lemma cpFinExtendScaled (c : ℝ) (m : ℕ) (j : Γ) :
    ContPoly (Γ := Γ) k (fun φ ↦ (c • finExtend φ m) j) := by
  by_cases hm : m < k
  · simpa [finExtend_eq, hm] using cpCmul c (cpEval ⟨m, hm⟩ j)
  · simpa [finExtend_eq, hm] using cpConst 0

end PolyCombinators

private lemma contPoly_w1Traj {Γ : Type*} [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u dt : ℝ) {k : ℕ} (n : ℕ) : ContPolyMat (Γ := Γ) (k := k) (fun φ ↦
      (w1Traj ε u dt φ n).rhoUp) ∧ ContPolyMat (Γ := Γ) (k := k) (fun φ ↦
        (w1Traj ε u dt φ n).fUp) := by
  induction n with
  | zero =>
    simp only [w1Traj_eq, w1HalfFillingSeq_zero]; exact ⟨cpMatConst 0, cpMatConst 0⟩
  | succ n ih =>
    obtain ⟨hρ, hF⟩ := ih
    have hdh : ContPolyMat (Γ := Γ) (k := k) (fun φ ↦ w1HalfFillingDh ε u dt
        (Real.sqrt dt • finExtend φ n) (w1Traj ε u dt φ n).rhoUp) := by
      simp_rw [w1HalfFillingDh_eq]
      exact cpMatSub (cpMatAdd (cpMatConst _) (cpMatSmul _ (cpMatDiagExtract hρ)))
        (cpMatSmul _ (cpMatDiagonal (cpFinExtendScaled _ n)))
    simp_rw [w1Traj_eq, w1HalfFillingSeq_succ, w1HalfFillingStep_eq, w1HalfFillingStepRho_eq,
      w1HalfFillingStepF_eq]
    have h1 := cpMatMul (cpMatMul (cpMatSub (cpMatConst 1) hF) hdh) hρ
    exact ⟨cpMatAdd hρ (cpMatSmul _ (cpMatSub (cpMatMul (cpMatMul (cpMatSub (cpMatConst 1) hF) hdh)
        (cpMatAdd (cpMatConst 1) hF)) (cpMatMul (cpMatMul hρ hdh) hρ))),
      cpMatAdd hF (cpMatSmul _ (cpMatSub h1 fun i j ↦ h1 j i))⟩

private lemma contPoly_w2Traj {Γ : Type*} [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u εu dt : ℝ) {k : ℕ} (n : ℕ) : ContPolyMat (Γ := Γ) (k := k) (fun ξ ↦
      (w2Traj ε u εu dt ξ n).rho) ∧ ContPolyMat (Γ := Γ) (k := k) (fun ξ ↦
        (w2Traj ε u εu dt ξ n).f) := by
  induction n with
  | zero =>
    simp only [w2Traj_eq, w2HalfFillingZeroRSSeq_zero]; exact ⟨cpMatConst 0, cpMatConst 0⟩
  | succ n ih =>
    obtain ⟨hρ, hF⟩ := ih
    have hd := cpMatDiagExtract fun i j ↦ hρ (.up, i) (.down, j)
    have hdg := cpMatDiagonal (cpFinExtendScaled (Γ := Γ) (k := k) (Real.sqrt dt) n)
    have hdh : ContPolyMat (Γ := Γ) (k := k) (fun ξ ↦ w2HalfFillingZeroRSDh ε u εu dt
        (Real.sqrt dt • finExtend ξ n) (w2Traj ε u εu dt ξ n).rho) := by
      simp_rw [w2HalfFillingZeroRSDh_eq]
      exact cpMatSub (cpMatAdd (cpMatConst _) (cpMatSmul _ (cpMatOfSpin (cpMatConst 0) hd
          (cpMatSmul _ hd) (cpMatConst 0))))
        (cpMatSmul _ (cpMatOfSpin (cpMatConst 0) hdg (cpMatSmul _ hdg) (cpMatConst 0)))
    simp_rw [w2Traj_eq, w2HalfFillingZeroRSSeq_succ, w2HalfFillingZeroRSStep_eq,
      w2HalfFillingStepRho_eq, w2HalfFillingZeroRSStepF_eq]
    have h1 := cpMatMul (cpMatMul (cpMatSub (cpMatConst 1) hF) hdh) fun i j ↦ hρ j i
    have hFt := cpMatMul (cpMatMul (cpMatConst swapP) hF) (cpMatConst swapP)
    exact ⟨cpMatAdd hρ (cpMatSmul _ (cpMatSub (cpMatMul (cpMatMul (cpMatSub (cpMatConst 1) hF) hdh)
        (cpMatAdd (cpMatConst 1) hFt)) (cpMatMul (cpMatMul hρ fun i j ↦ hdh j i) hρ))),
      cpMatAdd hF (cpMatSmul _ (cpMatSub h1 fun i j ↦ h1 j i))⟩

private lemma integrable_contPoly_mul_exp_k2 {Γ : Type*} [Fintype Γ]
    {f : (Fin 2 → Γ → ℝ) → ℝ} (hf : ContPoly 2 f) {c : ℝ} (hc : c < 1 / 2) (b : Γ → ℝ) (C : ℝ) :
    Integrable (fun φ : Fin 2 → Γ → ℝ ↦ f φ * (Real.exp C *
      ∏ j : Γ, Real.exp (c * (φ 0 j) ^ 2 + b j * φ 0 j))) (reducedGaussianMeasure Γ 2) := by
  rcases hf with ⟨hf_cont, M, N, hM, hf_bd⟩
  let g : Fin 2 → (Γ → ℝ) → ℝ := fun ℓ x ↦
    if ℓ = 0 then ∏ j : Γ, (1 + |x j|) ^ N * Real.exp (c * (x j) ^ 2 + b j * x j)
    else ∏ j : Γ, (1 + |x j|) ^ N
  have hg : ∀ ℓ : Fin 2, Integrable (g ℓ) (siteGaussianMeasure Γ) := fun ℓ ↦ by
    rw [siteGaussianMeasure_eq]; by_cases hℓ : ℓ = 0
    · subst hℓ; simpa [g] using Integrable.fintype_prod fun j ↦
        integrable_one_add_abs_pow_mul_exp_quad_gaussianReal hc (b j) N
    · simpa [g, hℓ] using Integrable.fintype_prod (f := fun _ x ↦ (1 + |x|) ^ N) fun _ ↦ by
        simpa using integrable_one_add_abs_pow_mul_exp_quad_gaussianReal (c := 0) (by norm_num) 0 N
  have hdom : Integrable (fun φ : Fin 2 → Γ → ℝ ↦ (M * Real.exp C) * ∏ ℓ : Fin 2, g ℓ (φ ℓ))
      (reducedGaussianMeasure Γ 2) :=
    reducedGaussianMeasure_def Γ 2 ▸ (Integrable.fintype_prod hg).const_mul (M * Real.exp C)
  refine hdom.mono' (hf_cont.mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun φ ↦ ?_)
  have hprod : (∏ ℓ : Fin 2, g ℓ (φ ℓ)) =
      polyDom 2 N φ * ∏ j : Γ, Real.exp (c * (φ 0 j) ^ 2 + b j * φ 0 j) := by
    simp only [g, polyDom, Fin.prod_univ_two, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
      Nat.succ_ne_self, Finset.prod_mul_distrib]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.exp_pos C)
    (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)), hprod]
  exact (mul_le_mul_of_nonneg_right (hf_bd φ) (by positivity)).trans_eq (by ring)

private lemma w1BoltzmannWeight_k2_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (φ : Fin 2 → Γ → ℝ) :
    let c₀ : ℝ := Real.sqrt |u| * Real.sqrt dt / 2
    let C : ℝ := (dt ^ 2 / 2) * Matrix.trace (ε * ε) +
      (|u| * dt / 4) * ∑ j : Γ, (dt / 2 * ε j j) ^ 2
    let b : Γ → ℝ := fun j ↦ c₀ * dt * (1 + |u| * dt / 4) * ε j j
    w1BoltzmannWeight ε u dt φ =
      Real.exp C * ∏ j : Γ, Real.exp (((|u| * dt) ^ 2 / 16) * (φ 0 j) ^ 2 + b j * φ 0 j) := by
  intro c₀ C b
  have hc₀_sq : c₀ ^ 2 = |u| * dt / 4 := by
    dsimp only [c₀]; rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg u), Real.sq_sqrt hdt]; ring
  rw [w1BoltzmannWeight_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  have h0 : w1HalfFillingEnergyW ε u (w1Traj ε u dt φ 0).rhoUp = 0 := by
    simp [w1Traj_eq, w1HalfFillingSeq_zero, w1HalfFillingEnergyW_eq]
  have hρ₁ : (w1Traj ε u dt φ 1).rhoUp = -(dt / 2) • ε - c₀ • Matrix.diagonal (φ 0) := by
    ext i j
    simp only [w1Traj_eq, w1HalfFillingSeq_succ, w1HalfFillingSeq_zero, w1HalfFillingStep_eq,
      w1HalfFillingDh_eq, w1HalfFillingStepRho_eq, finExtend_eq, Nat.zero_lt_succ, ↓reduceDIte,
      Fin.mk_zero, diagExtract_apply, Matrix.zero_apply, ite_self, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij, c₀] <;> ring
  have htr : Matrix.trace (ε * (w1Traj ε u dt φ 1).rhoUp) =
      -(dt / 2) * Matrix.trace (ε * ε) - c₀ * ∑ j : Γ, ε j j * φ 0 j := by
    rw [hρ₁, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    congr 1; simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  have hsq : ∑ j : Γ, ((w1Traj ε u dt φ 1).rhoUp j j) ^ 2 =
      ∑ j : Γ, (c₀ ^ 2 * (φ 0 j) ^ 2 + dt * c₀ * ε j j * φ 0 j + (dt / 2 * ε j j) ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hρ₁]; simp [smul_eq_mul]; ring
  rw [h0, zero_mul, zero_add, w1HalfFillingEnergyW_eq, htr, hsq]
  have hexp : -((-(dt / 2) * Matrix.trace (ε * ε) - c₀ * ∑ j : Γ, ε j j * φ 0 j - |u| / 4 *
      ∑ j : Γ, (c₀ ^ 2 * φ 0 j ^ 2 + dt * c₀ * ε j j * φ 0 j + (dt / 2 * ε j j) ^ 2)) * dt) =
      C + ∑ j : Γ, (((|u| * dt) ^ 2 / 16) * (φ 0 j) ^ 2 + b j * φ 0 j) := by
    rw [show -((-(dt / 2) * Matrix.trace (ε * ε) - c₀ * ∑ j : Γ, ε j j * φ 0 j - |u| / 4 *
        ∑ j : Γ, (c₀ ^ 2 * φ 0 j ^ 2 + dt * c₀ * ε j j * φ 0 j + (dt / 2 * ε j j) ^ 2)) * dt) =
        dt ^ 2 / 2 * Matrix.trace (ε * ε) + (c₀ * dt * ∑ j : Γ, ε j j * φ 0 j + |u| * dt / 4 *
          ∑ j : Γ, (c₀ ^ 2 * φ 0 j ^ 2 + dt * c₀ * ε j j * φ 0 j + (dt / 2 * ε j j) ^ 2)) by ring]
    dsimp only [C]; rw [add_assoc]; congr 1; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [b]; linear_combination (|u| * dt / 4) * (φ 0 j) ^ 2 * hc₀_sq
  rw [hexp, Real.exp_add, Real.exp_sum]

private lemma w2BoltzmannWeight_k2_eq {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (ξ : Fin 2 → Γ → ℝ) :
    w2BoltzmannWeight ε u εu dt ξ = Real.exp ((dt ^ 2 / 2) * Matrix.trace (ε * ε)) *
      ∏ j : Γ, Real.exp (((|u| * dt) ^ 2 / 16) * (ξ 0 j) ^ 2) := by
  let c₀ : ℝ := Real.sqrt |u| * Real.sqrt dt / 2
  have hc₀_sq : c₀ ^ 2 = |u| * dt / 4 := by
    dsimp only [c₀]; rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg u), Real.sq_sqrt hdt]; ring
  rw [w2BoltzmannWeight_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  have hs0 (σ τ : Spin) : spinBlock (0 : RMat Γ) σ τ = 0 := by ext i j; simp
  have h0 : w2HalfFillingEnergyW ε u (spinBlock (w2Traj ε u εu dt ξ 0).rho .up .up)
      (spinBlock (w2Traj ε u εu dt ξ 0).rho .up .down) = 0 := by
    simp [w2Traj_eq, w2HalfFillingZeroRSSeq_zero, w2HalfFillingEnergyW_eq, hs0]
  have hρ₁_uu : spinBlock (w2Traj ε u εu dt ξ 1).rho .up .up = -(dt / 2) • ε := by
    ext i j
    simp [w2Traj_eq, w2HalfFillingZeroRSSeq_succ, w2HalfFillingZeroRSSeq_zero,
      w2HalfFillingZeroRSStep_eq, w2HalfFillingZeroRSDh_eq, w2HalfFillingStepRho_eq]; ring
  have hρ₁_ud (j : Γ) : spinBlock (w2Traj ε u εu dt ξ 1).rho .up .down j j = -c₀ * ξ 0 j := by
    simp [w2Traj_eq, w2HalfFillingZeroRSSeq_succ, w2HalfFillingZeroRSSeq_zero,
      w2HalfFillingZeroRSStep_eq, w2HalfFillingZeroRSDh_eq, w2HalfFillingStepRho_eq,
      finExtend_eq, c₀]; ring
  have htr : Matrix.trace (ε * spinBlock (w2Traj ε u εu dt ξ 1).rho .up .up) =
      -(dt / 2) * Matrix.trace (ε * ε) := by
    rw [hρ₁_uu, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, neg_mul]
  have hsq : ∑ j : Γ, (spinBlock (w2Traj ε u εu dt ξ 1).rho .up .down j j) ^ 2 =
      (|u| * dt / 4) * ∑ j : Γ, (ξ 0 j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hρ₁_ud j, neg_mul, neg_sq, mul_pow, hc₀_sq]
  dsimp only; rw [h0, zero_mul, zero_add, w2HalfFillingEnergyW_eq, htr, hsq,
    show -((-(dt / 2) * Matrix.trace (ε * ε) - |u| / 4 * (|u| * dt / 4 * ∑ j : Γ, (ξ 0 j) ^ 2)) *
      dt) = dt ^ 2 / 2 * Matrix.trace (ε * ε) + ((|u| * dt) ^ 2 / 16) * ∑ j : Γ, (ξ 0 j) ^ 2 by
      ring, Finset.mul_sum, Real.exp_add, Real.exp_sum]

private lemma quad_coeff_lt_half {u dt : ℝ} (hdt : 0 ≤ dt) (hu : |u| * dt < Real.sqrt 8) :
    (|u| * dt) ^ 2 / 16 < 1 / 2 := by
  have hsq : (|u| * dt) ^ 2 < 8 := (pow_lt_pow_left₀ hu (mul_nonneg (abs_nonneg u) hdt)
    two_ne_zero).trans_eq (Real.sq_sqrt (by norm_num))
  linarith

private lemma integrable_contPoly_mul_w1BoltzmannWeight_k2 {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) {u dt : ℝ} (hdt : 0 ≤ dt) (hu : |u| * dt < Real.sqrt 8)
    {f : (Fin 2 → Γ → ℝ) → ℝ} (hf : ContPoly 2 f) : Integrable (fun φ : Fin 2 → Γ → ℝ ↦
      f φ * w1BoltzmannWeight ε u dt φ) (reducedGaussianMeasure Γ 2) := by
  simp_rw [w1BoltzmannWeight_k2_eq ε u hdt]
  exact integrable_contPoly_mul_exp_k2 hf (quad_coeff_lt_half hdt hu) _ _

private lemma integrable_contPoly_mul_w2BoltzmannWeight_k2 {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) {u εu dt : ℝ} (hdt : 0 ≤ dt) (hu : |u| * dt < Real.sqrt 8)
    {f : (Fin 2 → Γ → ℝ) → ℝ} (hf : ContPoly 2 f) : Integrable (fun ξ : Fin 2 → Γ → ℝ ↦
      f ξ * w2BoltzmannWeight ε u εu dt ξ) (reducedGaussianMeasure Γ 2) := by
  have hEq : ∀ ξ : Fin 2 → Γ → ℝ, w2BoltzmannWeight ε u εu dt ξ =
      Real.exp ((dt ^ 2 / 2) * Matrix.trace (ε * ε)) *
        ∏ j : Γ, Real.exp (((|u| * dt) ^ 2 / 16) * (ξ 0 j) ^ 2 + 0 * ξ 0 j) := fun ξ ↦ by
    simpa only [zero_mul, add_zero] using w2BoltzmannWeight_k2_eq ε u εu hdt ξ
  simp_rw [hEq]; exact integrable_contPoly_mul_exp_k2 hf (quad_coeff_lt_half hdt hu) (fun _ ↦ 0) _

end PolyAndGaussianHelpers

/-- Unregularized Gaussian integrability of `w1BoltzmannWeight` at $k = 2$ for $dt \ge 0$ and
$|u|\,dt < \sqrt{8}$. -/
theorem integrable_w1BoltzmannWeight_k2 {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) {u dt : ℝ} (hdt : 0 ≤ dt) (hu : |u| * dt < Real.sqrt 8) :
    Integrable (w1BoltzmannWeight ε u dt : (Fin 2 → Γ → ℝ) → ℝ) (reducedGaussianMeasure Γ 2) := by
  simpa only [one_mul] using
    integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt hu (cpConst (Γ := Γ) (k := 2) 1)

/-- Strict positivity of the unregularized partition integral of `w1BoltzmannWeight` at $k = 2$
for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem integral_w1BoltzmannWeight_k2_pos {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) {u dt : ℝ} (hdt : 0 ≤ dt) (hu : |u| * dt < Real.sqrt 8) :
    0 < ∫ φ : Fin 2 → Γ → ℝ, w1BoltzmannWeight ε u dt φ ∂(reducedGaussianMeasure Γ 2) :=
  integral_pos_of_pos_integrable _ (w1BoltzmannWeight_pos ε u dt)
    (integrable_w1BoltzmannWeight_k2 ε hdt hu)

/-- Unregularized Gaussian integrability of `w2BoltzmannWeight` at $k = 2$ for $dt \ge 0$ and
$|u|\,dt < \sqrt{8}$. -/
theorem integrable_w2BoltzmannWeight_k2 {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) {u εu dt : ℝ} (hdt : 0 ≤ dt) (hu : |u| * dt < Real.sqrt 8) :
    Integrable (w2BoltzmannWeight ε u εu dt : (Fin 2 → Γ → ℝ) → ℝ)
      (reducedGaussianMeasure Γ 2) := by
  simpa only [one_mul] using
    integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt hu (cpConst (Γ := Γ) (k := 2) 1)

/-- Strict positivity of the unregularized partition integral of `w2BoltzmannWeight` at $k = 2$
for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem integral_w2BoltzmannWeight_k2_pos {Γ : Type*} [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) {u εu dt : ℝ} (hdt : 0 ≤ dt) (hu : |u| * dt < Real.sqrt 8) :
    0 < ∫ ξ : Fin 2 → Γ → ℝ, w2BoltzmannWeight ε u εu dt ξ ∂(reducedGaussianMeasure Γ 2) :=
  integral_pos_of_pos_integrable _ (w2BoltzmannWeight_pos ε u εu dt)
    (integrable_w2BoltzmannWeight_k2 ε hdt hu)

section TwoStepExpectationsAndRescaling

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- Unregularized $k = 2$ Gaussian Monte Carlo spin-spin identity in the $w_1 = 1$ representation
at half-filling for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem theorem_4_3_a_expect_k2 (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu dt : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (hdt : 0 ≤ dt) (hbound : |u| * dt < Real.sqrt 8) :
    let μ := reducedGaussianMeasure Γ 2
    let w := w1BoltzmannWeight ε u dt (k := 2)
    let dx := fun (φ : Fin 2 → Γ → ℝ) m ↦ Real.sqrt dt • finExtend φ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) 2
        spinCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) 2
        H.fUp i j ^ 2 - H.rhoUp i j ^ 2 +
          (1 / 2 : ℝ) * (1 + εu) ^ 2 * H.rhoUp i i * H.rhoUp j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) 2
        spinCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun φ ↦
        1 + εu * (w1HalfFillingSeq ε u dt (dx φ) 2).rhoUp j j ^ 2) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := contPoly_w1Traj ε u dt (k := 2) 2
  have h := theorem_4_3_a_expect _ P hε_symm hε_off hεu hu dt _ 2 _
    (integral_w1BoltzmannWeight_k2_pos ε hdt hbound).ne'
    (fun {i j} _ ↦ integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt hbound
      (cpAdd (cpSub (cpSq (hF i j)) (cpSq (hρ i j))) (cpMul (cpCmul _ (hρ i i)) (hρ j j))))
    (fun j ↦ integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt hbound
      (cpAdd (cpConst 1) (cpCmul εu (cpSq (hρ j j)))))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Unregularized $k = 2$ Gaussian Monte Carlo spin-spin identity in the $w_2 = 1$ representation
at half-filling for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem theorem_4_3_b_expect_k2 (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu dt : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (hdt : 0 ≤ dt) (hbound : |u| * dt < Real.sqrt 8) :
    let μ := reducedGaussianMeasure Γ 2
    let w := w2BoltzmannWeight ε u εu dt (k := 2)
    let dy := fun (ξ : Fin 2 → Γ → ℝ) m ↦ Real.sqrt dt • finExtend ξ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) 2
        spinCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) 2
        spinBlock W.f .up .up i j ^ 2 - spinBlock W.rho .up .up i j ^ 2 -
          εu * spinBlock W.f .up .down i j ^ 2 +
          εu * spinBlock W.rho .up .down i j ^ 2) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) 2
        spinCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) 2
        1 + εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := contPoly_w2Traj ε u εu dt (k := 2) 2
  have h := theorem_4_3_b_expect _ P hε_symm hε_off hεu hu dt _ 2
    (w2BoltzmannWeight ε u εu dt (k := 2))
    (integral_w2BoltzmannWeight_k2_pos ε hdt hbound).ne'
    (fun {i j} _ ↦ integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt hbound
      (cpAdd (cpSub (cpSub (cpSq (hF (.up, i) (.up, j))) (cpSq (hρ (.up, i) (.up, j))))
        (cpCmul εu (cpSq (hF (.up, i) (.down, j))))) (cpCmul εu (cpSq (hρ (.up, i) (.down, j))))))
    (fun j ↦ integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt hbound
      (cpAdd (cpConst 1) (cpCmul εu (cpSq (hρ (.up, j) (.down, j))))))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Unregularized $k = 2$ Gaussian antiferromagnetic spin-spin sign inequalities for $u > 0$ in
the $w_2 = 1$ representation for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem theorem_4_3_b_antiferro_expect_k2 (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u dt : ℝ} (hu : 0 < u) (hdt : 0 ≤ dt)
    (hbound : |u| * dt < Real.sqrt 8) {i j : Γ} (hij : i ≠ j) :
    let μ := reducedGaussianMeasure Γ 2
    let w := w2BoltzmannWeight ε u 1 dt (k := 2)
    let dy := fun (ξ : Fin 2 → Γ → ℝ) m ↦ Real.sqrt dt • finExtend ξ m
    ((P.isA i ↔ P.isA j) →
      let val : ℝ := (1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ξ) 2
        spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .down i j ^ 2)
      complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ξ) 2
        spinCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ 0 ≤ val) ∧
    (¬ (P.isA i ↔ P.isA j) →
      let val : ℝ := -(1 / 2 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u 1 dt (dy ξ) 2
        spinBlock W.rho .up .up i j ^ 2 + spinBlock W.f .up .down i j ^ 2)
      complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 1 dt (fun _ _ ↦ 0) (dy ξ) 2
        spinCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ val ≤ 0) := by
  have ⟨hρ, hF⟩ := contPoly_w2Traj ε u 1 dt (k := 2) 2
  have h := theorem_4_3_b_antiferro_expect _ P hε_symm hε_off hu dt _ 2 _
    (fun ξ ↦ (w2BoltzmannWeight_pos ε u 1 dt ξ).le)
    (integral_w2BoltzmannWeight_k2_pos ε hdt hbound) hij
    (fun _ ↦ integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt hbound
      (cpAdd (cpSq (hF (.up, i) (.up, j))) (cpSq (hρ (.up, i) (.down, j)))))
    (fun _ ↦ integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt hbound
      (cpAdd (cpSq (hρ (.up, i) (.up, j))) (cpSq (hF (.up, i) (.down, j)))))
  exact ⟨fun hon ↦ (h.2.2.1 hon).2, fun hoff ↦ (h.2.2.2 hoff).2⟩

/-- Unregularized $k = 2$ Gaussian Monte Carlo pair-pair identity in the $w_1 = 1$ representation
at half-filling for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem theorem_4_4_a_expect_k2 (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu dt : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (hdt : 0 ≤ dt) (hbound : |u| * dt < Real.sqrt 8) :
    let μ := reducedGaussianMeasure Γ 2
    let w := w1BoltzmannWeight ε u dt (k := 2)
    let dx := fun (φ : Fin 2 → Γ → ℝ) m ↦ Real.sqrt dt • finExtend φ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) 2
        pairCorrWick (realPack E.rho E.fa E.fb) i j) =
      ((((1 / 4 : ℝ) * (P.chiOn i j - εu * P.chiOff i j)) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) 2
        (H.fUp i j + H.rhoUp i j) * (H.fUp i j - εu * H.rhoUp i j)) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 εu dt (dx φ) (fun _ _ ↦ 0) 2
        pairCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) 2
        (1 + H.rhoUp j j) * (1 - εu * H.rhoUp j j)) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := contPoly_w1Traj ε u dt (k := 2) 2
  have h := theorem_4_4_a_expect _ P hε_symm hε_off hεu hu dt _ 2 _
    (integral_w1BoltzmannWeight_k2_pos ε hdt hbound).ne'
    (fun {i j} _ ↦ integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt hbound
      (cpMul (cpAdd (hF i j) (hρ i j)) (cpSub (hF i j) (cpCmul εu (hρ i j)))))
    (fun j ↦ integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt hbound
      (cpMul (cpAdd (cpConst 1) (hρ j j)) (cpSub (cpConst 1) (cpCmul εu (hρ j j)))))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Unregularized $k = 2$ Gaussian Monte Carlo pair-pair nonnegativity for $u < 0$ in the
$w_1 = 1$ representation for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem theorem_4_4_a_attractive_expect_k2 (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u dt : ℝ} (hu : u < 0) (hdt : 0 ≤ dt)
    (hbound : |u| * dt < Real.sqrt 8) :
    let μ := reducedGaussianMeasure Γ 2
    let w := w1BoltzmannWeight ε u dt (k := 2)
    let dx := fun (φ : Fin 2 → Γ → ℝ) m ↦ Real.sqrt dt • finExtend φ m
    (∀ {i j : Γ}, i ≠ j →
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect μ w (fun φ ↦
        let H := w1HalfFillingSeq ε u dt (dx φ) 2
        (H.fUp i j + H.rhoUp i j) ^ 2)
      complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx φ) (fun _ _ ↦ 0) 2
        pairCorrWick (realPack E.rho E.fa E.fb) i j) = (val : ℂ) ∧ 0 ≤ val) ∧
    (∀ j : Γ,
      let val : ℝ := (1 / 4 : ℝ) * weightedMCExpect μ w (fun φ ↦
        (1 + (w1HalfFillingSeq ε u dt (dx φ) 2).rhoUp j j) ^ 2)
      complexMCExpect μ w (fun φ ↦
        let E := realEulerSeq ε 0 0 0 u 1 0 (-1) dt (dx φ) (fun _ _ ↦ 0) 2
        pairCorrWick (realPack E.rho E.fa E.fb) j j) = (val : ℂ) ∧ 0 ≤ val) := by
  have ⟨hρ, hF⟩ := contPoly_w1Traj ε u dt (k := 2) 2
  have h := theorem_4_4_a_attractive_expect _ P hε_symm hε_off hu dt _ 2 _
    (fun φ ↦ (w1BoltzmannWeight_pos ε u dt φ).le)
    (integral_w1BoltzmannWeight_k2_pos ε hdt hbound)
    (fun {i j} _ ↦ integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt hbound
      (cpSq (cpAdd (hF i j) (hρ i j))))
    (fun j ↦ integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt hbound
      (cpSq (cpAdd (cpConst 1) (hρ j j))))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

/-- Unregularized $k = 2$ Gaussian Monte Carlo pair-pair identity in the $w_2 = 1$ representation
at half-filling for $dt \ge 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem theorem_4_4_b_expect_k2 (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu dt : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (hdt : 0 ≤ dt) (hbound : |u| * dt < Real.sqrt 8) :
    let μ := reducedGaussianMeasure Γ 2
    let w := w2BoltzmannWeight ε u εu dt (k := 2)
    let dy := fun (ξ : Fin 2 → Γ → ℝ) m ↦ Real.sqrt dt • finExtend ξ m
    (∀ {i j : Γ}, i ≠ j → complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) 2
        pairCorrWick (realPack E.rho E.fa E.fb) i j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) 2
        spinBlock W.f .up .up i j ^ 2 + spinBlock W.rho .up .up i j ^ 2 -
          ((1 + εu) / 2) * (spinBlock W.f .up .down i j ^ 2 + spinBlock W.rho .up .down i j ^ 2) +
          ((1 - εu) / 2) * spinBlock W.rho .up .down i i *
            spinBlock W.rho .up .down j j) : ℝ) : ℂ)) ∧
    (∀ j : Γ, complexMCExpect μ w (fun ξ ↦
        let E := realEulerSeq ε 0 0 0 u 0 1 εu dt (fun _ _ ↦ 0) (dy ξ) 2
        pairCorrWick (realPack E.rho E.fa E.fb) j j) =
      (((1 / 4 : ℝ) * weightedMCExpect μ w (fun ξ ↦
        let W := w2HalfFillingZeroRSSeq ε u εu dt (dy ξ) 2
        1 - εu * spinBlock W.rho .up .down j j ^ 2) : ℝ) : ℂ)) := by
  have ⟨hρ, hF⟩ := contPoly_w2Traj ε u εu dt (k := 2) 2
  have h := theorem_4_4_b_expect _ P hε_symm hε_off hεu hu dt _ 2
    (w2BoltzmannWeight ε u εu dt (k := 2))
    (integral_w2BoltzmannWeight_k2_pos ε hdt hbound).ne'
    (fun {i j} _ ↦ integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt hbound
      (cpAdd (cpSub (cpAdd (cpSq (hF (.up, i) (.up, j))) (cpSq (hρ (.up, i) (.up, j))))
          (cpCmul ((1 + εu) / 2) (cpAdd (cpSq (hF (.up, i) (.down, j)))
            (cpSq (hρ (.up, i) (.down, j))))))
        (cpMul (cpCmul ((1 - εu) / 2) (hρ (.up, i) (.down, i))) (hρ (.up, j) (.down, j)))))
    (fun j ↦ integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt hbound
      (cpSub (cpConst 1) (cpCmul εu (cpSq (hρ (.up, j) (.down, j))))))
  exact ⟨fun hij ↦ (h.2.2.1 hij).2, fun j ↦ (h.2.2.2 j).2⟩

omit [DecidableEq Γ] in
private lemma gauss_integrable_of_reduced {f w : (Fin 2 → Γ → ℝ) → ℝ}
    (hf : Integrable (fun φ ↦ f φ * w φ) (reducedGaussianMeasure Γ 2))
    (hw : Integrable w (reducedGaussianMeasure Γ 2))
    (hpos : 0 < ∫ φ, w φ ∂(reducedGaussianMeasure Γ 2)) : Integrable (fun φ ↦ f φ * w φ *
      gaussProdWeight Γ 2 φ) volume ∧ Integrable (fun φ ↦ w φ * gaussProdWeight Γ 2 φ) volume ∧
      0 < ∫ φ, w φ * gaussProdWeight Γ 2 φ :=
  ⟨by simpa only [mul_assoc] using integrable_reducedGaussian_iff_gauss.mp hf,
   integrable_reducedGaussian_iff_gauss.mp hw, (mul_pos_iff_of_pos_left (gaussNormConst_pos Γ 2)).mp
     (integral_reducedGaussian_eq_gauss (Γ := Γ) (k := 2) w ▸ hpos)⟩

/-- Unregularized $k = 2$ Gaussian rescaling ratio in the $w_1 = 1$ representation under
$\phi_{j,\ell} = \sqrt{dt}\,\tilde\phi_{j,\ell}$ for all $dt > 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem zeroTemp_boltzmann_rescaling_ratio_w1_k2 (ε : Matrix Γ Γ ℝ) {u dt : ℝ} (hdt : 0 < dt)
    (hbound : |u| * dt < Real.sqrt 8) :
    let β : ℝ := (2 : ℝ) * dt
    let w1E (S : W1UpPair Γ) : ℝ := w1HalfFillingEnergyW ε u S.rhoUp
    Integrable (fun φ : Fin 2 → Γ → ℝ ↦
        w1E (w1ODETraj ε u dt φ 2) * Real.exp (-β * zeroTempActionW1 ε u dt φ)) volume ∧
      Integrable (fun φ : Fin 2 → Γ → ℝ ↦ Real.exp (-β * zeroTempActionW1 ε u dt φ)) volume ∧
      (0 < ∫ φ : Fin 2 → Γ → ℝ, Real.exp (-β * zeroTempActionW1 ε u dt φ)) ∧
      (weightedMCExpect (reducedGaussianMeasure Γ 2) (w1BoltzmannWeight ε u dt)
          (fun φ ↦ w1E (w1Traj ε u dt φ 2)) =
        (∫ φ : Fin 2 → Γ → ℝ, w1E (w1ODETraj ε u dt φ 2) *
            Real.exp (-β * zeroTempActionW1 ε u dt φ)) /
          (∫ φ : Fin 2 → Γ → ℝ, Real.exp (-β * zeroTempActionW1 ε u dt φ))) := by
  dsimp only; have ⟨hρ, _⟩ := contPoly_w1Traj ε u dt (k := 2) 2
  have hE : ContPoly 2 (fun φ ↦ w1HalfFillingEnergyW ε u (w1Traj ε u dt φ 2).rhoUp) := by
    simp_rw [w1HalfFillingEnergyW_eq]
    exact cpSub (cpSum _ fun i _ ↦ cpSum _ fun x _ ↦ cpCmul (ε i x) (hρ x i))
      (cpCmul (|u| / 4) (cpSum _ fun j _ ↦ cpSq (hρ j j)))
  obtain ⟨hNum, hDen, hpos⟩ := gauss_integrable_of_reduced
    (integrable_contPoly_mul_w1BoltzmannWeight_k2 ε hdt.le hbound hE)
    (integrable_w1BoltzmannWeight_k2 ε hdt.le hbound)
    (integral_w1BoltzmannWeight_k2_pos ε hdt.le hbound)
  simp only [w1BoltzmannWeight_def, gaussProdWeight_def] at hNum hDen hpos
  obtain ⟨h1, h2, h3, hrat⟩ :=
    zeroTemp_boltzmann_rescaling_ratio_w1 ε u dt hdt (by decide : 0 < 2) hNum hDen hpos
  refine ⟨h1, h2, h3, ?_⟩; rw [weightedMCExpect_reducedGaussian_eq_gauss]
  simpa only [w1BoltzmannWeight_def, gaussProdWeight_def, Nat.cast_ofNat] using hrat

/-- Unregularized $k = 2$ Gaussian rescaling ratio in the $w_2 = 1$ representation under
$\xi_{j,\ell} = \sqrt{dt}\,\tilde\xi_{j,\ell}$ for all $dt > 0$ and $|u|\,dt < \sqrt{8}$. -/
theorem zeroTemp_boltzmann_rescaling_ratio_w2_k2 (ε : Matrix Γ Γ ℝ) {u εu dt : ℝ} (hdt : 0 < dt)
    (hbound : |u| * dt < Real.sqrt 8) :
    let β : ℝ := (2 : ℝ) * dt
    let w2E (S : W2SpinPair Γ) : ℝ :=
      w2HalfFillingEnergyW ε u (spinBlock S.rho .up .up) (spinBlock S.rho .up .down)
    Integrable (fun ξ : Fin 2 → Γ → ℝ ↦
        w2E (w2ODETraj ε u εu dt ξ 2) * Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) volume ∧
      Integrable (fun ξ : Fin 2 → Γ → ℝ ↦ Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) volume ∧
      (0 < ∫ ξ : Fin 2 → Γ → ℝ, Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) ∧
      (weightedMCExpect (reducedGaussianMeasure Γ 2) (w2BoltzmannWeight ε u εu dt)
          (fun ξ ↦ w2E (w2Traj ε u εu dt ξ 2)) =
        (∫ ξ : Fin 2 → Γ → ℝ, w2E (w2ODETraj ε u εu dt ξ 2) *
            Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) /
          (∫ ξ : Fin 2 → Γ → ℝ, Real.exp (-β * zeroTempActionW2 ε u εu dt ξ))) := by
  dsimp only; have ⟨hρ, _⟩ := contPoly_w2Traj ε u εu dt (k := 2) 2
  have hE : ContPoly 2 (fun ξ ↦ w2HalfFillingEnergyW ε u (spinBlock (w2Traj ε u εu dt ξ 2).rho
      .up .up) (spinBlock (w2Traj ε u εu dt ξ 2).rho .up .down)) := by
    simp_rw [w2HalfFillingEnergyW_eq]
    exact cpSub (cpSum _ fun i _ ↦ cpSum _ fun x _ ↦ cpCmul (ε i x) (hρ (.up, x) (.up, i)))
      (cpCmul (|u| / 4) (cpSum _ fun j _ ↦ cpSq (hρ (.up, j) (.down, j))))
  obtain ⟨hNum, hDen, hpos⟩ := gauss_integrable_of_reduced
    (integrable_contPoly_mul_w2BoltzmannWeight_k2 ε hdt.le hbound hE)
    (integrable_w2BoltzmannWeight_k2 ε hdt.le hbound)
    (integral_w2BoltzmannWeight_k2_pos ε hdt.le hbound)
  simp only [w2BoltzmannWeight_def, gaussProdWeight_def] at hNum hDen hpos
  obtain ⟨h1, h2, h3, hrat⟩ :=
    zeroTemp_boltzmann_rescaling_ratio_w2 ε u εu dt hdt (by decide : 0 < 2) hNum hDen hpos
  refine ⟨h1, h2, h3, ?_⟩; rw [weightedMCExpect_reducedGaussian_eq_gauss]
  simpa only [w2BoltzmannWeight_def, gaussProdWeight_def, Nat.cast_ofNat] using hrat

end TwoStepExpectationsAndRescaling

end TwoStepGaussianIntegrability

/-! ### 2. Sharp Forward-Euler Non-Integrability Counterexamples -/

section SharpNonIntegrability

/-- Sharp failure of Gaussian integrability at $k = 2$ for $\Gamma = \mathrm{Fin}\,1$,
$\varepsilon = 0$, and $|u|\,dt \ge \sqrt{8}$. -/
theorem not_integrable_w1BoltzmannWeight_k2_ge {u dt : ℝ} (hdt : 0 ≤ dt)
    (hbound : Real.sqrt 8 ≤ |u| * dt) :
    ¬ Integrable (w1BoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt : (Fin 2 → Fin 1 → ℝ) → ℝ)
      (reducedGaussianMeasure (Fin 1) 2) := by
  intro hInt
  have hfn : (w1BoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt : (Fin 2 → Fin 1 → ℝ) → ℝ) =
      fun φ ↦ Real.exp (((|u| * dt) ^ 2 / 16) * (φ 0 0) ^ 2) := funext fun φ ↦ by
    simp [w1BoltzmannWeight_k2_eq (0 : Matrix (Fin 1) (Fin 1) ℝ) u hdt]
  rw [hfn] at hInt
  have mp : MeasurePreserving (fun φ : Fin 2 → Fin 1 → ℝ ↦ φ 0 0)
      (reducedGaussianMeasure (Fin 1) 2) (gaussianReal 0 1) :=
    reducedGaussianMeasure_def (Fin 1) 2 ▸ (measurePreserving_eval (fun _ : Fin 1 ↦
      gaussianReal 0 1) 0).comp (measurePreserving_eval (fun _ : Fin 2 ↦ siteGaussianMeasure _) 0)
  have h1D : Integrable (fun x : ℝ ↦ Real.exp (((|u| * dt) ^ 2 / 16) * x ^ 2))
      (gaussianReal 0 1) := by
    rw [← mp.map_eq]
    exact (integrable_map_measure (by fun_prop) mp.measurable.aemeasurable).mpr hInt
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top),
    show (fun x : ℝ ↦ Real.exp (((|u| * dt) ^ 2 / 16) * x ^ 2) * (gaussianPDF 0 1 x).toReal) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - (|u| * dt) ^ 2 / 16) * x ^ 2)
      from funext fun x ↦ by
        rw [toReal_gaussianPDF, gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)),
    integrable_exp_neg_mul_sq_iff] at h1D
  have hsq : 8 ≤ (|u| * dt) ^ 2 :=
    (Real.sq_sqrt (by norm_num)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg 8) hbound 2)
  linarith

private lemma w1HalfFillingSeq_fin1_fUp_zero (ε : Matrix (Fin 1) (Fin 1) ℝ) (u dt : ℝ)
    (dx : ℕ → Fin 1 → ℝ) (n : ℕ) : (w1HalfFillingSeq ε u dt dx n).fUp = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht (A : Matrix (Fin 1) (Fin 1) ℝ) : Aᵀ = A := by ext i j; fin_cases i; fin_cases j; rfl
    simp only [w1HalfFillingSeq_succ, w1HalfFillingStep_eq, ih, w1HalfFillingStepF_eq, ht,
      sub_self, smul_zero, add_zero]

private lemma w1Traj_fin1_rhoUp_2 {u dt : ℝ} (hdt : 0 < dt) {k : ℕ} (hk : 3 ≤ k)
    (φ : Fin k → Fin 1 → ℝ) :
    let c : ℝ := Real.sqrt (|u| * dt)
    let x : ℝ := φ ⟨0, by omega⟩ 0
    let y : ℝ := φ ⟨1, by omega⟩ 0
    (w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ 2).rhoUp 0 0 =
      (c ^ 5 / 32) * x ^ 3 + (c ^ 3 / 8) * y * x ^ 2 - (c / 2 + c ^ 3 / 8) * x - (c / 2) * y := by
  intro c x y
  have hstep n : let r := (w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ n).rhoUp 0 0
      let dh := (|u| * dt / 2) * r - c * finExtend φ n 0
      (w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ (n + 1)).rhoUp 0 0 =
        r + (1 / 2 : ℝ) * (dh - r * dh * r) := by
    have hf0 := w1HalfFillingSeq_fin1_fUp_zero 0 u dt (fun m ↦ Real.sqrt dt • finExtend φ m) n
    simp only [w1Traj_eq] at hf0 ⊢
    simp only [w1HalfFillingSeq_succ, w1HalfFillingStep_eq, w1HalfFillingStepRho_eq,
      w1HalfFillingDh_eq, hf0, smul_zero, neg_zero, zero_add, sub_zero, add_zero,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.one_apply, ↓reduceIte, diagExtract_apply, Matrix.diagonal_apply, Pi.smul_apply,
      smul_eq_mul, c, Real.sqrt_mul (abs_nonneg u)]; ring
  have hr1 : (w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ 1).rhoUp 0 0 = -(c / 2) * x := by
    have h := hstep 0; dsimp only at h
    rw [show (w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ 0).rhoUp 0 0 = 0 from rfl,
      show finExtend φ 0 0 = x by simp [finExtend_eq, (by omega : 0 < k), x]] at h; linarith [h]
  have h := hstep 1; dsimp only at h
  rw [hr1, show finExtend φ 1 0 = y by simp [finExtend_eq, (by omega : 1 < k), y],
    show |u| * dt = c ^ 2 from (Real.sq_sqrt (mul_nonneg (abs_nonneg u) hdt.le)).symm] at h
  linarith [h]

/-- Non-integrability of the unregularized $w_1 = 1$ forward-Euler Boltzmann weight on
$\Gamma = \mathrm{Fin}\,1$, $\varepsilon = 0$ for every $k \ge 3$, $u \ne 0$, and $dt > 0$. -/
theorem not_integrable_w1BoltzmannWeight_k_ge_3 {u dt : ℝ} (hu : u ≠ 0) (hdt : 0 < dt)
    {k : ℕ} (hk : 3 ≤ k) :
    ¬ Integrable (w1BoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt : (Fin k → Fin 1 → ℝ) → ℝ)
      (reducedGaussianMeasure (Fin 1) k) := by
  intro hInt; let c : ℝ := Real.sqrt (|u| * dt)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos (abs_pos.mpr hu) hdt)
  let K : ℝ := c ^ 3 / 8 + (c / 2 + c ^ 3 / 8 + 2 / c) + c / 2
  let M : ℝ := max 1 (32 * K / c ^ 5)
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩; let i₂ : Fin k := ⟨2, by omega⟩
  have hbot : ∀ φ : Fin k → Fin 1 → ℝ, M ≤ φ i₀ 0 → φ i₁ 0 ∈ Set.Icc (-1) 1 →
      Real.exp ((φ i₀ 0) ^ 2) ≤ w1BoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ := by
    intro φ hx hy; set x := φ i₀ 0; set y := φ i₁ 0
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hKc : K ≤ c ^ 5 / 32 * x := by
      have hm := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx)
        (by positivity : 0 ≤ c ^ 5 / 32)
      rwa [show (c ^ 5 / 32) * (32 * K / c ^ 5) = K by field_simp [hc.ne']] at hm
    have hr2 : (2 / c) * x ≤ (w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ 2).rhoUp 0 0 := by
      rw [w1Traj_fin1_rhoUp_2 hdt hk]
      have h1 : -(c ^ 3 / 8) * x ^ 2 ≤ (c ^ 3 / 8) * y * x ^ 2 := by
        nlinarith [hy.1, show 0 ≤ c ^ 3 / 8 * x ^ 2 by positivity]
      have h2 : -(c / 2 + c ^ 3 / 8 + 2 / c) * x ^ 2 ≤ -(c / 2 + c ^ 3 / 8 + 2 / c) * x := by
        have hpos : 0 ≤ c / 2 + c ^ 3 / 8 + 2 / c := by positivity
        nlinarith [show x ≤ x ^ 2 by nlinarith [hx1]]
      have h3 : -(c / 2) * x ^ 2 ≤ -(c / 2) * y := by
        nlinarith [hy.2, show (1 : ℝ) ≤ x ^ 2 by nlinarith [hx1], hc]
      have hmain : K * x ^ 2 ≤ (c ^ 5 / 32) * x ^ 3 := by nlinarith [sq_nonneg x, hKc]
      dsimp only [K] at hmain; linarith
    have hsq : x ^ 2 ≤ (|u| * dt / 4) *
        ((w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ 2).rhoUp 0 0) ^ 2 := by
      have h0 : 0 ≤ (2 / c) * x := by positivity
      calc x ^ 2 = (c ^ 2 / 4) * ((2 / c) * x) ^ 2 := by field_simp [hc.ne']; ring
        _ ≤ (|u| * dt / 4) * ((w1Traj (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ 2).rhoUp 0 0) ^ 2 := by
          rw [show |u| * dt = c ^ 2 from (Real.sq_sqrt (mul_nonneg (abs_nonneg u) hdt.le)).symm]
          gcongr
    refine w1BoltzmannWeight_def (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ ▸
      Real.exp_le_exp.mpr (hsq.trans ?_)
    rw [← Finset.sum_neg_distrib]
    refine le_trans (le_of_eq (by simp [w1HalfFillingEnergyW_eq, i₂]; ring))
      (Finset.single_le_sum (fun ℓ _ ↦ ?_) (Finset.mem_univ i₂))
    simp only [w1HalfFillingEnergyW_eq, Matrix.zero_mul, Matrix.trace_zero, zero_sub,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, neg_mul, neg_neg]
    positivity
  let g1 : ℝ → ℝ≥0∞ := (Set.Ici M).indicator fun x ↦ ENNReal.ofReal (Real.exp (x ^ 2))
  let g2 : ℝ → ℝ≥0∞ := (Set.Icc (-1 : ℝ) 1).indicator 1
  have hm1 : Measurable g1 := (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ici
  have hm2 : Measurable g2 := measurable_const.indicator measurableSet_Icc
  have hle : ∀ φ, g1 (φ i₀ 0) * g2 (φ i₁ 0) ≤
      ‖w1BoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ‖ₑ := fun φ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (w1BoltzmannWeight_pos _ _ _ φ)]
    by_cases hx : φ i₀ 0 ∈ Set.Ici M <;> by_cases hy : φ i₁ 0 ∈ Set.Icc (-1 : ℝ) 1
    · simpa [g1, g2, hx, hy] using ENNReal.ofReal_le_ofReal (hbot φ hx hy)
    all_goals simp [g1, g2, hx, hy]
  have mp : MeasurePreserving (fun φ : Fin k → Fin 1 → ℝ ↦ (φ i₀ 0, φ i₁ 0))
      (reducedGaussianMeasure (Fin 1) k) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [reducedGaussianMeasure_def]
    have mpSite := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
    exact (mpSite.prod mpSite).comp (TauCeti.measurePreserving_eval_pair
      (fun _ : Fin k ↦ siteGaussianMeasure (Fin 1)) (by simp [i₀, i₁, Fin.ext_iff]))
  have hI1 : ∫⁻ x, g1 x ∂(gaussianReal 0 1) = ∞ := by
    rw [lintegral_indicator measurableSet_Ici, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      setLIntegral_withDensity_eq_setLIntegral_mul volume (measurable_gaussianPDF 0 1)
        (by fun_prop) measurableSet_Ici]
    let κ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹; have hκ : 0 < κ := by positivity
    have hmono := setLIntegral_mono' (measurableSet_Ici (a := M)) (μ := volume)
      (f := fun _ ↦ ENNReal.ofReal κ) (g := fun x ↦ gaussianPDF 0 1 x * ENNReal.ofReal
        (Real.exp (x ^ 2))) fun x _ ↦ by
          rw [← ENNReal.ofReal_toReal gaussianPDF_lt_top.ne, toReal_gaussianPDF,
            ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [sub_zero, NNReal.coe_one, mul_one, κ]; rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right hκ.le (Real.one_le_exp (by linarith [sq_nonneg x]))
    rw [setLIntegral_const, Real.volume_Ici,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hκ).ne'] at hmono
    exact top_unique hmono
  have hI2 : ∫⁻ y, g2 y ∂(gaussianReal 0 1) ≠ 0 := by
    rw [lintegral_indicator_one measurableSet_Icc]; exact (gaussianReal_Icc_pos (by norm_num)).ne'
  have hInf : ∫⁻ φ, ‖w1BoltzmannWeight (0 : Matrix (Fin 1) (Fin 1) ℝ) u dt φ‖ₑ
      ∂(reducedGaussianMeasure (Fin 1) k) = ∞ := top_unique <| calc
    ∞ = (∫⁻ x, g1 x ∂(gaussianReal 0 1)) * (∫⁻ y, g2 y ∂(gaussianReal 0 1)) := by
        rw [hI1, ENNReal.top_mul hI2]
    _ = ∫⁻ p : ℝ × ℝ, g1 p.1 * g2 p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        (lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable).symm
    _ = ∫⁻ φ, g1 (φ i₀ 0) * g2 (φ i₁ 0) ∂(reducedGaussianMeasure (Fin 1) k) :=
        (mp.lintegral_comp ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd))).symm
    _ ≤ _ := lintegral_mono hle
  exact absurd hInf hInt.hasFiniteIntegral.ne

end SharpNonIntegrability

end Papers.arxiv_2511_13581
