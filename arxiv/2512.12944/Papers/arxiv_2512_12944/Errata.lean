module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.Examples

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Source Discrepancy Counterexamples (`arXiv:2512.12944v1`)

Constructs compiling counterexamples on genuine carriers satisfying all standing and local
assumptions of Kazuyuki Yoshida, *Intrinsic Geometry of Operational Contexts: A Riemannian-Style
Framework for Quantum Channels* (`arXiv:2512.12944v1`), proved under standard Lean axioms and
documenting the three quantitative discrepancies recorded in
`Papers/arxiv-2512.12944/README.md` (`## Formalization Notes`):

1. **Section 3.2, Proposition 3.4, eq. (3.2) (`\label{eq:gap-bound}`, lines 241–253)**:
   `erratum_prop3_4_counterexample` constructs a concrete 4-state CPTP continuous-time quantum
   channel semigroup `S : NQSChannelSemigroup (Fin 4)` satisfying
   `HasDoeblinMinorization S.channel S.stationaryState`, for which no decay rate `g > 0` satisfies
   `‖Φ_t(ρ) - ρ₀‖₁ ≤ e^{-g t} ‖ρ - ρ₀‖₁` for all `t ≥ 0` and all density matrices `ρ`. This shows
   that the continuous-time trace-norm bound requires a prefactor `M ≥ 1` on `0 < t < t₀` (proved
   in `doeblin_spectral_gap_bound` in `QLayer.lean` with `M = (1 - ε)⁻¹`).

2. **Section 4.3, Proposition 4.6 (lines 452–468)**:
   `erratum_prop4_6_kmb_ne_sld_counterexample` constructs a smooth non-commuting faithful qubit
   family `ρ(θ) = U(θ) diag(3/4, 1/4) U(θ)ᴴ` rotated by `U(θ) = rotY(θ₀)` around `θ⋆ = 0`.
   At `θ⋆ = 0`, the Hessian of `F(θ) = D(ρ(θ) ‖ ρ(θ⋆))` equals the KMB quantum Fisher metric
   `log 3 ≈ 1.0986`, whereas the unique symmetric logarithmic derivative `L = σ_x` yields SLD Fisher
   information `Re Tr(ρ(0) L²) = 1 ≠ log 3`.

3. **Section 8.2, unnumbered Hessian display (lines 1049–1068)**:
   `erratum_sec8_2_qutrit_gibbs_counterexample` evaluates the qutrit Gibbs family `qutritGibbsState`
   at inverse temperature `β = 2` and zero field `h⋆ = (0, 0)`, proving that the `(0, 0)` entry of
   the intrinsic metric equals `8 / 3` (`= β² Cov(H₃, H₃)`) rather than the unscaled covariance
   `2 / 3`.
-/

public section

open Filter Set Topology
open scoped Matrix MatrixOrder ComplexOrder

namespace Papers.arxiv_2512_12944

section Prop34Counterexample

private def shiftOp (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun X i j := X (i - k) (j - k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma shiftOp_apply (k : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    shiftOp k X i j = X (i - k) (j - k) := rfl

private def shiftPermMat (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if i - k = j then 1 else 0

private lemma shiftPermMat_conj_mul_self (k : Fin 4) :
    (shiftPermMat k)ᴴ * shiftPermMat k = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftPermMat, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (i + k)]
  · by_cases hij : i = j <;> simp [hij]
  · intro a _ ha
    have hne : a - k ≠ i := fun h ↦ ha (by rw [← h, sub_add_cancel])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shiftPermMat_mem_unitaryGroup (k : Fin 4) :
    shiftPermMat k ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simpa only [Matrix.star_eq_conjTranspose] using shiftPermMat_conj_mul_self k

private lemma shiftOp_eq_unitaryChannel (k : Fin 4) :
    shiftOp k = Matrix.unitaryChannel (shiftPermMat k) := by
  ext X i j
  simp only [shiftOp_apply, Matrix.unitaryChannel_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, shiftPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (j - k)]
  · rw [Finset.sum_eq_single (i - k)]
    · simp
    · intro a _ ha; simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [hb.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma shiftOp_zero (X : Matrix (Fin 4) (Fin 4) ℂ) : shiftOp 0 X = X := by
  ext i j
  change X (i - 0) (j - 0) = X i j
  simp

private lemma shiftOp_comp (k₁ k₂ : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    shiftOp k₁ (shiftOp k₂ X) = shiftOp (k₁ + k₂) X := by
  ext i j
  change X (i - k₁ - k₂) (j - k₁ - k₂) = X (i - (k₁ + k₂)) (j - (k₁ + k₂))
  rw [sub_sub, sub_sub]

private lemma shiftOp_one_eq :
    shiftOp 1 (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  ext i j
  change (1 : Matrix (Fin 4) (Fin 4) ℂ) (i - 1) (j - 1) = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
  simp [Matrix.one_apply]

private noncomputable def cycC0 (t : ℝ) : ℝ := (Real.cosh t + Real.cos t) / 2
private noncomputable def cycC1 (t : ℝ) : ℝ := (Real.sinh t + Real.sin t) / 2
private noncomputable def cycC2 (t : ℝ) : ℝ := (Real.cosh t - Real.cos t) / 2
private noncomputable def cycC3 (t : ℝ) : ℝ := (Real.sinh t - Real.sin t) / 2

private lemma cycC_sum (t : ℝ) : cycC0 t + cycC1 t + cycC2 t + cycC3 t = Real.exp t := by
  calc
    cycC0 t + cycC1 t + cycC2 t + cycC3 t
      = Real.cosh t + Real.sinh t := by dsimp [cycC0, cycC1, cycC2, cycC3]; ring
    _ = Real.exp t := Real.cosh_add_sinh t

private lemma hasDerivAt_cycC0 (t : ℝ) : HasDerivAt cycC0 (cycC3 t) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.cosh x + Real.cos x) / 2)
      ((Real.sinh t + -Real.sin t) / 2) t :=
    ((Real.hasDerivAt_cosh t).add (Real.hasDerivAt_cos t)).div_const 2
  change HasDerivAt (fun x : ℝ ↦ (Real.cosh x + Real.cos x) / 2)
    ((Real.sinh t - Real.sin t) / 2) t
  convert hd using 1

private lemma hasDerivAt_cycC1 (t : ℝ) : HasDerivAt cycC1 (cycC0 t) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.sinh x + Real.sin x) / 2)
      ((Real.cosh t + Real.cos t) / 2) t :=
    ((Real.hasDerivAt_sinh t).add (Real.hasDerivAt_sin t)).div_const 2
  change HasDerivAt (fun x : ℝ ↦ (Real.sinh x + Real.sin x) / 2)
    ((Real.cosh t + Real.cos t) / 2) t
  convert hd using 1

private lemma hasDerivAt_cycC2 (t : ℝ) : HasDerivAt cycC2 (cycC1 t) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.cosh x - Real.cos x) / 2)
      ((Real.sinh t - -Real.sin t) / 2) t :=
    ((Real.hasDerivAt_cosh t).sub (Real.hasDerivAt_cos t)).div_const 2
  change HasDerivAt (fun x : ℝ ↦ (Real.cosh x - Real.cos x) / 2)
    ((Real.sinh t + Real.sin t) / 2) t
  convert hd using 1
  ring

private lemma hasDerivAt_cycC3 (t : ℝ) : HasDerivAt cycC3 (cycC2 t) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.sinh x - Real.sin x) / 2)
      ((Real.cosh t - Real.cos t) / 2) t :=
    ((Real.hasDerivAt_sinh t).sub (Real.hasDerivAt_sin t)).div_const 2
  change HasDerivAt (fun x : ℝ ↦ (Real.sinh x - Real.sin x) / 2)
    ((Real.cosh t - Real.cos t) / 2) t
  convert hd using 1

private lemma cycC0_nonneg (t : ℝ) : 0 ≤ cycC0 t := by
  dsimp [cycC0]
  linarith [Real.neg_one_le_cos t, Real.one_le_cosh t]

private lemma cycC2_nonneg (t : ℝ) : 0 ≤ cycC2 t := by
  dsimp [cycC2]
  linarith [Real.cos_le_one t, Real.one_le_cosh t]

private lemma cycC1_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cycC1 t := by
  have hmono : MonotoneOn cycC1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hasDerivAt_cycC1 x).differentiableAt.continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_cycC1 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [(hasDerivAt_cycC1 x).deriv]; exact cycC0_nonneg x)
  have h0 : cycC1 0 = 0 := by simp [cycC1]
  rw [← h0]
  exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

private lemma cycC3_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cycC3 t := by
  have hmono : MonotoneOn cycC3 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hasDerivAt_cycC3 x).differentiableAt.continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_cycC3 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [(hasDerivAt_cycC3 x).deriv]; exact cycC2_nonneg x)
  have h0 : cycC3 0 = 0 := by simp [cycC3]
  rw [← h0]
  exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht

private noncomputable def cycChannel (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.exp (-t) * cycC0 t : ℂ) • shiftOp 0 +
  (Real.exp (-t) * cycC1 t : ℂ) • shiftOp 1 +
  (Real.exp (-t) * cycC2 t : ℂ) • shiftOp 2 +
  (Real.exp (-t) * cycC3 t : ℂ) • shiftOp 3

private lemma cycChannel_isQuantumChannel {t : ℝ} (ht : 0 ≤ t) :
    Matrix.IsQuantumChannel (cycChannel t) := by
  let w : Fin 4 → ℝ :=
    ![Real.exp (-t) * cycC0 t, Real.exp (-t) * cycC1 t,
      Real.exp (-t) * cycC2 t, Real.exp (-t) * cycC3 t]
  have hw_nonneg : ∀ k : Fin 4, 0 ≤ w k := by
    intro k
    fin_cases k
    · exact mul_nonneg (Real.exp_pos _).le (cycC0_nonneg t)
    · exact mul_nonneg (Real.exp_pos _).le (cycC1_nonneg ht)
    · exact mul_nonneg (Real.exp_pos _).le (cycC2_nonneg t)
    · exact mul_nonneg (Real.exp_pos _).le (cycC3_nonneg ht)
  have hw_sum : ∑ k : Fin 4, w k = 1 := by
    rw [Fin.sum_univ_four]
    calc
      w 0 + w 1 + w 2 + w 3
        = Real.exp (-t) * (cycC0 t + cycC1 t + cycC2 t + cycC3 t) := by dsimp [w]; ring
      _ = Real.exp (-t) * Real.exp t := by rw [cycC_sum]
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let K : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun k ↦ ((Real.sqrt (w k) : ℝ) : ℂ) • shiftPermMat k
  have hsq : ∀ k : Fin 4,
      ((Real.sqrt (w k) : ℝ) : ℂ) * ((Real.sqrt (w k) : ℝ) : ℂ) = (w k : ℂ) := fun k ↦ by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw_nonneg k)]
  have hK_eq : cycChannel t = Matrix.krausChannel K := by
    ext X i j
    simp only [cycChannel, LinearMap.add_apply, LinearMap.smul_apply, Matrix.krausChannel_apply,
      Fin.sum_univ_four, K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, shiftOp_eq_unitaryChannel,
      Matrix.unitaryChannel_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp [w]
  rw [hK_eq]
  refine Matrix.isQuantumChannel_krausChannel ?_
  have hterm : ∀ k : Fin 4, (K k)ᴴ * K k = (w k : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    intro k
    simp only [K, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, shiftPermMat_conj_mul_self]
  simp_rw [hterm, ← Finset.sum_smul]
  have hwc : ∑ k : Fin 4, (w k : ℂ) = 1 := by exact_mod_cast hw_sum
  rw [hwc, one_smul]

private lemma cycChannel_zero : cycChannel 0 = LinearMap.id := by
  ext X i j
  change (Real.exp (-0) * cycC0 0 : ℂ) * X (i - 0) (j - 0) +
      (Real.exp (-0) * cycC1 0 : ℂ) * X (i - 1) (j - 1) +
      (Real.exp (-0) * cycC2 0 : ℂ) * X (i - 2) (j - 2) +
      (Real.exp (-0) * cycC3 0 : ℂ) * X (i - 3) (j - 3) = X i j
  simp [cycC0, cycC1, cycC2, cycC3]

private lemma cycChannel_add (t s : ℝ) : cycChannel (t + s) = cycChannel t ∘ₗ cycChannel s := by
  ext X i j
  simp only [cycChannel, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, map_add, map_smul, shiftOp_comp, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  have h0 : cycC0 (t + s) =
      cycC0 t * cycC0 s + cycC1 t * cycC3 s + cycC2 t * cycC2 s + cycC3 t * cycC1 s := by
    dsimp [cycC0, cycC1, cycC2, cycC3]; rw [Real.cosh_add, Real.cos_add]; ring
  have h1 : cycC1 (t + s) =
      cycC0 t * cycC1 s + cycC1 t * cycC0 s + cycC2 t * cycC3 s + cycC3 t * cycC2 s := by
    dsimp [cycC0, cycC1, cycC2, cycC3]; rw [Real.sinh_add, Real.sin_add]; ring
  have h2 : cycC2 (t + s) =
      cycC0 t * cycC2 s + cycC1 t * cycC1 s + cycC2 t * cycC0 s + cycC3 t * cycC3 s := by
    dsimp [cycC0, cycC1, cycC2, cycC3]; rw [Real.cosh_add, Real.cos_add]; ring
  have h3 : cycC3 (t + s) =
      cycC0 t * cycC3 s + cycC1 t * cycC2 s + cycC2 t * cycC1 s + cycC3 t * cycC0 s := by
    dsimp [cycC0, cycC1, cycC2, cycC3]; rw [Real.sinh_add, Real.sin_add]; ring
  have hexp : Real.exp (-(t + s)) = Real.exp (-t) * Real.exp (-s) := by
    rw [neg_add, Real.exp_add]
  have hf0 : (0 : Fin 4) + 0 = 0 := rfl
  have hf1 : (0 : Fin 4) + 1 = 1 := rfl
  have hf2 : (0 : Fin 4) + 2 = 2 := rfl
  have hf3 : (0 : Fin 4) + 3 = 3 := rfl
  have hf10 : (1 : Fin 4) + 0 = 1 := rfl
  have hf11 : (1 : Fin 4) + 1 = 2 := rfl
  have hf12 : (1 : Fin 4) + 2 = 3 := rfl
  have hf13 : (1 : Fin 4) + 3 = 0 := rfl
  have hf20 : (2 : Fin 4) + 0 = 2 := rfl
  have hf21 : (2 : Fin 4) + 1 = 3 := rfl
  have hf22 : (2 : Fin 4) + 2 = 0 := rfl
  have hf23 : (2 : Fin 4) + 3 = 1 := rfl
  have hf30 : (3 : Fin 4) + 0 = 3 := rfl
  have hf31 : (3 : Fin 4) + 1 = 0 := rfl
  have hf32 : (3 : Fin 4) + 2 = 1 := rfl
  have hf33 : (3 : Fin 4) + 3 = 2 := rfl
  rw [hexp, h0, h1, h2, h3, hf0, hf1, hf2, hf3, hf10, hf11, hf12, hf13,
    hf20, hf21, hf22, hf23, hf30, hf31, hf32, hf33]
  push_cast
  ring

private lemma cycChannel_one (t : ℝ) :
    cycChannel t (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  have hs0 : shiftOp 0 (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := shiftOp_zero 1
  have hs1 : shiftOp 1 (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := shiftOp_one_eq
  have hs2 : shiftOp 2 (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
    have h2 : (2 : Fin 4) = 1 + 1 := rfl
    rw [h2, ← shiftOp_comp, hs1, hs1]
  have hs3 : shiftOp 3 (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
    have h3 : (3 : Fin 4) = 1 + 2 := rfl
    rw [h3, ← shiftOp_comp, hs2, hs1]
  simp only [cycChannel, LinearMap.add_apply, LinearMap.smul_apply, hs0, hs1, hs2, hs3]
  have hr : Real.exp (-t) * cycC0 t + Real.exp (-t) * cycC1 t +
      Real.exp (-t) * cycC2 t + Real.exp (-t) * cycC3 t = 1 := by
    calc
      Real.exp (-t) * cycC0 t + Real.exp (-t) * cycC1 t +
          Real.exp (-t) * cycC2 t + Real.exp (-t) * cycC3 t
        = Real.exp (-t) * (cycC0 t + cycC1 t + cycC2 t + cycC3 t) := by ring
      _ = Real.exp (-t) * Real.exp t := by rw [cycC_sum]
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hc : (Real.exp (-t) : ℂ) * (cycC0 t : ℂ) + (Real.exp (-t) : ℂ) * (cycC1 t : ℂ) +
      (Real.exp (-t) : ℂ) * (cycC2 t : ℂ) + (Real.exp (-t) : ℂ) * (cycC3 t : ℂ) = 1 := by
    exact_mod_cast hr
  rw [← add_smul, ← add_smul, ← add_smul, hc, one_smul]

private lemma hasDerivAt_matrix4_of_pi
    {f : ℝ → Fin 4 → Fin 4 → ℂ} {f' : Fin 4 → Fin 4 → ℂ} {t : ℝ}
    (hf : ∀ a b : Fin 4, HasDerivAt (fun s : ℝ ↦ f s a b) (f' a b) t) :
    HasDerivAt (fun s : ℝ ↦ (f s : Matrix (Fin 4) (Fin 4) ℂ))
      (f' : Matrix (Fin 4) (Fin 4) ℂ) t := by
  have hpi : HasFDerivAt (fun s : ℝ ↦ fun a : Fin 4 ↦ f s a)
      (ContinuousLinearMap.pi fun a : Fin 4 ↦
        ContinuousLinearMap.pi fun b : Fin 4 ↦
          ContinuousLinearMap.toSpanSingleton ℝ (f' a b)) t :=
    (hasFDerivAt_pi (φ := fun a : Fin 4 ↦ fun s : ℝ ↦ f s a)).mpr fun a ↦
      (hasFDerivAt_pi (φ := fun b : Fin 4 ↦ fun s : ℝ ↦ f s a b)).mpr fun b ↦ (hf a b).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  suffices heq :
      ContinuousLinearMap.toSpanSingleton ℝ f' =
        ContinuousLinearMap.pi fun a : Fin 4 ↦
          ContinuousLinearMap.pi fun b : Fin 4 ↦
            ContinuousLinearMap.toSpanSingleton ℝ (f' a b) by
    rwa [heq]
  ext c a
  simp

private lemma hasDerivAt_cycChannel_entry (t : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    HasDerivAt (fun s : ℝ ↦ cycChannel s X i j) (cycChannel t (shiftOp 1 X - X) i j) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have hd0 := hexp.mul (hasDerivAt_cycC0 t)
  have hd1 := hexp.mul (hasDerivAt_cycC1 t)
  have hd2 := hexp.mul (hasDerivAt_cycC2 t)
  have hd3 := hexp.mul (hasDerivAt_cycC3 t)
  have hsum := (((hd0.ofReal_comp.mul_const (shiftOp 0 X i j)).add
    (hd1.ofReal_comp.mul_const (shiftOp 1 X i j))).add
    (hd2.ofReal_comp.mul_const (shiftOp 2 X i j))).add
    (hd3.ofReal_comp.mul_const (shiftOp 3 X i j))
  have hfn : (fun s : ℝ ↦ cycChannel s X i j) =
      ((((fun y : ℝ ↦ ((Real.exp (-y) * cycC0 y : ℝ) : ℂ) * shiftOp 0 X i j) +
        fun y : ℝ ↦ ((Real.exp (-y) * cycC1 y : ℝ) : ℂ) * shiftOp 1 X i j) +
        fun y : ℝ ↦ ((Real.exp (-y) * cycC2 y : ℝ) : ℂ) * shiftOp 2 X i j) +
        fun y : ℝ ↦ ((Real.exp (-y) * cycC3 y : ℝ) : ℂ) * shiftOp 3 X i j) := by
    ext s
    simp [cycChannel, Matrix.add_apply, Matrix.smul_apply]
  rw [hfn]
  convert hsum using 1
  simp only [cycChannel, LinearMap.add_apply, LinearMap.smul_apply, map_sub, shiftOp_comp,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hf01 : (0 : Fin 4) + 1 = 1 := rfl
  have hf11 : (1 : Fin 4) + 1 = 2 := rfl
  have hf21 : (2 : Fin 4) + 1 = 3 := rfl
  have hf31 : (3 : Fin 4) + 1 = 0 := rfl
  rw [hf01, hf11, hf21, hf31]
  push_cast
  ring

private noncomputable def cyclic4State0 : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Fintype.card (Fin 4) : ℝ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ))

private lemma cyclic4State0_isDensity : cyclic4State0.IsDensityMatrix :=
  Matrix.isDensityMatrix_inv_card_smul_one

private lemma cyclic4State0_posDef : cyclic4State0.PosDef :=
  Matrix.posDef_inv_card_smul_one

private lemma real_smul_eq_complex_smul (r : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (r : ℝ) • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

private noncomputable def pinch4 (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (Matrix.diag X)

private noncomputable def pinch4Map :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.krausChannel (fun i : Fin 4 ↦ Matrix.single i i (1 : ℂ))

private lemma pinch4Map_apply (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pinch4Map X = pinch4 X := by
  ext a b
  simp only [pinch4Map, Matrix.krausChannel_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.single_apply, pinch4, Matrix.diagonal_apply,
    Matrix.diag_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [hab]
      · intro y _ hya; simp [hya.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hxa; simp [hxa.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    refine mul_eq_zero_of_left ?_ _
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hia]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pinch4Map_isQuantumChannel : Matrix.IsQuantumChannel pinch4Map := by
  refine Matrix.isQuantumChannel_krausChannel ?_
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro y _ hya; simp [hya.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hia]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pinch4_pinch4 (X : Matrix (Fin 4) (Fin 4) ℂ) : pinch4 (pinch4 X) = pinch4 X := by
  ext i j
  by_cases hij : i = j <;> simp [pinch4, hij]

private lemma pinch4_diagonal (d : Fin 4 → ℂ) :
    pinch4 (Matrix.diagonal d) = Matrix.diagonal d := by
  ext i j
  by_cases hij : i = j <;> simp [pinch4, hij]

private lemma pinch4_add (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    pinch4 (X + Y) = pinch4 X + pinch4 Y := by
  ext i j
  by_cases hij : i = j <;> simp [pinch4, hij]

private lemma pinch4_sub (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
    pinch4 (X - Y) = pinch4 X - pinch4 Y := by
  ext i j
  by_cases hij : i = j <;> simp [pinch4, hij]

private lemma pinch4_smul (c : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pinch4 (c • X) = c • pinch4 X := by
  ext i j
  by_cases hij : i = j <;> simp [pinch4, hij]

private lemma pinch4_shiftOp (k : Fin 4) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pinch4 (shiftOp k X) = shiftOp k (pinch4 X) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [pinch4, shiftOp_apply]
  · have hsub : i - k ≠ j - k := fun h ↦ hij (sub_left_inj.mp h)
    simp [pinch4, shiftOp_apply, hij, hsub]

private lemma pinch4_cycChannel (t : ℝ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    pinch4 (cycChannel t X) = cycChannel t (pinch4 X) := by
  ext i j
  simp only [cycChannel, LinearMap.add_apply, LinearMap.smul_apply]
  have hp0 := congr_fun (congr_fun (pinch4_shiftOp 0 X) i) j
  have hp1 := congr_fun (congr_fun (pinch4_shiftOp 1 X) i) j
  have hp2 := congr_fun (congr_fun (pinch4_shiftOp 2 X) i) j
  have hp3 := congr_fun (congr_fun (pinch4_shiftOp 3 X) i) j
  by_cases hij : i = j
  · subst hij
    simp only [pinch4, Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at hp0 hp1 hp2 hp3 ⊢
    rw [hp0, hp1, hp2, hp3]
  · have hsub1 : i - 1 ≠ j - 1 := fun h ↦ hij (sub_left_inj.mp h)
    have hsub2 : i - 2 ≠ j - 2 := fun h ↦ hij (sub_left_inj.mp h)
    have hsub3 : i - 3 ≠ j - 3 := fun h ↦ hij (sub_left_inj.mp h)
    simp [pinch4, shiftOp_apply, hij, hsub1, hsub2, hsub3]

private noncomputable def cyclic4PinchChannel (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun X :=
    (Real.exp (-t) : ℂ) • cycChannel t X +
      ((1 - Real.exp (-t) : ℝ) : ℂ) • cycChannel t (pinch4 X)
  map_add' X Y := by
    ext i j
    simp only [pinch4_add, map_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  map_smul' c X := by
    ext i j
    simp only [pinch4_smul, map_smul, RingHom.id_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

private lemma cyclic4PinchChannel_cptp {t : ℝ} (ht : 0 ≤ t) :
    Matrix.IsQuantumChannel (cyclic4PinchChannel t) := by
  have hEq : cyclic4PinchChannel t =
      (Real.exp (-t) : ℂ) • cycChannel t +
        ((1 - Real.exp (-t) : ℝ) : ℂ) • (cycChannel t ∘ₗ pinch4Map) := by
    ext X i j
    simp [cyclic4PinchChannel, pinch4Map_apply]
  rw [hEq]
  have hp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hq : 0 ≤ 1 - Real.exp (-t) := by
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  exact isQuantumChannel_convex_combo (cycChannel_isQuantumChannel ht)
    ((cycChannel_isQuantumChannel ht).comp pinch4Map_isQuantumChannel) hp hq (by ring)

private lemma cyclic4PinchChannel_stationary (t : ℝ) :
    cyclic4PinchChannel t cyclic4State0 = cyclic4State0 := by
  have hfix : cycChannel t cyclic4State0 = cyclic4State0 := by
    simp [cyclic4State0, cycChannel_one]
  have hp0 : pinch4 cyclic4State0 = cyclic4State0 := by
    simp [cyclic4State0, pinch4]
  ext i j
  simp only [cyclic4PinchChannel, LinearMap.coe_mk, AddHom.coe_mk, hp0, hfix,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hc_sub : ((1 - Real.exp (-t) : ℝ) : ℂ) = 1 - ((Real.exp (-t) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc_sub]
  ring

private lemma cycC_one_pos :
    0 < cycC0 1 ∧ 0 < cycC1 1 ∧ 0 < cycC2 1 ∧ 0 < cycC3 1 := by
  have hcosh1 : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr (by norm_num)
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hcos1 : Real.cos 1 < 1 := by nlinarith [Real.cos_sq_add_sin_sq 1]
  have hcos1_ge : -1 ≤ Real.cos 1 := Real.neg_one_le_cos 1
  have hsin1 : Real.sin 1 < 1 := Real.sin_lt (by norm_num)
  have hsin1_ge : -1 ≤ Real.sin 1 := Real.neg_one_le_sin 1
  have hexp1 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    exact hsum
  have hexpm1 : Real.exp (-1) ≤ (3 : ℝ) / 8 := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp1).trans (by norm_num)
  have hsinh1 : 1 < Real.sinh 1 := by rw [Real.sinh_eq]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [cycC0, cycC1, cycC2, cycC3] <;> linarith

private lemma cyclic4PinchChannel_doeblin :
    HasDoeblinMinorization cyclic4PinchChannel cyclic4State0 := by
  rw [hasDoeblinMinorization_iff]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := cycC_one_pos
  let cmin : ℝ := min (min (cycC0 1) (cycC1 1)) (min (cycC2 1) (cycC3 1))
  have hcmin_pos : 0 < cmin := lt_min (lt_min hc0 hc1) (lt_min hc2 hc3)
  have hcmin0 : cmin ≤ cycC0 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcmin1 : cmin ≤ cycC1 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcmin2 : cmin ≤ cycC2 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcmin3 : cmin ≤ cycC3 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  let ε : ℝ := 4 * (1 - Real.exp (-1)) * Real.exp (-1) * cmin
  have h1_sub_pos : 0 < 1 - Real.exp (-1) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hε_pos : 0 < ε := by positivity
  refine ⟨1, zero_lt_one, ε, hε_pos, fun ρ hρ ↦ ?_⟩
  have hsplit :
      cyclic4PinchChannel 1 ρ - ε • cyclic4State0 =
        (Real.exp (-1) : ℂ) • cycChannel 1 ρ +
          (((1 - Real.exp (-1) : ℝ) : ℂ) • cycChannel 1 (pinch4 ρ) - ε • cyclic4State0) := by
    simp only [cyclic4PinchChannel, LinearMap.coe_mk, AddHom.coe_mk]
    abel
  rw [hsplit]
  have hterm1 : ((Real.exp (-1) : ℂ) • cycChannel 1 ρ).PosSemidef := by
    rw [← real_smul_eq_complex_smul]
    exact ((cycChannel_isQuantumChannel zero_le_one).isPositiveMap hρ.posSemidef).smul
      (Real.exp_pos _).le
  let p : Fin 4 → ℝ := fun i ↦ RCLike.re (ρ i i)
  have hp_nonneg : ∀ i : Fin 4, 0 ≤ p i := fun i ↦
    (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).1
  have hp_diag : ∀ i : Fin 4, ρ i i = (p i : ℂ) := fun i ↦
    Complex.ext rfl (Complex.nonneg_iff.mp hρ.posSemidef.diag_nonneg).2.symm
  have hp_sum : p 0 + p 1 + p 2 + p 3 = 1 := by
    have htr := congr_arg RCLike.re hρ.trace
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, map_add] at htr
    exact htr
  let d : Fin 4 → ℝ := fun i ↦
    (1 - Real.exp (-1)) * Real.exp (-1) *
      (cycC0 1 * p (i - 0) + cycC1 1 * p (i - 1) + cycC2 1 * p (i - 2) + cycC3 1 * p (i - 3)) -
      ε / 4
  have hdiag_eq :
      ((1 - Real.exp (-1) : ℝ) : ℂ) • cycChannel 1 (pinch4 ρ) - ε • cyclic4State0 =
        Matrix.diagonal (fun i : Fin 4 ↦ (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [d, ε, cycChannel, pinch4, shiftOp_apply, cyclic4State0, LinearMap.add_apply,
        LinearMap.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.one_apply_eq, smul_eq_mul,
        Complex.real_smul, Fintype.card_fin]
      rw [hp_diag (i - 0), hp_diag (i - 1), hp_diag (i - 2), hp_diag (i - 3)]
      norm_num
      ring
    · have hsub1 : i - 1 ≠ j - 1 := fun h ↦ hij (sub_left_inj.mp h)
      have hsub2 : i - 2 ≠ j - 2 := fun h ↦ hij (sub_left_inj.mp h)
      have hsub3 : i - 3 ≠ j - 3 := fun h ↦ hij (sub_left_inj.mp h)
      simp [cycChannel, pinch4, shiftOp_apply, cyclic4State0, hij, hsub1, hsub2, hsub3]
  have hd_nonneg : ∀ i : Fin 4, 0 ≤ d i := by
    intro i
    have hperm : p (i - 0) + p (i - 1) + p (i - 2) + p (i - 3) = 1 := by
      fin_cases i <;> dsimp <;> linarith
    have hlb : cmin * (p (i - 0) + p (i - 1) + p (i - 2) + p (i - 3)) ≤
        cycC0 1 * p (i - 0) + cycC1 1 * p (i - 1) + cycC2 1 * p (i - 2) + cycC3 1 * p (i - 3) := by
      have h0 := mul_le_mul_of_nonneg_right hcmin0 (hp_nonneg (i - 0))
      have h1 := mul_le_mul_of_nonneg_right hcmin1 (hp_nonneg (i - 1))
      have h2 := mul_le_mul_of_nonneg_right hcmin2 (hp_nonneg (i - 2))
      have h3 := mul_le_mul_of_nonneg_right hcmin3 (hp_nonneg (i - 3))
      linarith
    dsimp [d, ε]
    have hprod : 0 ≤ (1 - Real.exp (-1)) * Real.exp (-1) := by positivity
    nlinarith
  have hterm2 :
      (((1 - Real.exp (-1) : ℝ) : ℂ) • cycChannel 1 (pinch4 ρ) - ε • cyclic4State0).PosSemidef := by
    rw [hdiag_eq]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    change (0 : ℂ) ≤ (d i : ℂ)
    exact_mod_cast hd_nonneg i
  exact hterm1.add hterm2

private noncomputable def cyclic4PinchGenerator :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun X := (shiftOp 1 X - X) + (pinch4 X - X)
  map_add' X Y := by
    ext i j
    simp only [pinch4_add, map_add, Matrix.add_apply, Matrix.sub_apply]
    ring
  map_smul' c X := by
    ext i j
    simp only [pinch4_smul, map_smul, RingHom.id_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring

private noncomputable def cyclic4PinchSemigroup : NQSChannelSemigroup (Fin 4) where
  channel := cyclic4PinchChannel
  generator := cyclic4PinchGenerator
  stationaryState := cyclic4State0
  channel_zero := by
    ext X i j
    simp [cyclic4PinchChannel, cycChannel_zero]
  channel_add t s _ _ := by
    ext X i j
    simp only [cyclic4PinchChannel, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp,
      Function.comp_apply, pinch4_add, pinch4_smul, map_add, map_smul, cycChannel_add,
      pinch4_cycChannel, pinch4_pinch4, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hc_exp : ((Real.exp (-(t + s)) : ℝ) : ℂ) =
        ((Real.exp (-t) : ℝ) : ℂ) * ((Real.exp (-s) : ℝ) : ℂ) := by
      have hexp : Real.exp (-(t + s)) = Real.exp (-t) * Real.exp (-s) := by
        have harg : -(t + s) = -t + -s := by ring
        rw [harg, Real.exp_add]
      exact_mod_cast hexp
    have hc_sub1 : ((1 - Real.exp (-(t + s)) : ℝ) : ℂ) =
        1 - ((Real.exp (-(t + s)) : ℝ) : ℂ) := by push_cast; rfl
    have hc_sub2 : ((1 - Real.exp (-t) : ℝ) : ℂ) =
        1 - ((Real.exp (-t) : ℝ) : ℂ) := by push_cast; rfl
    have hc_sub3 : ((1 - Real.exp (-s) : ℝ) : ℂ) =
        1 - ((Real.exp (-s) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc_sub1, hc_sub2, hc_sub3, hc_exp]
    ring
  channel_cptp t ht := cyclic4PinchChannel_cptp ht
  stationary_isDensity := cyclic4State0_isDensity
  stationary_posDef := cyclic4State0_posDef
  stationary_fixed t _ := cyclic4PinchChannel_stationary t
  stationary_unique ρ hρ hfix := by
    obtain ⟨t₀, ht₀, ε, hε, hminor⟩ := hasDoeblinMinorization_iff.mp cyclic4PinchChannel_doeblin
    have hstep := doeblin_one_step_contraction
      (cyclic4PinchChannel_cptp ht₀.le).isTracePreservingMap cyclic4State0_isDensity hminor
      hρ cyclic4State0_isDensity
    rw [hfix t₀ ht₀.le, cyclic4PinchChannel_stationary t₀] at hstep
    have hnorm0 : (ρ - cyclic4State0).traceNorm = 0 := by
      nlinarith [Matrix.traceNorm_nonneg (ρ - cyclic4State0)]
    exact sub_eq_zero.mp (Matrix.traceNorm_eq_zero_iff.mp hnorm0)
  hasDerivAt_channel t _ X := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s))
        (0 - Real.exp (-t) * (-1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hexp
    refine hasDerivAt_matrix4_of_pi fun i j ↦ ?_
    have hcyc_ij := hasDerivAt_cycChannel_entry t X i j
    have hcyc_p_ij := hasDerivAt_cycChannel_entry t (pinch4 X) i j
    have hd1 : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) : ℂ) * cycChannel s X i j)
        (((Real.exp (-t) * (-1) : ℝ) : ℂ) * cycChannel t X i j +
          (Real.exp (-t) : ℂ) * cycChannel t (shiftOp 1 X - X) i j) t :=
      hexp.ofReal_comp.mul hcyc_ij
    have hd2 :
        HasDerivAt
          (fun s : ℝ ↦ ((1 - Real.exp (-s) : ℝ) : ℂ) * cycChannel s (pinch4 X) i j)
          (((0 - Real.exp (-t) * (-1) : ℝ) : ℂ) * cycChannel t (pinch4 X) i j +
            ((1 - Real.exp (-t) : ℝ) : ℂ) *
              cycChannel t (shiftOp 1 (pinch4 X) - pinch4 X) i j) t :=
      hsub.ofReal_comp.mul hcyc_p_ij
    have hfn : (fun s : ℝ ↦ cyclic4PinchChannel s X i j) =
        ((fun s : ℝ ↦ (Real.exp (-s) : ℂ) * cycChannel s X i j) +
          fun s : ℝ ↦ ((1 - Real.exp (-s) : ℝ) : ℂ) * cycChannel s (pinch4 X) i j) := by
      ext s
      simp [cyclic4PinchChannel, Matrix.add_apply, Matrix.smul_apply]
    rw [hfn]
    convert hd1.add hd2 using 1
    simp only [cyclic4PinchChannel, cyclic4PinchGenerator, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_sub, pinch4_shiftOp, pinch4_pinch4]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  generator_commute t _ := by
    ext X i j
    have hcomm : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ,
        cycChannel t (shiftOp 1 Y) = shiftOp 1 (cycChannel t Y) := by
      intro Y
      simp only [cycChannel, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        shiftOp_comp]
      have hf01 : (0 : Fin 4) + 1 = 1 + 0 := rfl
      have hf11 : (1 : Fin 4) + 1 = 1 + 1 := rfl
      have hf21 : (2 : Fin 4) + 1 = 1 + 2 := rfl
      have hf31 : (3 : Fin 4) + 1 = 1 + 3 := rfl
      rw [hf01, hf11, hf21, hf31]
    simp only [cyclic4PinchChannel, cyclic4PinchGenerator, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, pinch4_add, pinch4_sub, pinch4_smul, map_add, map_sub,
      map_smul, pinch4_cycChannel, pinch4_shiftOp, pinch4_pinch4, hcomm]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma traceNorm_diagonal4 (d : Fin 4 → ℝ) :
    (Matrix.diagonal (fun i : Fin 4 ↦ (d i : ℂ))).traceNorm =
      |d 0| + |d 1| + |d 2| + |d 3| := by
  rw [Matrix.traceNorm_diagonal, Fin.sum_univ_four]
  simp [Complex.norm_real, Real.norm_eq_abs]

private lemma cos_add_sin_ge_quad {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t - t ^ 2 ≤ Real.cos t + Real.sin t := by
  have hcos : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 1 - u ^ 2 / 2 ≤ Real.cos u := by
    intro u hu0 hu1
    let f : ℝ → ℝ := fun v ↦ Real.cos v - (1 - v ^ 2 / 2)
    have hf_deriv : ∀ v : ℝ, HasDerivAt f (v - Real.sin v) v := fun v ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 2) (-v) v := by
        convert ((hasDerivAt_const v (1 : ℝ)).sub (((hasDerivAt_pow 2 v).div_const 2))) using 1
        ring
      convert (Real.hasDerivAt_cos v).sub hd1 using 1
      ring
    have hmono : MonotoneOn f (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun v _ ↦ (hf_deriv v).differentiableAt.continuousAt.continuousWithinAt)
        (fun v _ ↦ (hf_deriv v).differentiableAt.differentiableWithinAt)
        (fun v hv ↦ by
          rw [(hf_deriv v).deriv]
          have hsin := Real.sin_le (mem_Icc.mp (interior_subset hv)).1
          linarith)
    have h0 : f 0 = 0 := by simp [f]
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
    dsimp [f] at hle h0
    linarith
  have hsin : t - t ^ 2 / 2 ≤ Real.sin t := by
    let g : ℝ → ℝ := fun u ↦ Real.sin u - (u - u ^ 2 / 2)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.cos u - (1 - u)) u := fun u ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - (2 : ℕ) * u ^ 1 / 2) u :=
        (hasDerivAt_id u).sub (((hasDerivAt_pow 2 u).div_const 2))
      convert (Real.hasDerivAt_sin u).sub hd1 using 1
      ring
    have hmono : MonotoneOn g (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun u _ ↦ (hg_deriv u).differentiableAt.continuousAt.continuousWithinAt)
        (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hg_deriv u).deriv]
          obtain ⟨hu0, hu1⟩ := mem_Icc.mp (interior_subset hu)
          nlinarith [hcos u hu0 hu1])
    have h0 : g 0 = 0 := by simp [g]
    have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
    dsimp [g] at hle h0
    linarith
  linarith [hcos t ht0 ht1]

/-- **Counterexample to Proposition 3.4, eq. (3.2) (`\label{eq:gap-bound}`) without `M ≥ 1`**:
there exists a concrete 4-state CPTP continuous-time quantum channel semigroup `S` satisfying
`HasDoeblinMinorization S.channel S.stationaryState` for which **no** decay rate `g > 0`
(even depending on `S`) satisfies `‖Φ_t(ρ) - ρ₀‖₁ ≤ e^{-g t} ‖ρ - ρ₀‖₁` for all `t ≥ 0` and all
density matrices `ρ`. -/
theorem erratum_prop3_4_counterexample :
    ∃ (S : NQSChannelSemigroup (Fin 4)),
      HasDoeblinMinorization S.channel S.stationaryState ∧
      ¬ ∃ g > (0 : ℝ),
        ∀ t ≥ (0 : ℝ), ∀ ρ : Matrix (Fin 4) (Fin 4) ℂ, ρ.IsDensityMatrix →
          (S.channel t ρ - S.stationaryState).traceNorm ≤
            Real.exp (-g * t) * (ρ - S.stationaryState).traceNorm := by
  refine ⟨cyclic4PinchSemigroup, cyclic4PinchChannel_doeblin, ?_⟩
  rintro ⟨g, hg, hbound⟩
  let ρInit : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal ![(1 / 2 : ℂ), 1 / 4, 0, 1 / 4]
  have hρInit : ρInit.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp,
       by simp [ρInit, Matrix.trace_diagonal, Fin.sum_univ_four]; norm_num⟩
  let t : ℝ := min (1 / 4) (g / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_le_quarter_g : t ≤ g / 4 := min_le_right _ _
  have ht_le_one : t ≤ 1 := by linarith
  let E₀ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![(1 / 4 : ℂ), 0, -1 / 4, 0]
  let E₁ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![0, (1 / 4 : ℂ), 0, -1 / 4]
  have hρInit_split : ρInit = cyclic4State0 + E₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρInit, cyclic4State0, E₀, Complex.real_smul] <;> norm_num
  have hnorm0 : (ρInit - cyclic4PinchSemigroup.stationaryState).traceNorm = 1 / 2 := by
    have hdiff : ρInit - cyclic4PinchSemigroup.stationaryState =
        Matrix.diagonal (fun i : Fin 4 ↦ (![(1 / 4 : ℝ), 0, -1 / 4, 0] i : ℂ)) := by
      rw [hρInit_split]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cyclic4PinchSemigroup, E₀]
    rw [hdiff, traceNorm_diagonal4]
    norm_num
  have hnormt :
      (cyclic4PinchSemigroup.channel t ρInit - cyclic4PinchSemigroup.stationaryState).traceNorm =
        (1 / 2 : ℝ) * Real.exp (-t) * (Real.cos t + Real.sin t) := by
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.two_le_pi])
    have hs0 : shiftOp 0 E₀ = E₀ := shiftOp_zero E₀
    have hs1 : shiftOp 1 E₀ = E₁ := by
      ext i j
      rw [shiftOp_apply]
      fin_cases i <;> fin_cases j <;> simp [E₀, E₁, show (-1 : Fin 4) = 3 from rfl]
    have hs2 : shiftOp 2 E₀ = -E₀ := by
      ext i j
      rw [shiftOp_apply]
      fin_cases i <;> fin_cases j <;> simp [E₀, show (-2 : Fin 4) = 2 from rfl] <;> norm_num
    have hs3 : shiftOp 3 E₀ = -E₁ := by
      have h2 : (2 : Fin 4) = 1 + 1 := rfl
      have h3 : (3 : Fin 4) = 2 + 1 := rfl
      have h1_E1 : shiftOp 1 E₁ = -E₀ := by rw [← hs1, shiftOp_comp, ← h2, hs2]
      have h2_E1 : shiftOp 2 E₁ = -E₁ := by rw [h2, ← shiftOp_comp, h1_E1, map_neg, hs1]
      rw [h3, ← shiftOp_comp, hs1, h2_E1]
    have hcyc0 : cycChannel t cyclic4State0 = cyclic4State0 := by
      simp [cyclic4State0, cycChannel_one]
    have hcycE : cycChannel t E₀ =
        ((Real.exp (-t) * Real.cos t : ℝ) : ℂ) • E₀ +
          ((Real.exp (-t) * Real.sin t : ℝ) : ℂ) • E₁ := by
      simp only [cycChannel, LinearMap.add_apply, LinearMap.smul_apply, hs0, hs1, hs2, hs3,
        smul_neg, ← sub_eq_add_neg]
      have hc : (Real.exp (-t) : ℂ) * (cycC0 t : ℂ) - (Real.exp (-t) : ℂ) * (cycC2 t : ℂ) =
          ((Real.exp (-t) * Real.cos t : ℝ) : ℂ) := by
        have hr : Real.exp (-t) * cycC0 t - Real.exp (-t) * cycC2 t =
            Real.exp (-t) * Real.cos t := by dsimp [cycC0, cycC2]; ring
        exact_mod_cast hr
      have hs : (Real.exp (-t) : ℂ) * (cycC1 t : ℂ) - (Real.exp (-t) : ℂ) * (cycC3 t : ℂ) =
          ((Real.exp (-t) * Real.sin t : ℝ) : ℂ) := by
        have hr : Real.exp (-t) * cycC1 t - Real.exp (-t) * cycC3 t =
            Real.exp (-t) * Real.sin t := by dsimp [cycC1, cycC3]; ring
        exact_mod_cast hr
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination (E₀ i j) * hc + (E₁ i j) * hs
    have hpinch_init : pinch4 ρInit = ρInit := pinch4_diagonal _
    have hdiff : cyclic4PinchSemigroup.channel t ρInit - cyclic4PinchSemigroup.stationaryState =
        Matrix.diagonal (fun i : Fin 4 ↦
          (((1 / 4 : ℝ) * Real.exp (-t) *
            ![Real.cos t, Real.sin t, -Real.cos t, -Real.sin t] i : ℝ) : ℂ)) := by
      have hch : cyclic4PinchSemigroup.channel t ρInit - cyclic4PinchSemigroup.stationaryState =
          cycChannel t ρInit - cyclic4State0 := by
        ext i j
        simp only [cyclic4PinchSemigroup, cyclic4PinchChannel, LinearMap.coe_mk, AddHom.coe_mk,
          hpinch_init, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hc_sub : ((1 - Real.exp (-t) : ℝ) : ℂ) =
            1 - ((Real.exp (-t) : ℝ) : ℂ) := by push_cast; rfl
        rw [hc_sub]
        ring
      rw [hch, hρInit_split, map_add, hcyc0, add_sub_cancel_left, hcycE]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E₀, E₁] <;> ring
    rw [hdiff, traceNorm_diagonal4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have hc0 : 0 ≤ (1 / 4 : ℝ) * Real.exp (-t) * Real.cos t := by positivity
    have hs0' : 0 ≤ (1 / 4 : ℝ) * Real.exp (-t) * Real.sin t := by positivity
    rw [abs_of_nonneg hc0, abs_of_nonneg hs0',
      show (1 / 4 : ℝ) * Real.exp (-t) * -Real.cos t =
        -((1 / 4 : ℝ) * Real.exp (-t) * Real.cos t) by ring,
      show (1 / 4 : ℝ) * Real.exp (-t) * -Real.sin t =
        -((1 / 4 : ℝ) * Real.exp (-t) * Real.sin t) by ring,
      abs_neg, abs_neg, abs_of_nonneg hc0, abs_of_nonneg hs0']
    ring
  have hmain := hbound t ht_pos.le ρInit hρInit
  rw [hnorm0, hnormt] at hmain
  have hexp_cmp : Real.exp (-g * t) < Real.exp (-t) * (Real.cos t + Real.sin t) := by
    have hquad := cos_add_sin_ge_quad ht_pos.le ht_le_one
    have h1 : Real.exp ((1 - g) * t) < 1 + t - t ^ 2 := by
      by_cases hg1 : g ≤ 1
      · let x : ℝ := (1 - g) * t
        have hx_le_quarter : x ≤ 1 / 4 := by dsimp [x]; nlinarith
        have hpos_den : 0 < 1 - x := by linarith
        have hexp_inv : Real.exp x ≤ (1 - x)⁻¹ := by
          have hadd := Real.add_one_le_exp (-x)
          have hpos_exp : 0 < Real.exp x := Real.exp_pos x
          rw [Real.exp_neg] at hadd
          have hadd' : 1 - x ≤ (Real.exp x)⁻¹ := by linarith
          have hmul := mul_le_mul_of_nonneg_right hadd' hpos_exp.le
          rw [inv_mul_cancel₀ hpos_exp.ne'] at hmul
          have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos_den.le)
          rw [← mul_assoc, inv_mul_cancel₀ hpos_den.ne', one_mul, mul_one] at hdiv
          exact hdiv
        have hpoly : 1 < (1 - x) * (1 + t - t ^ 2) := by
          dsimp [x]
          have hdiff_poly :
              (1 - (1 - g) * t) * (1 + t - t ^ 2) - 1 =
                g * t - (2 - g) * t ^ 2 + (1 - g) * t ^ 3 := by ring
          have hgt : 0 < g * t := mul_pos hg ht_pos
          have ht2 : (2 - g) * t ^ 2 ≤ (g / 2) * t := by nlinarith
          have ht3 : 0 ≤ (1 - g) * t ^ 3 :=
            mul_nonneg (by linarith) (pow_nonneg ht_pos.le 3)
          linarith
        have hlt_inv : (1 - x)⁻¹ < 1 + t - t ^ 2 := by
          have hmul := mul_lt_mul_of_pos_left hpoly (inv_pos.mpr hpos_den)
          rw [← mul_assoc, inv_mul_cancel₀ hpos_den.ne', one_mul, mul_one] at hmul
          exact hmul
        exact hexp_inv.trans_lt hlt_inv
      · have hg1' : 1 < g := lt_of_not_ge hg1
        have hx_neg : (1 - g) * t < 0 := by nlinarith
        have hexp_lt_one : Real.exp ((1 - g) * t) < 1 := Real.exp_lt_one_iff.mpr hx_neg
        have hquad_gt_one : 1 < 1 + t - t ^ 2 := by nlinarith
        linarith
    have hmul := mul_lt_mul_of_pos_left (h1.trans_le hquad) (Real.exp_pos (-t))
    rw [← Real.exp_add] at hmul
    have harg : -t + (1 - g) * t = -g * t := by ring
    rw [harg] at hmul
    exact hmul
  linarith

end Prop34Counterexample

section Prop46Counterexample

private noncomputable def rotY (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)]

private lemma rotY_conjTranspose_mul_self (t : ℝ) : (rotY t)ᴴ * rotY t = 1 := by
  have hsc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, rotY, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.star_def, map_neg, Complex.conj_ofReal,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  exact ⟨⟨by linear_combination hsc, by ring⟩, ⟨by ring, by linear_combination hsc⟩⟩

private lemma rotY_mul_conjTranspose_self (t : ℝ) : rotY t * (rotY t)ᴴ = 1 := by
  have hsc : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, rotY, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.star_def, map_neg, Complex.conj_ofReal,
    ↓reduceIte, zero_ne_one, one_ne_zero]
  exact ⟨⟨by linear_combination hsc, by ring⟩, ⟨by ring, by linear_combination hsc⟩⟩

private noncomputable def qubitDiag0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(3 / 4 : ℂ), 1 / 4]

private lemma qubitDiag0_posDef : qubitDiag0.PosDef := by
  refine Matrix.posDef_diagonal_iff.mpr fun i ↦ ?_
  fin_cases i <;> rw [Complex.pos_iff] <;> norm_num

private lemma qubitDiag0_isDensity : qubitDiag0.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨qubitDiag0_posDef.posSemidef, ?_⟩
  simp [qubitDiag0, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num

private noncomputable def qubitRotFamily (θ : EuclideanSpace ℝ (Fin 1)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.unitaryChannel (rotY (θ 0)) qubitDiag0

private lemma qubitRotFamily_zero : qubitRotFamily 0 = qubitDiag0 := by
  have hrot0 : rotY 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotY]
  simp [qubitRotFamily, hrot0]

private lemma qubitRotFamily_posDef (θ : EuclideanSpace ℝ (Fin 1)) :
    (qubitRotFamily θ).PosDef := by
  have hU_inj : Function.Injective (rotY (θ 0))ᴴ.mulVec := fun x y hxy ↦ by
    have h1 := congr_arg (rotY (θ 0)).mulVec hxy
    simpa only [Matrix.mulVec_mulVec, rotY_mul_conjTranspose_self, Matrix.one_mulVec] using h1
  simpa only [qubitRotFamily, Matrix.unitaryChannel_apply, Matrix.conjTranspose_conjTranspose]
    using qubitDiag0_posDef.conjTranspose_mul_mul_same hU_inj

private lemma qubitRotFamily_isDensity (θ : EuclideanSpace ℝ (Fin 1)) :
    (qubitRotFamily θ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨(qubitRotFamily_posDef θ).posSemidef, ?_⟩
  rw [qubitRotFamily, Matrix.unitaryChannel_apply,
    Matrix.trace_conj_of_conjTranspose_mul_self (rotY_conjTranspose_mul_self (θ 0)),
    qubitDiag0_isDensity.trace]

private lemma qubitRotFamily_eq_trig (θ : EuclideanSpace ℝ (Fin 1)) :
    qubitRotFamily θ =
      !![((1 / 2 + 1 / 4 * Real.cos (2 * θ 0) : ℝ) : ℂ),
          ((1 / 4 * Real.sin (2 * θ 0) : ℝ) : ℂ);
         ((1 / 4 * Real.sin (2 * θ 0) : ℝ) : ℂ),
          ((1 / 2 - 1 / 4 * Real.cos (2 * θ 0) : ℝ) : ℂ)] := by
  have hsc : (Real.cos (θ 0) : ℂ) ^ 2 + (Real.sin (θ 0) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ 0)
  have hcos2 : (Real.cos (2 * θ 0) : ℂ) =
      (Real.cos (θ 0) : ℂ) ^ 2 - (Real.sin (θ 0) : ℂ) ^ 2 := by
    have hr : Real.cos (2 * θ 0) = Real.cos (θ 0) ^ 2 - Real.sin (θ 0) ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq (θ 0)]
    exact_mod_cast hr
  have hsin2 : (Real.sin (2 * θ 0) : ℂ) =
      2 * (Real.sin (θ 0) : ℂ) * (Real.cos (θ 0) : ℂ) := by
    exact_mod_cast Real.sin_two_mul (θ 0)
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, qubitRotFamily, Matrix.unitaryChannel_apply, qubitDiag0, rotY,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_neg,
    Complex.conj_ofReal, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, hcos2, hsin2]
  exact ⟨⟨by linear_combination (1 / 2 : ℂ) * hsc, by ring⟩,
    ⟨by ring, by linear_combination (1 / 2 : ℂ) * hsc⟩⟩

private lemma cfc_log_qubitDiag0 :
    cfc Real.log qubitDiag0 =
      Matrix.diagonal ![(Real.log (3 / 4) : ℂ), (Real.log (1 / 4) : ℂ)] := by
  have hspec : spectrum ℝ qubitDiag0 ⊆ ({(3 / 4 : ℝ), (1 / 4 : ℝ)} : Set ℝ) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hne1 : (x : ℂ) - 3 / 4 ≠ 0 := fun h ↦
      hnot.1 (Complex.ofReal_injective (by push_cast; exact sub_eq_zero.mp h))
    have hne2 : (x : ℂ) - 1 / 4 ≠ 0 := fun h ↦
      hnot.2 (Complex.ofReal_injective (by push_cast; exact sub_eq_zero.mp h))
    have hdiag : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) x - qubitDiag0 =
        Matrix.diagonal ![(x : ℂ) - 3 / 4, (x : ℂ) - 1 / 4] := by
      rw [← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, qubitDiag0, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Complex.real_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, sub_zero, and_self]
    have hunit : IsUnit (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) x - qubitDiag0) := by
      rw [hdiag]
      refine ⟨⟨Matrix.diagonal ![(x : ℂ) - 3 / 4, (x : ℂ) - 1 / 4],
        Matrix.diagonal ![((x : ℂ) - 3 / 4)⁻¹, ((x : ℂ) - 1 / 4)⁻¹], ?_, ?_⟩, rfl⟩
      · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; revert i; rw [Fin.forall_fin_two]
        exact ⟨mul_inv_cancel₀ hne1, mul_inv_cancel₀ hne2⟩
      · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext i; revert i; rw [Fin.forall_fin_two]
        exact ⟨inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2⟩
    exact hx hunit
  let a : ℝ := 2 * Real.log 3
  let b : ℝ := Real.log (1 / 4) - (1 / 2 : ℝ) * Real.log 3
  have hlog34 : Real.log (3 / 4) = Real.log 3 + Real.log (1 / 4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hcongr : cfc Real.log qubitDiag0 = cfc (fun x : ℝ ↦ a * x + b) qubitDiag0 := by
    refine cfc_congr fun x hx ↦ ?_
    rcases hspec hx with rfl | rfl
    · dsimp [a, b]; linarith
    · dsimp [a, b]; ring
  have hsa : IsSelfAdjoint qubitDiag0 :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp qubitDiag0_posDef.isHermitian
  rw [hcongr,
    cfc_add (f := fun x : ℝ ↦ a * x) (g := fun _ : ℝ ↦ b) qubitDiag0
      (qubitDiag0.finite_real_spectrum.continuousOn _)
      (qubitDiag0.finite_real_spectrum.continuousOn _),
    cfc_const_mul a (fun x : ℝ ↦ x) qubitDiag0 (qubitDiag0.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ qubitDiag0 hsa, cfc_const b qubitDiag0 (ha := hsa),
    Algebra.algebraMap_eq_smul_one, ← Matrix.ext_iff]
  have hc0 : (a : ℂ) * (3 / 4 : ℂ) + (b : ℂ) = (Real.log (3 / 4) : ℂ) := by
    have hr : a * (3 / 4 : ℝ) + b = Real.log (3 / 4) := by dsimp [a, b]; linarith
    rw [← hr]; push_cast; ring
  have hc1 : (a : ℂ) * (1 / 4 : ℂ) + (b : ℂ) = (Real.log (1 / 4) : ℂ) := by
    have hr : a * (1 / 4 : ℝ) + b = Real.log (1 / 4) := by dsimp [a, b]; ring
    rw [← hr]; push_cast; ring
  simp only [Fin.forall_fin_two, qubitDiag0, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Complex.real_smul, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero,
    hc0, hc1, and_self]

private lemma entropySelfPreservation_qubitRotFamily (θ : EuclideanSpace ℝ (Fin 1)) :
    entropySelfPreservation qubitRotFamily 0 θ =
      (1 / 4 : ℝ) * (1 - Real.cos (2 * θ 0)) * Real.log 3 := by
  rw [entropySelfPreservation_def, qubitRotFamily_zero,
    Matrix.relativeEntropy_of_posDef qubitDiag0_posDef, EReal.toReal_coe,
    Matrix.mul_sub, Matrix.trace_sub, map_sub]
  have h1 : RCLike.re (qubitRotFamily θ * cfc Real.log (qubitRotFamily θ)).trace =
      RCLike.re (qubitDiag0 * cfc Real.log qubitDiag0).trace := by
    have hv1 :=
      (qubitRotFamily_isDensity θ).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
    have hv0 := qubitDiag0_isDensity.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
    have hconj : (qubitRotFamily θ).vonNeumannEntropy = qubitDiag0.vonNeumannEntropy :=
      Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self
        (rotY_conjTranspose_mul_self (θ 0)) qubitDiag0
    linarith
  rw [h1, ← map_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, cfc_log_qubitDiag0,
    qubitRotFamily_eq_trig]
  have hlog34 : Real.log (3 / 4) - Real.log (1 / 4) = Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  simp only [qubitDiag0, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
    add_zero, zero_add, map_add]
  have hre0 :
      RCLike.re (((3 / 4 : ℂ) - ((1 / 2 + 1 / 4 * Real.cos (2 * θ 0) : ℝ) : ℂ)) *
        (Real.log (3 / 4) : ℂ)) =
        (1 / 4 : ℝ) * (1 - Real.cos (2 * θ 0)) * Real.log (3 / 4) := by
    rw [show (3 / 4 : ℂ) - ((1 / 2 + 1 / 4 * Real.cos (2 * θ 0) : ℝ) : ℂ) =
        (((1 / 4 : ℝ) * (1 - Real.cos (2 * θ 0)) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  have hre1 :
      RCLike.re (((1 / 4 : ℂ) - ((1 / 2 - 1 / 4 * Real.cos (2 * θ 0) : ℝ) : ℂ)) *
        (Real.log (1 / 4) : ℂ)) =
        -((1 / 4 : ℝ) * (1 - Real.cos (2 * θ 0)) * Real.log (1 / 4)) := by
    rw [show (1 / 4 : ℂ) - ((1 / 2 - 1 / 4 * Real.cos (2 * θ 0) : ℝ) : ℂ) =
        ((-((1 / 4 : ℝ) * (1 - Real.cos (2 * θ 0))) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  rw [hre0, hre1]
  linear_combination (1 / 4 : ℝ) * (1 - Real.cos (2 * θ 0)) * hlog34

private noncomputable def embedRealMatCLM :
    (Fin 2 → Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Matrix.of fun i j ↦ (M i j : ℂ)
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }

private noncomputable def proj0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap

private lemma qubitRotFamily_fderiv (θ : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ qubitRotFamily θ ∧
    fderiv ℝ qubitRotFamily θ (EuclideanSpace.single 0 1) =
      !![((-(1 / 2) * Real.sin (2 * θ 0) : ℝ) : ℂ),
          ((1 / 2 * Real.cos (2 * θ 0) : ℝ) : ℂ);
         ((1 / 2 * Real.cos (2 * θ 0) : ℝ) : ℂ),
          ((1 / 2 * Real.sin (2 * θ 0) : ℝ) : ℂ)] := by
  let E : ℝ → Fin 2 → Fin 2 → ℝ := fun t ↦
    !![1 / 2 + 1 / 4 * Real.cos (2 * t), 1 / 4 * Real.sin (2 * t);
       1 / 4 * Real.sin (2 * t), 1 / 2 - 1 / 4 * Real.cos (2 * t)]
  let E' : ℝ → Fin 2 → Fin 2 → ℝ := fun t ↦
    !![-(1 / 2) * Real.sin (2 * t), 1 / 2 * Real.cos (2 * t);
       1 / 2 * Real.cos (2 * t), 1 / 2 * Real.sin (2 * t)]
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E' t) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t h2
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t h2
    have hpi : ∀ a b : Fin 2, HasDerivAt (fun s : ℝ ↦ E s a b) (E' t a b) t := by
      simp only [Fin.forall_fin_two, E, E', Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · convert (hasDerivAt_const t (1 / 2 : ℝ)).add (hcos.const_mul (1 / 4 : ℝ)) using 1; ring
      · convert hsin.const_mul (1 / 4 : ℝ) using 1; ring
      · convert hsin.const_mul (1 / 4 : ℝ) using 1; ring
      · convert (hasDerivAt_const t (1 / 2 : ℝ)).sub (hcos.const_mul (1 / 4 : ℝ)) using 1; ring
    have hfd : HasFDerivAt E
        (ContinuousLinearMap.pi fun a : Fin 2 ↦
          ContinuousLinearMap.pi fun b : Fin 2 ↦
            ContinuousLinearMap.toSpanSingleton ℝ (E' t a b)) t :=
      (hasFDerivAt_pi (φ := fun a : Fin 2 ↦ fun s : ℝ ↦ E s a)).mpr fun a ↦
        (hasFDerivAt_pi (φ := fun b : Fin 2 ↦ fun s : ℝ ↦ E s a b)).mpr fun b ↦
          (hpi a b).hasFDerivAt
    rw [hasDerivAt_iff_hasFDerivAt]
    suffices heq :
        ContinuousLinearMap.toSpanSingleton ℝ (E' t) =
          ContinuousLinearMap.pi fun a : Fin 2 ↦
            ContinuousLinearMap.pi fun b : Fin 2 ↦
              ContinuousLinearMap.toSpanSingleton ℝ (E' t a b) by
      rwa [heq]
    ext c a; simp
  have hfun : qubitRotFamily = embedRealMatCLM ∘ (E ∘ proj0CLM) := by
    ext η i j
    rw [Function.comp_apply, Function.comp_apply, qubitRotFamily_eq_trig η]
    fin_cases i <;> fin_cases j <;> simp [embedRealMatCLM, proj0CLM, E]
  have h1 : HasFDerivAt (E ∘ proj0CLM)
      ((ContinuousLinearMap.toSpanSingleton ℝ (E' (proj0CLM θ))).comp proj0CLM) θ :=
    (hE_deriv (proj0CLM θ)).hasFDerivAt.comp θ proj0CLM.hasFDerivAt
  have hcomp : HasFDerivAt qubitRotFamily
      (embedRealMatCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (E' (proj0CLM θ))).comp proj0CLM)) θ := by
    rw [hfun]; exact embedRealMatCLM.hasFDerivAt.comp θ h1
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  have hp0 : proj0CLM (EuclideanSpace.single 0 1) = 1 := rfl
  simp only [ContinuousLinearMap.comp_apply, hp0, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [embedRealMatCLM, proj0CLM, E']

/-- **Counterexample to Proposition 4.6 (Section 4.3, lines 452–468) claiming SLD equality for
general non-commuting families**:
for the smooth faithful non-commuting qubit family
`ρ(θ) = rotY(θ₀) · diag(3/4, 1/4) · rotY(θ₀)ᴴ` around `θ⋆ = 0`, the relative-entropy Hessian
`intrinsicMetric (entropySelfPreservation ρ θ⋆) θ⋆ 0 0` equals the KMB Fisher information
`log 3 ≈ 1.0986`, whereas every (unique) SLD operator `L` gives SLD Fisher information
`Re Tr(ρ(θ⋆) L²) = 1 ≠ log 3`. -/
theorem erratum_prop4_6_kmb_ne_sld_counterexample :
    ∃ (ρ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ)
      (θStar : EuclideanSpace ℝ (Fin 1)),
      (∀ θ, (ρ θ).IsDensityMatrix ∧ (ρ θ).PosDef) ∧
      (∀ θ, entropySelfPreservation ρ θStar θStar ≤ entropySelfPreservation ρ θStar θ) ∧
      (Differentiable ℝ ρ ∧
        DifferentiableAt ℝ (fun θ ↦ fderiv ℝ ρ θ (EuclideanSpace.single 0 1)) θStar) ∧
      intrinsicMetric (entropySelfPreservation ρ θStar) θStar 0 0 = Real.log 3 ∧
      (∀ L : Matrix (Fin 2) (Fin 2) ℂ,
        IsSymmetricLogarithmicDerivative (ρ θStar)
          (fderiv ℝ ρ θStar (EuclideanSpace.single 0 1)) L →
        RCLike.re (ρ θStar * L * L).trace = 1) ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℂ,
        IsSymmetricLogarithmicDerivative (ρ θStar)
          (fderiv ℝ ρ θStar (EuclideanSpace.single 0 1)) L ∧
        intrinsicMetric (entropySelfPreservation ρ θStar) θStar 0 0 =
          RCLike.re (ρ θStar * L * L).trace := by
  have hp0 : proj0CLM (EuclideanSpace.single 0 1) = 1 := rfl
  have hmetric : intrinsicMetric (entropySelfPreservation qubitRotFamily 0) 0 0 0 = Real.log 3 := by
    have hF : entropySelfPreservation qubitRotFamily 0 =
        fun θ ↦ (1 / 4 : ℝ) * (1 - Real.cos (2 * proj0CLM θ)) * Real.log 3 := by
      ext θ; exact entropySelfPreservation_qubitRotFamily θ
    have hF_deriv : ∀ θ : EuclideanSpace ℝ (Fin 1),
        fderiv ℝ (entropySelfPreservation qubitRotFamily 0) θ (EuclideanSpace.single 0 1) =
          (1 / 2 : ℝ) * Real.sin (2 * proj0CLM θ) * Real.log 3 := by
      intro θ
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (proj0CLM θ) := by
        simpa using (hasDerivAt_id (proj0CLM θ)).const_mul (2 : ℝ)
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * proj0CLM θ) * 2)
          (proj0CLM θ) := (Real.hasDerivAt_cos (2 * proj0CLM θ)).comp (proj0CLM θ) h2
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * (1 - Real.cos (2 * s)) * Real.log 3)
          ((1 / 2 : ℝ) * Real.sin (2 * proj0CLM θ) * Real.log 3) (proj0CLM θ) := by
        convert (((hasDerivAt_const (proj0CLM θ) (1 : ℝ)).sub hcos).const_mul (1 / 4 : ℝ)).mul_const
          (Real.log 3) using 1
        ring
      have hcomp : HasFDerivAt (entropySelfPreservation qubitRotFamily 0)
          (((1 / 2 : ℝ) * Real.sin (2 * proj0CLM θ) * Real.log 3) • proj0CLM) θ := by
        rw [hF]; exact h1.comp_hasFDerivAt θ proj0CLM.hasFDerivAt
      rw [hcomp.fderiv]; simp [hp0]
    rw [intrinsicMetric_apply]
    change fderiv ℝ
      (fun θ ↦ fderiv ℝ (entropySelfPreservation qubitRotFamily 0) θ
        (EuclideanSpace.single 0 1)) 0 (EuclideanSpace.single 0 1) = Real.log 3
    rw [show (fun θ ↦ fderiv ℝ (entropySelfPreservation qubitRotFamily 0) θ
        (EuclideanSpace.single 0 1)) =
        (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * s) * Real.log 3) ∘ proj0CLM from funext hF_deriv]
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (proj0CLM 0) := by
      simpa using (hasDerivAt_id (proj0CLM 0)).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * proj0CLM 0) * 2)
        (proj0CLM 0) := (Real.hasDerivAt_sin (2 * proj0CLM 0)).comp (proj0CLM 0) h2
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * s) * Real.log 3)
        (Real.cos (2 * proj0CLM 0) * Real.log 3) (proj0CLM 0) := by
      convert (hsin.const_mul (1 / 2 : ℝ)).mul_const (Real.log 3) using 1; ring
    rw [(hd2.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) proj0CLM.hasFDerivAt).fderiv]
    simp [proj0CLM]
  have hsld : ∀ L : Matrix (Fin 2) (Fin 2) ℂ,
      IsSymmetricLogarithmicDerivative (qubitRotFamily 0)
        (fderiv ℝ qubitRotFamily 0 (EuclideanSpace.single 0 1)) L →
      RCLike.re (qubitRotFamily 0 * L * L).trace = 1 := by
    intro L hL
    let L₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    have hdρ0 : fderiv ℝ qubitRotFamily 0 (EuclideanSpace.single 0 1) =
        !![0, (1 / 2 : ℂ); (1 / 2 : ℂ), 0] := by
      rw [(qubitRotFamily_fderiv 0).2]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hL₀ : IsSymmetricLogarithmicDerivative (qubitRotFamily 0)
        (fderiv ℝ qubitRotFamily 0 (EuclideanSpace.single 0 1)) L₀ := by
      rw [isSymmetricLogarithmicDerivative_iff, qubitRotFamily_zero, hdρ0]
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [L₀]
      · rw [← Matrix.ext_iff]
        simp only [Fin.forall_fin_two, L₀, qubitDiag0, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, ↓reduceIte, zero_ne_one,
          one_ne_zero]
        norm_num
    have hEq : L = L₀ :=
      isSymmetricLogarithmicDerivative_unique (qubitRotFamily_posDef 0) hL hL₀
    rw [hEq, qubitRotFamily_zero]
    have hL₀_sq : L₀ * L₀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L₀, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mul_assoc, hL₀_sq, Matrix.mul_one, qubitDiag0_isDensity.trace]
    simp
  refine ⟨qubitRotFamily, 0,
    fun θ ↦ ⟨qubitRotFamily_isDensity θ, qubitRotFamily_posDef θ⟩,
    fun θ ↦ by
      rw [entropySelfPreservation_self]
      exact entropySelfPreservation_nonneg (qubitRotFamily_isDensity θ)
        (qubitRotFamily_isDensity 0),
    ⟨fun θ ↦ (qubitRotFamily_fderiv θ).1, ?_⟩, hmetric, hsld, ?_⟩
  · let G : ℝ → Fin 2 → Fin 2 → ℝ := fun t ↦
      !![-(1 / 2) * Real.sin (2 * t), 1 / 2 * Real.cos (2 * t);
         1 / 2 * Real.cos (2 * t), 1 / 2 * Real.sin (2 * t)]
    have hfn : (fun θ ↦ fderiv ℝ qubitRotFamily θ (EuclideanSpace.single 0 1)) =
        embedRealMatCLM ∘ (G ∘ proj0CLM) := by
      ext θ i j
      rw [Function.comp_apply, Function.comp_apply,
        congr_fun (congr_fun (qubitRotFamily_fderiv θ).2 i) j]
      fin_cases i <;> fin_cases j <;> simp [embedRealMatCLM, proj0CLM, G]
    rw [hfn]
    have hG_diff : DifferentiableAt ℝ G (proj0CLM 0) := by
      refine differentiableAt_pi.mpr fun a ↦ differentiableAt_pi.mpr fun b ↦ ?_
      fin_cases a <;> fin_cases b <;> dsimp [G] <;> fun_prop
    exact embedRealMatCLM.differentiableAt.comp (0 : EuclideanSpace ℝ (Fin 1))
      (hG_diff.comp (0 : EuclideanSpace ℝ (Fin 1)) proj0CLM.differentiableAt)
  · rintro ⟨L, hL, hEq⟩
    have h1_lt : (1 : ℝ) < Real.log 3 := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hlt := Real.log_lt_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at hlt
    linarith [hsld L hL]

end Prop46Counterexample

section Sec82Counterexample

/-- **Counterexample to the unscaled covariance display in Section 8.2 (lines 1049–1068)**:
at inverse temperature `β = 2` and zero field `h⋆ = (0, 0)`, the `(0, 0)` Hessian component of the
qutrit Gibbs relative-entropy self-preservation functional with Gell-Mann Cartan generators
`H₃ = λ₃, H₈ = λ₈` equals `8 / 3 = 2² · (2 / 3)`, whereas the unscaled covariance
`Cov_{ρ(2, 0)}(H₃, H₃)` equals `2 / 3`. -/
theorem erratum_sec8_2_qutrit_gibbs_counterexample :
    let H_diag : Fin 2 → Fin 3 → ℝ := fun a x ↦ RCLike.re (qutritCartanFamily a x x)
    let pStar : Fin 3 → ℝ := qutritGibbsProb 2 (0 : EuclideanSpace ℝ (Fin 2))
    let cov00 : ℝ :=
      (∑ x : Fin 3, pStar x * (H_diag 0 x * H_diag 0 x)) -
        (∑ x : Fin 3, pStar x * H_diag 0 x) * (∑ x : Fin 3, pStar x * H_diag 0 x)
    intrinsicMetric
      (entropySelfPreservation
        (fun h ↦ qutritGibbsState 2 (h 0) (h 1)) (0 : EuclideanSpace ℝ (Fin 2)))
      0 0 0 = 8 / 3 ∧
    cov00 = 2 / 3 ∧
    intrinsicMetric
      (entropySelfPreservation
        (fun h ↦ qutritGibbsState 2 (h 0) (h 1)) (0 : EuclideanSpace ℝ (Fin 2)))
      0 0 0 ≠ cov00 := by
  intro H_diag pStar cov00
  have hpStar : ∀ x : Fin 3, pStar x = 1 / 3 := by
    intro x
    fin_cases x <;> simp [pStar, qutritGibbsProb_def, qutritCartanDiag_def] <;> norm_num
  have hcov : cov00 = 2 / 3 := by
    dsimp [cov00, H_diag]
    rw [qutritCartanFamily_def, qutritGellMann3_def]
    simp [Fin.sum_univ_three, hpStar]
    norm_num
  have hhess := qutritGibbs_hessian_eq_beta_sq_cov 2 0 0 0
  dsimp only at hhess
  have hval : intrinsicMetric
      (entropySelfPreservation
        (fun h ↦ qutritGibbsState 2 (h 0) (h 1)) (0 : EuclideanSpace ℝ (Fin 2)))
      0 0 0 = 8 / 3 := by
    rw [hhess]
    change (2 : ℝ) ^ 2 * cov00 = 8 / 3
    rw [hcov]
    norm_num
  exact ⟨hval, hcov, by rw [hval, hcov]; norm_num⟩

end Sec82Counterexample

end Papers.arxiv_2512_12944
