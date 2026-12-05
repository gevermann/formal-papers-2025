module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09990.ThermalPartialTrace
public import Papers.arxiv_2511_09990.ContinuumDecoherence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 4–5 Thermal Dephasing Channel, Source Notes, and Continuum Ohmic Limit

Completes the formalization of Section 4 (`NH_open.tex`, lines 181–198) and the
discrete-to-continuum bridge of Section 5 (`NH_open.tex`, lines 217–230) of Duttatreya, Mohanty,
and Dey (`arXiv:2511.09990v1`), building on `ThermalPartialTrace` under standard Lean axioms:

* **Reduced Qubit Density Matrix & Dephasing Channel (Eqs. (16)–(18))**: From the genuine thermal
  partial trace `reducedQubitState` (`reducedQubitState_eq_sigmaX_decomp`), proves preservation of
  `IsDensityMatrix` (`isDensityMatrix_reducedQubitState`), exact $\sigma_x$-eigenbasis population
  conservation ($\langle \pm | \rho_S(t) | \pm \rangle = \langle \pm | \rho_S(0) | \pm \rangle$),
  and off-diagonal pure dephasing
  $\langle + | \rho_S(t) | - \rangle = e^{-\Lambda_{\mathrm{disc}}(t)}
  \langle + | \rho_S(0) | - \rangle$.
* **Eqs. (17)–(19) Source Notes (`NH_open.tex:185, 192, 193–198`)**: Refutes computational-basis
  population invariance (`exists_reducedQubitState_zero_zero_ne`), literal Eq. (17) off-diagonal
  decay (`exists_reducedQubitState_zero_one_ne_literalEq17`), and the printed prefactor in Eq. (19)
  (`discreteDecoherenceFactorLiteralEq19_ne_actual`), proving the repaired
  `discreteDecoherenceFactor` (`discreteDecoherenceFactor_eq_sum_norm_sq`).
* **Discrete-to-Continuum Ohmic Bridge (Eq. (20) $\to$ Eq. (21), and Eq. (22))**: Exact
  Riemann-sum equality on uniform Ohmic frequency meshes (`NH_open.tex:217–219`,
  `discreteDecoherenceFactor_ohmic_eq_riemannSum`, `discreteDecoherenceFactor_uniformOhmic_eq`),
  mesh-refinement and cutoff-extension convergence to the continuum factor $\Lambda(t)$ of Eq. (21)
  (`NH_open.tex:221–226`, `tendsto_discreteDecoherenceFactor_uniformOhmic_atTop`,
  `tendsto_truncated_decoherenceFactor_atTop`), and joint convergence for $\Lambda(t)$ and
  `coherenceDecay` (`exists_discreteDecoherenceFactor_close_to_continuum`, complementing the
  Hermitian limit $\lambda(t)$ of Eq. (22) at `NH_open.tex:228–230`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open Complex Filter InnerProductSpace Matrix MeasureTheory Set SymmetricFock
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Reduced Qubit Density Matrix Properties & Pure Dephasing (Eqs. (16)–(18)) -/

/-- Discrete decoherence factor $\Lambda_{\mathrm{disc}}(t)$ from the thermal partial trace
(repaired Eq. (19) of `NH_open.tex:193–198`, matching Eq. (18)'s $\mathfrak{D}(2\mu_i(t))$):
$$\Lambda_{\mathrm{disc}}(t) = \sum_{i=0}^{M-1} 2 |\mu_i(t)|^2
  \coth\left(\frac{\beta \omega_i}{2}\right).$$ -/
def discreteDecoherenceFactor {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) : ℝ :=
  ∑ i : Fin M, (2 * E1 ^ 2 / modeFreq ζ δ (ω i) ^ 4) *
    ((ζ ^ 2 * (c i).re ^ 2 + δ ^ 2 * (c i).im ^ 2) *
      (4 * ω i ^ 2 * Real.sin (modeFreq ζ δ (ω i) * t / 2) ^ 4) +
      modeFreq ζ δ (ω i) ^ 2 * Complex.normSq (c i) *
        Real.sin (modeFreq ζ δ (ω i) * t) ^ 2 +
      4 * modeFreq ζ δ (ω i) * ω i * (δ - ζ) * (c i).re * (c i).im *
        Real.sin (modeFreq ζ δ (ω i) * t / 2) ^ 2 * Real.sin (modeFreq ζ δ (ω i) * t)) *
    Real.coth (β * ω i / 2)

/-- Definitional unfolding of `discreteDecoherenceFactor`. -/
theorem discreteDecoherenceFactor_def {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) :
    discreteDecoherenceFactor E1 ζ δ β ω c t =
      ∑ i : Fin M, (2 * E1 ^ 2 / modeFreq ζ δ (ω i) ^ 4) *
        ((ζ ^ 2 * (c i).re ^ 2 + δ ^ 2 * (c i).im ^ 2) *
          (4 * ω i ^ 2 * Real.sin (modeFreq ζ δ (ω i) * t / 2) ^ 4) +
          modeFreq ζ δ (ω i) ^ 2 * Complex.normSq (c i) *
            Real.sin (modeFreq ζ δ (ω i) * t) ^ 2 +
          4 * modeFreq ζ δ (ω i) * ω i * (δ - ζ) * (c i).re * (c i).im *
            Real.sin (modeFreq ζ δ (ω i) * t / 2) ^ 2 * Real.sin (modeFreq ζ δ (ω i) * t)) *
        Real.coth (β * ω i / 2) := by rfl

/-- Exact equality $\Lambda_{\mathrm{disc}}(t) = \sum_{i=0}^{M-1} 2 |\mu_i(t)|^2
\coth(\beta\omega_i / 2)$. -/
theorem discreteDecoherenceFactor_eq_sum_norm_sq {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ)
    (c : Fin M → ℂ) (t : ℝ) :
    discreteDecoherenceFactor E1 ζ δ β ω c t =
      ∑ i : Fin M, 2 * ‖displacementCoeff E1 ζ δ (ω i) (c i) t‖ ^ 2 *
        Real.coth (β * ω i / 2) := by
  rw [discreteDecoherenceFactor_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sq_displacementCoeff]
  ring

/-- Nonnegativity of `discreteDecoherenceFactor` for `0 < β` and `∀ i, 0 < ω i`. -/
theorem discreteDecoherenceFactor_nonneg {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ) :
    0 ≤ discreteDecoherenceFactor E1 ζ δ β ω c t := by
  rw [discreteDecoherenceFactor_eq_sum_norm_sq]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hcoth : 0 ≤ Real.coth (β * ω i / 2) :=
    (Real.coth_pos_of_pos (div_pos (mul_pos hβ (hω i)) two_pos)).le
  positivity

/-- Exact identity between the multi-mode thermal Wigner factor at $2 \mu(t)$ and
$\exp(-\Lambda_{\mathrm{disc}}(t))$. -/
theorem multiModeThermalWigner_two_displacementCoeff {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ) :
    multiModeThermalWigner β ω (fun i ↦ (2 : ℂ) * displacementCoeff E1 ζ δ (ω i) (c i) t) =
      Complex.exp (-((discreteDecoherenceFactor E1 ζ δ β ω c t : ℝ) : ℂ)) := by
  rw [multiModeThermalWigner_eq_exp hβ hω, discreteDecoherenceFactor_eq_sum_norm_sq]
  have hsum : (∑ i : Fin M, ‖(2 : ℂ) * displacementCoeff E1 ζ δ (ω i) (c i) t‖ ^ 2 / 2 *
        Real.coth (β * ω i / 2)) =
      ∑ i : Fin M, 2 * ‖displacementCoeff E1 ζ δ (ω i) (c i) t‖ ^ 2 *
        Real.coth (β * ω i / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_ofNat]
    ring
  rw [hsum]

/-- At $t = 0$, `reducedQubitState` equals the initial state `ρS`. -/
@[simp] theorem reducedQubitState_zero {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ)
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    reducedQubitState E1 ζ δ β ω c 0 ρS = ρS := by
  rw [reducedQubitState_eq_sigmaX_decomp E1 ζ δ β hβ hω]
  have hzero : (fun i : Fin M ↦ (2 : ℂ) * displacementCoeff E1 ζ δ (ω i) (c i) 0) = 0 := by
    ext i; simp
  have hγ : multiModeThermalWigner β ω
      (fun i ↦ (2 : ℂ) * displacementCoeff E1 ζ δ (ω i) (c i) 0) = 1 := by
    rw [hzero, multiModeThermalWigner_zero hβ hω]
  dsimp only
  rw [hγ, star_one, one_smul, one_smul]
  have hid : sigmaXProjPlus + sigmaXProjMinus = 1 := sigmaXProjPlus_add_minus
  have hmat : sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus +
      sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus +
      sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus +
      sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus =
      CStarMatrix.ofMatrix.symm ρS := by
    calc sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus +
          sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus +
          sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus +
          sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus
        = (sigmaXProjPlus + sigmaXProjMinus) * CStarMatrix.ofMatrix.symm ρS *
            (sigmaXProjPlus + sigmaXProjMinus) := by noncomm_ring
      _ = 1 * CStarMatrix.ofMatrix.symm ρS * 1 := by rw [hid]
      _ = CStarMatrix.ofMatrix.symm ρS := by rw [one_mul, mul_one]
  rw [hmat, CStarMatrix.ofMatrix.apply_symm_apply]

/-- Helper: `reducedQubitState` equals the pure-dephasing Kraus map in the $\sigma_x$ eigenbasis
with off-diagonal damping factor `γ`. -/
private lemma reducedQubitState_eq_kraus {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ∃ p0 p1 : ℝ, 0 ≤ p0 ∧ 0 ≤ p1 ∧ p0 + p1 = 1 ∧
      reducedQubitState E1 ζ δ β ω c t ρS =
        CStarMatrix.schrodingerKrausMap
          ![CStarMatrix.ofMatrix ((Real.sqrt p0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)),
            CStarMatrix.ofMatrix ((Real.sqrt p1 : ℂ) • sigmaX)] ρS := by
  set Λ := discreteDecoherenceFactor E1 ζ δ β ω c t
  have hΛ : 0 ≤ Λ := discreteDecoherenceFactor_nonneg E1 ζ δ β hβ hω c t
  set γ : ℝ := Real.exp (-Λ)
  have hγ_pos : 0 < γ := Real.exp_pos _
  have hγ_le : γ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hΛ)
  refine ⟨(1 + γ) / 2, (1 - γ) / 2, by linarith, by linarith, by ring, ?_⟩
  have hγ_c : multiModeThermalWigner β ω
      (fun i ↦ (2 : ℂ) * displacementCoeff E1 ζ δ (ω i) (c i) t) = (γ : ℂ) := by
    rw [multiModeThermalWigner_two_displacementCoeff E1 ζ δ β hβ hω,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [reducedQubitState_eq_sigmaX_decomp E1 ζ δ β hβ hω]
  dsimp only
  rw [hγ_c, Complex.star_def, Complex.conj_ofReal,
    CStarMatrix.schrodingerKrausMap_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ext i j
  simp only [CStarMatrix.add_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
    CStarMatrix.ofMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.one_apply, Complex.star_def,
    sigmaXProjPlus_apply, sigmaXProjMinus_apply, sigmaX_apply, Fin.sum_univ_two]
  have hs1 : (Real.sqrt ((1 + γ) / 2) : ℂ) * (Real.sqrt ((1 + γ) / 2) : ℂ) =
      (1 / 2 : ℂ) + (γ : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  have hs2 : (Real.sqrt ((1 - γ) / 2) : ℂ) * (Real.sqrt ((1 - γ) / 2) : ℂ) =
      (1 / 2 : ℂ) - (γ : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  have hc1 : starRingEnd ℂ (Real.sqrt ((1 + γ) / 2) : ℂ) =
      (Real.sqrt ((1 + γ) / 2) : ℂ) := Complex.conj_ofReal _
  have hc2 : starRingEnd ℂ (Real.sqrt ((1 - γ) / 2) : ℂ) =
      (Real.sqrt ((1 - γ) / 2) : ℂ) := Complex.conj_ofReal _
  have hρ : ∀ a b : Fin 2, CStarMatrix.ofMatrix.symm ρS a b = ρS a b := fun _ _ ↦ rfl
  simp only [hρ, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
      mul_one, mul_zero, zero_mul, map_zero, zero_add, add_zero] <;>
    (rw [hc1, hc2, mul_right_comm _ (ρS _ _) _, mul_right_comm _ (ρS _ _) _, hs1, hs2]; ring)

/-- `reducedQubitState` preserves `IsDensityMatrix` for every initial qubit density matrix
`ρS`. -/
theorem isDensityMatrix_reducedQubitState {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ)
    {ρS : CStarMatrix (Fin 2) (Fin 2) ℂ} (hρS : CStarMatrix.IsDensityMatrix ρS) :
    CStarMatrix.IsDensityMatrix (reducedQubitState E1 ζ δ β ω c t ρS) := by
  obtain ⟨p0, p1, hp0, hp1, hp01, hEq⟩ := reducedQubitState_eq_kraus E1 ζ δ β hβ hω c t ρS
  rw [hEq]
  let K : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ :=
    ![CStarMatrix.ofMatrix ((Real.sqrt p0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)),
      CStarMatrix.ofMatrix ((Real.sqrt p1 : ℂ) • sigmaX)]
  have hK : ∑ s : Fin 2, (K s).conjTranspose * K s = 1 := by
    ext i j
    rw [CStarMatrix.sum_apply, Fin.sum_univ_two]
    simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.ofMatrix_apply,
      CStarMatrix.one_apply, Matrix.smul_apply, Matrix.one_apply, sigmaX_apply,
      Complex.star_def, Fin.sum_univ_two]
    have hs0 : (Real.sqrt p0 : ℂ) * (Real.sqrt p0 : ℂ) = (p0 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    have hs1 : (Real.sqrt p1 : ℂ) * (Real.sqrt p1 : ℂ) = (p1 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp1]
    have hp01c : (p0 : ℂ) + (p1 : ℂ) = 1 := by exact_mod_cast hp01
    fin_cases i <;> fin_cases j <;> simp <;> linear_combination hs0 + hs1 + hp01c
  have htp := (QuantumInformation.isTracePreserving_schrodingerKrausMap_iff K).mpr hK
  exact (QuantumInformation.QuantumChannel.mk (CStarMatrix.schrodingerKrausMap K)
    htp).map_isDensityMatrix hρS

private lemma star_vecMul_eq (x : Fin 2 → ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    star x ᵥ* A = star (Aᴴ *ᵥ x) := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

/-- Exact $\sigma_x$-eigenbasis population invariance for `plusKet`:
$\langle + | \rho_S(t) | + \rangle = \langle + | \rho_S(0) | + \rangle$. -/
theorem plusKet_reducedQubitState_plusKet {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    star plusKet ⬝ᵥ CStarMatrix.ofMatrix.symm (reducedQubitState E1 ζ δ β ω c t ρS) *ᵥ plusKet =
      star plusKet ⬝ᵥ CStarMatrix.ofMatrix.symm ρS *ᵥ plusKet := by
  rw [reducedQubitState_eq_sigmaX_decomp E1 ζ δ β hβ hω, Equiv.symm_apply_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    ← Matrix.mulVec_mulVec]
  have hpp : star plusKet ⬝ᵥ
      (sigmaXProjPlus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjPlus *ᵥ plusKet))) =
      star plusKet ⬝ᵥ CStarMatrix.ofMatrix.symm ρS *ᵥ plusKet := by
    rw [sigmaXProjPlus_mulVec_plusKet, dotProduct_mulVec, star_vecMul_eq,
      sigmaXProjPlus_conjTranspose, sigmaXProjPlus_mulVec_plusKet]
  have hmm : star plusKet ⬝ᵥ
      (sigmaXProjMinus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjMinus *ᵥ plusKet))) =
      0 := by
    rw [sigmaXProjMinus_mulVec_plusKet, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hpm : star plusKet ⬝ᵥ
      (sigmaXProjPlus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjMinus *ᵥ plusKet))) =
      0 := by
    rw [sigmaXProjMinus_mulVec_plusKet, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hmp : star plusKet ⬝ᵥ
      (sigmaXProjMinus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjPlus *ᵥ plusKet))) =
      0 := by
    rw [sigmaXProjPlus_mulVec_plusKet, dotProduct_mulVec, star_vecMul_eq,
      sigmaXProjMinus_conjTranspose, sigmaXProjMinus_mulVec_plusKet, star_zero, zero_dotProduct]
  rw [hpp, hmm, hpm, hmp, smul_zero, smul_zero, add_zero, add_zero, add_zero]

/-- Exact $\sigma_x$-eigenbasis population invariance for `minusKet`:
$\langle - | \rho_S(t) | - \rangle = \langle - | \rho_S(0) | - \rangle$. -/
theorem minusKet_reducedQubitState_minusKet {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    star minusKet ⬝ᵥ CStarMatrix.ofMatrix.symm (reducedQubitState E1 ζ δ β ω c t ρS) *ᵥ minusKet =
      star minusKet ⬝ᵥ CStarMatrix.ofMatrix.symm ρS *ᵥ minusKet := by
  rw [reducedQubitState_eq_sigmaX_decomp E1 ζ δ β hβ hω, Equiv.symm_apply_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    ← Matrix.mulVec_mulVec]
  have hmm : star minusKet ⬝ᵥ
      (sigmaXProjMinus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjMinus *ᵥ minusKet))) =
      star minusKet ⬝ᵥ CStarMatrix.ofMatrix.symm ρS *ᵥ minusKet := by
    rw [sigmaXProjMinus_mulVec_minusKet, dotProduct_mulVec, star_vecMul_eq,
      sigmaXProjMinus_conjTranspose, sigmaXProjMinus_mulVec_minusKet]
  have hpp : star minusKet ⬝ᵥ
      (sigmaXProjPlus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjPlus *ᵥ minusKet))) = 0 := by
    rw [sigmaXProjPlus_mulVec_minusKet, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hpm : star minusKet ⬝ᵥ
      (sigmaXProjPlus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjMinus *ᵥ minusKet))) = 0 := by
    rw [sigmaXProjMinus_mulVec_minusKet, dotProduct_mulVec, star_vecMul_eq,
      sigmaXProjPlus_conjTranspose, sigmaXProjPlus_mulVec_minusKet, star_zero, zero_dotProduct]
  have hmp : star minusKet ⬝ᵥ
      (sigmaXProjMinus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjPlus *ᵥ minusKet))) = 0 := by
    rw [sigmaXProjPlus_mulVec_minusKet, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  rw [hpp, hmm, hpm, hmp, smul_zero, smul_zero, zero_add, add_zero, add_zero]

/-- Exact $\sigma_x$-eigenbasis off-diagonal pure dephasing decay:
$\langle + | \rho_S(t) | - \rangle = e^{-\Lambda_{\mathrm{disc}}(t)} \langle + | \rho_S(0) | -
\rangle$.
-/
theorem plusKet_reducedQubitState_minusKet {M : ℕ} (E1 ζ δ β : ℝ) {ω : Fin M → ℝ}
    (hβ : 0 < β) (hω : ∀ i, 0 < ω i) (c : Fin M → ℂ) (t : ℝ)
    (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    star plusKet ⬝ᵥ CStarMatrix.ofMatrix.symm (reducedQubitState E1 ζ δ β ω c t ρS) *ᵥ minusKet =
      Complex.exp (-((discreteDecoherenceFactor E1 ζ δ β ω c t : ℝ) : ℂ)) *
        (star plusKet ⬝ᵥ CStarMatrix.ofMatrix.symm ρS *ᵥ minusKet) := by
  rw [reducedQubitState_eq_sigmaX_decomp E1 ζ δ β hβ hω, Equiv.symm_apply_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    ← Matrix.mulVec_mulVec]
  have hpp : star plusKet ⬝ᵥ
      (sigmaXProjPlus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjPlus *ᵥ minusKet))) =
      0 := by
    rw [sigmaXProjPlus_mulVec_minusKet, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  have hmm : star plusKet ⬝ᵥ
      (sigmaXProjMinus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjMinus *ᵥ minusKet))) =
      0 := by
    rw [sigmaXProjMinus_mulVec_minusKet, dotProduct_mulVec, star_vecMul_eq,
      sigmaXProjMinus_conjTranspose, sigmaXProjMinus_mulVec_plusKet, star_zero, zero_dotProduct]
  have hpm : star plusKet ⬝ᵥ
      (sigmaXProjPlus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjMinus *ᵥ minusKet))) =
      star plusKet ⬝ᵥ CStarMatrix.ofMatrix.symm ρS *ᵥ minusKet := by
    rw [sigmaXProjMinus_mulVec_minusKet, dotProduct_mulVec, star_vecMul_eq,
      sigmaXProjPlus_conjTranspose, sigmaXProjPlus_mulVec_plusKet]
  have hmp : star plusKet ⬝ᵥ
      (sigmaXProjMinus *ᵥ (CStarMatrix.ofMatrix.symm ρS *ᵥ (sigmaXProjPlus *ᵥ minusKet))) =
      0 := by
    rw [sigmaXProjPlus_mulVec_minusKet, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
  rw [hpp, hmm, hpm, hmp, smul_zero, zero_add, zero_add, add_zero, smul_eq_mul,
    multiModeThermalWigner_two_displacementCoeff E1 ζ δ β hβ hω]

/-! ### 2. Eqs. (17)–(19) (`NH_open.tex:185, 192, 193–198`): Basis and Prefactor Notes -/

/-- **Source Note 5a (`NH_open.tex:185, 192`)**: Contrary to the computational-basis statement in
Eq. (17) (`\rho_S^{ii}(t) = \rho_S^{ii}(0)`), since $\mathcal{H}_S = E_1 \sigma_x$ and
$\mathcal{H}_{\mathrm{int}} \propto \sigma_x$ commute with $\sigma_x$ rather than $\sigma_z$, the
computational-basis population $\rho_S^{00}(t)$ is not time-independent on initial state
$|0\rangle\langle 0|$ when $\gamma(t) \ne 1$. -/
theorem exists_reducedQubitState_zero_zero_ne :
    ∃ (E1 ζ δ β : ℝ) (ω : Fin 1 → ℝ) (c : Fin 1 → ℂ) (t : ℝ)
      (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ),
      0 < E1 ∧ E1 ≤ 1 ∧ 0 < ζ ∧ 0 < δ ∧ 0 < β ∧
        (∀ i, 0 < ω i) ∧ (∀ i, c i ≠ 0) ∧ 0 < t ∧
        CStarMatrix.IsDensityMatrix ρS ∧
        reducedQubitState E1 ζ δ β ω c t ρS 0 0 ≠ ρS 0 0 := by
  let ρS : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
  have hρS : CStarMatrix.IsDensityMatrix ρS := CStarMatrix.isDensityMatrix_pure_stdBasis 0
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, Real.pi / 2, ρS,
    one_pos, le_rfl, one_pos, one_pos, one_pos, fun _ ↦ one_pos, fun _ ↦ one_ne_zero,
    Real.pi_div_two_pos, hρS, ?_⟩
  rw [reducedQubitState_eq_sigmaX_decomp 1 1 1 1 one_pos (fun _ ↦ one_pos)]
  dsimp only
  have hγ : multiModeThermalWigner 1 (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun i ↦ (2 : ℂ) * displacementCoeff 1 1 1 1 1 (Real.pi / 2)) =
      Complex.exp (-((discreteDecoherenceFactor 1 1 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
        (Real.pi / 2) : ℝ) : ℂ)) :=
    multiModeThermalWigner_two_displacementCoeff 1 1 1 1 one_pos (fun _ ↦ one_pos) _ _
  set Λ := discreteDecoherenceFactor 1 1 1 1 (fun _ : Fin 1 ↦ (1 : ℝ))
    (fun _ : Fin 1 ↦ (1 : ℂ)) (Real.pi / 2)
  have hΛ_pos : 0 < Λ := by
    dsimp only [Λ]
    rw [discreteDecoherenceFactor_def, Fin.sum_univ_one]
    have hΓ : modeFreq 1 1 1 = 1 := by simp [modeFreq_def]
    have hcoth : 0 < Real.coth (1 * 1 / 2) := Real.coth_pos_of_pos (by norm_num)
    simp only [hΓ, one_pow, div_one, Complex.one_re, Complex.one_im, Complex.normSq_one,
      mul_zero, add_zero, mul_one, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have hs4 : 0 ≤ Real.sin (1 * (Real.pi / 2) / 2) ^ 4 := by positivity
    have hs2 : Real.sin (1 * (Real.pi / 2)) ^ 2 = 1 := by simp [Real.sin_pi_div_two]
    rw [hs2]
    nlinarith
  have hγ_real : multiModeThermalWigner 1 (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun i ↦ (2 : ℂ) * displacementCoeff 1 1 1 1 1 (Real.pi / 2)) =
      ((Real.exp (-Λ) : ℝ) : ℂ) := by
    rw [hγ, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hγ_real, Complex.star_def, Complex.conj_ofReal]
  have h00 : (CStarMatrix.ofMatrix
      (sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus +
        sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus +
        ((Real.exp (-Λ) : ℝ) : ℂ) •
          (sigmaXProjPlus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjMinus) +
        ((Real.exp (-Λ) : ℝ) : ℂ) •
          (sigmaXProjMinus * CStarMatrix.ofMatrix.symm ρS * sigmaXProjPlus))) 0 0 =
      (((1 + Real.exp (-Λ)) / 2 : ℝ) : ℂ) := by
    have hρ_entry : ∀ a b : Fin 2,
        CStarMatrix.ofMatrix.symm ρS a b = if a = 0 ∧ b = 0 then 1 else 0 := by
      intro a b
      change ρS a b = _
      simp [ρS, CStarMatrix.stdBasis_apply, eq_comm]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, sigmaXProjPlus_apply, sigmaXProjMinus_apply, hρ_entry,
      Fin.isValue, zero_ne_one, one_ne_zero, and_self, ↓reduceIte]
    push_cast
    ring
  rw [h00]
  have hρ00 : ρS 0 0 = (1 : ℂ) := by simp [ρS, CStarMatrix.stdBasis_apply]
  rw [hρ00]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  have hexp_lt : Real.exp (-Λ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hΛ_pos)
  linarith

/-- **Source Note 5a' (`NH_open.tex:185`)**: Contrary to literal Eq. (17)
($\rho_S^{ij}(t) = \rho_S^{ij}(0)\prod_k \langle \mathfrak{D}(\mu_k(t)) \rangle$, $i \ne j$),
on initial state `plusState` ($|+\rangle\langle +|$) entry `(0, 1)` equals `1 / 2` for all `t`
because $P_+ |+\rangle\langle +| P_+ = |+\rangle\langle +|$, whereas `multiModeThermalWigner` is
strictly less than `1`. -/
theorem exists_reducedQubitState_zero_one_ne_literalEq17 :
    ∃ (E1 ζ δ β : ℝ) (ω : Fin 1 → ℝ) (c : Fin 1 → ℂ) (t : ℝ)
      (ρS : CStarMatrix (Fin 2) (Fin 2) ℂ),
      0 < E1 ∧ E1 ≤ 1 ∧ 0 < ζ ∧ 0 < δ ∧ 0 < β ∧
        (∀ i, 0 < ω i) ∧ (∀ i, c i ≠ 0) ∧ 0 < t ∧
        CStarMatrix.IsDensityMatrix ρS ∧
        reducedQubitState E1 ζ δ β ω c t ρS 0 1 ≠
          ρS 0 1 * multiModeThermalWigner β ω
            (fun i ↦ displacementCoeff E1 ζ δ (ω i) (c i) t) := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, Real.pi / 2, plusState,
    one_pos, le_rfl, one_pos, one_pos, one_pos, fun _ ↦ one_pos, fun _ ↦ one_ne_zero,
    Real.pi_div_two_pos, isDensityMatrix_plusState, ?_⟩
  rw [reducedQubitState_eq_sigmaX_decomp 1 1 1 1 one_pos (fun _ ↦ one_pos)]
  dsimp only
  have hρ_entry : ∀ a b : Fin 2, CStarMatrix.ofMatrix.symm plusState a b = (1 / 2 : ℂ) := by
    intro a b
    change plusState a b = (1 / 2 : ℂ)
    exact plusState_apply a b
  have hlhs : (CStarMatrix.ofMatrix
      (sigmaXProjPlus * CStarMatrix.ofMatrix.symm plusState * sigmaXProjPlus +
        sigmaXProjMinus * CStarMatrix.ofMatrix.symm plusState * sigmaXProjMinus +
        multiModeThermalWigner 1 (fun _ : Fin 1 ↦ 1)
            (fun i ↦ (2 : ℂ) * displacementCoeff 1 1 1 1 1 (Real.pi / 2)) •
          (sigmaXProjPlus * CStarMatrix.ofMatrix.symm plusState * sigmaXProjMinus) +
        star (multiModeThermalWigner 1 (fun _ : Fin 1 ↦ 1)
            (fun i ↦ (2 : ℂ) * displacementCoeff 1 1 1 1 1 (Real.pi / 2))) •
          (sigmaXProjMinus * CStarMatrix.ofMatrix.symm plusState * sigmaXProjPlus))) 0 1 =
      (1 / 2 : ℂ) := by
    simp only [CStarMatrix.ofMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, sigmaXProjPlus_apply, sigmaXProjMinus_apply, hρ_entry,
      Fin.isValue, zero_ne_one, ↓reduceIte, smul_eq_mul]
    ring
  rw [hlhs, plusState_apply, multiModeThermalWigner_eq_exp one_pos (fun _ ↦ one_pos),
    Fin.sum_univ_one]
  set r : ℝ := ‖displacementCoeff 1 1 1 1 1 (Real.pi / 2)‖ ^ 2 / 2 * Real.coth (1 * 1 / 2)
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [norm_sq_displacementCoeff]
    have hΓ : modeFreq 1 1 1 = 1 := by simp [modeFreq_def]
    have hcoth : 0 < Real.coth (1 * 1 / 2) := Real.coth_pos_of_pos (by norm_num)
    simp only [hΓ, one_pow, div_one, Complex.one_re, Complex.one_im, Complex.normSq_one,
      mul_zero, add_zero, mul_one, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have hs4 : 0 ≤ Real.sin (1 * (Real.pi / 2) / 2) ^ 4 := by positivity
    have hs2 : Real.sin (1 * (Real.pi / 2)) ^ 2 = 1 := by simp [Real.sin_pi_div_two]
    rw [hs2]
    nlinarith
  have hexp_eq : Complex.exp (-((r : ℝ) : ℂ)) = ((Real.exp (-r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [hexp_eq]
  intro h
  have hre := congrArg Complex.re h
  simp only [one_div, Complex.inv_re, Complex.re_ofNat, normSq_ofNat,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hr_pos)
  linarith

/-- Literal Eq. (19) discrete decoherence sum printed in `NH_open.tex:193–198` (with factor
`E_1^2 / Γ_i^4` instead of `2 E_1^2 / Γ_i^4`, and an extra leading factor `|c_i|^2`). -/
def discreteDecoherenceFactorLiteralEq19 {M : ℕ} (E1 ζ δ β : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ)
    (t : ℝ) : ℝ :=
  ∑ i : Fin M, Complex.normSq (c i) * (E1 ^ 2 / modeFreq ζ δ (ω i) ^ 4) *
    ((ζ ^ 2 * (c i).re ^ 2 + δ ^ 2 * (c i).im ^ 2) *
      (4 * ω i ^ 2 * Real.sin (modeFreq ζ δ (ω i) * t / 2) ^ 4) +
      modeFreq ζ δ (ω i) ^ 2 * Real.sin (modeFreq ζ δ (ω i) * t) ^ 2 +
      4 * modeFreq ζ δ (ω i) * ω i * (δ - ζ) * (c i).re * (c i).im *
        Real.sin (modeFreq ζ δ (ω i) * t / 2) ^ 2 * Real.sin (modeFreq ζ δ (ω i) * t)) *
    Real.coth (β * ω i / 2)

/-- **Source Note 5b (`NH_open.tex:189, 193–198`)**: Literal Eq. (19) disagrees both with the
exact `2 * ∑ |μ_i|^2 coth(β ω_i / 2)` exponent (`discreteDecoherenceFactor`) and with Eq. (18)'s
printed exponent `∑ (|μ_i|^2 / 2) coth(β ω_i / 2)`. -/
theorem discreteDecoherenceFactorLiteralEq19_ne_actual :
    ∃ (E1 ζ δ β : ℝ) (ω : Fin 1 → ℝ) (c : Fin 1 → ℂ) (t : ℝ),
      0 < E1 ∧ E1 ≤ 1 ∧ 0 < ζ ∧ 0 < δ ∧ 0 < β ∧
        (∀ i, 0 < ω i) ∧ (∀ i, c i ≠ 0) ∧ 0 < t ∧
        discreteDecoherenceFactorLiteralEq19 E1 ζ δ β ω c t ≠
          discreteDecoherenceFactor E1 ζ δ β ω c t ∧
        discreteDecoherenceFactorLiteralEq19 E1 ζ δ β ω c t ≠
          ∑ i : Fin 1, ‖displacementCoeff E1 ζ δ (ω i) (c i) t‖ ^ 2 / 2 *
            Real.coth (β * ω i / 2) := by
  refine ⟨1, 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, Real.pi / 2,
    one_pos, le_rfl, one_pos, one_pos, one_pos, fun _ ↦ one_pos, fun _ ↦ one_ne_zero,
    Real.pi_div_two_pos, ?_⟩
  have hsin4 : Real.sin (Real.pi / 2 / 2) ^ 4 = 1 / 4 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    calc (Real.sqrt 2 / 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 / 16 := by ring
      _ = 2 ^ 2 / 16 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 1 / 4 := by norm_num
  have hlit : discreteDecoherenceFactorLiteralEq19 1 1 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
      (Real.pi / 2) = 2 * Real.coth (1 / 2) := by
    simp only [discreteDecoherenceFactorLiteralEq19, modeFreq_def, Fin.sum_univ_one,
      Complex.one_re, Complex.one_im, Complex.normSq_one, mul_one, one_mul, Real.sqrt_one,
      Real.sin_pi_div_two]
    rw [hsin4]; ring
  have hact : discreteDecoherenceFactor 1 1 1 1 (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1)
      (Real.pi / 2) = 4 * Real.coth (1 / 2) := by
    simp only [discreteDecoherenceFactor_def, modeFreq_def, Fin.sum_univ_one,
      Complex.one_re, Complex.one_im, Complex.normSq_one, mul_one, one_mul, Real.sqrt_one,
      Real.sin_pi_div_two]
    rw [hsin4]; ring
  have heq18 : (∑ i : Fin 1, ‖displacementCoeff 1 1 1 1 1 (Real.pi / 2)‖ ^ 2 / 2 *
      Real.coth (1 * 1 / 2)) = 1 * Real.coth (1 / 2) := by
    rw [Fin.sum_univ_one, norm_sq_displacementCoeff]
    simp only [modeFreq_def, Complex.one_re, Complex.one_im, Complex.normSq_one, mul_one, one_mul,
      Real.sqrt_one, Real.sin_pi_div_two]
    rw [hsin4]; ring
  have hcoth : Real.coth (1 / 2) ≠ 0 := (Real.coth_pos_of_pos (by norm_num)).ne'
  rw [hlit, hact, heq18]
  constructor <;> intro h <;> apply hcoth <;> linarith

/-! ### 3. Discrete-to-Continuum Ohmic Spectral Density Limit (`NH_open.tex:217–230`) -/

/-- Exact discrete-to-continuum algebraic identity (Eq. (20) discretization, `NH_open.tex:217–219`):
when a finite bath of `M` modes has frequencies `ω i > 0` and couplings
`c i = √(w i * J(ω i)) * (cos θ + i sin θ)` with `|c i|^2 = w i * J(ω i)`, the discrete
decoherence factor `discreteDecoherenceFactor` equals the Riemann sum of `decoherenceIntegrand`
with weights `w i`. -/
theorem discreteDecoherenceFactor_ohmic_eq_riemannSum {M : ℕ}
    (E1 ζ δ θ A Ω K T t : ℝ) (hA : 0 ≤ A) (w ω : Fin M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hω : ∀ i, 0 < ω i) :
    let c : Fin M → ℂ := fun i ↦
      ((Real.sqrt (w i * ohmicSpectralDensity A Ω (ω i)) : ℝ) : ℂ) *
        (Complex.cos θ + Complex.I * Complex.sin θ)
    discreteDecoherenceFactor E1 ζ δ (1 / (K * T)) ω c t =
      ∑ i : Fin M, w i * decoherenceIntegrand E1 ζ δ θ A Ω K T t (ω i) := by
  intro c
  rw [discreteDecoherenceFactor_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hJ : 0 ≤ ohmicSpectralDensity A Ω (ω i) := ohmicSpectralDensity_nonneg hA (hω i).le
  have hprod : 0 ≤ w i * ohmicSpectralDensity A Ω (ω i) := mul_nonneg (hw i) hJ
  set R : ℝ := Real.sqrt (w i * ohmicSpectralDensity A Ω (ω i))
  have hR2 : R ^ 2 = w i * ohmicSpectralDensity A Ω (ω i) := Real.sq_sqrt hprod
  have hre : (c i).re = R * Real.cos θ := by
    simp [c, R, Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have him : (c i).im = R * Real.sin θ := by
    simp [c, R, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have hnsq : Complex.normSq (c i) = w i * ohmicSpectralDensity A Ω (ω i) := by
    rw [Complex.normSq_apply, hre, him]
    calc (R * Real.cos θ) * (R * Real.cos θ) + (R * Real.sin θ) * (R * Real.sin θ)
        = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = R ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = w i * ohmicSpectralDensity A Ω (ω i) := by rw [mul_one, hR2]
  have hre2 : (c i).re ^ 2 = (w i * ohmicSpectralDensity A Ω (ω i)) * Real.cos θ ^ 2 := by
    rw [hre, mul_pow, hR2]
  have him2 : (c i).im ^ 2 = (w i * ohmicSpectralDensity A Ω (ω i)) * Real.sin θ ^ 2 := by
    rw [him, mul_pow, hR2]
  have hreim : (c i).re * (c i).im =
      (w i * ohmicSpectralDensity A Ω (ω i)) * Real.cos θ * Real.sin θ := by
    rw [hre, him]
    calc (R * Real.cos θ) * (R * Real.sin θ) = R ^ 2 * Real.cos θ * Real.sin θ := by ring
      _ = _ := by rw [hR2]
  have harg : (1 / (K * T)) * ω i / 2 = ω i / (2 * K * T) := by ring
  have hreim_assoc : ∀ X : ℝ, X * (c i).re * (c i).im =
      X * ((w i * ohmicSpectralDensity A Ω (ω i)) * Real.cos θ * Real.sin θ) := fun X ↦ by
    rw [mul_assoc, hreim]
  rw [decoherenceIntegrand_apply, modeFreq_def, hre2, him2, hreim_assoc, hnsq, harg]
  ring

/-- Right-endpoint Riemann sum on `(0, b]` converges to `∫ x in (0 : ℝ)..b, f x` for any `f`
continuous on `Set.Icc 0 b`. -/
private lemma tendsto_riemannSum_intervalIntegral {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Set.Icc 0 b)) :
    Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, (b / (N : ℝ)) * f ((((k : ℝ) + 1) * b) / (N : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..b, f x)) := by
  have hi : IntervalIntegrable f volume 0 b :=
    (hf.mono (Set.uIcc_of_le hb.le).subset).intervalIntegrable
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (2 * b)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (b / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hstep_pos : 0 < b / (N : ℝ) := div_pos hb hN_pos
  have hstep_lt : b / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hlt := (div_lt_iff₀ hδ).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)))
    linarith
  let x : ℕ → ℝ := fun k ↦ ((k : ℝ) * b) / (N : ℝ)
  have hx0 : x 0 = 0 := by simp [x]
  have hxN : x N = b := by simp [x, hN_pos.ne']
  have hx_mem : ∀ k ≤ N, x k ∈ Set.Icc 0 b := fun k hk ↦ by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg k) hb.le) hN_pos.le,
      (div_le_iff₀ hN_pos).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hb.le).trans_eq (mul_comm _ _)
  have hx_step : ∀ k : ℕ, x (k + 1) - x k = b / (N : ℝ) := fun k ↦ by
    dsimp [x]; push_cast; ring
  have hint_split : ∫ t in (0 : ℝ)..b, f t =
      ∑ k ∈ Finset.range N, ∫ t in x k..x (k + 1), f t := by
    rw [← hx0, ← hxN]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_).symm
    have hsub : Set.uIcc (x k) (x (k + 1)) ⊆ Set.Icc 0 b :=
      Set.uIcc_subset_Icc (hx_mem k (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt hk)))
        (hx_mem (k + 1) hk)
    exact (hf.mono hsub).intervalIntegrable
  have hsum_eq : ∑ k ∈ Finset.range N, (b / (N : ℝ)) * f ((((k : ℝ) + 1) * b) / (N : ℝ)) =
      ∑ k ∈ Finset.range N, ∫ _ in x k..x (k + 1), f (x (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, hx_step, smul_eq_mul]
    simp [x]
  rw [Real.dist_eq, hsum_eq, hint_split, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      ‖∫ t in x k..x (k + 1), (f (x (k + 1)) - f t)‖ ≤ (b / (N : ℝ)) * (ε / (2 * b)) := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    have hxk_le : x k ≤ x (k + 1) := by dsimp [x]; gcongr; norm_num
    have hsub : Set.uIcc (x k) (x (k + 1)) ⊆ Set.Icc 0 b :=
      Set.uIcc_subset_Icc (hx_mem k hklt.le) (hx_mem (k + 1) hklt)
    have hic : IntervalIntegrable (fun t ↦ f (x (k + 1)) - f t) volume (x k) (x (k + 1)) :=
      (continuousOn_const.sub (hf.mono hsub)).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * b))
      fun t ht ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le hxk_le] at ht
      have ht_mem : t ∈ Set.Icc 0 b := hsub (Set.uIcc_of_le hxk_le ▸ ⟨ht.1.le, ht.2⟩)
      have hdist : dist (x (k + 1)) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        have hlt1 : x (k + 1) - t < x (k + 1) - x k := by linarith [ht.1]
        linarith [hx_step k]
      exact (hunif (x (k + 1)) (hx_mem (k + 1) hklt) t ht_mem hdist).le
    · rw [abs_of_nonneg (sub_nonneg.mpr hxk_le), hx_step, mul_comm]
  have hnorm_sum : ‖∑ k ∈ Finset.range N,
        ∫ t in x k..x (k + 1), (f (x (k + 1)) - f t)‖ ≤ ε / 2 := by
    have h1 : ‖∑ k ∈ Finset.range N,
          ∫ t in x k..x (k + 1), (f (x (k + 1)) - f t)‖ ≤
        ∑ k ∈ Finset.range N, (b / (N : ℝ)) * (ε / (2 * b)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ hterm k hk)
    refine h1.trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_pos.ne', hb.ne']
  have hdiff_eq : ∑ k ∈ Finset.range N,
        ((∫ _ in x k..x (k + 1), f (x (k + 1))) - ∫ t in x k..x (k + 1), f t) =
      ∑ k ∈ Finset.range N, ∫ t in x k..x (k + 1), (f (x (k + 1)) - f t) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < N := Finset.mem_range.mp hk
    have hsub : Set.uIcc (x k) (x (k + 1)) ⊆ Set.Icc 0 b :=
      Set.uIcc_subset_Icc (hx_mem k hklt.le) (hx_mem (k + 1) hklt)
    exact (intervalIntegral.integral_sub intervalIntegrable_const
      (hf.mono hsub).intervalIntegrable).symm
  rw [hdiff_eq, ← Real.norm_eq_abs]
  exact lt_of_le_of_lt hnorm_sum (by linarith)

/-- Continuous extension of `decoherenceIntegrand` across `ω = 0` via `Real.sinc` and
`Real.mulCoth` (limiting value `4 A E1^2 K T t^2` at `ω = 0`). -/
private def smoothDecoherenceIntegrand (E1 ζ δ θ A Ω K T t ω : ℝ) : ℝ :=
  let q1 := (Real.sqrt (ζ * δ) * t / 2) * Real.sinc (Real.sqrt (ζ * δ) * ω * t / 2)
  let q2 := (Real.sqrt (ζ * δ) * t) * Real.sinc (Real.sqrt (ζ * δ) * ω * t)
  let mc := (2 * K * T) * Real.mulCoth (ω / (2 * K * T))
  (2 * E1 ^ 2 / (ζ ^ 2 * δ ^ 2)) * (A * Real.exp (-ω / Ω)) *
    ((ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) * (4 * (ω ^ 2 * q1 ^ 4)) +
      (ζ * δ) * (q2 ^ 2) +
      4 * Real.sqrt (ζ * δ) * (δ - ζ) * Real.cos θ * Real.sin θ * (ω * (q1 ^ 2 * q2))) *
    mc

private lemma continuous_smoothDecoherenceIntegrand (E1 ζ δ θ A Ω K T t : ℝ) :
    Continuous (smoothDecoherenceIntegrand E1 ζ δ θ A Ω K T t) := by
  change Continuous fun ω : ℝ ↦
    let q1 := (Real.sqrt (ζ * δ) * t / 2) * Real.sinc (Real.sqrt (ζ * δ) * ω * t / 2)
    let q2 := (Real.sqrt (ζ * δ) * t) * Real.sinc (Real.sqrt (ζ * δ) * ω * t)
    let mc := (2 * K * T) * Real.mulCoth (ω / (2 * K * T))
    (2 * E1 ^ 2 / (ζ ^ 2 * δ ^ 2)) * (A * Real.exp (-ω / Ω)) *
      ((ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) * (4 * (ω ^ 2 * q1 ^ 4)) +
        (ζ * δ) * (q2 ^ 2) +
        4 * Real.sqrt (ζ * δ) * (δ - ζ) * Real.cos θ * Real.sin θ * (ω * (q1 ^ 2 * q2))) *
      mc
  dsimp only
  have hsinc : Continuous fun u : ℝ ↦ Real.sinc u := Real.continuous_sinc
  have hq1 : Continuous fun ω : ℝ ↦
      (Real.sqrt (ζ * δ) * t / 2) * Real.sinc (Real.sqrt (ζ * δ) * ω * t / 2) :=
    continuous_const.mul (hsinc.comp (by fun_prop))
  have hq2 : Continuous fun ω : ℝ ↦
      (Real.sqrt (ζ * δ) * t) * Real.sinc (Real.sqrt (ζ * δ) * ω * t) :=
    continuous_const.mul (hsinc.comp (by fun_prop))
  have hmc : Continuous fun ω : ℝ ↦
      (2 * K * T) * Real.mulCoth (ω / (2 * K * T)) :=
    continuous_const.mul (Real.continuous_mulCoth.comp (continuous_id.div_const _))
  fun_prop

private lemma smoothDecoherenceIntegrand_eq_of_ne_zero {E1 ζ δ θ A Ω K T t ω : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) (hK : 0 < K) (hT : 0 < T) (hω : ω ≠ 0) :
    smoothDecoherenceIntegrand E1 ζ δ θ A Ω K T t ω =
      decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by
  have hΓ2 : Real.sqrt (ζ * δ) ^ 2 = ζ * δ := Real.sq_sqrt (mul_pos hζ hδ).le
  have hΓ4 : Real.sqrt (ζ * δ) ^ 4 = ζ ^ 2 * δ ^ 2 := by
    calc Real.sqrt (ζ * δ) ^ 4 = (Real.sqrt (ζ * δ) ^ 2) ^ 2 := by ring
      _ = ζ ^ 2 * δ ^ 2 := by rw [hΓ2]; ring
  let q1 : ℝ := (Real.sqrt (ζ * δ) * t / 2) * Real.sinc (Real.sqrt (ζ * δ) * ω * t / 2)
  let q2 : ℝ := (Real.sqrt (ζ * δ) * t) * Real.sinc (Real.sqrt (ζ * δ) * ω * t)
  let mc : ℝ := (2 * K * T) * Real.mulCoth (ω / (2 * K * T))
  have hq1_val : ω * q1 = Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) := by
    dsimp [q1]
    by_cases ht : t = 0
    · subst ht; simp
    · have ha : Real.sqrt (ζ * δ) * ω * t / 2 ≠ 0 := by positivity
      rw [Real.sinc_of_ne_zero ha]
      field_simp [ha]
  have hq2_val : ω * q2 = Real.sin (Real.sqrt (ζ * δ) * ω * t) := by
    dsimp [q2]
    by_cases ht : t = 0
    · subst ht; simp
    · have ha : Real.sqrt (ζ * δ) * ω * t ≠ 0 := by positivity
      rw [Real.sinc_of_ne_zero ha]
      field_simp [ha]
  have hKT : 2 * K * T ≠ 0 := by positivity
  have harg_coth : ω / (2 * K * T) ≠ 0 := div_ne_zero hω hKT
  have hmc_val : mc = ω * Real.coth (ω / (2 * K * T)) := by
    dsimp [mc]
    rw [Real.mulCoth_of_ne_zero harg_coth]
    field_simp [hKT]
  have hterm1 : ω ^ 2 * q1 ^ 4 =
      Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 / ω ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hω)]
    calc ω ^ 2 * q1 ^ 4 * ω ^ 2 = (ω * q1) ^ 4 := by ring
      _ = Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 4 := by rw [hq1_val]
  have hterm2 : q2 ^ 2 = Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 / ω ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hω)]
    calc q2 ^ 2 * ω ^ 2 = (ω * q2) ^ 2 := by ring
      _ = Real.sin (Real.sqrt (ζ * δ) * ω * t) ^ 2 := by rw [hq2_val]
  have hterm3 : ω * (q1 ^ 2 * q2) =
      (Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 *
        Real.sin (Real.sqrt (ζ * δ) * ω * t)) / ω ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hω)]
    calc ω * (q1 ^ 2 * q2) * ω ^ 2 = (ω * q1) ^ 2 * (ω * q2) := by ring
      _ = Real.sin (Real.sqrt (ζ * δ) * ω * t / 2) ^ 2 *
            Real.sin (Real.sqrt (ζ * δ) * ω * t) := by rw [hq1_val, hq2_val]
  change (2 * E1 ^ 2 / (ζ ^ 2 * δ ^ 2)) * (A * Real.exp (-ω / Ω)) *
      ((ζ ^ 2 * Real.cos θ ^ 2 + δ ^ 2 * Real.sin θ ^ 2) * (4 * (ω ^ 2 * q1 ^ 4)) +
        (ζ * δ) * (q2 ^ 2) +
        4 * Real.sqrt (ζ * δ) * (δ - ζ) * Real.cos θ * Real.sin θ * (ω * (q1 ^ 2 * q2))) *
      mc = decoherenceIntegrand E1 ζ δ θ A Ω K T t ω
  rw [hterm1, hterm2, hterm3, hmc_val, decoherenceIntegrand_apply, ohmicSpectralDensity_apply,
    mul_pow (Real.sqrt (ζ * δ)) ω, mul_pow (Real.sqrt (ζ * δ)) ω, hΓ4, hΓ2]
  field_simp [hζ.ne', hδ.ne', hω]

/-- Uniform-grid Ohmic bath discretization of `M` modes on `(0, ωMax]` with step
`Δω = ωMax / M`, frequencies `ω_k = (k + 1) * Δω`, and couplings
`c_k = √(Δω * J(ω_k)) * (cos θ + i sin θ)` (Eq. (20), `NH_open.tex:217–219`). -/
def uniformOhmicFreq (ωMax : ℝ) (M : ℕ) (k : Fin M) : ℝ :=
  (((k : ℝ) + 1) * ωMax) / (M : ℝ)

/-- Uniform-grid Ohmic coupling constants `c_k = √(Δω * J(ω_k)) * (cos θ + i sin θ)`. -/
def uniformOhmicCoupling (θ A Ω ωMax : ℝ) (M : ℕ) (k : Fin M) : ℂ :=
  ((Real.sqrt ((ωMax / (M : ℝ)) * ohmicSpectralDensity A Ω (uniformOhmicFreq ωMax M k)) : ℝ) :
      ℂ) *
    (Complex.cos θ + Complex.I * Complex.sin θ)

/-- Exact equality between `discreteDecoherenceFactor` for the `M`-mode uniform Ohmic grid on
`(0, ωMax]` and the right-endpoint Riemann sum on `(0, ωMax]` (Eq. (20), `NH_open.tex:217–219`).
-/
theorem discreteDecoherenceFactor_uniformOhmic_eq (E1 ζ δ θ A Ω K T t ωMax : ℝ)
    (hA : 0 ≤ A) (hωMax : 0 < ωMax) (M : ℕ) (hM : 0 < M) :
    discreteDecoherenceFactor E1 ζ δ (1 / (K * T)) (uniformOhmicFreq ωMax M)
        (uniformOhmicCoupling θ A Ω ωMax M) t =
      ∑ k : Fin M, (ωMax / (M : ℝ)) *
        decoherenceIntegrand E1 ζ δ θ A Ω K T t (uniformOhmicFreq ωMax M k) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  exact discreteDecoherenceFactor_ohmic_eq_riemannSum E1 ζ δ θ A Ω K T t hA
    (fun _ ↦ ωMax / (M : ℝ)) (uniformOhmicFreq ωMax M)
    (fun _ ↦ div_nonneg hωMax.le hM_pos.le)
    (fun k ↦ div_pos (mul_pos (by positivity) hωMax) hM_pos)

/-- **Mesh-refinement convergence on `(0, ωMax]` (`NH_open.tex:217–226`)**: for any fixed cutoff
`ωMax > 0`, as the number of bath modes `M → ∞`, the discrete decoherence factor
`discreteDecoherenceFactor` on the uniform Ohmic mesh converges to the truncated spectral integral
`∫ ω in Set.Ioc 0 ωMax, decoherenceIntegrand ... ω`. -/
theorem tendsto_discreteDecoherenceFactor_uniformOhmic_atTop
    (E1 ζ δ θ A Ω K T t ωMax : ℝ)
    (hζ : 0 < ζ) (hδ : 0 < δ) (hA : 0 ≤ A) (hK : 0 < K) (hT : 0 < T)
    (hωMax : 0 < ωMax) :
    Tendsto (fun M : ℕ ↦
        discreteDecoherenceFactor E1 ζ δ (1 / (K * T)) (uniformOhmicFreq ωMax M)
          (uniformOhmicCoupling θ A Ω ωMax M) t)
      atTop (𝓝 (∫ ω in Set.Ioc 0 ωMax, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω)) := by
  let g := smoothDecoherenceIntegrand E1 ζ δ θ A Ω K T t
  have hg_cont : Continuous g := continuous_smoothDecoherenceIntegrand E1 ζ δ θ A Ω K T t
  have hriem := tendsto_riemannSum_intervalIntegral hωMax hg_cont.continuousOn
  have hint_eq : (∫ ω in (0 : ℝ)..ωMax, g ω) =
      ∫ ω in Set.Ioc 0 ωMax, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω := by
    rw [intervalIntegral.integral_of_le hωMax.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun ω (hω : 0 < ω ∧ _) ↦ ?_
    dsimp only [g]
    exact smoothDecoherenceIntegrand_eq_of_ne_zero hζ hδ hK hT hω.1.ne'
  rw [hint_eq] at hriem
  refine hriem.congr' ((eventually_gt_atTop 0).mono fun M hM ↦ ?_)
  dsimp only
  symm
  rw [discreteDecoherenceFactor_uniformOhmic_eq E1 ζ δ θ A Ω K T t ωMax hA hωMax M hM]
  simp only [uniformOhmicFreq]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (ωMax / (M : ℝ)) * decoherenceIntegrand E1 ζ δ θ A Ω K T t ((((k : ℝ) + 1) * ωMax) / (M : ℝ)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : ((((k : ℝ) + 1) * ωMax) / (M : ℝ)) ≠ 0 := by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    positivity
  dsimp only [g]
  rw [smoothDecoherenceIntegrand_eq_of_ne_zero hζ hδ hK hT hpos]

/-- **Cutoff-extension convergence (`NH_open.tex:221–226`)**: as the ultraviolet frequency
cutoff `ωMax → ∞`, the truncated continuum decoherence integral on `(0, ωMax]` converges to
the full continuum decoherence factor `decoherenceFactor` $\Lambda(t)$ of Eq. (21). -/
theorem tendsto_truncated_decoherenceFactor_atTop
    (E1 ζ δ θ A Ω K T t : ℝ)
    (hζ : 0 < ζ) (hδ : 0 < δ) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T) :
    Tendsto (fun ωMax : ℝ ↦
        ∫ ω in Set.Ioc 0 ωMax, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω)
      atTop (𝓝 (decoherenceFactor E1 ζ δ θ A Ω K T t)) := by
  rw [decoherenceFactor_apply]
  have hint := decoherenceIntegrand_integrableOn (E1 := E1) (θ := θ) (A := A) (t := t)
    hζ hδ hΩ hK hT
  have h := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  refine h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun ωMax hωMax ↦ ?_)
  exact intervalIntegral.integral_of_le hωMax

/-- **Joint discrete-to-continuum Ohmic theorem (`NH_open.tex:217–226`)**: for every tolerance
`ε > 0`, there exist a cutoff `ωMax > 0` and minimum mode count `M₀` such that for all `M ≥ M₀`,
the `M`-mode discrete decoherence factor `discreteDecoherenceFactor` (Eq. (20)) is within `ε` of
the continuum `decoherenceFactor` $\Lambda(t)$ (Eq. (21)), and likewise for `coherenceDecay`
(`e^{-Λ(t)}`, complementing Eq. (22) at `NH_open.tex:228–230`). -/
theorem exists_discreteDecoherenceFactor_close_to_continuum
    (E1 ζ δ θ A Ω K T t ε : ℝ)
    (hζ : 0 < ζ) (hδ : 0 < δ) (hA : 0 ≤ A) (hΩ : 0 < Ω) (hK : 0 < K) (hT : 0 < T)
    (hε : 0 < ε) :
    ∃ (ωMax : ℝ) (M₀ : ℕ), 0 < ωMax ∧ 0 < M₀ ∧
      ∀ M : ℕ, M₀ ≤ M →
        |discreteDecoherenceFactor E1 ζ δ (1 / (K * T)) (uniformOhmicFreq ωMax M)
            (uniformOhmicCoupling θ A Ω ωMax M) t -
          decoherenceFactor E1 ζ δ θ A Ω K T t| < ε ∧
        |Real.exp (-discreteDecoherenceFactor E1 ζ δ (1 / (K * T)) (uniformOhmicFreq ωMax M)
            (uniformOhmicCoupling θ A Ω ωMax M) t) -
          coherenceDecay E1 ζ δ θ A Ω K T t| < ε := by
  have hcut := Metric.tendsto_atTop.mp
    (tendsto_truncated_decoherenceFactor_atTop E1 ζ δ θ A Ω K T t hζ hδ hΩ hK hT)
    (ε / 2) (by positivity)
  obtain ⟨W, hW⟩ := hcut
  set ωMax := max W 1
  have hωMax_pos : 0 < ωMax := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcut_dist : |(∫ ω in Set.Ioc 0 ωMax, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω) -
      decoherenceFactor E1 ζ δ θ A Ω K T t| < ε / 2 := by
    have hw := hW ωMax (le_max_left _ _)
    rwa [Real.dist_eq] at hw
  have hmesh := Metric.tendsto_atTop.mp
    (tendsto_discreteDecoherenceFactor_uniformOhmic_atTop E1 ζ δ θ A Ω K T t ωMax
      hζ hδ hA hK hT hωMax_pos)
    (ε / 2) (by positivity)
  obtain ⟨M₁, hM₁⟩ := hmesh
  refine ⟨ωMax, max M₁ 1, hωMax_pos, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun M hM ↦ ?_⟩
  have hmesh_dist : |discreteDecoherenceFactor E1 ζ δ (1 / (K * T)) (uniformOhmicFreq ωMax M)
      (uniformOhmicCoupling θ A Ω ωMax M) t -
      ∫ ω in Set.Ioc 0 ωMax, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω| < ε / 2 := by
    have hm := hM₁ M (le_trans (le_max_left _ _) hM)
    rwa [Real.dist_eq] at hm
  set Λd := discreteDecoherenceFactor E1 ζ δ (1 / (K * T)) (uniformOhmicFreq ωMax M)
    (uniformOhmicCoupling θ A Ω ωMax M) t
  set Λc := decoherenceFactor E1 ζ δ θ A Ω K T t
  set Λm := ∫ ω in Set.Ioc 0 ωMax, decoherenceIntegrand E1 ζ δ θ A Ω K T t ω
  have hΛ : |Λd - Λc| < ε := by
    calc |Λd - Λc|
        ≤ |Λd - Λm| + |Λm - Λc| := abs_sub_le Λd Λm Λc
      _ < ε / 2 + ε / 2 := add_lt_add hmesh_dist hcut_dist
      _ = ε := by ring
  refine ⟨hΛ, ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hM
  have hKT_pos : 0 < 1 / (K * T) := div_pos one_pos (mul_pos hK hT)
  have hω_pos : ∀ k : Fin M, 0 < uniformOhmicFreq ωMax M k := fun k ↦ by
    have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    exact div_pos (mul_pos (by positivity) hωMax_pos) hM'
  have hΛd_nonneg : 0 ≤ Λd :=
    discreteDecoherenceFactor_nonneg E1 ζ δ (1 / (K * T)) hKT_pos hω_pos _ t
  have hΛc_nonneg : 0 ≤ Λc := decoherenceFactor_nonneg hA hK.le hT.le
  rw [coherenceDecay_apply]
  have hexp_lip : |Real.exp (-Λd) - Real.exp (-Λc)| ≤ |Λd - Λc| := by
    have h1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := by
      intro x y hx hxy
      have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
      have hexp2 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
        linarith [Real.add_one_le_exp (-(y - x))]
      have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        ring_nf
      rw [hfac]
      have hsub_nonneg : 0 ≤ 1 - Real.exp (-(y - x)) := by
        linarith [Real.exp_le_one_iff.mpr (by linarith : -(y - x) ≤ 0)]
      calc Real.exp (-x) * (1 - Real.exp (-(y - x)))
          ≤ 1 * (1 - Real.exp (-(y - x))) :=
            mul_le_mul_of_nonneg_right hexp1 hsub_nonneg
        _ ≤ y - x := by linarith
    rcases le_total Λd Λc with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))),
        abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact h1 hΛd_nonneg hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))), neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1 hΛc_nonneg hle
  exact lt_of_le_of_lt hexp_lip hΛ

end Papers.arxiv_2511_09990

end
