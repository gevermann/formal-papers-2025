module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Capacity of
   MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)", arXiv:2506.05983 (v1),
   https://arxiv.org/abs/2506.05983v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05983.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digital MIMO Beamforming Comparison and Thevenin Matched Circuit Model

Formalizes Section VI and the Appendix of Matteo Nerini and Bruno Clerckx,
*Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)*
(`arXiv:2506.05983v1`).

## Main declarations

- `matchedVoltageDivider`, `matchedVoltageDivider_eq_half`, `matchedTxAntennaSignal`,
  `matchedTxAntennaSignal_eq_half_smul`, `matchedRxRfSignal`, `matchedRxRfSignal_eq_half_smul`:
  Thevenin matched voltage divider ($Z_0 / (Z_0 + Z_0) = 1/2$) at the transmitting and
  receiving antennas (Appendix, Fig. 9, lines 985 & 992).
- `digitalSourceSignal`, `digitalEndToEndOutput`, `digitalEndToEndOutput_of_matched_circuits`:
  end-to-end digital MIMO signal model $\mathbf{z} = \frac{\sqrt{P_T}}{4}\mathbf{H}\mathbf{W}
  \mathbf{s} + \frac{1}{2}\mathbf{n}$ (Section VI, Fig. 6, Eqs. (94)–(96), lines 876–893).
- `digitalAchievableRate`, `isFeasibleDigitalPrecoder`, `optimalDigitalPrecoder`,
  `isFeasibleDigitalPrecoder_optimalDigitalPrecoder`:
  digital mutual-information rate, precoder power constraint $\|\mathbf{W}\|_F^2 = 1$, and
  eigenmode precoder $\mathbf{W}^\star = \bar{\mathbf{V}}\mathbf{P}^{\star 1/2}$
  (Eqs. (97)–(99), lines 899–909).
- `digitalAchievableRate_optimalDigitalPrecoder`, `achievableRate_eq_digitalAchievableRate`:
  capacity achieved by $\mathbf{W}^\star$ and exact equivalence between MiLAC-aided and digital
  beamforming with $N_S$ parallel streams (Section VI, lines 910–911).

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.05983v1`):
- Appendix, Fig. 9, lines 985 & 992: `matchedVoltageDivider`,
  `matchedVoltageDivider_eq_half`, `matchedTxAntennaSignal`, `matchedTxAntennaSignal_eq_half_smul`,
  `matchedRxRfSignal`, `matchedRxRfSignal_eq_half_smul`.
- Section VI, Fig. 6, Eqs. (94)–(99),
  lines 876–911: `digitalSourceSignal`, `digitalEndToEndOutput`,
  `digitalEndToEndOutput_of_matched_circuits`, `digitalAchievableRate`, `isFeasibleDigitalPrecoder`,
  `optimalDigitalPrecoder`, `isFeasibleDigitalPrecoder_optimalDigitalPrecoder`,
  `digitalAchievableRate_optimalDigitalPrecoder`, `achievableRate_eq_digitalAchievableRate`.

## References

- Matteo Nerini and Bruno Clerckx,
  *Capacity of MIMO Systems Aided by Microwave Linear Analog Computers (MiLACs)*,
  `arXiv:2506.05983v1` (2025).
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace Papers.arxiv_2506_05983

/-! ### Appendix: Thevenin Equivalent Matched Voltage Divider -/

section TheveninDivider

/-- Voltage transfer across a matched voltage divider with source and load impedance `Z₀`:
`v_out = (Z₀ / (Z₀ + Z₀)) * v_in`. -/
@[expose] noncomputable def matchedVoltageDivider (Z₀ v : ℂ) : ℂ :=
  (Z₀ / (Z₀ + Z₀)) * v

/-- When `Z₀ ≠ 0`, a matched voltage divider halves the source voltage (`v_out = v / 2`). -/
theorem matchedVoltageDivider_eq_half {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (v : ℂ) :
    matchedVoltageDivider Z₀ v = v / 2 := by
  rw [matchedVoltageDivider]; field_simp [hZ₀]; ring

/-- Signal `x ∈ ℂ^{N_T}` at the transmitting antennas obtained from the source generator signal
`c ∈ ℂ^{N_T}` when each transmitting antenna is matched to `Z₀`. -/
@[expose] noncomputable def matchedTxAntennaSignal {N_T : ℕ} (Z₀ : ℂ) (c : Fin N_T → ℂ) :
    Fin N_T → ℂ :=
  fun n ↦ matchedVoltageDivider Z₀ (c n)

@[simp]
lemma matchedTxAntennaSignal_apply {N_T : ℕ} (Z₀ : ℂ) (c : Fin N_T → ℂ) (n : Fin N_T) :
    matchedTxAntennaSignal Z₀ c n = matchedVoltageDivider Z₀ (c n) := rfl

/-- For `Z₀ ≠ 0`, the matched transmitting antenna signal satisfies `x = (1 / 2) • c`. -/
theorem matchedTxAntennaSignal_eq_half_smul {N_T : ℕ} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    (c : Fin N_T → ℂ) :
    matchedTxAntennaSignal Z₀ c = ((1 / 2 : ℂ)) • c := by
  ext n; simp only [matchedTxAntennaSignal_apply, matchedVoltageDivider_eq_half hZ₀,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Signal `z ∈ ℂ^{N_R}` read at the receiving RF chains obtained from the receiving antenna
signal `y ∈ ℂ^{N_R}` when each receiving RF chain is matched to `Z₀`. -/
@[expose] noncomputable def matchedRxRfSignal {N_R : ℕ} (Z₀ : ℂ) (y : Fin N_R → ℂ) :
    Fin N_R → ℂ :=
  fun n ↦ matchedVoltageDivider Z₀ (y n)

@[simp]
lemma matchedRxRfSignal_apply {N_R : ℕ} (Z₀ : ℂ) (y : Fin N_R → ℂ) (n : Fin N_R) :
    matchedRxRfSignal Z₀ y n = matchedVoltageDivider Z₀ (y n) := rfl

/-- For `Z₀ ≠ 0`, the matched receiving RF chain signal satisfies `z = (1 / 2) • y`. -/
theorem matchedRxRfSignal_eq_half_smul {N_R : ℕ} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) (y : Fin N_R → ℂ) :
    matchedRxRfSignal Z₀ y = ((1 / 2 : ℂ)) • y := by
  ext n; simp only [matchedRxRfSignal_apply, matchedVoltageDivider_eq_half hZ₀,
    Pi.smul_apply, smul_eq_mul]; ring

end TheveninDivider

/-! ### Section VI: Digital MIMO System Model and Capacity Equivalence -/

section DigitalMimo

/-- Source signal `c = √P_T W s ∈ ℂ^{N_T}` at the transmitting voltage generators. -/
@[expose] noncomputable def digitalSourceSignal {N_T N_S : ℕ}
    (W : Matrix (Fin N_T) (Fin N_S) ℂ) (P_T : ℝ) (s : Fin N_S → ℂ) : Fin N_T → ℂ :=
  ((Real.sqrt P_T : ℂ) • W) *ᵥ s

/-- End-to-end digital MIMO signal `z = (√P_T / 4) H W s + (1 / 2) n ∈ ℂ^{N_R}` at the
receiving RF chains. -/
@[expose] noncomputable def digitalEndToEndOutput {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (W : Matrix (Fin N_T) (Fin N_S) ℂ)
    (P_T : ℝ) (s : Fin N_S → ℂ) (n : Fin N_R → ℂ) : Fin N_R → ℂ :=
  ((Real.sqrt P_T / 4 : ℂ) • (H * W)) *ᵥ s + ((1 / 2 : ℂ)) • n

/-- Cascading matched transmitting antennas (`x = c / 2`), wireless channel (`y = H x + n`), and
matched receiving RF chains (`z = y / 2`) yields `digitalEndToEndOutput`. -/
theorem digitalEndToEndOutput_of_matched_circuits {N_R N_T N_S : ℕ} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (W : Matrix (Fin N_T) (Fin N_S) ℂ)
    (P_T : ℝ) (s : Fin N_S → ℂ) (n : Fin N_R → ℂ) :
    matchedRxRfSignal Z₀
        (H *ᵥ matchedTxAntennaSignal Z₀ (digitalSourceSignal W P_T s) + n) =
      digitalEndToEndOutput H W P_T s n := by
  rw [matchedTxAntennaSignal_eq_half_smul hZ₀, matchedRxRfSignal_eq_half_smul hZ₀,
    digitalSourceSignal, digitalEndToEndOutput]
  ext r
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.mulVec, Matrix.smul_apply, Matrix.mul_apply,
    dotProduct, smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Achievable mutual-information rate `R = log₂ det (I_{N_R} + (P_T / (4 σ²)) H W Wᴴ Hᴴ)`
(in bits/s/Hz) of the fully digital MIMO system. -/
@[expose] noncomputable def digitalAchievableRate {N_R N_T N_S : ℕ}
    (H : Matrix (Fin N_R) (Fin N_T) ℂ) (W : Matrix (Fin N_T) (Fin N_S) ℂ)
    (P_T σsq : ℝ) : ℝ :=
  Real.logb 2 (Matrix.det (1 + ((P_T / (4 * σsq) : ℝ) : ℂ) • (H * W * Wᴴ * Hᴴ))).re

/-- Feasibility predicate `‖W‖_F² = 1` for a digital MIMO precoding matrix `W ∈ ℂ^{N_T × N_S}`. -/
@[expose] def isFeasibleDigitalPrecoder {N_T N_S : ℕ} (W : Matrix (Fin N_T) (Fin N_S) ℂ) : Prop :=
  ∑ i : Fin N_T, ∑ s : Fin N_S, Complex.normSq (W i s) = 1

/-- Optimal digital precoder `W⋆ = V̄ P⋆^{1/2}` using the first `N_S` columns of `V` and power
allocation `pStar`. -/
@[expose] noncomputable def optimalDigitalPrecoder {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) (pStar : Fin N_S → ℝ) :
    Matrix (Fin N_T) (Fin N_S) ℂ :=
  Matrix.of fun i s ↦ V i ⟨s.1, lt_of_lt_of_le s.2 hST⟩ * (Real.sqrt (pStar s) : ℂ)

@[simp]
lemma optimalDigitalPrecoder_apply {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    (V : Matrix (Fin N_T) (Fin N_T) ℂ) (pStar : Fin N_S → ℝ) (i : Fin N_T) (s : Fin N_S) :
    optimalDigitalPrecoder hST V pStar i s =
      V i ⟨s.1, lt_of_lt_of_le s.2 hST⟩ * (Real.sqrt (pStar s) : ℂ) := rfl

private lemma unitary_col_normSq_sum {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (k : Fin N) :
    ∑ i : Fin N, Complex.normSq (U i k) = 1 := by
  have hUH : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hk : (Uᴴ * U) k k = 1 := by rw [hUH, Matrix.one_apply_eq]
  have hre := congr_arg Complex.re hk
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_apply]; ring

/-- When `V` is unitary and `pStar` is a valid power allocation (`0 ≤ pStar s`, `∑ pStar s = 1`),
the optimal digital precoder `W⋆ = V̄ P⋆^{1/2}` satisfies `‖W⋆‖_F² = 1`. -/
theorem isFeasibleDigitalPrecoder_optimalDigitalPrecoder {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    {pStar : Fin N_S → ℝ} (hp : IsPowerAllocation pStar) :
    isFeasibleDigitalPrecoder (optimalDigitalPrecoder hST V pStar) := by
  rw [isFeasibleDigitalPrecoder, Finset.sum_comm]
  have hterm : ∀ s : Fin N_S,
      ∑ i : Fin N_T, Complex.normSq (optimalDigitalPrecoder hST V pStar i s) = pStar s := by
    intro s
    simp only [optimalDigitalPrecoder_apply, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (hp.1 s), ← Finset.sum_mul,
      unitary_col_normSq_sum hV ⟨s.1, lt_of_lt_of_le s.2 hST⟩, one_mul]
  simp only [hterm, hp.2]

private lemma unitary_conjTranspose_mul_optimalPrecoder {N_S N_T : ℕ} (hST : N_S ≤ N_T)
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    (pStar : Fin N_S → ℝ) (t : Fin N_T) (s : Fin N_S) :
    (Vᴴ * optimalDigitalPrecoder hST V pStar) t s =
      if t.1 = s.1 then (Real.sqrt (pStar s) : ℂ) else 0 := by
  let t₀ : Fin N_T := ⟨s.1, lt_of_lt_of_le s.2 hST⟩
  have hVH : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hentry : (Vᴴ * V) t t₀ = if t = t₀ then 1 else 0 := by rw [hVH, Matrix.one_apply]
  simp only [Matrix.mul_apply, optimalDigitalPrecoder_apply, ← mul_assoc, ← Finset.sum_mul]
  change (Vᴴ * V) t t₀ * (Real.sqrt (pStar s) : ℂ) = _
  rw [hentry]
  by_cases hts : t.1 = s.1
  · have htt₀ : t = t₀ := Fin.ext hts; simp [htt₀, t₀]
  · have htt₀ : t ≠ t₀ := fun h ↦ hts (congr_arg Fin.val h); simp [hts, htt₀]

private lemma gram_optimalPrecoder {N_R N_T N_S : ℕ} (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    {H : Matrix (Fin N_R) (Fin N_T) ℂ} {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} {σ : Fin (min N_R N_T) → ℝ}
    (hSVD : H = U * rectDiagSigma σ * Vᴴ) (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    {pStar : Fin N_S → ℝ} (hp : IsPowerAllocation pStar) :
    let W := optimalDigitalPrecoder hST V pStar
    let d : Fin N_R → ℂ := fun r ↦
      if hr : r.1 < N_S then
        ((pStar ⟨r.1, hr⟩ *
          (σ ⟨r.1, Nat.lt_min.2 ⟨r.2, lt_of_lt_of_le hr hST⟩⟩) ^ 2 : ℝ) : ℂ)
      else 0
    H * W * Wᴴ * Hᴴ = U * Matrix.diagonal d * Uᴴ := by
  intro W d
  let C : Matrix (Fin N_R) (Fin N_S) ℂ := Matrix.of fun r (s : Fin N_S) ↦
    if r.1 = s.1 then
      (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩ : ℂ) *
        (Real.sqrt (pStar s) : ℂ)
    else 0
  have hHW : H * W = U * C := by
    rw [hSVD, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    dsimp only [W, C]
    ext r s
    simp only [Matrix.mul_apply, unitary_conjTranspose_mul_optimalPrecoder hST hV pStar,
      Matrix.of_apply]
    let t₀ : Fin N_T := ⟨s.1, lt_of_lt_of_le s.2 hST⟩
    rw [Finset.sum_eq_single t₀]
    · simp only [t₀, ↓reduceIte, rectDiagSigma_apply]
      by_cases hrs : r.1 = s.1 <;> simp [hrs]
    · intro t _ htt₀
      have hts : t.1 ≠ s.1 := fun h ↦ htt₀ (Fin.ext h)
      simp [hts]
    · intro ht₀; exact absurd (Finset.mem_univ t₀) ht₀
  have hCC : C * Cᴴ = Matrix.diagonal d := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, C,
      Matrix.of_apply]
    by_cases hr₁₂ : r₁ = r₂
    · subst hr₁₂
      simp only [↓reduceIte, d]
      by_cases hr : r₁.1 < N_S
      · simp only [hr, ↓reduceDIte]
        let s₀ : Fin N_S := ⟨r₁.1, hr⟩
        rw [Finset.sum_eq_single s₀]
        · simp only [s₀, ↓reduceIte, Complex.star_def, map_mul, Complex.conj_ofReal]
          have hsqrt : (Real.sqrt (pStar s₀) : ℂ) * (Real.sqrt (pStar s₀) : ℂ) =
              (pStar s₀ : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hp.1 s₀)
          have hsq : ∀ a b : ℂ, (a * b) * (a * b) = (b * b) * a ^ 2 := fun a b ↦ by ring
          rw [hsq, hsqrt]
          push_cast
          ring
        · intro s _ hss₀
          have hrs : r₁.1 ≠ s.1 := fun h ↦ hss₀ (Fin.ext h.symm)
          simp [hrs]
        · intro hs₀; exact absurd (Finset.mem_univ s₀) hs₀
      · simp only [hr, ↓reduceDIte]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hrs : r₁.1 ≠ s.1 := fun h ↦ hr (h ▸ s.2)
        simp [hrs]
    · simp only [hr₁₂, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hr₁s : r₁.1 = s.1
      · have hr₂s : r₂.1 ≠ s.1 := fun h ↦ hr₁₂ (Fin.ext (hr₁s.trans h.symm))
        simp [hr₂s]
      · simp [hr₁s]
  have hassoc : H * W * Wᴴ * Hᴴ = (H * W) * (H * W)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hassoc, hHW, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc C Cᴴ Uᴴ, hCC,
    ← Matrix.mul_assoc]

/-- Substituting the optimal digital precoder `W⋆ = V̄ P⋆^{1/2}` into the digital MIMO rate
achieves the capacity `∑_{s=1}^{N_S} log₂ (1 + P_T p⋆_s σ_s² / (4 σ²))`. -/
theorem digitalAchievableRate_optimalDigitalPrecoder {N_R N_T N_S : ℕ}
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    {H : Matrix (Fin N_R) (Fin N_T) ℂ} {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} {σ : Fin (min N_R N_T) → ℝ}
    (hSVD : H = U * rectDiagSigma σ * Vᴴ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    {pStar : Fin N_S → ℝ} (hp : IsPowerAllocation pStar)
    {P_T σsq : ℝ} (hPT : 0 ≤ P_T) (hσsq : 0 < σsq) :
    digitalAchievableRate H (optimalDigitalPrecoder hST V pStar) P_T σsq =
      ∑ s : Fin N_S, Real.logb 2
        (1 + P_T * pStar s *
          (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2 /
          (4 * σsq)) := by
  rw [digitalAchievableRate, gram_optimalPrecoder hSR hST hSVD hV hp]
  set α : ℂ := ((P_T / (4 * σsq) : ℝ) : ℂ)
  let d : Fin N_R → ℂ := fun r ↦
    if hr : r.1 < N_S then
      ((pStar ⟨r.1, hr⟩ *
        (σ ⟨r.1, Nat.lt_min.2 ⟨r.2, lt_of_lt_of_le hr hST⟩⟩) ^ 2 : ℝ) : ℂ)
    else 0
  have hUUH : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hdiag_add : 1 + α • Matrix.diagonal d = Matrix.diagonal (fun r ↦ 1 + α * d r) := by
    ext r₁ r₂; by_cases h : r₁ = r₂ <;> simp [h]
  have hconj : 1 + α • (U * Matrix.diagonal d * Uᴴ) =
      U * Matrix.diagonal (fun r ↦ 1 + α * d r) * Uᴴ := by
    symm
    rw [← hdiag_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hUUH, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  have hdetU : Matrix.det U * star (Matrix.det U) = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hUUH, Matrix.det_one]
  let q : Fin N_R → ℝ := fun r ↦
    if hr : r.1 < N_S then
      1 + P_T * pStar ⟨r.1, hr⟩ *
        (σ ⟨r.1, Nat.lt_min.2 ⟨r.2, lt_of_lt_of_le hr hST⟩⟩) ^ 2 / (4 * σsq)
    else 1
  have hdet_eq : Matrix.det (1 + α • (U * Matrix.diagonal d * Uᴴ)) =
      ((∏ r : Fin N_R, q r : ℝ) : ℂ) := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal]
    have hprod : ∏ r : Fin N_R, (1 + α * d r) = ((∏ r : Fin N_R, q r : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp only [d, q, α]
      split_ifs with hr
      · push_cast; ring
      · simp
    rw [hprod]
    calc
      Matrix.det U * ((∏ r : Fin N_R, q r : ℝ) : ℂ) * star (Matrix.det U) =
          (Matrix.det U * star (Matrix.det U)) * ((∏ r : Fin N_R, q r : ℝ) : ℂ) := by ring
      _ = ((∏ r : Fin N_R, q r : ℝ) : ℂ) := by rw [hdetU, one_mul]
  rw [hdet_eq, Complex.ofReal_re]
  have hq_ne : ∀ r ∈ (Finset.univ : Finset (Fin N_R)), q r ≠ 0 := by
    intro r _; simp only [q]
    split_ifs with hr
    · have := hp.1 ⟨r.1, hr⟩
      have : 0 ≤ P_T * pStar ⟨r.1, hr⟩ *
          (σ ⟨r.1, Nat.lt_min.2 ⟨r.2, lt_of_lt_of_le hr hST⟩⟩) ^ 2 / (4 * σsq) := by positivity
      linarith
    · exact one_ne_zero
  simp only [Real.logb]
  rw [Real.log_prod hq_ne, Finset.sum_div]
  let emb : Fin N_S ↪ Fin N_R :=
    ⟨fun s ↦ ⟨s.1, lt_of_lt_of_le s.2 hSR⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsum_sub :
      ∑ r : Fin N_R, Real.log (q r) / Real.log 2 =
        ∑ r ∈ Finset.univ.map emb, Real.log (q r) / Real.log 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not_mem ↦ ?_
    have hr_ge : ¬ r.1 < N_S := fun hr_lt ↦
      hr_not_mem (Finset.mem_map.mpr ⟨⟨r.1, hr_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [q, hr_ge]
  rw [hsum_sub, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [emb, q]
  split_ifs with hs
  · rfl
  · exact absurd s.2 hs

/-- Capacity equivalence between MiLAC-aided beamforming (`achievableRate` with optimal eigenmode
beamformers `F⋆ = (1 / 2) V̄` and `G⋆ = (1 / 2) Ūᴴ`) and fully digital beamforming
(`digitalAchievableRate` with `W⋆ = V̄ P⋆^{1/2}`) for the same number of streams `N_S`. -/
theorem achievableRate_eq_digitalAchievableRate {N_R N_T N_S : ℕ}
    (hSR : N_S ≤ N_R) (hST : N_S ≤ N_T)
    {H : Matrix (Fin N_R) (Fin N_T) ℂ} {U : Matrix (Fin N_R) (Fin N_R) ℂ}
    {V : Matrix (Fin N_T) (Fin N_T) ℂ} {σ : Fin (min N_R N_T) → ℝ}
    (hSVD : H = U * rectDiagSigma σ * Vᴴ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N_R) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin N_T) ℂ)
    {pStar : Fin N_S → ℝ} (hp : IsPowerAllocation pStar)
    {P_T σsq : ℝ} (hPT : 0 ≤ P_T) (hσsq : 0 < σsq) :
    let Fstar : Matrix (Fin N_T) (Fin N_S) ℂ :=
      ((1 / 2 : ℂ)) • Matrix.of fun t s ↦ V t ⟨s.1, lt_of_lt_of_le s.2 hST⟩
    let Gstar : Matrix (Fin N_S) (Fin N_R) ℂ :=
      ((1 / 2 : ℂ)) • Matrix.of fun s r ↦ star (U r ⟨s.1, lt_of_lt_of_le s.2 hSR⟩)
    achievableRate H Fstar Gstar pStar P_T σsq =
      digitalAchievableRate H (optimalDigitalPrecoder hST V pStar) P_T σsq := by
  intro Fstar Gstar
  rw [digitalAchievableRate_optimalDigitalPrecoder hSR hST hSVD hU hV hp hPT hσsq,
    achievableRate_eq_row_col]
  have hUH : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hVH : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hGHF : ∀ s t : Fin N_S,
      (∑ r : Fin N_R, ∑ t' : Fin N_T, Gstar s r * H r t' * Fstar t' t) =
        if s = t then
          ((1 / 4 : ℂ)) *
            (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩ : ℂ)
        else 0 := by
    intro s t
    let r₀ : Fin N_R := ⟨s.1, lt_of_lt_of_le s.2 hSR⟩
    let c₀ : Fin N_T := ⟨t.1, lt_of_lt_of_le t.2 hST⟩
    have hGU : ∀ a : Fin N_R, (Gstar * U) s a = if r₀ = a then (1 / 2 : ℂ) else 0 := by
      intro a
      simp only [Gstar, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
        mul_assoc, ← Finset.mul_sum]
      have h : (Uᴴ * U) r₀ a = if r₀ = a then 1 else 0 := by rw [hUH, Matrix.one_apply]
      change (1 / 2 : ℂ) * (Uᴴ * U) r₀ a = _
      rw [h]; split_ifs <;> ring
    have hVF : ∀ b : Fin N_T, (Vᴴ * Fstar) b t = if b = c₀ then (1 / 2 : ℂ) else 0 := by
      intro b
      have hfactor : (Vᴴ * Fstar) b t = (Vᴴ * V) b c₀ * (1 / 2 : ℂ) := by
        simp only [Fstar, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h : (Vᴴ * V) b c₀ = if b = c₀ then 1 else 0 := by rw [hVH, Matrix.one_apply]
      rw [hfactor, h]; split_ifs <;> ring
    have hsum_eq : (∑ r : Fin N_R, ∑ t' : Fin N_T, Gstar s r * H r t' * Fstar t' t) =
        ((Gstar * U) * rectDiagSigma σ * (Vᴴ * Fstar)) s t := by
      have hprod : Gstar * H * Fstar = (Gstar * U) * rectDiagSigma σ * (Vᴴ * Fstar) := by
        rw [hSVD]; simp only [Matrix.mul_assoc]
      rw [← hprod]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hsum_eq]; simp only [Matrix.mul_apply, hGU, hVF]
    rw [Finset.sum_eq_single c₀]
    · simp only [↓reduceIte]; rw [Finset.sum_eq_single r₀]
      · simp only [↓reduceIte, rectDiagSigma_apply, r₀, c₀]
        by_cases hst : s = t
        · subst hst; simp; ring
        · have hne : s.1 ≠ t.1 := fun h ↦ hst (Fin.ext h)
          simp [hne, hst]
      · intro a _ har₀; simp [Ne.symm har₀]
      · intro hr₀; exact absurd (Finset.mem_univ r₀) hr₀
    · intro b _ hbc₀; simp [hbc₀]
    · intro hc₀; exact absurd (Finset.mem_univ c₀) hc₀
  have hstar_normSq : ∀ z : ℂ, Complex.normSq (star z) = Complex.normSq z := fun z ↦ by
    simp [Complex.normSq_apply]
  have hGrow : ∀ s : Fin N_S, ∑ r : Fin N_R, Complex.normSq (Gstar s r) = 1 / 4 := by
    intro s
    have hcol := unitary_col_normSq_sum hU ⟨s.1, lt_of_lt_of_le s.2 hSR⟩
    simp only [Gstar, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.normSq_mul,
      hstar_normSq, ← Finset.mul_sum, hcol, mul_one]
    norm_num [Complex.normSq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdiag : Complex.normSq
      (∑ r : Fin N_R, ∑ t' : Fin N_T, Gstar s r * H r t' * Fstar t' s) =
      (1 / 16 : ℝ) *
        (σ ⟨s.1, Nat.lt_min.2 ⟨lt_of_lt_of_le s.2 hSR, lt_of_lt_of_le s.2 hST⟩⟩) ^ 2 := by
    rw [hGHF s s]; simp only [↓reduceIte, Complex.normSq_mul, Complex.normSq_ofReal]
    norm_num [Complex.normSq, sq]
  have hoff : ∑ t ∈ Finset.univ.erase s, pStar t * Complex.normSq
      (∑ r : Fin N_R, ∑ t' : Fin N_T, Gstar s r * H r t' * Fstar t' t) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hst : s ≠ t := (Finset.ne_of_mem_erase ht).symm
    rw [hGHF s t, ite_eq_right_iff.mpr fun h ↦ absurd h hst, Complex.normSq_zero, mul_zero]
  rw [hdiag, hoff, hGrow s]
  congr 1
  have hσne : σsq ≠ 0 := hσsq.ne'
  field_simp [hσne]
  ring

end DigitalMimo

end Papers.arxiv_2506_05983
