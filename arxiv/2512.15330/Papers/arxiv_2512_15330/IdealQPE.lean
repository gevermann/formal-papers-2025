module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Bagourd, Julian Jang-Jaccard, Vincent
   Lenders, Alain Mermoud, Torsten Hoefler, Cornelius Hempel, "Practical Challenges in Executing
   Shor's Algorithm on Existing Quantum Platforms", arXiv:2512.15330,
   https://arxiv.org/abs/2512.15330. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2512_15330.AcceptanceWindows
public import Papers.arxiv_2512_15330.OrderFinding
public import TauCeti.Analysis.Fourier.Fejer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Ideal Quantum Phase Estimation and the $4 / \pi^2$ Peak Bound

Formalizes the parallel Quantum Phase Estimation (QPE) circuit on `ZMod L × Fin (2 ^ n)`, the
squared Dirichlet/Fejér output distribution, its exact uniform-mixture decomposition over the
`r` eigenphases `s / r`, the universal `4 / π ^ 2` single-peak lower bound, and the resulting
constant per-run success probability lower bound in the ideal regime from `arXiv:2512.15330`
(§4.2, Appendix A.2 eq. `eq:psucc_factor`, and Appendix A.5
eqs. `eq:ideal_mass`–`eq:psucc_constant`).

## Main definitions

* `Papers.arxiv_2512_15330.tensorState`: tensor product `ψ ⊗ φ` in `EuclideanSpace ℂ (ι × κ)`.
* `Papers.arxiv_2512_15330.controlledPow`: controlled modular-exponentiation unitary
  `|x⟩|j⟩ ↦ |x⟩ (U ^ x.val |j⟩)` on `ZMod L × κ`.
* `Papers.arxiv_2512_15330.qpeCircuitState`: full parallel QPE state
  `(QFT_L⁻¹ ⊗ I) · ctrl-U · (QFT_L ⊗ I) (|0⟩ ⊗ |ψ₀⟩)`.
* `Papers.arxiv_2512_15330.qpePhaseState`: single-eigenphase QPE state on `ZMod L`.
* `Papers.arxiv_2512_15330.qpeKernelProb`: single-eigenphase QPE outcome probability
  `P_L(φ; y) = |⟨y | qpePhaseState L φ⟩|^2`.
* `Papers.arxiv_2512_15330.qpeOrderFindingProb`: marginal probability of measuring outcome `y`
  in the phase register after running QPE for `modMulUnitary` on `|0⟩|1⟩`.
* `Papers.arxiv_2512_15330.idealPerRunSuccessProb`: ideal per-run factoring success probability
  `p_succ(N) = Pr_QPE(𝒜_N) * ν_N` (eq. `eq:psucc_factor`).

## Main results

* `Papers.arxiv_2512_15330.qpeKernelProb_eq_fejerKernel`: exact identification
  `P_L(φ; y) = L⁻¹ * TauCeti.fejerKernel L (φ - y / L)`.
* `Papers.arxiv_2512_15330.qpeKernelProb_eq_sin_div`: closed-form squared Dirichlet kernel
  `sin(π(Lφ - y))^2 / (L^2 sin(π(φ - y/L))^2)` off-grid and `1` on-grid.
* `Papers.arxiv_2512_15330.qpeOrderFindingProb_eq_avg`: the QPE phase-register outcome
  distribution is the exact uniform mixture `r⁻¹ ∑_{s < r} P_L(s / r; y)` over the `r` eigenphases
  (Appendix A.5, `main.tex:559`).
* `Papers.arxiv_2512_15330.four_div_pi_sq_le_qpeKernelProb_nearest`: universal peak bound
  `4 / π ^ 2 ≤ P_L(φ; round(Lφ))` for all `φ : ℝ` and `L ≥ 1`.
* `Papers.arxiv_2512_15330.ideal_qpe_acceptance_prob_ge`: `4 / π ^ 2 ≤ Pr_QPE(𝒜_N)` and
  `0.405 < Pr_QPE(𝒜_N)` whenever `2 * ⌈log₂ N⌉₊ ≤ t` (Appendix A.5, eq. `eq:ideal_mass`).
* `Papers.arxiv_2512_15330.ideal_shor_perRunSuccess_ge`: combining with `ν_N ≥ 1 / 2`,
  `2 / π ^ 2 ≤ p_succ(N)` for every odd composite `N` with `≥ 2` distinct prime factors
  (Appendix A.5, eq. `eq:psucc_constant`).
-/

public section

namespace Papers.arxiv_2512_15330

open Cslib.Quantum Finset Matrix
open scoped Real

/-! ### Parallel QPE Circuit on `ZMod L × κ` -/

/-- Tensor product `ψ ⊗ φ` of two pure states in `EuclideanSpace ℂ (ι × κ)`. -/
noncomputable def tensorState {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ (ι × κ) :=
  WithLp.toLp 2 fun p => ψ.ofLp p.1 * φ.ofLp p.2

/-- Entrywise evaluation of `tensorState`. -/
@[simp]
theorem tensorState_apply {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ)
    (i : ι) (k : κ) :
    (tensorState ψ φ).ofLp (i, k) = ψ.ofLp i * φ.ofLp k := by
  rfl

/-- Right additivity of `tensorState`. -/
theorem tensorState_add_right {ι κ : Type*} (ψ : EuclideanSpace ℂ ι)
    (φ₁ φ₂ : EuclideanSpace ℂ κ) :
    tensorState ψ (φ₁ + φ₂) = tensorState ψ φ₁ + tensorState ψ φ₂ := by
  ext ⟨i, k⟩
  simp [tensorState, mul_add]

/-- Right scalar homogeneity of `tensorState`. -/
theorem tensorState_smul_right {ι κ : Type*} (ψ : EuclideanSpace ℂ ι) (c : ℂ)
    (φ : EuclideanSpace ℂ κ) :
    tensorState ψ (c • φ) = c • tensorState ψ φ := by
  ext ⟨i, k⟩
  simp [tensorState]; ring

/-- Right linearity of `tensorState` over finite sums. -/
theorem tensorState_sum_right {ι κ α : Type*} (ψ : EuclideanSpace ℂ ι) (s : Finset α)
    (φ : α → EuclideanSpace ℂ κ) :
    tensorState ψ (∑ a ∈ s, φ a) = ∑ a ∈ s, tensorState ψ (φ a) := by
  ext ⟨i, k⟩
  simp [tensorState, Finset.mul_sum]

/-- The controlled-powers unitary `ctrl-U` on `ZMod L × κ` acting as
`|x⟩|ψ⟩ ↦ |x⟩ (U ^ x.val |ψ⟩)` (Section 4.2, `main.tex:289-291`). -/
noncomputable def controlledPow (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : unitaryGroup κ ℂ) : unitaryGroup (ZMod L × κ) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1 = q.1 then (U ^ p.1.val).1 p.2 q.2 else 0, by
    rw [mem_unitaryGroup_iff]
    ext ⟨x, j⟩ ⟨x', k⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases hx : x = x'
    · subst hx
      rw [Fintype.sum_eq_single x]
      · simp only [↓reduceIte, true_and]
        have hunit : (U ^ x.val).1 * star (U ^ x.val).1 = 1 :=
          mem_unitaryGroup_iff.mp (U ^ x.val).2
        have hjk := congrFun (congrFun hunit j) k
        rw [Matrix.mul_apply, Matrix.one_apply] at hjk
        simp only [Matrix.star_apply, Complex.star_def] at hjk ⊢
        exact hjk
      · intro y hy
        exact Finset.sum_eq_zero fun l _ => by rw [ite_eq_right hy.symm, zero_mul]
    · rw [ite_eq_right (fun h => hx h.1)]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun l _ => ?_
      by_cases hxy : x = y
      · subst hxy; rw [ite_eq_right (Ne.symm hx), star_zero, mul_zero]
      · rw [ite_eq_right hxy, zero_mul]⟩

/-- Action of `controlledPow L U` on a product state `|x⟩ ⊗ |ψ⟩`. -/
theorem unitaryEquiv_controlledPow_tensorState {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (U : unitaryGroup κ ℂ) (x : ZMod L) (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv (controlledPow L U) (tensorState (ket x) ψ) =
      tensorState (ket x) (unitaryEquiv (U ^ x.val) ψ) := by
  ext ⟨y, j⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [controlledPow, Matrix.of_apply, tensorState_apply, ket_apply, unitaryEquiv_apply,
    mulVec, dotProduct]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, one_mul, Fintype.sum_eq_single y]
    · simp
    · intro x' hx'
      exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (Ne.symm hx'), zero_mul]
  · rw [ite_eq_right hyx, zero_mul]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hyx' : y = x'
    · subst hyx'; rw [ite_eq_right hyx, zero_mul, mul_zero]
    · rw [ite_eq_right hyx', zero_mul]

/-- Action of `onFirst V` (`V ⊗ I`) on a tensor product state `ψ ⊗ φ`. -/
theorem unitaryEquiv_onFirst_tensorState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    unitaryEquiv (onFirst V) (tensorState ψ φ) = tensorState (unitaryEquiv V ψ) φ := by
  ext ⟨y, j⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [onFirst_apply, tensorState_apply, unitaryEquiv_apply, mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single j]
  · simp [mul_assoc]
  · intro k hk
    rw [ite_eq_right (Ne.symm hk), mul_zero, zero_mul]

/-- The full parallel QPE circuit state `(QFT_L⁻¹ ⊗ I) · ctrl-U · (QFT_L ⊗ I) (|0⟩ ⊗ |ψ₀⟩)`
on `ZMod L × κ` (Section 4.2, `main.tex:291`; Appendix A.5, `main.tex:559`). -/
noncomputable def qpeCircuitState (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : unitaryGroup κ ℂ) (ψ₀ : EuclideanSpace ℂ κ) : EuclideanSpace ℂ (ZMod L × κ) :=
  unitaryEquiv (onFirst (qft L)⁻¹)
    (unitaryEquiv (controlledPow L U)
      (unitaryEquiv (onFirst (qft L)) (tensorState (ket (0 : ZMod L)) ψ₀)))

/-- Single-eigenphase QPE output state on the phase register `ZMod L`:
`QFT_L⁻¹ (L^{-1/2} ∑_{x} exp(2πi φ x) |x⟩)` (Appendix A.5, `main.tex:559`; Appendix A.7,
`main.tex:590`). -/
noncomputable def qpePhaseState (L : ℕ) [NeZero L] (φ : ℝ) : EuclideanSpace ℂ (ZMod L) :=
  unitaryEquiv (qft L)⁻¹
    (WithLp.toLp 2 fun x : ZMod L =>
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * φ * (x.val : ℂ)))

/-- Explicit amplitude of `|y⟩` in `qpePhaseState L φ`:
`L⁻¹ ∑_{x : ZMod L} exp(2πi x.val (φ - y.val / L))`. -/
theorem qpePhaseState_apply (L : ℕ) [NeZero L] (φ : ℝ) (y : ZMod L) :
    (qpePhaseState L φ).ofLp y =
      (L : ℂ)⁻¹ *
        ∑ x : ZMod L,
          Complex.exp (2 * π * Complex.I * (x.val : ℂ) * (φ - (y.val : ℂ) / (L : ℂ))) := by
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [qpePhaseState, unitaryEquiv_apply, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hinv : (((qft L)⁻¹ : unitaryGroup (ZMod L) ℂ) : Matrix (ZMod L) (ZMod L) ℂ) y x =
      star ((qft L : Matrix (ZMod L) (ZMod L) ℂ) x y) := by
    change (star (qft L : Matrix (ZMod L) (ZMod L) ℂ)) y x = _
    rfl
  rw [hinv, qft_apply_eq_exp, star_div₀, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  have hconj :
      (starRingEnd ℂ) (2 * π * Complex.I * (x.val : ℂ) * (y.val : ℂ) / (L : ℂ)) =
        -(2 * π * Complex.I * (x.val : ℂ) * (y.val : ℂ) / (L : ℂ)) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  rw [hconj, div_eq_mul_inv]
  have hsqrt :
      ((Real.sqrt L : ℂ))⁻¹ * (((Real.sqrt L)⁻¹ : ℝ) : ℂ) = (L : ℂ)⁻¹ := by
    rw [Complex.ofReal_inv, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg L)]
    push_cast; rfl
  calc
    Complex.exp (-(2 * π * Complex.I * ↑x.val * ↑y.val / ↑L)) * (↑√↑L)⁻¹ *
        (↑(√↑L)⁻¹ * Complex.exp (2 * π * Complex.I * ↑φ * ↑x.val))
        = ((Real.sqrt L : ℂ)⁻¹ * (((Real.sqrt L)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (-(2 * π * Complex.I * ↑x.val * ↑y.val / ↑L)) *
              Complex.exp (2 * π * Complex.I * ↑φ * ↑x.val)) := by ring
    _ = (L : ℂ)⁻¹ *
          Complex.exp (2 * π * Complex.I * (x.val : ℂ) * (φ - (y.val : ℂ) / (L : ℂ))) := by
        rw [hsqrt, ← Complex.exp_add]
        congr 2
        field_simp [hLne]
        ring

/-- Action of the full parallel QPE circuit on an eigenstate `ψ` of `U` with eigenvalue
`exp(2πi φ)`: produces `qpePhaseState L φ ⊗ ψ`. -/
theorem qpeCircuitState_of_eigenstate {L : ℕ} [NeZero L] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : unitaryGroup κ ℂ) {ψ : EuclideanSpace ℂ κ} {φ : ℝ}
    (hψ : ∀ k : ℕ, unitaryEquiv (U ^ k) ψ = Complex.exp (2 * π * Complex.I * (k : ℂ) * φ) • ψ) :
    qpeCircuitState L U ψ = tensorState (qpePhaseState L φ) ψ := by
  unfold qpeCircuitState
  -- Step 1: `(QFT_L ⊗ I)(|0⟩ ⊗ ψ) = (L^{-1/2} ∑_x |x⟩) ⊗ ψ`
  have hqft0 : unitaryEquiv (qft L) (ket (0 : ZMod L)) =
      ∑ x : ZMod L, (((Real.sqrt L)⁻¹ : ℝ) : ℂ) • ket x := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [ket_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qft_apply]
    simp
  rw [unitaryEquiv_onFirst_tensorState, hqft0]
  have htsum : tensorState (∑ x : ZMod L, (((Real.sqrt L)⁻¹ : ℝ) : ℂ) • ket x) ψ =
      ∑ x : ZMod L, (((Real.sqrt L)⁻¹ : ℝ) : ℂ) • tensorState (ket x) ψ := by
    ext ⟨y, j⟩
    simp [tensorState]
  rw [htsum, map_sum]
  simp_rw [map_smul, unitaryEquiv_controlledPow_tensorState, hψ, tensorState_smul_right, smul_smul]
  have hphase_vec :
      ∑ x : ZMod L,
        ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (x.val : ℂ) * φ)) •
          tensorState (ket x) ψ =
      tensorState
        (WithLp.toLp 2 fun x : ZMod L =>
          (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * φ * (x.val : ℂ))) ψ := by
    ext ⟨y, j⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      tensorState_apply, ket_apply]
    rw [Fintype.sum_eq_single y]
    · simp only [↓reduceIte]
      have hcomm :
          (2 * π * Complex.I * (y.val : ℂ) * φ) = (2 * π * Complex.I * φ * (y.val : ℂ)) := by
        ring
      rw [hcomm]; ring
    · intro x hx
      rw [ite_eq_right (Ne.symm hx), zero_mul, mul_zero]
  rw [hphase_vec, unitaryEquiv_onFirst_tensorState]
  rfl

/-! ### Squared Dirichlet / Fejér Kernel and the $4/\pi^2$ Lower Bound -/

/-- Single-eigenphase QPE measurement probability `P_L(φ; y) = |⟨y | qpePhaseState L φ⟩|^2`
(Appendix A.5, `main.tex:559`). -/
noncomputable def qpeKernelProb (L : ℕ) [NeZero L] (φ : ℝ) (y : ZMod L) : ℝ :=
  ‖(qpePhaseState L φ).ofLp y‖ ^ 2

/-- Nonnegativity of `qpeKernelProb`. -/
theorem qpeKernelProb_nonneg (L : ℕ) [NeZero L] (φ : ℝ) (y : ZMod L) :
    0 ≤ qpeKernelProb L φ y :=
  sq_nonneg _

/-- Exact identification with `TauCeti.fejerKernel`:
`P_L(φ; y) = L⁻¹ * TauCeti.fejerKernel L (φ - y.val / L)` (Appendix A.5, `main.tex:559`). -/
theorem qpeKernelProb_eq_fejerKernel (L : ℕ) [NeZero L] (φ : ℝ) (y : ZMod L) :
    qpeKernelProb L φ y =
      (L : ℝ)⁻¹ * TauCeti.fejerKernel (T := (1 : ℝ)) L ((φ - (y.val : ℝ) / (L : ℝ) : ℝ)) := by
  unfold qpeKernelProb
  rw [qpePhaseState_apply, TauCeti.fejerKernel_def, norm_mul, mul_pow, norm_inv,
    Complex.norm_natCast, sq ((L : ℝ)⁻¹), mul_assoc]
  have hsum :
      (∑ x : ZMod L,
          Complex.exp (2 * π * Complex.I * (x.val : ℂ) * (φ - (y.val : ℂ) / (L : ℂ)))) =
        ∑ j ∈ Finset.range L,
          fourier (T := (1 : ℝ)) (j : ℤ) ((φ - (y.val : ℝ) / (L : ℝ) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : ZMod L ≃ Fin L :=
      { toFun := fun x => ⟨x.val, x.val_lt⟩
        invFun := fun i => (i.val : ZMod L)
        left_inv := fun x => ZMod.natCast_zmod_val x
        right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [fourier_coe_apply]
    congr 1
    have hval : (e x).val = x.val := rfl
    rw [hval]
    push_cast
    ring
  rw [hsum]

/-- Squared modulus identity `‖exp(2πi θ) - 1‖ ^ 2 = 4 * sin(π θ) ^ 2`. -/
private lemma norm_exp_two_pi_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 4 * Real.sin (π * θ) ^ 2 := by
  have hexp : Complex.exp (2 * π * Complex.I * (θ : ℂ)) =
      ((Real.cos (2 * π * θ) : ℝ) : ℂ) + ((Real.sin (2 * π * θ) : ℝ) : ℂ) * Complex.I := by
    have harg : (2 * π * Complex.I * (θ : ℂ)) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
  have hcs := Real.cos_sq_add_sin_sq (2 * π * θ)
  have hdouble : Real.cos (2 * π * θ) = 1 - 2 * Real.sin (π * θ) ^ 2 := by
    have h2 : 2 * π * θ = 2 * (π * θ) := by ring
    rw [h2, Real.cos_two_mul']
    nlinarith [Real.cos_sq_add_sin_sq (π * θ)]
  nlinarith

/-- On-grid exact value of the QPE kernel: when `φ - y.val / L ∈ ℤ`, `qpeKernelProb L φ y = 1`. -/
theorem qpeKernelProb_eq_one_of_sub_int (L : ℕ) [NeZero L] {φ : ℝ} {y : ZMod L}
    (hint : ∃ k : ℤ, φ - (y.val : ℝ) / (L : ℝ) = k) :
    qpeKernelProb L φ y = 1 := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [qpeKernelProb_eq_fejerKernel]
  obtain ⟨k, hk⟩ := hint
  have hzero : ((φ - (y.val : ℝ) / (L : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [hk, QuotientAddGroup.eq_zero_iff]
    exact ⟨k, by simp⟩
  rw [hzero, TauCeti.fejerKernel_apply_zero, inv_mul_cancel₀ hLne]

/-- Closed-form squared Dirichlet/Fejér kernel formula for `qpeKernelProb` away from exact grid
alignment: when `φ - y.val / L ∉ ℤ`,
`qpeKernelProb L φ y = sin(π (L φ - y.val))^2 / (L^2 sin(π (φ - y.val / L))^2)`. -/
theorem qpeKernelProb_eq_sin_div (L : ℕ) [NeZero L] {φ : ℝ} {y : ZMod L}
    (hnot : ¬ ∃ k : ℤ, φ - (y.val : ℝ) / (L : ℝ) = k) :
    qpeKernelProb L φ y =
      Real.sin (π * ((L : ℝ) * φ - (y.val : ℝ))) ^ 2 /
        ((L : ℝ) ^ 2 * Real.sin (π * (φ - (y.val : ℝ) / (L : ℝ))) ^ 2) := by
  set θ : ℝ := φ - (y.val : ℝ) / (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  have hLθ : (L : ℝ) * θ = (L : ℝ) * φ - (y.val : ℝ) := by
    simp only [θ]; field_simp [hLne]
  rw [qpeKernelProb_eq_fejerKernel]
  have hfourier1 : fourier (T := (1 : ℝ)) 1 (θ : AddCircle (1 : ℝ)) =
      Complex.exp (2 * π * Complex.I * (θ : ℂ)) := by
    rw [fourier_coe_apply]; push_cast; ring_nf
  have hfourierL : fourier (T := (1 : ℝ)) (L : ℤ) (θ : AddCircle (1 : ℝ)) =
      Complex.exp (2 * π * Complex.I * ((L : ℝ) * θ : ℂ)) := by
    rw [fourier_coe_apply]; push_cast; ring_nf
  have hsin_ne : Real.sin (π * θ) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    apply hnot
    refine ⟨k, ?_⟩
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hnorm1 : ‖fourier (T := (1 : ℝ)) 1 (θ : AddCircle (1 : ℝ)) - 1‖ ^ 2 =
      4 * Real.sin (π * θ) ^ 2 := by
    rw [hfourier1]; exact norm_exp_two_pi_I_sub_one_sq θ
  have hnormL : ‖fourier (T := (1 : ℝ)) (L : ℤ) (θ : AddCircle (1 : ℝ)) - 1‖ ^ 2 =
      4 * Real.sin (π * ((L : ℝ) * θ)) ^ 2 := by
    rw [hfourierL]
    simpa using norm_exp_two_pi_I_sub_one_sq ((L : ℝ) * θ)
  have hmul := TauCeti.fejerKernel_mul_norm_sq (T := (1 : ℝ)) L (θ : AddCircle (1 : ℝ))
  rw [hnorm1, hnormL, hLθ] at hmul
  have hdenom_ne : 4 * Real.sin (π * θ) ^ 2 ≠ 0 := by positivity
  have hfej : TauCeti.fejerKernel (T := (1 : ℝ)) L (θ : AddCircle (1 : ℝ)) =
      (L : ℝ)⁻¹ * (4 * Real.sin (π * ((L : ℝ) * φ - (y.val : ℝ))) ^ 2) /
        (4 * Real.sin (π * θ) ^ 2) :=
    eq_div_of_mul_eq hdenom_ne hmul
  rw [hfej]
  field_simp [hLne, hsin_ne]

/-- **Universal `4 / π ^ 2` single-peak lower bound** (Appendix A.5, `main.tex:559-561`):
for any eigenphase `φ ∈ ℝ`, any grid size `L ≥ 1`, and any bin `y : ZMod L` with
`|(L : ℝ) * φ - y.val| ≤ 1 / 2`, the QPE kernel probability satisfies `4 / π ^ 2 ≤ P_L(φ; y)`. -/
theorem four_div_pi_sq_le_qpeKernelProb_of_abs_le_half {L : ℕ} [NeZero L] {φ : ℝ} {y : ZMod L}
    (hdist : |(L : ℝ) * φ - (y.val : ℝ)| ≤ 1 / 2) :
    4 / π ^ 2 ≤ qpeKernelProb L φ y := by
  have hpi_pos : 0 < π := Real.pi_pos
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  by_cases hint : ∃ k : ℤ, φ - (y.val : ℝ) / (L : ℝ) = k
  · rw [qpeKernelProb_eq_one_of_sub_int L hint, div_le_one (by positivity)]
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith
  · rw [qpeKernelProb_eq_sin_div L hint]
    set δ : ℝ := (L : ℝ) * φ - (y.val : ℝ)
    have hθ : φ - (y.val : ℝ) / (L : ℝ) = δ / (L : ℝ) := by
      simp only [δ]; field_simp [hLpos.ne']
    rw [hθ]
    have hδne : δ ≠ 0 := by
      intro h0
      apply hint
      exact ⟨0, by rw [hθ, h0, zero_div, Int.cast_zero]⟩
    have habs_pos : 0 < |δ| := abs_pos.mpr hδne
    -- Numerator lower bound: `2 * |δ| ≤ |sin(π δ)|` via `Real.mul_le_sin`
    have hnum : 2 * |δ| ≤ |Real.sin (π * δ)| := by
      have harg_nonneg : 0 ≤ π * |δ| := by positivity
      have harg_le : π * |δ| ≤ π / 2 := by nlinarith
      have hsin_ge := Real.mul_le_sin harg_nonneg harg_le
      have heq_sin : |Real.sin (π * δ)| = Real.sin (π * |δ|) := by
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · rw [abs_of_nonneg hδ0] at harg_le ⊢
          exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith))
        · rw [abs_of_neg hδ0, mul_neg, Real.sin_neg, abs_of_neg]
          have hpos : 0 < π * (-δ) := by nlinarith
          have hlt : π * (-δ) < π := by
            have : -δ ≤ 1 / 2 := by linarith [abs_of_neg hδ0]
            nlinarith
          have hspos := Real.sin_pos_of_pos_of_lt_pi hpos hlt
          rw [show π * δ = -(π * (-δ)) by ring, Real.sin_neg]
          linarith
      rw [heq_sin]
      have hsimp : 2 / π * (π * |δ|) = 2 * |δ| := by field_simp [hpi_pos.ne']
      linarith
    -- Denominator upper bound: `|sin(π δ / L)| ≤ π * |δ| / L`
    have hden : |Real.sin (π * (δ / (L : ℝ)))| ≤ π * |δ| / (L : ℝ) := by
      calc
        |Real.sin (π * (δ / (L : ℝ)))| ≤ |π * (δ / (L : ℝ))| := Real.abs_sin_le_abs
        _ = π * |δ| / (L : ℝ) := by
          rw [abs_mul, abs_div, abs_of_pos hpi_pos, abs_of_pos hLpos]; ring
    have hsin_den_pos : 0 < Real.sin (π * (δ / (L : ℝ))) ^ 2 := by
      have hsin_ne : Real.sin (π * (δ / (L : ℝ))) ≠ 0 := by
        intro h0
        rw [Real.sin_eq_zero_iff] at h0
        obtain ⟨k, hk⟩ := h0
        apply hint
        exact ⟨k, by rw [hθ]; exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)⟩
      positivity
    have hnum_sq : (2 * |δ|) ^ 2 ≤ Real.sin (π * δ) ^ 2 := by
      have h0 : 0 ≤ 2 * |δ| := by positivity
      exact sq_le_sq.mpr (by rw [abs_of_nonneg h0]; exact hnum)
    have hden_sq : Real.sin (π * (δ / (L : ℝ))) ^ 2 ≤ (π * |δ| / (L : ℝ)) ^ 2 := by
      have h0 : 0 ≤ π * |δ| / (L : ℝ) := by positivity
      exact sq_le_sq.mpr (by rw [abs_of_nonneg h0]; exact hden)
    have hden_mul : (L : ℝ) ^ 2 * Real.sin (π * (δ / (L : ℝ))) ^ 2 ≤ π ^ 2 * |δ| ^ 2 := by
      calc
        (L : ℝ) ^ 2 * Real.sin (π * (δ / (L : ℝ))) ^ 2
            ≤ (L : ℝ) ^ 2 * (π * |δ| / (L : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hden_sq (by positivity)
        _ = π ^ 2 * |δ| ^ 2 := by field_simp [hLpos.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      4 * ((L : ℝ) ^ 2 * Real.sin (π * (δ / (L : ℝ))) ^ 2)
          ≤ 4 * (π ^ 2 * |δ| ^ 2) := mul_le_mul_of_nonneg_left hden_mul (by norm_num)
      _ = π ^ 2 * (2 * |δ|) ^ 2 := by ring
      _ ≤ π ^ 2 * Real.sin (π * δ) ^ 2 := mul_le_mul_of_nonneg_left hnum_sq (by positivity)
      _ = Real.sin (π * δ) ^ 2 * π ^ 2 := by ring

/-! ### Ideal QPE Distribution for Shor's Order Finding (Appendix A.5) -/

/-- The two-register ideal QPE state for Shor's order-finding unitary `modMulUnitary N n a`
initialized in `|0⟩ ⊗ |1⟩` (Appendix A.5, `main.tex:559`). -/
noncomputable def qpeOrderFindingState (N n a L : ℕ) [NeZero L] (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) : EuclideanSpace ℂ (ZMod L × Fin (2 ^ n)) :=
  qpeCircuitState L (modMulUnitary N n a hN ha) (ket (⟨1, by omega⟩ : Fin (2 ^ n)))

/-- Marginal probability of observing phase-register outcome `y : ZMod L` in `qpeOrderFindingState`,
obtained by summing `|ψ(y, x)|^2` over all target-register basis states `x : Fin (2 ^ n)`. -/
noncomputable def qpeOrderFindingProb (N n a L : ℕ) [NeZero L] (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) (y : ZMod L) : ℝ :=
  ∑ x : Fin (2 ^ n), ‖(qpeOrderFindingState N n a L hN2 hN ha).ofLp (y, x)‖ ^ 2

/-- Probability that ideal QPE lands inside a subset `A ⊆ ZMod L` of phase outcomes. -/
noncomputable def qpeOrderFindingSetProb (N n a L : ℕ) [NeZero L] (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) (A : Finset (ZMod L)) : ℝ :=
  ∑ y ∈ A, qpeOrderFindingProb N n a L hN2 hN ha y

/-- **Uniform mixture over `r` eigenphases** (Appendix A.5, `main.tex:559`):
the marginal QPE phase-register outcome distribution on `|0⟩ ⊗ |1⟩` is the exact uniform mixture
`r⁻¹ ∑_{s=0}^{r-1} P_L(s / r; y)` of the `r` squared Dirichlet/Fejér kernels. -/
theorem qpeOrderFindingProb_eq_avg (N n a L : ℕ) [NeZero L] (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) (y : ZMod L) :
    qpeOrderFindingProb N n a L hN2 hN ha y =
      ((orderOf (a : ZMod N) : ℝ))⁻¹ *
        ∑ s : Fin (orderOf (a : ZMod N)),
          qpeKernelProb L ((s.val : ℝ) / (orderOf (a : ZMod N) : ℝ)) y := by
  let r := orderOf (a : ZMod N)
  have hr : 0 < r := orderOf_zmod_pos hN2 ha
  have hstate :
      qpeOrderFindingState N n a L hN2 hN ha =
        (((Real.sqrt r)⁻¹ : ℝ) : ℂ) •
          ∑ s : Fin r,
            tensorState (qpePhaseState L ((s.val : ℝ) / (r : ℝ)))
              (modMulEigenstate N n a hN2 hN s) := by
    unfold qpeOrderFindingState qpeCircuitState
    rw [ket_one_eq_sum_modMulEigenstate hN2 hN ha, tensorState_smul_right, tensorState_sum_right,
      map_smul, map_smul, map_smul, map_sum, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    exact qpeCircuitState_of_eigenstate (modMulUnitary N n a hN ha) (fun k => by
      have h := unitaryEquiv_modMulUnitary_pow_eigenstate hN2 hN ha k s
      convert h using 3
      dsimp only [r]
      push_cast; ring)
  -- For fixed `y`, slice the target-register vector `v_y = r^{-1/2} ∑_s α_s |u_s⟩`.
  let v : EuclideanSpace ℂ (Fin (2 ^ n)) :=
    (((Real.sqrt r)⁻¹ : ℝ) : ℂ) •
      ∑ s : Fin r,
        ((qpePhaseState L ((s.val : ℝ) / (r : ℝ))).ofLp y) •
          modMulEigenstate N n a hN2 hN s
  have hv_apply : ∀ x : Fin (2 ^ n),
      (qpeOrderFindingState N n a L hN2 hN ha).ofLp (y, x) = v.ofLp x := fun x => by
    rw [hstate]
    simp [v, tensorState_apply]
  have hnorm_sq : qpeOrderFindingProb N n a L hN2 hN ha y = ‖v‖ ^ 2 := by
    unfold qpeOrderFindingProb
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun x _ => by rw [hv_apply x]
  rw [hnorm_sq]
  have horth := modMulEigenstate_orthonormal hN2 hN ha
  have hsum_norm :
      ‖∑ s : Fin r,
          ((qpePhaseState L ((s.val : ℝ) / (r : ℝ))).ofLp y) •
            modMulEigenstate N n a hN2 hN s‖ ^ 2 =
        ∑ s : Fin r, ‖(qpePhaseState L ((s.val : ℝ) / (r : ℝ))).ofLp y‖ ^ 2 := by
    have hinner := @inner_self_eq_norm_sq ℂ _ _ _ _
      (∑ s : Fin r,
        ((qpePhaseState L ((s.val : ℝ) / (r : ℝ))).ofLp y) •
          modMulEigenstate N n a hN2 hN s)
    rw [horth.inner_sum] at hinner
    rw [← hinner, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [RCLike.conj_mul, ← map_pow, RCLike.ofReal_re]
  rw [show v = (((Real.sqrt r)⁻¹ : ℝ) : ℂ) • _ from rfl, norm_smul, mul_pow, hsum_norm]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg r)]
  rfl

/-- **Ideal QPE acceptance mass lower bound** (Appendix A.5, eq. `eq:ideal_mass`, `main.tex:561`):
whenever `N ≥ 2`, `gcd(a, N) = 1`, `N ≤ 2 ^ n`, and the phase register satisfies
`t ≥ 2 * ⌈log₂ N⌉₊` (eq. `eq:t_choice`, `L = 2 ^ t`), the probability of landing inside the
continued-fraction acceptance set `𝒜_N` is at least `4 / π ^ 2` (independent of `N`), and strictly
greater than `0.405`. -/
theorem ideal_qpe_acceptance_prob_ge {N n a t : ℕ} (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n)
    (ha : Nat.Coprime a N) (ht : 2 * ⌈Real.logb 2 (N : ℝ)⌉₊ ≤ t) :
    (4 / π ^ 2 ≤ qpeOrderFindingSetProb N n a (2 ^ t) hN2 hN ha
        (cfAcceptanceSet (2 ^ t) (orderOf (a : ZMod N)))) ∧
      ((405 : ℝ) / 1000 < qpeOrderFindingSetProb N n a (2 ^ t) hN2 hN ha
        (cfAcceptanceSet (2 ^ t) (orderOf (a : ZMod N)))) := by
  let L := 2 ^ t
  let r := orderOf (a : ZMod N)
  have hrpos : 0 < r := orderOf_zmod_pos hN2 ha
  have hrlt : r < N := orderOf_zmod_lt hN2 ha
  have hNsq : N ^ 2 ≤ L := sq_le_two_pow_of_two_mul_ceil_logb_le hN2 ht
  have hr2lt : r ^ 2 < L := lt_of_lt_of_le (Nat.pow_lt_pow_left hrlt (by norm_num)) hNsq
  have hmain : 4 / π ^ 2 ≤ qpeOrderFindingSetProb N n a L hN2 hN ha (cfAcceptanceSet L r) := by
    unfold qpeOrderFindingSetProb
    simp_rw [qpeOrderFindingProb_eq_avg]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpeak : ∀ s : Fin r,
        4 / π ^ 2 ≤ ∑ y ∈ cfAcceptanceSet L r, qpeKernelProb L ((s.val : ℝ) / (r : ℝ)) y := by
      intro s
      have hnear := nearestInt_mem_cfWindow_of_sq_lt (L := L) (r := r) (s := s.val)
        hrpos hr2lt s.isLt
      set y₀ : ℕ := (round ((s.val : ℝ) * (L : ℝ) / (r : ℝ))).toNat
      have hy₀_lt : y₀ < L := hnear.1
      have hy₀_mem : (y₀ : ZMod L) ∈ cfAcceptanceSet L r := hnear.2.2
      have hround_nonneg : 0 ≤ round ((s.val : ℝ) * (L : ℝ) / (r : ℝ)) := by
        have hnonneg : (0 : ℝ) ≤ (s.val : ℝ) * (L : ℝ) / (r : ℝ) := by positivity
        have h1 := (abs_le.mp (abs_sub_round ((s.val : ℝ) * (L : ℝ) / (r : ℝ)))).2
        have hgt : ((-1 : ℤ) : ℝ) < (round ((s.val : ℝ) * (L : ℝ) / (r : ℝ)) : ℝ) := by
          push_cast; linarith
        have hgtZ : (-1 : ℤ) < round ((s.val : ℝ) * (L : ℝ) / (r : ℝ)) := Int.cast_lt.mp hgt
        omega
      have hy₀_cast : (y₀ : ℝ) = (round ((s.val : ℝ) * (L : ℝ) / (r : ℝ)) : ℝ) := by
        have h1 : ((round ((s.val : ℝ) * (L : ℝ) / (r : ℝ))).toNat : ℤ) =
            round ((s.val : ℝ) * (L : ℝ) / (r : ℝ)) := Int.toNat_of_nonneg hround_nonneg
        dsimp only [y₀]
        exact_mod_cast h1
      have hdist : |(L : ℝ) * ((s.val : ℝ) / (r : ℝ)) - ((y₀ : ZMod L).val : ℝ)| ≤ 1 / 2 := by
        rw [ZMod.val_natCast_of_lt hy₀_lt, hy₀_cast,
          show (L : ℝ) * ((s.val : ℝ) / (r : ℝ)) = (s.val : ℝ) * (L : ℝ) / (r : ℝ) by ring]
        exact abs_sub_round _
      calc
        4 / π ^ 2 ≤ qpeKernelProb L ((s.val : ℝ) / (r : ℝ)) (y₀ : ZMod L) :=
          four_div_pi_sq_le_qpeKernelProb_of_abs_le_half hdist
        _ ≤ ∑ y ∈ cfAcceptanceSet L r, qpeKernelProb L ((s.val : ℝ) / (r : ℝ)) y :=
          Finset.single_le_sum (fun y _ => qpeKernelProb_nonneg L _ y) hy₀_mem
    have hsum_ge : (r : ℝ) * (4 / π ^ 2) ≤
        ∑ s : Fin r, ∑ y ∈ cfAcceptanceSet L r, qpeKernelProb L ((s.val : ℝ) / (r : ℝ)) y := by
      calc
        (r : ℝ) * (4 / π ^ 2) = ∑ _s : Fin r, (4 / π ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ s : Fin r, ∑ y ∈ cfAcceptanceSet L r, qpeKernelProb L ((s.val : ℝ) / (r : ℝ)) y :=
          Finset.sum_le_sum fun s _ => hpeak s
    have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrpos
    calc
      4 / π ^ 2 = (r : ℝ)⁻¹ * ((r : ℝ) * (4 / π ^ 2)) := by field_simp [hrR.ne']
      _ ≤ (r : ℝ)⁻¹ *
            ∑ s : Fin r, ∑ y ∈ cfAcceptanceSet L r, qpeKernelProb L ((s.val : ℝ) / (r : ℝ)) y :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  refine ⟨hmain, lt_of_lt_of_le ?_ hmain⟩
  -- `0.405 < 4 / π ^ 2` since `π < 3.1416`, so `π ^ 2 < 9.87 < 4 / 0.405 = 9.8765...`
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < π := Real.pi_pos
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- Per-run factoring success probability `p_succ(N) = Pr_QPE(𝒜_N) * ν_N`
(Appendix A.2 eq. `eq:psucc_factor`, `main.tex:500`). -/
noncomputable def idealPerRunSuccessProb (N n a L : ℕ) [NeZero N] [NeZero L]
    (hN2 : 2 ≤ N) (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N) : ℝ :=
  qpeOrderFindingSetProb N n a L hN2 hN ha (cfAcceptanceSet L (orderOf (a : ZMod N))) *
    classicalStepProb N

/-- Any natural number with at least two distinct prime factors satisfies `2 ≤ N`. -/
theorem two_le_of_two_le_primeFactors {N : ℕ} (hm : 2 ≤ N.primeFactors.card) : 2 ≤ N := by
  match N with
  | 0 => simp at hm
  | 1 => simp at hm
  | _ + 2 => omega

/-- **Ideal Shor constant per-run success probability** (Appendix A.5, eq. `eq:psucc_constant`,
`main.tex:565`): for any odd composite `N` with at least two distinct prime factors, any coprime
base `a`, and `t ≥ 2 * ⌈log₂ N⌉₊`, `p_succ(N) ≥ (4 / π ^ 2) * ν_N ≥ 2 / π ^ 2 > 0`. -/
theorem ideal_shor_perRunSuccess_ge {N n a t : ℕ} (hodd : Odd N) (hm : 2 ≤ N.primeFactors.card)
    (hN : N ≤ 2 ^ n) (ha : Nat.Coprime a N) (ht : 2 * ⌈Real.logb 2 (N : ℝ)⌉₊ ≤ t) :
    have : NeZero N :=
      ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (two_le_of_two_le_primeFactors hm))⟩
    (4 / π ^ 2) * classicalStepProb N ≤
        idealPerRunSuccessProb N n a (2 ^ t) (two_le_of_two_le_primeFactors hm) hN ha ∧
      2 / π ^ 2 ≤
        idealPerRunSuccessProb N n a (2 ^ t) (two_le_of_two_le_primeFactors hm) hN ha := by
  have hN2 : 2 ≤ N := two_le_of_two_le_primeFactors hm
  have : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hN2)⟩
  have hqpe := (ideal_qpe_acceptance_prob_ge hN2 hN ha ht).1
  have hcls := classicalStepProb_ge_half hodd hm
  have hstep1 : (4 / π ^ 2) * classicalStepProb N ≤
      idealPerRunSuccessProb N n a (2 ^ t) hN2 hN ha := by
    unfold idealPerRunSuccessProb
    exact mul_le_mul_of_nonneg_right hqpe (classicalStepProb_nonneg N)
  refine ⟨hstep1, le_trans ?_ hstep1⟩
  have hpi_sq : 0 < π ^ 2 := by positivity
  calc
    2 / π ^ 2 = (4 / π ^ 2) * (1 / 2) := by ring
    _ ≤ (4 / π ^ 2) * classicalStepProb N := mul_le_mul_of_nonneg_left hcls (by positivity)

/-- Concrete non-vacuity witness for `ideal_qpe_acceptance_prob_ge` and
`ideal_shor_perRunSuccess_ge` on the paper's benchmark instance `N = 15, n = 4, a = 7, t = 8`
(with `L = 2 ^ 8 = 256 ≥ 15 ^ 2 = 225`, Section 4.3). -/
theorem ideal_shor_perRunSuccess_N15 :
    (4 / π ^ 2 ≤ qpeOrderFindingSetProb 15 4 7 (2 ^ 8) (by decide) (by decide) (by decide)
        (cfAcceptanceSet (2 ^ 8) (orderOf (7 : ZMod 15)))) ∧
      (2 / π ^ 2 ≤ idealPerRunSuccessProb 15 4 7 (2 ^ 8) (by decide) (by decide) (by decide)) := by
  have hodd : Odd 15 := ⟨7, by omega⟩
  have hm : 2 ≤ (15 : ℕ).primeFactors.card := by
    have h3 : 3 ∈ (15 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have h5 : 5 ∈ (15 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
    have hsub : ({3, 5} : Finset ℕ) ⊆ (15 : ℕ).primeFactors := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    exact le_trans (by decide) (Finset.card_le_card hsub)
  have ht : 2 * ⌈Real.logb 2 (15 : ℝ)⌉₊ ≤ 8 := by
    have hlog : Real.logb 2 (15 : ℝ) ≤ (4 : ℕ) := by
      have h16 : (15 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      calc
        Real.logb 2 (15 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) h16
        _ = (4 : ℕ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hceil : ⌈Real.logb 2 (15 : ℝ)⌉₊ ≤ 4 := Nat.ceil_le.mpr hlog
    omega
  exact ⟨(ideal_qpe_acceptance_prob_ge (by decide) (by decide) (by decide) ht).1,
    (ideal_shor_perRunSuccess_ge hodd hm (by decide) (by decide) ht).2⟩

end Papers.arxiv_2512_15330
