module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17061.LocalTomography

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Zero-Relative-Phase Pure States and Strict Informational Completeness

This module formalizes strict informational completeness of the two local measurement bases
$\{|i\rangle\}$ and $\{H^{\otimes n}|i\rangle\}$ for zero-relative-phase $n$-qubit pure states
from Feng et al. (`arXiv:2501.17061v1`), proved under standard Lean axioms:

1. **Hadamard two-basis scheme**: defines the $n$-qubit Hadamard orthonormal measurement basis
   `hadamardBasis` and the two-basis family `hadamardTwoBases`.
2. **Nonnegative-real and zero-relative-phase pure states**: defines `IsNonnegRealState`,
   `nonnegRealPureStates`, `IsZeroRelPhaseState`, and `zeroRelPhasePureStates`, along with
   positive and negative separation witnesses on `QubitSpace 2`.
3. **Strict informational completeness**: proves
   `hadamardTwoBases_isStrictlyInfoCompleteWrt_zeroRelPhasePureStates` and
   `hadamardTwoBases_isStrictlyInfoCompleteWrt_nonnegRealPureStates`, showing that no distinct
   pure state (including transcendental pure states) can reproduce the two-basis outcomes of a
   zero-relative-phase pure state.
4. **Canonical multi-qubit state families**: defines `bitWeight` and `dickeState` and proves that
   GHZ states, W states, and Dicke states $|D^n_k\rangle$ ($k \le n$) belong to
   `nonnegRealPureStates`.

## Main declarations

- `Papers.arxiv_2501_17061.hadamardBasis`,
  `Papers.arxiv_2501_17061.hadamardTwoBases`: computational and Hadamard measurement bases.
- `Papers.arxiv_2501_17061.IsNonnegRealState`,
  `Papers.arxiv_2501_17061.nonnegRealPureStates`,
  `Papers.arxiv_2501_17061.IsZeroRelPhaseState`,
  `Papers.arxiv_2501_17061.zeroRelPhasePureStates`: nonnegative-real and zero-relative-phase
  pure state sets $\Lambda$.
- `Papers.arxiv_2501_17061.hadamardTwoBases_isStrictlyInfoCompleteWrt_zeroRelPhasePureStates`,
  `Papers.arxiv_2501_17061.hadamardTwoBases_isStrictlyInfoCompleteWrt_nonnegRealPureStates`:
  strict informational completeness with respect to all pure states $\mathbb{P}$.
- `Papers.arxiv_2501_17061.ghzState_mem_nonnegRealPureStates`,
  `Papers.arxiv_2501_17061.wState_mem_nonnegRealPureStates`,
  `Papers.arxiv_2501_17061.bitWeight`,
  `Papers.arxiv_2501_17061.dickeState`,
  `Papers.arxiv_2501_17061.dickeState_mem_nonnegRealPureStates`: membership of GHZ, W, and
  Dicke states in `nonnegRealPureStates`.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Section II (`\label{thm:zero-phase}`, lines 585–603) and Methods (`\label{thm:zero-phase}`,
    lines 1130–1151): `hadamardBasis`, `hadamardTwoBases`, `IsNonnegRealState`,
    `IsZeroRelPhaseState`, `hadamardTwoBases_isStrictlyInfoCompleteWrt_zeroRelPhasePureStates`,
    `ghzState_mem_nonnegRealPureStates`, `wState_mem_nonnegRealPureStates`, `dickeState`,
    `dickeState_mem_nonnegRealPureStates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_17061

open scoped BigOperators InnerProductSpace

section ZeroPhaseStrictCompleteness

/-- The $n$-qubit Hadamard orthonormal measurement basis $\{H^{\otimes n} |j\rangle\}$. -/
noncomputable def hadamardBasis (n : ℕ) :
    OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n) :=
  unitaryBasis (stdBasis (Fin n → Bool)) (hadamardTensorEquiv n)

/-- Definitional expansion of `hadamardBasis`. -/
lemma hadamardBasis_def (n : ℕ) :
    hadamardBasis n = unitaryBasis (stdBasis (Fin n → Bool)) (hadamardTensorEquiv n) := rfl

/-- Evaluation of the $j$-th vector of `hadamardBasis n`. -/
@[simp, grind =]
lemma hadamardBasis_apply (n : ℕ) (j : Fin n → Bool) :
    hadamardBasis n j = hadamardTensorEquiv n (stdBasis (Fin n → Bool) j) := rfl

/-- The two-local-measurement-bases family $(\{|i\rangle\}, \{H^{\otimes n}|i\rangle\})$ for
zero-relative-phase pure states. -/
noncomputable def hadamardTwoBases (n : ℕ) :
    Fin 2 → OrthonormalBasis (Fin n → Bool) ℂ (QuantumInformation.QubitSpace n)
  | 0 => stdBasis (Fin n → Bool)
  | 1 => hadamardBasis n

/-- Definitional expansion of `hadamardTwoBases`. -/
lemma hadamardTwoBases_def (n : ℕ) :
    hadamardTwoBases n = ![stdBasis (Fin n → Bool), hadamardBasis n] := by
  ext k; fin_cases k <;> rfl

/-- The first measurement basis of `hadamardTwoBases n` is the computational basis. -/
@[simp, grind =]
lemma hadamardTwoBases_zero (n : ℕ) :
    hadamardTwoBases n 0 = stdBasis (Fin n → Bool) := rfl

/-- The second measurement basis of `hadamardTwoBases n` is the Hadamard basis. -/
@[simp, grind =]
lemma hadamardTwoBases_one (n : ℕ) :
    hadamardTwoBases n 1 = hadamardBasis n := rfl

/-- A vector $\psi \in \ell^2(\iota, \mathbb{C})$ has nonnegative real computational-basis
amplitudes if $\mathrm{Im}(\psi_k) = 0$ and $0 \le \mathrm{Re}(\psi_k)$ for all $k$. -/
def IsNonnegRealState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ k, (ψ.ofLp k).im = 0 ∧ 0 ≤ (ψ.ofLp k).re

/-- Definitional unfolding of `IsNonnegRealState`. -/
lemma isNonnegRealState_def {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    IsNonnegRealState ψ ↔ ∀ k, (ψ.ofLp k).im = 0 ∧ 0 ≤ (ψ.ofLp k).re := Iff.rfl

/-- Coordinate characterization of `IsNonnegRealState`. -/
@[simp, grind =]
lemma isNonnegRealState_iff {ι : Type*} (ψ : EuclideanSpace ℂ ι) :
    IsNonnegRealState ψ ↔ ∀ k, (ψ.ofLp k).im = 0 ∧ 0 ≤ (ψ.ofLp k).re := Iff.rfl

/-- The set of normalized pure states with nonnegative real computational-basis amplitudes. -/
def nonnegRealPureStates (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℂ ι) :=
  {ψ | IsPureState ψ ∧ IsNonnegRealState ψ}

/-- Definitional unfolding of `nonnegRealPureStates`. -/
lemma nonnegRealPureStates_def (ι : Type*) [Fintype ι] :
    nonnegRealPureStates ι = {ψ | IsPureState ψ ∧ IsNonnegRealState ψ} := rfl

/-- Membership characterization for `nonnegRealPureStates`. -/
@[simp, grind =]
lemma mem_nonnegRealPureStates_iff {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ nonnegRealPureStates ι ↔ IsPureState ψ ∧ IsNonnegRealState ψ := Iff.rfl

/-- A state vector $\psi$ has zero relative phase if it is global-phase equivalent to a vector
with nonnegative real computational-basis amplitudes. -/
def IsZeroRelPhaseState {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∃ ψ₀, GlobalPhaseEquiv ψ ψ₀ ∧ IsNonnegRealState ψ₀

/-- Definitional unfolding of `IsZeroRelPhaseState`. -/
lemma isZeroRelPhaseState_def {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    IsZeroRelPhaseState ψ ↔ ∃ ψ₀, GlobalPhaseEquiv ψ ψ₀ ∧ IsNonnegRealState ψ₀ := Iff.rfl

/-- Characterization of `IsZeroRelPhaseState`. -/
@[simp, grind =]
lemma isZeroRelPhaseState_iff {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    IsZeroRelPhaseState ψ ↔ ∃ ψ₀, GlobalPhaseEquiv ψ ψ₀ ∧ IsNonnegRealState ψ₀ := Iff.rfl

/-- Every state with nonnegative real amplitudes has zero relative phase. -/
lemma isZeroRelPhaseState_of_isNonnegRealState {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℂ ι} (h : IsNonnegRealState ψ) : IsZeroRelPhaseState ψ :=
  ⟨ψ, globalPhaseEquiv_refl ψ, h⟩

/-- Global phase equivalence preserves and reflects `IsZeroRelPhaseState`. -/
lemma GlobalPhaseEquiv.isZeroRelPhaseState_iff {ι : Type*} [Fintype ι]
    {ψ₁ ψ₂ : EuclideanSpace ℂ ι} (h : GlobalPhaseEquiv ψ₁ ψ₂) :
    IsZeroRelPhaseState ψ₁ ↔ IsZeroRelPhaseState ψ₂ :=
  ⟨fun ⟨ψ₀, h10, hnn⟩ ↦ ⟨ψ₀, globalPhaseEquiv_trans (globalPhaseEquiv_symm h) h10, hnn⟩,
   fun ⟨ψ₀, h20, hnn⟩ ↦ ⟨ψ₀, globalPhaseEquiv_trans h h20, hnn⟩⟩

/-- The set $\Lambda$ of normalized pure states with zero relative phase. -/
def zeroRelPhasePureStates (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℂ ι) :=
  {ψ | IsPureState ψ ∧ IsZeroRelPhaseState ψ}

/-- Definitional unfolding of `zeroRelPhasePureStates`. -/
lemma zeroRelPhasePureStates_def (ι : Type*) [Fintype ι] :
    zeroRelPhasePureStates ι = {ψ | IsPureState ψ ∧ IsZeroRelPhaseState ψ} := rfl

/-- Membership characterization for `zeroRelPhasePureStates`. -/
@[simp, grind =]
lemma mem_zeroRelPhasePureStates_iff {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ zeroRelPhasePureStates ι ↔ IsPureState ψ ∧ IsZeroRelPhaseState ψ := Iff.rfl

/-- Every normalized nonnegative-real pure state belongs to `zeroRelPhasePureStates`. -/
lemma nonnegRealPureStates_subset_zeroRelPhasePureStates (ι : Type*) [Fintype ι] :
    nonnegRealPureStates ι ⊆ zeroRelPhasePureStates ι :=
  fun _ ⟨hp, hnn⟩ ↦ ⟨hp, isZeroRelPhaseState_of_isNonnegRealState hnn⟩

private lemma norm_eq_one_of_sq {H : Type*} [SeminormedAddCommGroup H] {x : H}
    (hx : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

private lemma ghz_bell_isPureState (n : ℕ) [NeZero n] (φ : ℝ) :
    IsPureState (ghzLikeState n (1 / Real.sqrt 2) (1 / Real.sqrt 2) φ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [isPureState_iff]
  apply norm_eq_one_of_sq
  rw [EuclideanSpace.norm_sq_eq]
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  have hterm : ∀ x : Fin n → Bool,
      ‖(ghzLikeState n (1 / Real.sqrt 2) (1 / Real.sqrt 2) φ).ofLp x‖ ^ 2 =
        if x = x₀ then 1 / 2 else if x = x₁ then 1 / 2 else 0 := by
    intro x
    by_cases hx0 : x = x₀
    · subst hx0; rw [ghzLikeState_apply_false hn]
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · by_cases hx1 : x = x₁
      · subst hx1; rw [ghzLikeState_apply_true hn]
        have hif : (if x₁ = x₀ then (1 / 2 : ℝ) else if x₁ = x₁ then 1 / 2 else 0) = 1 / 2 := by
          simp [hxne.symm]
        rw [hif, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I (φ : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]
        have hif : (if x = x₀ then (1 / 2 : ℝ) else if x = x₁ then 1 / 2 else 0) = 0 := by
          simp [hx0, hx1]
        rw [hif, norm_zero, zero_pow two_ne_zero]
  have hsum2 :
      (∑ x : Fin n → Bool, if x = x₀ then (1 / 2 : ℝ) else if x = x₁ then 1 / 2 else 0) =
        (∑ x : Fin n → Bool, if x = x₀ then (1 / 2 : ℝ) else 0) +
          (∑ x : Fin n → Bool, if x = x₁ then (1 / 2 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : x = x₀
    · subst hx0; simp [hxne]
    · simp [hx0]
  simp only [hterm, hsum2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Non-vacuity witness: on the 2-qubit space `QubitSpace 2`, there exists a pure state with zero
relative phase (the Bell state $(|00\rangle + |11\rangle)/\sqrt{2}$). -/
lemma exists_isZeroRelPhaseState_qubit_two :
    ∃ ψ : QuantumInformation.QubitSpace 2, ψ ∈ zeroRelPhasePureStates (Fin 2 → Bool) := by
  refine ⟨ghzLikeState 2 (1 / Real.sqrt 2) (1 / Real.sqrt 2) 0, ghz_bell_isPureState 2 0,
    isZeroRelPhaseState_of_isNonnegRealState fun x ↦ ?_⟩
  by_cases hx0 : x = fun _ ↦ false
  · subst hx0; rw [ghzLikeState_apply_false (by decide)]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  · by_cases hx1 : x = fun _ ↦ true
    · subst hx1; rw [ghzLikeState_apply_true (by decide)]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
    · rw [ghzLikeState_apply_of_ne 2 _ _ _ hx0 hx1]
      simp

/-- Non-tautology witness: on `QubitSpace 2`, the state $(|00\rangle + i|11\rangle)/\sqrt{2}$ is
a pure state that does not have zero relative phase. -/
lemma exists_not_isZeroRelPhaseState_qubit_two :
    ∃ ψ : QuantumInformation.QubitSpace 2,
      IsPureState ψ ∧ ψ ∉ zeroRelPhasePureStates (Fin 2 → Bool) := by
  let ψ := ghzLikeState 2 (1 / Real.sqrt 2) (1 / Real.sqrt 2) (Real.pi / 2)
  refine ⟨ψ, ghz_bell_isPureState 2 (Real.pi / 2), ?_⟩
  rintro ⟨_, ⟨ψ₀, ⟨θ, rfl⟩, hnn⟩⟩
  have hx0 : ψ.ofLp (fun _ ↦ false) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    ghzLikeState_apply_false (by decide) _ _ _
  have hx1 : ψ.ofLp (fun _ ↦ true) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    rw [ghzLikeState_apply_true (by decide)]
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    rw [hexp]
  have hc0 := hnn (fun _ ↦ false)
  have hc1 := hnn (fun _ ↦ true)
  simp only [PiLp.smul_apply, smul_eq_mul, hx0, hx1] at hc0 hc1
  have hr_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hcos : Real.cos θ = (Complex.exp (Complex.I * (θ : ℂ))).re := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsin : Real.sin θ = (Complex.exp (Complex.I * (θ : ℂ))).im := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him0 : (1 / Real.sqrt 2) * Real.sin θ = 0 := by
    rw [hsin, mul_comm]
    have h0 := hc0.1
    simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add] at h0
    exact h0
  have him1 : (1 / Real.sqrt 2) * Real.cos θ = 0 := by
    rw [hcos, mul_comm]
    have h1 := hc1.1
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h1
    exact h1
  have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp him0).resolve_left hr_pos.ne'
  have hcos0 : Real.cos θ = 0 := (mul_eq_zero.mp him1).resolve_left hr_pos.ne'
  have hsq := Real.sin_sq_add_cos_sq θ
  rw [hsin0, hcos0] at hsq
  norm_num at hsq

private lemma complex_im_eq_zero_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z.im = 0 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [← h] at hsq
  exact sq_eq_zero_iff.mp (by linarith)

private lemma hadamardBasis_zero_prob_eq {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    basisProb (hadamardBasis n) ψ (fun _ ↦ false) =
      (1 / (2 ^ n : ℝ)) * ‖∑ x : Fin n → Bool, ψ.ofLp x‖ ^ 2 := by
  rw [hadamardBasis_def, basisProb_unitaryBasis, hadamardTensorEquiv_symm,
    hadamardTensorEquiv_apply, stdBasis_def, EuclideanSpace.basisFun_inner,
    hadamardTensorLinearMap_apply, norm_mul, mul_pow]
  have hpref : ‖((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 / (2 ^ n : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hsum : (∑ y : Fin n → Bool, ((-1 : ℂ) ^ bitDot (fun _ ↦ false) y) * ψ.ofLp y) =
      ∑ y : Fin n → Bool, ψ.ofLp y :=
    Finset.sum_congr rfl fun y _ ↦ by simp [bitDot_apply]
  rw [hpref, hsum]

/-- **Strict Informational Completeness for Zero-Relative-Phase Pure States**:
any zero-relative-phase pure state $\psi_1 \in \Lambda$ is uniquely determined (up to global
phase) among **all** pure states $\mathbb{P}$ (including transcendental states) by the two local
measurement bases $\{|i\rangle\}$ and $\{H^{\otimes n}|i\rangle\}$. -/
theorem hadamardTwoBases_isStrictlyInfoCompleteWrt_zeroRelPhasePureStates (n : ℕ) :
    IsStrictlyInfoCompleteWrt (hadamardTwoBases n) (zeroRelPhasePureStates (Fin n → Bool))
      (pureStates (Fin n → Bool)) := by
  intro ψ₁ hψ₁ ψ₂ _ hsame
  obtain ⟨hψ₁_pure, ⟨ψ₀, heq₁₀, hnn⟩⟩ := hψ₁
  have hψ₀_pure : IsPureState ψ₀ := heq₁₀.isPureState_iff.mp hψ₁_pure
  have hsame₀ : SameMeasurementOutcomes (hadamardTwoBases n) ψ₀ ψ₂ :=
    sameMeasurementOutcomes_trans
      (sameMeasurementOutcomes_of_globalPhaseEquiv _ (globalPhaseEquiv_symm heq₁₀)) hsame
  let r : (Fin n → Bool) → ℝ := fun x ↦ (ψ₀.ofLp x).re
  have hψ₀_real : ∀ x, ψ₀.ofLp x = (r x : ℂ) := fun x ↦ Complex.ext rfl (hnn x).1
  have hr_nonneg : ∀ x, 0 ≤ r x := fun x ↦ (hnn x).2
  have hnorm_x : ∀ x, ‖ψ₂.ofLp x‖ = r x := fun x ↦ by
    have hx := hsame₀ 0 x
    simp only [hadamardTwoBases_zero, basisProb_apply, stdBasis_def,
      EuclideanSpace.basisFun_inner] at hx
    have hsq : ‖ψ₂.ofLp x‖ ^ 2 = r x ^ 2 := by
      rw [← hx, hψ₀_real x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (hr_nonneg x)).mp hsq
  have hprob_zero : ‖∑ x : Fin n → Bool, ψ₂.ofLp x‖ ^ 2 = (∑ x : Fin n → Bool, r x) ^ 2 := by
    have h0 := hsame₀ 1 (fun _ ↦ false)
    simp only [hadamardTwoBases_one, hadamardBasis_zero_prob_eq] at h0
    have hpref_ne : (1 / (2 ^ n : ℝ)) ≠ 0 := by positivity
    have hnorm_sum : ‖∑ x : Fin n → Bool, ψ₂.ofLp x‖ ^ 2 =
        ‖∑ x : Fin n → Bool, ψ₀.ofLp x‖ ^ 2 := mul_left_cancel₀ hpref_ne h0.symm
    have hsum0 : ‖∑ x : Fin n → Bool, ψ₀.ofLp x‖ ^ 2 = (∑ x : Fin n → Bool, r x) ^ 2 := by
      have hcoe : (∑ x : Fin n → Bool, ψ₀.ofLp x) = ((∑ x : Fin n → Bool, r x : ℝ) : ℂ) := by
        simp_rw [hψ₀_real, ← Complex.ofReal_sum]
      rw [hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun x _ ↦ hr_nonneg x)]
    exact hnorm_sum.trans hsum0
  have hexpand : ‖∑ x : Fin n → Bool, ψ₂.ofLp x‖ ^ 2 =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, (ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y)).re := by
    have h1 : ((‖∑ x : Fin n → Bool, ψ₂.ofLp x‖ ^ 2 : ℝ) : ℂ) =
        (∑ x : Fin n → Bool, ψ₂.ofLp x) * starRingEnd ℂ (∑ y : Fin n → Bool, ψ₂.ofLp y) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hre := congr_arg Complex.re h1
    rw [Complex.ofReal_re] at hre
    rw [hre, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
  let diff : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y ↦
    r x * r y - (ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y)).re
  have hdiff_nonneg : ∀ x y, 0 ≤ diff x y := fun x y ↦ by
    dsimp [diff]
    have hle : (ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y)).re ≤
        ‖ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y)‖ := Complex.re_le_norm _
    rw [norm_mul, Complex.norm_conj, hnorm_x x, hnorm_x y] at hle
    linarith
  have hdiff_sum : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, diff x y = 0 := by
    simp only [diff, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [← sq, ← hexpand, hprob_zero, sub_self]
  have hdiff_row : ∀ x ∈ Finset.univ, ∑ y : Fin n → Bool, diff x y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ hdiff_nonneg x y)).mp hdiff_sum
  have hdiff_zero : ∀ x y, diff x y = 0 := fun x y ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ ↦ hdiff_nonneg x y')).mp
      (hdiff_row x (Finset.mem_univ x)) y (Finset.mem_univ y)
  have hmul_eq : ∀ x y, ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y) = ((r x * r y : ℝ) : ℂ) := by
    intro x y
    have hre : (ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y)).re = r x * r y := by
      linarith [hdiff_zero x y]
    have hnorm_prod : ‖ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y)‖ = r x * r y := by
      rw [norm_mul, Complex.norm_conj, hnorm_x x, hnorm_x y]
    have him : (ψ₂.ofLp x * starRingEnd ℂ (ψ₂.ofLp y)).im = 0 :=
      complex_im_eq_zero_of_re_eq_norm (hre.trans hnorm_prod.symm)
    exact Complex.ext (by simp [hre]) (by simp [him])
  have hex_nz : ∃ g : Fin n → Bool, r g ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hψ₀_pure.ne_zero
    ext x
    rw [hψ₀_real x, hnone x, Complex.ofReal_zero, PiLp.zero_apply]
  obtain ⟨g, hg⟩ := hex_nz
  let u : ℂ := ψ₂.ofLp g / (r g : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, hnorm_x g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr_nonneg g),
      div_self hg]
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hrgC : (r g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have hconj_g : starRingEnd ℂ (ψ₂.ofLp g) = u⁻¹ * (r g : ℂ) := by
    have hprod : ψ₂.ofLp g * starRingEnd ℂ (ψ₂.ofLp g) = ((r g * r g : ℝ) : ℂ) := hmul_eq g g
    have hu_eq : u * (r g : ℂ) = ψ₂.ofLp g := div_mul_cancel₀ _ hrgC
    have h1 : u * ((r g : ℂ) * starRingEnd ℂ (ψ₂.ofLp g)) =
        u * ((r g : ℂ) * (u⁻¹ * (r g : ℂ))) := by
      have hrhs : u * ((r g : ℂ) * (u⁻¹ * (r g : ℂ))) = (r g : ℂ) * (r g : ℂ) := by
        rw [mul_left_comm (r g : ℂ) u⁻¹ (r g : ℂ), ← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
      rw [hrhs]
      calc u * ((r g : ℂ) * starRingEnd ℂ (ψ₂.ofLp g))
        _ = (u * (r g : ℂ)) * starRingEnd ℂ (ψ₂.ofLp g) := by ring
        _ = ψ₂.ofLp g * starRingEnd ℂ (ψ₂.ofLp g) := by rw [hu_eq]
        _ = ((r g * r g : ℝ) : ℂ) := hprod
        _ = (r g : ℂ) * (r g : ℂ) := by push_cast; ring
    exact mul_left_cancel₀ hrgC (mul_left_cancel₀ hu_ne h1)
  have heq₀₂ : GlobalPhaseEquiv ψ₀ ψ₂ := by
    refine (globalPhaseEquiv_iff ψ₀ ψ₂).mpr ⟨u, hu_norm, ?_⟩
    ext x
    simp only [PiLp.smul_apply, smul_eq_mul, hψ₀_real x]
    have hxm := hmul_eq x g
    rw [hconj_g] at hxm
    have h1 : (ψ₂.ofLp x * u⁻¹) * (r g : ℂ) = ((r x : ℂ) * (r g : ℂ)) := by
      calc (ψ₂.ofLp x * u⁻¹) * (r g : ℂ)
        _ = ψ₂.ofLp x * (u⁻¹ * (r g : ℂ)) := by ring
        _ = ((r x * r g : ℝ) : ℂ) := hxm
        _ = (r x : ℂ) * (r g : ℂ) := by push_cast; ring
    have h2 : ψ₂.ofLp x * u⁻¹ = (r x : ℂ) := mul_right_cancel₀ hrgC h1
    calc ψ₂.ofLp x = (ψ₂.ofLp x * u⁻¹) * u := by rw [mul_assoc, inv_mul_cancel₀ hu_ne, mul_one]
      _ = u * (r x : ℂ) := by rw [h2, mul_comm]
  exact globalPhaseEquiv_trans heq₁₀ heq₀₂

/-- Strict informational completeness specialized to `nonnegRealPureStates`. -/
theorem hadamardTwoBases_isStrictlyInfoCompleteWrt_nonnegRealPureStates (n : ℕ) :
    IsStrictlyInfoCompleteWrt (hadamardTwoBases n) (nonnegRealPureStates (Fin n → Bool))
      (pureStates (Fin n → Bool)) :=
  (hadamardTwoBases_isStrictlyInfoCompleteWrt_zeroRelPhasePureStates n).mono
    (nonnegRealPureStates_subset_zeroRelPhasePureStates _) Set.Subset.rfl

/-- Canonical $n$-qubit GHZ state $(|0\cdots 0\rangle + |1\cdots 1\rangle)/\sqrt{2}$ belongs to
`nonnegRealPureStates` for every $n \ge 1$. -/
lemma ghzState_mem_nonnegRealPureStates (n : ℕ) [NeZero n] :
    ghzLikeState n (1 / Real.sqrt 2) (1 / Real.sqrt 2) 0 ∈
      nonnegRealPureStates (Fin n → Bool) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨ghz_bell_isPureState n 0, fun x ↦ ?_⟩
  by_cases hx0 : x = fun _ ↦ false
  · subst hx0; rw [ghzLikeState_apply_false hn]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  · by_cases hx1 : x = fun _ ↦ true
    · subst hx1; rw [ghzLikeState_apply_true hn]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
    · rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]; simp

/-- Canonical $n$-qubit $W$ state $\frac{1}{\sqrt{n}}\sum_{j=0}^{n-1} |e_j\rangle$ belongs to
`nonnegRealPureStates` for every $n \ge 1$. -/
lemma wState_mem_nonnegRealPureStates (n : ℕ) [NeZero n] :
    wLikeState (fun _ ↦ 1 / Real.sqrt (n : ℝ)) (fun _ ↦ 0) ∈
      nonnegRealPureStates (Fin n → Bool) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isPureState_iff]
    apply norm_eq_one_of_sq
    rw [EuclideanSpace.norm_sq_eq]
    have himg : (∑ x : Fin n → Bool,
        ‖(wLikeState (fun _ ↦ 1 / Real.sqrt (n : ℝ)) (fun _ ↦ 0)).ofLp x‖ ^ 2) =
        ∑ x ∈ Finset.image (oneHotBitstring (n := n)) Finset.univ,
          ‖(wLikeState (fun _ ↦ 1 / Real.sqrt (n : ℝ)) (fun _ ↦ 0)).ofLp x‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      have hx0 : ∀ j : Fin n, x ≠ oneHotBitstring j := fun j hj ↦
        hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩)
      rw [wLikeState_apply_of_not_oneHot _ _ hx0]; simp
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ oneHotBitstring_injective n h)]
    have hterm : ∀ j : Fin n,
        ‖(wLikeState (fun _ ↦ 1 / Real.sqrt (n : ℝ))
          (fun _ ↦ 0)).ofLp (oneHotBitstring j)‖ ^ 2 = 1 / (n : ℝ) := fun j ↦ by
      rw [wLikeState_apply_oneHotBitstring]
      simp [Real.sq_sqrt hn_pos.le]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hn_pos.ne'
  · by_cases hx : ∃ j : Fin n, x = oneHotBitstring j
    · obtain ⟨j, rfl⟩ := hx
      rw [wLikeState_apply_oneHotBitstring]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
    · have hx0 : ∀ j : Fin n, x ≠ oneHotBitstring j := fun j h ↦ hx ⟨j, h⟩
      rw [wLikeState_apply_of_not_oneHot _ _ hx0]
      simp

/-- Hamming weight (number of `true` entries) of an $n$-bit string. -/
def bitWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card

/-- Definitional expansion of `bitWeight`. -/
lemma bitWeight_def {n : ℕ} (x : Fin n → Bool) :
    bitWeight x = (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card := rfl

private lemma dicke_support_nonempty (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ bitWeight x = k)).Nonempty := by
  let x₀ : Fin n → Bool := fun i ↦ decide (i.val < k)
  refine ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ x₀ i = true) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
    ext i; simp [x₀]
  rw [bitWeight_def, hfilt]
  have hbij : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = (Finset.range k).card :=
    Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hbij, Finset.card_range]

/-- The $n$-qubit Dicke state $|D^n_k\rangle$, the uniform superposition over all
computational-basis bitstrings of Hamming weight $k$. -/
noncomputable def dickeState (n k : ℕ) : QuantumInformation.QubitSpace n :=
  let S := Finset.univ.filter (fun x : Fin n → Bool ↦ bitWeight x = k)
  ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) • ∑ x ∈ S, QuantumInformation.ket x

/-- Every $n$-qubit Dicke state $|D^n_k\rangle$ with $k \le n$ belongs to
`nonnegRealPureStates`. -/
lemma dickeState_mem_nonnegRealPureStates (n k : ℕ) (hk : k ≤ n) :
    dickeState n k ∈ nonnegRealPureStates (Fin n → Bool) := by
  let S := Finset.univ.filter (fun x : Fin n → Bool ↦ bitWeight x = k)
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (dicke_support_nonempty n k hk).card_pos
  have hcoord : ∀ x, (dickeState n k).ofLp x =
      if x ∈ S then ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) else 0 := fun x ↦ by
    simp only [dickeState, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      QuantumInformation.ket_apply]
    change ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) * ∑ y ∈ S, (if x = y then 1 else 0) = _
    by_cases hx : x ∈ S
    · simp only [hx, ite_true]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx.symm]
      · intro hx'; exact absurd hx hx'
    · simp only [hx, ite_false]
      rw [Finset.sum_eq_zero, mul_zero]
      intro y hy
      have hyx : x ≠ y := fun h ↦ hx (h ▸ hy)
      simp [hyx]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isPureState_iff]
    apply norm_eq_one_of_sq
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hcoord]
    have hsq : ∀ x : Fin n → Bool,
        ‖if x ∈ S then ((1 / Real.sqrt (S.card : ℝ) : ℝ) : ℂ) else 0‖ ^ 2 =
          if x ∈ S then 1 / (S.card : ℝ) else 0 := fun x ↦ by
      split_ifs
      · simp [Real.sq_sqrt hS_pos.le]
      · simp
    simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel hS_pos.ne'
  · rw [hcoord x]
    split_ifs
    · exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
    · simp

end ZeroPhaseStrictCompleteness

end Papers.arxiv_2501_17061
