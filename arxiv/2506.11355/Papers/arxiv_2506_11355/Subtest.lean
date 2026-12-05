module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, William He, Ryan O'Donnell,
   "Few Single-Qubit Measurements Suffice to Certify Any Quantum State", arXiv:2506.11355,
   https://arxiv.org/abs/2506.11355. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11355.Bloch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of the Subtest and Fidelity Gap (Sections 2.2–2.3 of `arXiv:2506.11355`)

Formalizes the subtest `SubTest_L(|V⟩ : |U⟩)` (Section 2.2), the fidelity gap `Δ(|V⟩ : |U⟩)`
(Section 2.2), Remark 2 (`rem:nonneg`), Proposition 2 (`prop:subtest`), Proposition 3 (Section 2.3),
and Theorem 4 (`thm:subtest`), together with a concrete 2-qubit counterexample for the literal
typesetting typo `\ket{\lab^{x1}}` in the statement of `thm:subtest`.

## Main definitions

* `sliceTail`, `condTail`: 1-qubit state on qubit 0 conditioned on measuring the last `d` qubits
  in an orthonormal basis `L` and observing `ℓ`.
* `subtestAcceptProb`, `subtestRejectProb`: acceptance and rejection probabilities of the subtest.
* `fidelityGap`: the fidelity gap `Δ(|V⟩ : |U⟩) = 𝔼_b[|⟨U^b|V^b⟩|²] - |⟨U|V⟩|²`.

## Main results

* `subtestAcceptProb_eq_norm_sq`, `subtestRejectProb_eq_norm_sq` (`prop:subtest`): exact
  norm-squared formulas for subtest acceptance and rejection probabilities.
* `fidelityGap_eq_norm_sq` (Proposition in Section 2.3): exact formula
  `Δ(|V⟩ : |U⟩) = |a¹ ⟨U⁰|v⁰⟩ - a⁰ ⟨U¹|v¹⟩|²`.
* `fidelityGap_nonneg` (`rem:nonneg`): nonnegativity of the fidelity gap.
* `subtest_accept_ge`, `subtest_reject_ge` (`thm:subtest`): `Pr[accept] ≥ |⟨U|V⟩|²` and
  `Pr[reject] ≥ Δ(|V⟩ : |U⟩)`.
* `subtest_literal_lab_counterexample`: 2-qubit witness showing that requiring `|U⁰⟩` and `|V¹⟩`
  (instead of `|U⁰⟩` and `|U¹⟩`) to be phase states does not imply `Pr[reject] ≥ Δ(|V⟩ : |U⟩)`.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators

/-! ### SubTest probabilities and fidelity gap -/

/-- Unnormalized 1-qubit vector on qubit `0` of `W : Qubits (d + 1)` conditioned on observing
basis vector `L ℓ` on the last `d` qubits. -/
noncomputable def sliceTail {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (W : Qubits (d + 1)) : Qubit :=
  WithLp.toLp 2 (fun b : Bool ↦ inner ℂ (L ℓ) (sliceFirstQubit W b))

@[simp]
theorem sliceTail_ofLp {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (W : Qubits (d + 1)) (b : Bool) :
    (sliceTail L ℓ W).ofLp b = inner ℂ (L ℓ) (sliceFirstQubit W b) := by
  rfl

/-- Normalized 1-qubit target state on qubit `0` conditioned on observing `L ℓ` on the last `d`
qubits (falling back to `|0⟩` if the conditional amplitude vanishes). -/
noncomputable def condTail {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (U : Qubits (d + 1)) : Qubit :=
  if ‖sliceTail L ℓ U‖ = 0 then ketZero
  else ((‖sliceTail L ℓ U‖⁻¹ : ℝ) : ℂ) • sliceTail L ℓ U

/-- `condTail L ℓ U` always has unit norm. -/
theorem norm_condTail {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (U : Qubits (d + 1)) :
    ‖condTail L ℓ U‖ = 1 := by
  unfold condTail
  split_ifs with h
  · exact norm_ketZero
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ h]

/-- Explicit normalized form of `condTail L ℓ U` when `sliceTail L ℓ U` is nonzero. -/
theorem condTail_eq_smul_of_ne_zero {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (ℓ : Fin d → Bool) (U : Qubits (d + 1)) (h : ‖sliceTail L ℓ U‖ ≠ 0) :
    condTail L ℓ U = ((‖sliceTail L ℓ U‖⁻¹ : ℝ) : ℂ) • sliceTail L ℓ U := by
  simp [condTail, h]

/-- Acceptance probability of `SubTest_L(|V⟩ : |U⟩)` (Section 2.2, Definition & Section 2.3):
measure the last `d` qubits of `|V⟩` in `L` to obtain `ℓ`, then measure qubit `0` in a basis
containing `|U_ℓ⟩ = condTail L ℓ U`, accepting iff the outcome is `|U_ℓ⟩`. -/
noncomputable def subtestAcceptProb {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (U V : Qubits (d + 1)) : ℝ :=
  ∑ ℓ : Fin d → Bool, ‖inner ℂ (condTail L ℓ U) (sliceTail L ℓ V)‖ ^ 2

/-- Sum formula for `subtestAcceptProb`. -/
theorem subtestAcceptProb_eq {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d)) (U V : Qubits (d + 1)) :
    subtestAcceptProb L U V =
      ∑ ℓ : Fin d → Bool, ‖inner ℂ (condTail L ℓ U) (sliceTail L ℓ V)‖ ^ 2 := by
  rfl

/-- Rejection probability of `SubTest_L(|V⟩ : |U⟩)`: outcome `|U_ℓ⊥⟩` on qubit `0`. -/
noncomputable def subtestRejectProb {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (U V : Qubits (d + 1)) : ℝ :=
  ∑ ℓ : Fin d → Bool, ‖inner ℂ (orthoQubit (condTail L ℓ U)) (sliceTail L ℓ V)‖ ^ 2

/-- Sum formula for `subtestRejectProb`. -/
theorem subtestRejectProb_eq {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d)) (U V : Qubits (d + 1)) :
    subtestRejectProb L U V =
      ∑ ℓ : Fin d → Bool, ‖inner ℂ (orthoQubit (condTail L ℓ U)) (sliceTail L ℓ V)‖ ^ 2 := by
  rfl

/-- Parseval identity across the subtest: `Pr[accept] + Pr[reject] = ‖V‖²`. -/
theorem subtestAcceptProb_add_rejectProb {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    (U V : Qubits (d + 1)) :
    subtestAcceptProb L U V + subtestRejectProb L U V = ‖V‖ ^ 2 := by
  unfold subtestAcceptProb subtestRejectProb
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ ℓ : Fin d → Bool,
      ‖inner ℂ (condTail L ℓ U) (sliceTail L ℓ V)‖ ^ 2 +
      ‖inner ℂ (orthoQubit (condTail L ℓ U)) (sliceTail L ℓ V)‖ ^ 2 =
      ‖sliceTail L ℓ V‖ ^ 2 := by
    intro ℓ
    let B := SingleQubitBasis.ofUnitVec (condTail L ℓ U) (norm_condTail L ℓ U)
    have hparse := B.toOrthonormalBasis.sum_sq_norm_inner_right (sliceTail L ℓ V)
    rw [Fintype.sum_bool, add_comm] at hparse
    simpa [B] using hparse
  simp_rw [hterm, EuclideanSpace.norm_sq_eq, Fintype.sum_bool, sliceTail_ofLp,
    Finset.sum_add_distrib, L.sum_sq_norm_inner_right, add_comm, ← norm_sq_eq_sum_sliceFirstQubit,
    ← EuclideanSpace.norm_sq_eq]

/-- The **fidelity gap** `Δ(|V⟩ : |U⟩) = 𝔼_b[|⟨U^b|V^b⟩|²] - |⟨U|V⟩|²` (Section 2.2, Definition),
where `b ∈ {0, 1}` is drawn by measuring the first qubit of `|V⟩` in the computational basis. -/
noncomputable def fidelityGap {d : ℕ} (V U : Qubits (d + 1)) : ℝ :=
  (‖sliceFirstQubit V false‖ ^ 2 *
      ‖inner ℂ (condFirstQubit U false) (condFirstQubit V false)‖ ^ 2 +
    ‖sliceFirstQubit V true‖ ^ 2 *
      ‖inner ℂ (condFirstQubit U true) (condFirstQubit V true)‖ ^ 2) -
  ‖inner ℂ U V‖ ^ 2

/-- Expansion formula for `fidelityGap`. -/
theorem fidelityGap_eq {d : ℕ} (V U : Qubits (d + 1)) :
    fidelityGap V U =
      (‖sliceFirstQubit V false‖ ^ 2 *
          ‖inner ℂ (condFirstQubit U false) (condFirstQubit V false)‖ ^ 2 +
        ‖sliceFirstQubit V true‖ ^ 2 *
          ‖inner ℂ (condFirstQubit U true) (condFirstQubit V true)‖ ^ 2) -
      ‖inner ℂ U V‖ ^ 2 := by
  rfl

/-! ### Phase-state diagonal unitary construction and Proposition `prop:subtest` -/

/-- Norm-squared expansion identity for `‖a⁰ v⁰ + a¹ ṽ¹‖² + ‖a¹ v⁰ - a⁰ ṽ¹‖²` (Section 2.3). -/
theorem norm_sq_rot_add_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a₀ a₁ : ℝ) (x y : E) :
    ‖(a₀ : ℂ) • x + (a₁ : ℂ) • y‖ ^ 2 + ‖(a₁ : ℂ) • x - (a₀ : ℂ) • y‖ ^ 2 =
      (a₀ ^ 2 + a₁ ^ 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have h1 : ‖(a₀ : ℂ) • x + (a₁ : ℂ) • y‖ ^ 2 =
      a₀ ^ 2 * ‖x‖ ^ 2 + 2 * a₀ * a₁ * (inner ℂ x y).re + a₁ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have h2 : ‖(a₁ : ℂ) • x - (a₀ : ℂ) • y‖ ^ 2 =
      a₁ ^ 2 * ‖x‖ ^ 2 - 2 * a₀ * a₁ * (inner ℂ x y).re + a₀ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  linarith

/-- Given unit states `U, V` and an orthonormal basis `L` in which `U⁰, U¹` are both phase states,
construct the diagonal-rotated vector `ṽ¹ = D† v¹` and establish **Proposition 2 (`prop:subtest`,
Section 2.3)**:
* `subtestAcceptProb L U V = ‖a⁰ v⁰ + a¹ ṽ¹‖²`,
* `subtestRejectProb L U V = ‖a¹ v⁰ - a⁰ ṽ¹‖²`,
* `‖ṽ¹‖ = ‖v¹‖`, and `⟨U⁰|ṽ¹⟩ = ⟨U¹|v¹⟩`. -/
theorem exists_rotated_subtest_eq {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hU₀ : IsPhaseState L (condFirstQubit U false))
    (hU₁ : IsPhaseState L (condFirstQubit U true)) :
    ∃ vTilde₁ : Qubits d,
      ‖vTilde₁‖ = ‖sliceFirstQubit V true‖ ∧
      inner ℂ (condFirstQubit U false) vTilde₁ =
        inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) ∧
      subtestAcceptProb L U V =
        ‖((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
         ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁‖ ^ 2 ∧
      subtestRejectProb L U V =
        ‖((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
         ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁‖ ^ 2 := by
  obtain ⟨ω₀, hω₀, hU₀_eq⟩ := hU₀.exists_phases
  obtain ⟨ω₁, hω₁, hU₁_eq⟩ := hU₁.exists_phases
  let a₀ : ℝ := ‖sliceFirstQubit U false‖
  let a₁ : ℝ := ‖sliceFirstQubit U true‖
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 = 1 := by
    have h := norm_sq_eq_sum_sliceFirstQubit U
    rw [hU, one_pow] at h
    exact h.symm
  let ζ : (Fin d → Bool) → ℂ := fun ℓ ↦ ω₁ ℓ * star (ω₀ ℓ)
  have hζ_norm : ∀ ℓ, ‖ζ ℓ‖ = 1 := by
    intro ℓ
    simp [ζ, hω₀ ℓ, hω₁ ℓ]
  have hζ_mul : ∀ ℓ, ζ ℓ * ω₀ ℓ = ω₁ ℓ := by
    intro ℓ
    have h0 : star (ω₀ ℓ) * ω₀ ℓ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hω₀ ℓ]; norm_num
    calc ζ ℓ * ω₀ ℓ = ω₁ ℓ * (star (ω₀ ℓ) * ω₀ ℓ) := by ring
      _ = ω₁ ℓ := by rw [h0, mul_one]
  let vTilde₁ : Qubits d :=
    ∑ ℓ : Fin d → Bool, (star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true)) • L ℓ
  have hvTilde_coord : ∀ ℓ : Fin d → Bool,
      inner ℂ (L ℓ) vTilde₁ = star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true) := by
    intro ℓ
    simp only [vTilde₁, inner_sum, inner_smul_right, orthonormal_iff_ite.mp L.orthonormal,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hvTilde_norm : ‖vTilde₁‖ = ‖sliceFirstQubit V true‖ := by
    have hsq : ‖vTilde₁‖ ^ 2 = ‖sliceFirstQubit V true‖ ^ 2 := by
      rw [← L.sum_sq_norm_inner_right vTilde₁, ← L.sum_sq_norm_inner_right (sliceFirstQubit V true)]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [hvTilde_coord ℓ, norm_mul, norm_star, hζ_norm ℓ, one_mul]
    nlinarith [norm_nonneg vTilde₁, norm_nonneg (sliceFirstQubit V true)]
  have hU₀_coord : ∀ ℓ : Fin d → Bool,
      inner ℂ (L ℓ) (condFirstQubit U false) =
        (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₀ ℓ := by
    intro ℓ
    rw [hU₀_eq, inner_smul_right, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp L.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hU₁_coord : ∀ ℓ : Fin d → Bool,
      inner ℂ (L ℓ) (condFirstQubit U true) =
        (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₁ ℓ := by
    intro ℓ
    rw [hU₁_eq, inner_smul_right, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp L.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hvTilde_inner :
      inner ℂ (condFirstQubit U false) vTilde₁ =
        inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) := by
    rw [← L.sum_inner_mul_inner (condFirstQubit U false) vTilde₁,
        ← L.sum_inner_mul_inner (condFirstQubit U true) (sliceFirstQubit V true)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← inner_conj_symm (condFirstQubit U false) (L ℓ),
        ← inner_conj_symm (condFirstQubit U true) (L ℓ),
        hU₀_coord ℓ, hU₁_coord ℓ, hvTilde_coord ℓ, map_mul, map_mul,
        Complex.conj_ofReal]
    have hconj : star (ω₀ ℓ) * star (ζ ℓ) = star (ω₁ ℓ) := by
      rw [← star_mul', mul_comm (ω₀ ℓ), hζ_mul ℓ]
    simp only [starRingEnd_apply]
    calc (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * star (ω₀ ℓ) *
            (star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true))
        = (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) *
            (star (ω₀ ℓ) * star (ζ ℓ)) * inner ℂ (L ℓ) (sliceFirstQubit V true) := by ring
      _ = (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * star (ω₁ ℓ) *
            inner ℂ (L ℓ) (sliceFirstQubit V true) := by rw [hconj]
  have hacc : subtestAcceptProb L U V =
      ‖(a₀ : ℂ) • sliceFirstQubit V false + (a₁ : ℂ) • vTilde₁‖ ^ 2 := by
    unfold subtestAcceptProb
    rw [← L.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hd_pos : (0 : ℝ) < (Fintype.card (Fin d → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card (Fin d → Bool)) := Real.sqrt_pos.mpr hd_pos
    have hsl0 : (sliceTail L ℓ U).ofLp false =
        (a₀ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₀ ℓ := by
      rw [sliceTail_ofLp, ← smul_condFirstQubit U false, inner_smul_right, hU₀_coord ℓ]
      ring
    have hsl1 : (sliceTail L ℓ U).ofLp true =
        (a₁ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) * ω₁ ℓ := by
      rw [sliceTail_ofLp, ← smul_condFirstQubit U true, inner_smul_right, hU₁_coord ℓ]
      ring
    have hnorm_sl : ‖sliceTail L ℓ U‖ = (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ := by
      have hsq : ‖sliceTail L ℓ U‖ ^ 2 = ((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool, hsl0, hsl1]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos hsqrt_pos, hω₀ ℓ, hω₁ ℓ, mul_one, mul_pow, sq_abs]
        have : a₁ ^ 2 * (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ ^ 2 +
            a₀ ^ 2 * (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ ^ 2 =
            (a₀ ^ 2 + a₁ ^ 2) * (Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ ^ 2 := by ring
        rw [this, ha_sq, one_mul]
      nlinarith [norm_nonneg (sliceTail L ℓ U), inv_pos.mpr hsqrt_pos]
    have hcond : condTail L ℓ U =
        ((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) • sliceTail L ℓ U := by
      unfold condTail
      have hne : ‖sliceTail L ℓ U‖ ≠ 0 := by rw [hnorm_sl]; exact (inv_pos.mpr hsqrt_pos).ne'
      simp only [hne, ↓reduceIte]
      rw [hnorm_sl, inv_inv]
    have hinner_eq : inner ℂ (condTail L ℓ U) (sliceTail L ℓ V) =
        star (ω₀ ℓ) *
          inner ℂ (L ℓ) ((a₀ : ℂ) • sliceFirstQubit V false + (a₁ : ℂ) • vTilde₁) := by
      rw [hcond, inner_smul_left, PiLp.inner_apply, Fintype.sum_bool, hsl0, hsl1,
        sliceTail_ofLp, sliceTail_ofLp, inner_add_right, inner_smul_right, inner_smul_right,
        hvTilde_coord ℓ, Complex.conj_ofReal]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_mul']
      have hsc : ((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) *
          (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt_pos.ne', Complex.ofReal_one]
      have hconj : star (ω₀ ℓ) * star (ζ ℓ) = star (ω₁ ℓ) := by
        rw [← star_mul', mul_comm (ω₀ ℓ), hζ_mul ℓ]
      have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by
        rw [Complex.star_def, Complex.conj_ofReal]
      simp_rw [hstar_real]
      calc ((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) *
            (inner ℂ (L ℓ) (sliceFirstQubit V true) *
              (((a₁ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ)) *
                star (ω₁ ℓ)) +
            inner ℂ (L ℓ) (sliceFirstQubit V false) *
              (((a₀ : ℂ) * (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ)) *
                star (ω₀ ℓ)))
          = (((Real.sqrt (Fintype.card (Fin d → Bool)) : ℝ) : ℂ) *
              (((Real.sqrt (Fintype.card (Fin d → Bool)))⁻¹ : ℝ) : ℂ)) *
            ((a₀ : ℂ) * star (ω₀ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V false) +
             (a₁ : ℂ) * star (ω₁ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true)) := by ring
        _ = (a₀ : ℂ) * star (ω₀ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V false) +
            (a₁ : ℂ) * (star (ω₀ ℓ) * star (ζ ℓ)) * inner ℂ (L ℓ) (sliceFirstQubit V true) := by
            rw [hsc, one_mul, hconj]
        _ = star (ω₀ ℓ) * ((a₀ : ℂ) * inner ℂ (L ℓ) (sliceFirstQubit V false) +
            (a₁ : ℂ) * (star (ζ ℓ) * inner ℂ (L ℓ) (sliceFirstQubit V true))) := by ring
    rw [hinner_eq, norm_mul, norm_star, hω₀ ℓ, one_mul]
  have hrej : subtestRejectProb L U V =
      ‖(a₁ : ℂ) • sliceFirstQubit V false - (a₀ : ℂ) • vTilde₁‖ ^ 2 := by
    have hsum := subtestAcceptProb_add_rejectProb L U V
    rw [hV, one_pow, hacc] at hsum
    have hrot := norm_sq_rot_add_sq a₀ a₁ (sliceFirstQubit V false) vTilde₁
    have hv_sq : ‖sliceFirstQubit V false‖ ^ 2 + ‖vTilde₁‖ ^ 2 = 1 := by
      rw [hvTilde_norm, ← norm_sq_eq_sum_sliceFirstQubit, hV, one_pow]
    rw [ha_sq, hv_sq, mul_one] at hrot
    linarith
  exact ⟨vTilde₁, hvTilde_norm, hvTilde_inner, hacc, hrej⟩

/-! ### Exact formula for `fidelityGap` (Proposition in Section 2.3) and `thm:subtest` -/

/-- **Proposition (Section 2.3)**: For any unit states `U, V : Qubits (d + 1)`,
`Δ(|V⟩ : |U⟩) = |a¹ ⟨U⁰|v⁰⟩ - a⁰ ⟨U¹|v¹⟩|²`. -/
theorem fidelityGap_eq_norm_sq {d : ℕ} {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) :
    fidelityGap V U =
      ‖((‖sliceFirstQubit U true‖ : ℝ) : ℂ) *
          inner ℂ (condFirstQubit U false) (sliceFirstQubit V false) -
        ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) *
          inner ℂ (condFirstQubit U true) (sliceFirstQubit V true)‖ ^ 2 := by
  let a₀ : ℝ := ‖sliceFirstQubit U false‖
  let a₁ : ℝ := ‖sliceFirstQubit U true‖
  have ha_sq : a₀ ^ 2 + a₁ ^ 2 = 1 := by
    have h := norm_sq_eq_sum_sliceFirstQubit U
    rw [hU, one_pow] at h
    exact h.symm
  let z₀ : ℂ := inner ℂ (condFirstQubit U false) (sliceFirstQubit V false)
  let z₁ : ℂ := inner ℂ (condFirstQubit U true) (sliceFirstQubit V true)
  have hterm : ∀ b : Bool,
      ‖sliceFirstQubit V b‖ ^ 2 * ‖inner ℂ (condFirstQubit U b) (condFirstQubit V b)‖ ^ 2 =
        ‖inner ℂ (condFirstQubit U b) (sliceFirstQubit V b)‖ ^ 2 := by
    intro b
    conv_rhs => rw [← smul_condFirstQubit V b]
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), mul_pow]
  have huv : inner ℂ U V = (a₀ : ℂ) * z₀ + (a₁ : ℂ) * z₁ := by
    rw [inner_eq_sum_sliceFirstQubit]
    conv_lhs =>
      rw [← smul_condFirstQubit U false, ← smul_condFirstQubit U true]
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  unfold fidelityGap
  rw [hterm false, hterm true, huv]
  have hrot := norm_sq_rot_add_sq (E := ℂ) a₀ a₁ z₀ z₁
  simp only [smul_eq_mul] at hrot
  rw [ha_sq, one_mul] at hrot
  change ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 - ‖(a₀ : ℂ) * z₀ + (a₁ : ℂ) * z₁‖ ^ 2 =
    ‖(a₁ : ℂ) * z₀ - (a₀ : ℂ) * z₁‖ ^ 2
  linarith

/-- **Remark 2 (`rem:nonneg`, Section 2.2)**: The fidelity gap `Δ(|V⟩ : |U⟩)` is always
nonnegative. -/
theorem fidelityGap_nonneg {d : ℕ} {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) :
    0 ≤ fidelityGap V U := by
  rw [fidelityGap_eq_norm_sq hU]
  positivity

/-- **Theorem 4 (`thm:subtest`, Acceptance bound, Section 2.2)**: If `|U⁰⟩` and `|U¹⟩` are both
phase states in an orthonormal basis `L`, then `Pr[SubTest_L(|V⟩ : |U⟩) accepts] ≥ |⟨U|V⟩|²`. -/
theorem subtest_accept_ge {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hU₀ : IsPhaseState L (condFirstQubit U false))
    (hU₁ : IsPhaseState L (condFirstQubit U true)) :
    ‖inner ℂ U V‖ ^ 2 ≤ subtestAcceptProb L U V := by
  obtain ⟨vTilde₁, _, hvInner, hacc, _⟩ := exists_rotated_subtest_eq L hU hV hU₀ hU₁
  rw [hacc]
  have huv : inner ℂ U V =
      inner ℂ (condFirstQubit U false)
        (((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
         ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁) := by
    rw [inner_eq_sum_sliceFirstQubit, inner_add_right, inner_smul_right, inner_smul_right,
      hvInner]
    conv_lhs =>
      rw [← smul_condFirstQubit U false, ← smul_condFirstQubit U true]
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [huv]
  have hcs : ‖inner ℂ (condFirstQubit U false)
      (((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
       ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁)‖ ≤
      ‖condFirstQubit U false‖ *
        ‖((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
         ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁‖ :=
    norm_inner_le_norm _ _
  rw [norm_condFirstQubit, one_mul] at hcs
  nlinarith [norm_nonneg (inner ℂ (condFirstQubit U false)
    (((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • sliceFirstQubit V false +
     ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • vTilde₁))]

/-- **Theorem 4 (`thm:subtest`, Rejection bound, Section 2.2)**: If `|U⁰⟩` and `|U¹⟩` are both
phase states in an orthonormal basis `L`, then `Pr[SubTest_L(|V⟩ : |U⟩) rejects] ≥ Δ(|V⟩ : |U⟩)`. -/
theorem subtest_reject_ge {d : ℕ}
    (L : OrthonormalBasis (Fin d → Bool) ℂ (Qubits d))
    {U V : Qubits (d + 1)} (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hU₀ : IsPhaseState L (condFirstQubit U false))
    (hU₁ : IsPhaseState L (condFirstQubit U true)) :
    fidelityGap V U ≤ subtestRejectProb L U V := by
  obtain ⟨vTilde₁, _, hvInner, _, hrej⟩ := exists_rotated_subtest_eq L hU hV hU₀ hU₁
  rw [hrej, fidelityGap_eq_norm_sq hU]
  have hdiff : ((‖sliceFirstQubit U true‖ : ℝ) : ℂ) *
        inner ℂ (condFirstQubit U false) (sliceFirstQubit V false) -
      ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) *
        inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) =
      inner ℂ (condFirstQubit U false)
        (((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
         ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁) := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hvInner]
  rw [hdiff]
  have hcs : ‖inner ℂ (condFirstQubit U false)
      (((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
       ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁)‖ ≤
      ‖condFirstQubit U false‖ *
        ‖((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
         ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁‖ :=
    norm_inner_le_norm _ _
  rw [norm_condFirstQubit, one_mul] at hcs
  nlinarith [norm_nonneg (inner ℂ (condFirstQubit U false)
    (((‖sliceFirstQubit U true‖ : ℝ) : ℂ) • sliceFirstQubit V false -
     ((‖sliceFirstQubit U false‖ : ℝ) : ℂ) • vTilde₁))]

/-! ### Counterexample for the literal typesetting typo `\ket{\lab^{x1}}` in `thm:subtest` -/

/-- Counterexample showing that if `L` makes `|U⁰⟩` and `|V¹⟩` (rather than `|U⁰⟩` and `|U¹⟩`)
phase states, the rejection bound `Pr[SubTest rejects] ≥ Δ(|V⟩ : |U⟩)` fails:
take `|U⟩ = (|0+⟩ + |10⟩)/√2`, `|V⟩ = (|01⟩ - |1+⟩)/√2`, and computational basis `L = {|0⟩, |1⟩}`,
for which `Pr[reject] = 1/3 < 1/2 = Δ(|V⟩ : |U⟩)`. -/
theorem subtest_literal_lab_counterexample :
    ∃ (U V : Qubits 2) (T : DTBasis 1),
      ‖U‖ = 1 ∧ ‖V‖ = 1 ∧
      IsPhaseState T.toOrthonormalBasis (condFirstQubit U false) ∧
      IsPhaseState T.toOrthonormalBasis (condFirstQubit V true) ∧
      subtestRejectProb T.toOrthonormalBasis U V < fidelityGap V U := by
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let U : Qubits 2 := WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
    match x 0, x 1 with
    | false, false => (2⁻¹ : ℂ)
    | false, true => (2⁻¹ : ℂ)
    | true, false => s2
    | true, true => 0)
  let V : Qubits 2 := WithLp.toLp 2 (fun x : Fin 2 → Bool ↦
    match x 0, x 1 with
    | false, false => 0
    | false, true => s2
    | true, false => -(2⁻¹ : ℂ)
    | true, true => -(2⁻¹ : ℂ))
  let T : DTBasis 1 := DTBasis.constant SingleQubitBasis.computational 1
  have hs2_norm : ‖s2‖ ^ 2 = 2⁻¹ := by
    simp only [s2, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℝ,
      ∑ x : Fin 2 → Bool, f x =
        f (Fin.cons false (fun _ ↦ false)) + f (Fin.cons false (fun _ ↦ true)) +
        f (Fin.cons true (fun _ ↦ false)) + f (Fin.cons true (fun _ ↦ true)) := by
    intro f
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun p ↦ Fin.cons p.1 (fun _ ↦ p.2)
        left_inv := fun x ↦ by
          funext i; fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp [e]; ring
  have hU : ‖U‖ = 1 := by
    have hsq : ‖U‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, hsum2]
      simp [U, hs2_norm]
      norm_num
    nlinarith [norm_nonneg U]
  have hV : ‖V‖ = 1 := by
    have hsq : ‖V‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, hsum2]
      simp [V, hs2_norm]
      norm_num
    nlinarith [norm_nonneg V]
  have hsum1R : ∀ (f : (Fin 1 → Bool) → ℝ),
      ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun x ↦ x 0
        invFun := fun b _ ↦ b
        left_inv := fun x ↦ by funext i; fin_cases i; rfl
        right_inv := fun b ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool, add_comm]
    rfl
  have hsum1C : ∀ (f : (Fin 1 → Bool) → ℂ),
      ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun x ↦ x 0
        invFun := fun b _ ↦ b
        left_inv := fun x ↦ by funext i; fin_cases i; rfl
        right_inv := fun b ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_bool, add_comm]
    rfl
  have hTleaf : ∀ (ℓ x : Fin 1 → Bool),
      (T.leafVec ℓ).ofLp x = if x = ℓ then 1 else 0 := by
    intro ℓ x
    simp only [T, DTBasis.constant_succ, DTBasis.constant_zero, DTBasis.leafVec_node,
      DTBasis.leafVec_leaf, tensorHead_ofLp, SingleQubitBasis.computational_vec, ket_apply,
      ite_self]
    have htail : Fin.tail x = Fin.elim0 := Subsingleton.elim _ _
    simp only [htail, ↓reduceIte, mul_one]
    have hiff : x 0 = ℓ 0 ↔ x = ℓ := by
      constructor
      · intro h; funext i; fin_cases i; exact h
      · intro h; rw [h]
    by_cases h : x 0 = ℓ 0
    · simp [hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hinnerT : ∀ (ℓ : Fin 1 → Bool) (w : Qubits 1),
      inner ℂ (T.leafVec ℓ) w = w.ofLp ℓ := by
    intro ℓ w
    rw [PiLp.inner_apply, Finset.sum_eq_single ℓ]
    · simp [RCLike.inner_apply, hTleaf ℓ ℓ]
    · intro x _ hx
      simp [RCLike.inner_apply, hTleaf ℓ x, hx]
    · intro h; exact (h (Finset.mem_univ ℓ)).elim
  have hnorm_u0 : ‖sliceFirstQubit U false‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖sliceFirstQubit U false‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum1R]
      simp [U, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (sliceFirstQubit U false),
      inv_nonneg.mpr (Real.sqrt_nonneg 2)]
  have hnorm_v1 : ‖sliceFirstQubit V true‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖sliceFirstQubit V true‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsum1R]
      simp [V, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg (sliceFirstQubit V true),
      inv_nonneg.mpr (Real.sqrt_nonneg 2)]
  have hU0_phase : IsPhaseState T.toOrthonormalBasis (condFirstQubit U false) := by
    rw [isPhaseState_iff]
    intro ℓ
    rw [DTBasis.toOrthonormalBasis_apply, hinnerT,
      condFirstQubit_eq_smul_of_ne_zero U false (by rw [hnorm_u0]; positivity), hnorm_u0, inv_inv]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sliceFirstQubit_ofLp,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat]
    cases h0 : ℓ 0 <;>
      simp [U, h0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have hV1_phase : IsPhaseState T.toOrthonormalBasis (condFirstQubit V true) := by
    rw [isPhaseState_iff]
    intro ℓ
    rw [DTBasis.toOrthonormalBasis_apply, hinnerT,
      condFirstQubit_eq_smul_of_ne_zero V true (by rw [hnorm_v1]; positivity), hnorm_v1, inv_inv]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sliceFirstQubit_ofLp,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one, Nat.cast_ofNat]
    cases h0 : ℓ 0 <;>
      simp [V, h0, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  refine ⟨U, V, T, hU, hV, hU0_phase, hV1_phase, ?_⟩
  have hgap : fidelityGap V U = 2⁻¹ := by
    rw [fidelityGap_eq_norm_sq hU]
    have hnorm_u1 : ‖sliceFirstQubit U true‖ = (Real.sqrt 2)⁻¹ := by
      have hsq : ‖sliceFirstQubit U true‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hsum1R]
        simp [U, hs2_norm, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (sliceFirstQubit U true),
        inv_nonneg.mpr (Real.sqrt_nonneg 2)]
    have hinner0 : inner ℂ (condFirstQubit U false) (sliceFirstQubit V false) = (2⁻¹ : ℂ) := by
      rw [condFirstQubit_eq_smul_of_ne_zero U false (by rw [hnorm_u0]; positivity),
        hnorm_u0, inv_inv, inner_smul_left, PiLp.inner_apply, hsum1C]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, sliceFirstQubit_ofLp, U, V,
        Fin.cons_zero, Fin.cons_one, s2, map_inv₀, map_ofNat, zero_mul, zero_add]
      have hsr : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
          Complex.ofReal_one]
      calc ((Real.sqrt 2 : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2⁻¹ : ℂ))
          = (((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (2⁻¹ : ℂ) := by ring
        _ = (2⁻¹ : ℂ) := by rw [hsr, one_mul]
    have hinner1 : inner ℂ (condFirstQubit U true) (sliceFirstQubit V true) = -(2⁻¹ : ℂ) := by
      rw [condFirstQubit_eq_smul_of_ne_zero U true (by rw [hnorm_u1]; positivity),
        hnorm_u1, inv_inv, inner_smul_left, PiLp.inner_apply, hsum1C]
      simp only [RCLike.inner_apply, Complex.conj_ofReal, sliceFirstQubit_ofLp, U, V,
        Fin.cons_zero, Fin.cons_one, s2, map_zero, mul_zero, add_zero]
      have hsr : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
          Complex.ofReal_one]
      calc ((Real.sqrt 2 : ℝ) : ℂ) * (-(2⁻¹ : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = -((((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (2⁻¹ : ℂ)) := by ring
        _ = -(2⁻¹ : ℂ) := by rw [hsr, one_mul]
    rw [hnorm_u0, hnorm_u1, hinner0, hinner1]
    have hcomb : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (2⁻¹ : ℂ) -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -(2⁻¹ : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
    rw [hcomb]
    exact hs2_norm
  have hrej : subtestRejectProb T.toOrthonormalBasis U V = 3⁻¹ := by
    have hacc_rej := subtestAcceptProb_add_rejectProb T.toOrthonormalBasis U V
    rw [hV, one_pow] at hacc_rej
    have hacc : subtestAcceptProb T.toOrthonormalBasis U V = 2 / 3 := by
      unfold subtestAcceptProb
      rw [hsum1R]
      -- Branch ℓ = 0: sliceTail U = (1/2, 1/√2), ‖·‖² = 3/4; sliceTail V = (0, -1/2)
      -- |⟪condTail U, sliceTail V⟫|² = (1/4 * 1/2) / (3/4) = 1/6.
      have h0 : ‖inner ℂ (condTail T.toOrthonormalBasis (fun _ ↦ false) U)
          (sliceTail T.toOrthonormalBasis (fun _ ↦ false) V)‖ ^ 2 = 6⁻¹ := by
        have hsl_norm_sq : ‖sliceTail T.toOrthonormalBasis (fun _ ↦ false) U‖ ^ 2 = 3 / 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          simp only [sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply, hinnerT,
            sliceFirstQubit_ofLp, U, Fin.cons_zero, Fin.cons_one, hs2_norm]
          norm_num
        have hsl_pos : 0 < ‖sliceTail T.toOrthonormalBasis (fun _ ↦ false) U‖ := by
          nlinarith [norm_nonneg (sliceTail T.toOrthonormalBasis (fun _ ↦ false) U)]
        rw [condTail]
        simp only [hsl_pos.ne', ↓reduceIte, inner_smul_left, Complex.conj_ofReal, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hsl_pos, mul_pow, inv_pow,
          hsl_norm_sq]
        have hdot : ‖inner ℂ (sliceTail T.toOrthonormalBasis (fun _ ↦ false) U)
            (sliceTail T.toOrthonormalBasis (fun _ ↦ false) V)‖ ^ 2 = 8⁻¹ := by
          rw [PiLp.inner_apply, Fintype.sum_bool]
          simp only [RCLike.inner_apply, sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply,
            hinnerT, sliceFirstQubit_ofLp, U, V, Fin.cons_zero, Fin.cons_one, zero_mul, add_zero,
            norm_mul, norm_neg, starRingEnd_apply, norm_star, mul_pow, hs2_norm]
          norm_num
        rw [hdot]; norm_num
      -- Branch ℓ = 1: sliceTail U = (1/2, 0), ‖·‖² = 1/4; sliceTail V = (1/√2, -1/2)
      -- |⟪condTail U, sliceTail V⟫|² = (1/4 * 1/2) / (1/4) = 1/2.
      have h1 : ‖inner ℂ (condTail T.toOrthonormalBasis (fun _ ↦ true) U)
          (sliceTail T.toOrthonormalBasis (fun _ ↦ true) V)‖ ^ 2 = 2⁻¹ := by
        have hsl_norm_sq : ‖sliceTail T.toOrthonormalBasis (fun _ ↦ true) U‖ ^ 2 = 4⁻¹ := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
          simp only [sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply, hinnerT,
            sliceFirstQubit_ofLp, U, Fin.cons_zero, Fin.cons_one]
          norm_num
        have hsl_pos : 0 < ‖sliceTail T.toOrthonormalBasis (fun _ ↦ true) U‖ := by
          nlinarith [norm_nonneg (sliceTail T.toOrthonormalBasis (fun _ ↦ true) U)]
        rw [condTail]
        simp only [hsl_pos.ne', ↓reduceIte, inner_smul_left, Complex.conj_ofReal, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hsl_pos, mul_pow, inv_pow,
          hsl_norm_sq]
        have hdot : ‖inner ℂ (sliceTail T.toOrthonormalBasis (fun _ ↦ true) U)
            (sliceTail T.toOrthonormalBasis (fun _ ↦ true) V)‖ ^ 2 = 8⁻¹ := by
          rw [PiLp.inner_apply, Fintype.sum_bool]
          simp only [RCLike.inner_apply, sliceTail_ofLp, DTBasis.toOrthonormalBasis_apply,
            hinnerT, sliceFirstQubit_ofLp, U, V, Fin.cons_zero, Fin.cons_one, map_zero, mul_zero,
            zero_add, norm_mul, starRingEnd_apply, norm_star, mul_pow, hs2_norm]
          norm_num
        rw [hdot]; norm_num
      rw [h0, h1]; norm_num
    linarith
  rw [hrej, hgap]
  norm_num

end Papers.arxiv_2506_11355
