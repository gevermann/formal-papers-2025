module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartung, Karl Jansen, "Convergence
   and efficiency proof of quantum imaginary time evolution for bounded order systems",
   arXiv:2506.03014, https://arxiv.org/abs/2506.03014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03014.Convergence
public import Papers.arxiv_2506_03014.Defs

import Papers.arxiv_2506_03014.Complexity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 obstructions to local-circuit compilation and non-vacuity (`arXiv:2506.03014`)

This module proves public refutations under all standing and local hypotheses of the fixed-order
local-circuit compilation claims in `imaginarytimeevolution.tex`, lines 113–115 (on which Theorem 1
part 2 at line 74 depends), together with an unconditional joint non-vacuity witness:

* `local_unitary_ite_error_lower_bound`, `not_local_unitary_ite_exact`,
  `not_local_unitary_ite_quadratic_error`: on the two-qubit Bell state with `S = Z₀`, every
  1-qubit unitary on qubit `0` (even up to arbitrary global phase) incurs squared error
  `≥ sinh² δ / cosh (2 δ)` and `Ω(δ)` `ℓ²`-error, refuting exact and `O(δ²)` compilation.
* `bell_omega_maximized_at_identity`: `Ω(δ, U)` is globally maximized at `U = I` for all `δ`.
* `not_local_circuit_convergence_bell`, `local_circuit_convergence_prob_lt_one`: on the 1-local
  Hamiltonian `H = Z₀ + Z₁`, no 1-qubit circuit raises Bell-state ground fidelity above `1 / 2`,
  and a positive-measure spherical neighbourhood of the Bell state has fidelity `< 3 / 4`.
* `not_two_local_ite_quadratic_error_from_uniform`: on the 2-local Pauli-`Z` Hamiltonian
  `H = Z₀ Z₂ + Z₁ Z₂ + Z₀ + Z₁` from `|+⟩^{⊗ 3}`, at every `t > 0`, no 2-qubit unitary on
  `{0, 1}` approximates the `S = Z₀ Z₁` step to `O(δ²)` error.
* `standing_hypotheses_nonvacuous`: unconditional joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2506_03014

open PaperLib Matrix Finset Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Case-2 disproofs of local-circuit compilation (`imaginarytimeevolution.tex`, L113–115) -/

private lemma norm_iteUnnorm_bell (δ : ℝ) :
    ‖iteUnnorm (pauliZOnQubit 2 0) δ twoQubitBell‖ ^ 2 = Real.cosh (2 * δ) := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool]
  simp only [iteUnnorm_pauliZ0, twoQubitBell_apply, show ((0 : Fin 2) == 1) = false from rfl,
    show ((1 : Fin 2) == 1) = true from rfl, show ((0 : Fin 2) == 0) = true from rfl,
    show ((1 : Fin 2) == 0) = false from rfl, Cslib.BitString.signVal_false,
    Cslib.BitString.signVal_true, mul_one, mul_neg, Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul]
  rw [Real.cosh_eq]
  have h1 : -(((2 : ℕ) : ℝ) * δ) = -(2 * δ) := by push_cast; ring
  rw [h1, neg_neg]; ring

private lemma unitary_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i j : ι) : ‖U.1 i j‖ ≤ 1 := by
  have hmem := Matrix.mem_unitaryGroup_iff.mp U.2
  have hdiag := congrArg (fun M : Matrix ι ι ℂ ↦ M i i) hmem
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at hdiag
  have hsq : ∑ k : ι, ‖U.1 i k‖ ^ 2 = 1 := by
    have hre := congrArg (RCLike.re (K := ℂ)) hdiag
    simp only [map_sum, RCLike.re_to_complex, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    generalize U.1 i k = z
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle : ‖U.1 i j‖ ^ 2 ≤ 1 := by
    rw [← hsq]
    exact Finset.single_le_sum (f := fun k ↦ ‖U.1 i k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U.1 i j)]

private lemma bell_place_qubit0_eval (U : Cslib.Quantum.Gate 1) (x : Fin 2 → Bool) :
    (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) twoQubitBell).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * U.1 (fun _ ↦ x 0) (fun _ ↦ x 1) := by
  rw [Cslib.Quantum.unitaryEquiv_apply]
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.place_apply, sum_fin2_bool,
    twoQubitBell_apply]
  have hcheck : ∀ z : Fin 2 → Bool,
      (∀ j : Fin 2, (¬∃ i : Fin 1, qubit0Emb i = j) → x j = z j) ↔ x 1 = z 1 := by
    intro z
    constructor
    · intro h; exact h 1 (fun ⟨i, hi⟩ ↦ by change (0 : Fin 2) = 1 at hi; exact Fin.zero_ne_one hi)
    · intro h j hj
      fin_cases j
      · exact False.elim (hj ⟨0, rfl⟩)
      · simpa using h
  have hcomp : ∀ z : Fin 2 → Bool, z ∘ qubit0Emb = fun _ ↦ z 0 := fun z ↦ by
    ext i; fin_cases i; rfl
  simp_rw [hcheck, hcomp]
  simp only [show ((0 : Fin 2) == 1) = false from rfl,
    show ((1 : Fin 2) == 1) = true from rfl, show ((0 : Fin 2) == 0) = true from rfl,
    show ((1 : Fin 2) == 0) = false from rfl]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, mul_comm]

/-- **Quantitative Case-2 obstruction for 1-local unitary ITE compilation**
(`imaginarytimeevolution.tex`, lines 113–115): on the two-qubit Bell state with `S = Z₀`, every
1-qubit unitary `U` placed on qubit `0` (even up to an arbitrary global phase `c` with `‖c‖ = 1`)
incurs squared `ℓ²`-error at least `sinh² δ / cosh (2 δ)`. -/
theorem local_unitary_ite_error_lower_bound (δ : ℝ) (U : Cslib.Quantum.Gate 1) {c : ℂ}
    (hc : ‖c‖ = 1) :
    Real.sinh δ ^ 2 / Real.cosh (2 * δ) ≤
      ‖c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) twoQubitBell -
        iteState (pauliZOnQubit 2 0) δ twoQubitBell‖ ^ 2 := by
  set ψV := Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) twoQubitBell
  set φ := iteState (pauliZOnQubit 2 0) δ twoQubitBell
  have hbell_ne : twoQubitBell ≠ 0 := by intro h; have := norm_twoQubitBell; simp [h] at this
  have hψV_norm : ‖c • ψV‖ = 1 := by
    rw [norm_smul, hc, one_mul, (Cslib.Quantum.unitaryEquiv _).norm_map, norm_twoQubitBell]
  have hφ_norm : ‖φ‖ = 1 := PaperLib.Quantum.norm_iteState _ δ hbell_ne
  have hnorm_un : ‖iteUnnorm (pauliZOnQubit 2 0) δ twoQubitBell‖ =
      Real.sqrt (Real.cosh (2 * δ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_iteUnnorm_bell]
  have hinner_eval :
      @inner ℂ _ _ (c • ψV) φ =
        starRingEnd ℂ c *
          ((Real.exp (-δ) * starRingEnd ℂ (U.1 (fun _ ↦ false) (fun _ ↦ false)) +
            Real.exp δ * starRingEnd ℂ (U.1 (fun _ ↦ true) (fun _ ↦ true))) /
            (2 * Real.sqrt (Real.cosh (2 * δ)) : ℂ)) := by
    rw [inner_smul_left, PiLp.inner_apply, sum_fin2_bool]
    dsimp only [φ, ψV]
    simp_rw [iteState_apply, hnorm_un, bell_place_qubit0_eval, iteUnnorm_pauliZ0,
      twoQubitBell_apply]
    simp only [show ((0 : Fin 2) == 1) = false from rfl, show ((1 : Fin 2) == 1) = true from rfl,
      show ((0 : Fin 2) == 0) = true from rfl, show ((1 : Fin 2) == 0) = false from rfl,
      Cslib.BitString.signVal_false, Cslib.BitString.signVal_true, mul_one, mul_neg,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, add_zero,
      RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsqrt_ne : (Real.sqrt (Real.cosh (2 * δ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne'
    have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    congr 1
    field_simp [hsqrt_ne, hsqrt2_ne]
    linear_combination
      -((Real.exp (-δ) : ℂ) * starRingEnd ℂ (U.1 (fun _ ↦ false) (fun _ ↦ false)) +
        (Real.exp δ : ℂ) * starRingEnd ℂ (U.1 (fun _ ↦ true) (fun _ ↦ true))) * hsq2
  have hinner_le : ‖@inner ℂ _ _ (c • ψV) φ‖ ≤
      Real.cosh δ / Real.sqrt (Real.cosh (2 * δ)) := by
    rw [hinner_eval, norm_mul, Complex.norm_conj, hc, one_mul, norm_div]
    have hnum_le :
        ‖(Real.exp (-δ) : ℂ) * starRingEnd ℂ (U.1 (fun _ ↦ false) (fun _ ↦ false)) +
          (Real.exp δ : ℂ) * starRingEnd ℂ (U.1 (fun _ ↦ true) (fun _ ↦ true))‖ ≤
          Real.exp (-δ) + Real.exp δ := by
      calc
        _ ≤ ‖(Real.exp (-δ) : ℂ) *
                starRingEnd ℂ (U.1 (fun _ ↦ false) (fun _ ↦ false))‖ +
            ‖(Real.exp δ : ℂ) *
                starRingEnd ℂ (U.1 (fun _ ↦ true) (fun _ ↦ true))‖ :=
          norm_add_le _ _
        _ = Real.exp (-δ) * ‖U.1 (fun _ ↦ false) (fun _ ↦ false)‖ +
            Real.exp δ * ‖U.1 (fun _ ↦ true) (fun _ ↦ true)‖ := by
          simp only [norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ Real.exp (-δ) * 1 + Real.exp δ * 1 := by
          gcongr <;> exact unitary_entry_norm_le_one U _ _
        _ = Real.exp (-δ) + Real.exp δ := by ring
    have hden : ‖(2 * Real.sqrt (Real.cosh (2 * δ)) : ℂ)‖ =
        2 * Real.sqrt (Real.cosh (2 * δ)) := by
      have : (2 * Real.sqrt (Real.cosh (2 * δ)) : ℂ) =
          ((2 * Real.sqrt (Real.cosh (2 * δ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hden]
    calc
      _ ≤ (Real.exp (-δ) + Real.exp δ) / (2 * Real.sqrt (Real.cosh (2 * δ))) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = Real.cosh δ / Real.sqrt (Real.cosh (2 * δ)) := by
        rw [Real.cosh_eq δ]; ring
  have hdist : ‖c • ψV - φ‖ ^ 2 = 2 - 2 * RCLike.re (@inner ℂ _ _ (c • ψV) φ) := by
    have hpol : ‖c • ψV - φ‖ ^ 2 = ‖c • ψV‖ ^ 2 - 2 * @inner ℝ _ _ (c • ψV) φ + ‖φ‖ ^ 2 :=
      norm_sub_sq_real _ _
    have hre : @inner ℝ _ _ (c • ψV) φ = RCLike.re (@inner ℂ _ _ (c • ψV) φ) := by
      have h1 := norm_add_sq_real (c • ψV) φ
      have h2 := norm_add_sq (𝕜 := ℂ) (c • ψV) φ
      linarith
    rw [hpol, hre, hψV_norm, hφ_norm]; ring
  have hre_le : RCLike.re (@inner ℂ _ _ (c • ψV) φ) ≤
      Real.cosh δ / Real.sqrt (Real.cosh (2 * δ)) :=
    (Complex.re_le_norm _).trans hinner_le
  have halg : Real.sinh δ ^ 2 / Real.cosh (2 * δ) ≤
      2 * (1 - Real.cosh δ / Real.sqrt (Real.cosh (2 * δ))) := by
    have hc2_pos : 0 < Real.cosh (2 * δ) := Real.cosh_pos _
    have hs2_pos : 0 < Real.sqrt (Real.cosh (2 * δ)) := Real.sqrt_pos.mpr hc2_pos
    have hsq2 : Real.sqrt (Real.cosh (2 * δ)) ^ 2 = Real.cosh (2 * δ) :=
      Real.sq_sqrt hc2_pos.le
    have hident : Real.cosh (2 * δ) - Real.cosh δ ^ 2 = Real.sinh δ ^ 2 := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq]
      have h1 : Real.exp (2 * δ) = Real.exp δ * Real.exp δ := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(2 * δ)) = Real.exp (-δ) * Real.exp (-δ) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
      rw [h1, h2]; nlinarith [h3]
    rw [div_le_iff₀ hc2_pos]
    have hdiff :
        2 * (1 - Real.cosh δ / Real.sqrt (Real.cosh (2 * δ))) * Real.cosh (2 * δ) -
          Real.sinh δ ^ 2 =
          (Real.sqrt (Real.cosh (2 * δ)) - Real.cosh δ) ^ 2 := by
      have hne : Real.sqrt (Real.cosh (2 * δ)) ≠ 0 := hs2_pos.ne'
      field_simp [hne]
      rw [← hident]
      linear_combination (2 * Real.cosh δ - Real.sqrt (Real.cosh (2 * δ))) * hsq2
    linarith [sq_nonneg (Real.sqrt (Real.cosh (2 * δ)) - Real.cosh δ)]
  linarith

/-- **Refutation of exact 1-local unitary ITE compilation** (`imaginarytimeevolution.tex`,
line 113): for every `δ ≠ 0`, no 1-qubit unitary on qubit `0` (even up to arbitrary global phase)
equals the normalized imaginary time step `iteState (pauliZOnQubit 2 0) δ twoQubitBell`. -/
theorem not_local_unitary_ite_exact {δ : ℝ} (hδ : δ ≠ 0) (U : Cslib.Quantum.Gate 1) {c : ℂ}
    (hc : ‖c‖ = 1) :
    c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) twoQubitBell ≠
      iteState (pauliZOnQubit 2 0) δ twoQubitBell := by
  intro heq
  have hlb := local_unitary_ite_error_lower_bound δ U hc
  rw [heq, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hlb
  have hsinh : Real.sinh δ ≠ 0 := by
    intro h0
    rw [Real.sinh_eq] at h0
    have hexp : Real.exp δ = Real.exp (-δ) := by linarith
    have := Real.exp_injective hexp
    exact hδ (by linarith)
  have hpos : 0 < Real.sinh δ ^ 2 / Real.cosh (2 * δ) :=
    div_pos (sq_pos_of_ne_zero hsinh) (Real.cosh_pos _)
  linarith

/-- **Refutation of `O(δ²)` local-unitary ITE compilation** (`imaginarytimeevolution.tex`,
line 113): no constant `C` bounds the `ℓ²`-error of a 1-qubit unitary on qubit `0` (even up to
arbitrary global phase) by `C δ²` for all `δ ∈ (0, 1)`. -/
theorem not_local_unitary_ite_quadratic_error :
    ¬ ∃ C : ℝ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (U : Cslib.Quantum.Gate 1) (c : ℂ), ‖c‖ = 1 ∧
        ‖c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) twoQubitBell -
          iteState (pauliZOnQubit 2 0) δ twoQubitBell‖ ≤ C * δ ^ 2 := by
  rintro ⟨C, hC⟩
  let M : ℝ := (|C| + 1) * Real.sqrt (Real.cosh 2)
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) ((2 * M)⁻¹)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr (by positivity))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_inv : δ ≤ (2 * M)⁻¹ := min_le_right _ _
  obtain ⟨U, c, hc, hbound⟩ := hC δ ⟨hδ_pos, hδ_lt1⟩
  have hlb := local_unitary_ite_error_lower_bound δ U hc
  have hsinh_ge : δ ≤ Real.sinh δ := by
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦
          ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt)
        (fun t _ ↦
          ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
        fun t _ ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh t - t) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      have hcosh : 1 ≤ Real.cosh t := Real.one_le_cosh t
      linarith
    have h0 := hmono le_rfl hδ_pos.le hδ_pos.le
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith
  have hcosh_le : Real.cosh (2 * δ) ≤ Real.cosh 2 := by
    have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (Real.hasDerivAt_cosh t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (Real.hasDerivAt_cosh t).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [(Real.hasDerivAt_cosh t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hsinh_nn : 0 ≤ Real.sinh t := by
        rw [Real.sinh_eq]
        have : 1 ≤ Real.exp t := Real.one_le_exp ht0
        have : Real.exp (-t) ≤ 1 := by
          rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_exp ht0)
        linarith
      exact hsinh_nn
    exact hmono (show (0 : ℝ) ≤ 2 * δ by linarith) (show (0 : ℝ) ≤ 2 by norm_num) (by linarith)
  have herr_ge : δ / Real.sqrt (Real.cosh 2) ≤
      ‖c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) twoQubitBell -
        iteState (pauliZOnQubit 2 0) δ twoQubitBell‖ := by
    have hsq_ge : (δ / Real.sqrt (Real.cosh 2)) ^ 2 ≤
        ‖c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U) twoQubitBell -
          iteState (pauliZOnQubit 2 0) δ twoQubitBell‖ ^ 2 := by
      calc
        (δ / Real.sqrt (Real.cosh 2)) ^ 2 = δ ^ 2 / Real.cosh 2 := by
          rw [div_pow, Real.sq_sqrt (Real.cosh_pos 2).le]
        _ ≤ Real.sinh δ ^ 2 / Real.cosh (2 * δ) :=
          div_le_div₀ (sq_nonneg _) (by nlinarith [hsinh_ge, hδ_pos]) (Real.cosh_pos _) hcosh_le
        _ ≤ _ := hlb
    nlinarith [norm_nonneg (c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb U)
      twoQubitBell - iteState (pauliZOnQubit 2 0) δ twoQubitBell),
      div_nonneg hδ_pos.le (Real.sqrt_nonneg (Real.cosh 2))]
  have hC_le : C * δ ^ 2 ≤ |C| * δ ^ 2 := by
    nlinarith [le_abs_self C, sq_nonneg δ]
  have hcontra : δ / Real.sqrt (Real.cosh 2) ≤ |C| * δ ^ 2 :=
    herr_ge.trans (hbound.trans hC_le)
  have hdiv : 1 ≤ |C| * Real.sqrt (Real.cosh 2) * δ := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr (Real.cosh_pos 2))).mp hcontra
    have h2 : 1 * δ ≤ (|C| * Real.sqrt (Real.cosh 2) * δ) * δ := by linarith
    exact le_of_mul_le_mul_right h2 hδ_pos
  have hlt : |C| * Real.sqrt (Real.cosh 2) * δ < 1 := by
    have hleM : |C| * Real.sqrt (Real.cosh 2) < M := by
      dsimp only [M]
      have : 0 < Real.sqrt (Real.cosh 2) := Real.sqrt_pos.mpr (Real.cosh_pos 2)
      nlinarith
    have hmul : M * δ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hδ_le_inv hM_pos.le
      have hsimp : M * (2 * M)⁻¹ = 1 / 2 := by field_simp [hM_pos.ne']
      linarith
    nlinarith
  linarith

/-- **Global maximization of `Ω(δ, U)` at the identity** (`imaginarytimeevolution.tex`,
line 115): on the two-qubit Bell state with `S = Z₀`, every 1-qubit unitary `U` placed on
qubit `0` satisfies `Ω(δ, U) ≤ cosh δ = Ω(δ, I)` for all `δ ∈ ℝ`, so maximising `Ω` (and
homotopy continuation from `U(0) = I`) remains stuck at the identity. -/
theorem bell_omega_maximized_at_identity (δ : ℝ) (U : Cslib.Quantum.Gate 1) :
    omegaFunctional (pauliZOnQubit 2 0) 1 δ
        (Cslib.Quantum.place qubit0Emb U : Matrix _ _ ℂ) twoQubitBell ≤ Real.cosh δ ∧
      omegaFunctional (pauliZOnQubit 2 0) 1 δ
        (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) twoQubitBell = Real.cosh δ := by
  have hval : ∀ V : Cslib.Quantum.Gate 1,
      omegaFunctional (pauliZOnQubit 2 0) 1 δ
          (Cslib.Quantum.place qubit0Emb V).1 twoQubitBell =
        (Real.exp (-δ) * (V.1 (fun _ ↦ false) (fun _ ↦ false)).re +
          Real.exp δ * (V.1 (fun _ ↦ true) (fun _ ↦ true)).re) / 2 := by
    intro V
    rw [omegaFunctional_eq_re_inner]
    have harg : (-(δ * 1 : ℝ) : ℂ) = -(δ : ℂ) := by push_cast; ring
    rw [harg, PiLp.inner_apply, map_sum, sum_fin2_bool]
    have heval_step : ∀ x : Fin 2 → Bool,
        ((NormedSpace.exp ((-(δ : ℂ)) • pauliZOnQubit 2 0)) *ᵥ
          ((Cslib.Quantum.place qubit0Emb V).1 *ᵥ twoQubitBell.ofLp)) x =
          (Real.exp (-δ * Cslib.BitString.signVal (x 0)) : ℂ) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * V.1 (fun _ ↦ x 0) (fun _ ↦ x 1) := by
      intro x
      have h1 := iteUnnorm_pauliZ0 δ
        (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit0Emb V) twoQubitBell) x
      rw [iteUnnorm_apply, Cslib.Quantum.unitaryEquiv_apply] at h1
      rw [h1, ← Cslib.Quantum.unitaryEquiv_apply, bell_place_qubit0_eval, mul_assoc]
    simp_rw [heval_step]
    simp only [twoQubitBell_apply, show ((0 : Fin 2) == 1) = false from rfl,
      show ((1 : Fin 2) == 1) = true from rfl, show ((0 : Fin 2) == 0) = true from rfl,
      show ((1 : Fin 2) == 0) = false from rfl, Cslib.BitString.signVal_false,
      Cslib.BitString.signVal_true, mul_one, mul_neg, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, RCLike.inner_apply, mul_zero, map_zero, add_zero,
      Complex.conj_ofReal, RCLike.re_to_complex]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsimp : ∀ (e : ℝ) (z : ℂ),
        (((e : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)).re) =
          e * z.re / 2 := by
      intro e z
      have hcomm : (e : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
          ((e / 2 : ℝ) : ℂ) * z := by
        calc
          _ = (e : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * z := by
            ring
          _ = (e : ℂ) * ((1 / 2 : ℝ) : ℂ) * z := by rw [h2]
          _ = ((e / 2 : ℝ) : ℂ) * z := by push_cast; ring
      rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hsimp, hsimp, neg_neg]
    ring
  constructor
  · rw [hval U, Real.cosh_eq]
    have h0 : (U.1 (fun _ ↦ false) (fun _ ↦ false)).re ≤ 1 :=
      (Complex.re_le_norm _).trans (unitary_entry_norm_le_one U _ _)
    have h1 : (U.1 (fun _ ↦ true) (fun _ ↦ true)).re ≤ 1 :=
      (Complex.re_le_norm _).trans (unitary_entry_norm_le_one U _ _)
    have he1 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
    have he2 : 0 ≤ Real.exp δ := (Real.exp_pos _).le
    nlinarith
  · have hone : (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        (Cslib.Quantum.place qubit0Emb (1 : Cslib.Quantum.Gate 1)).1 := by
      rw [map_one]; rfl
    rw [hone, hval 1, Real.cosh_eq]
    simp only [Submonoid.coe_one, Matrix.one_apply_eq, Complex.one_re, mul_one]
    ring

/-! ### Global 1-qubit circuit obstruction and positive-measure failure on `H = Z₀ + Z₁` -/

private lemma hamiltonianZ0Z1_ground :
    let hH := hamiltonianZ0Z1.isHermitian_toMatrix
    groundEnergy hH = -2 ∧
      groundMultiplicity hH = 1 ∧
      spectralGap hH = 2 ∧
      ∀ ψ : QubitSpace 2, ‖groundProjection hH ψ‖ ^ 2 = ‖ψ.ofLp (fun _ ↦ true)‖ ^ 2 := by
  set hH := hamiltonianZ0Z1.isHermitian_toMatrix
  have hmul : ∀ (j : Fin (Fintype.card (Fin 2 → Bool))) (z : Fin 2 → Bool),
      (sortedEigenvalues hH j - hamiltonianZ0Z1Z.energy z) *
        @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
    intro j z
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
    have h := hsym (sortedEigenbasis hH j) (Cslib.Quantum.ket z)
    have hl : (Matrix.toEuclideanLin hamiltonianZ0Z1.toMatrix) (sortedEigenbasis hH j) =
        (sortedEigenvalues hH j : ℂ) • sortedEigenbasis hH j :=
      WithLp.ofLp_injective 2 (PaperLib.Quantum.mulVec_sortedEigenbasis hH j)
    have hr : (Matrix.toEuclideanLin hamiltonianZ0Z1.toMatrix) (Cslib.Quantum.ket z) =
        (hamiltonianZ0Z1Z.energy z : ℂ) • Cslib.Quantum.ket z :=
      WithLp.ofLp_injective 2 (hamiltonianZ0Z1Z.mulVec_ket z)
    rw [hl, hr, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    have hsub : ((sortedEigenvalues hH j : ℂ) - (hamiltonianZ0Z1Z.energy z : ℂ)) *
        @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
      linear_combination h
    simpa only [Complex.ofReal_sub] using hsub
  let z11 : Fin 2 → Bool := fun _ ↦ true
  have he11 : hamiltonianZ0Z1Z.energy z11 = -2 := by
    rw [hamiltonianZ0Z1Z_energy]
    simp [z11, Cslib.BitString.signVal_true]; norm_num
  have he_ge : ∀ z : Fin 2 → Bool, z ≠ z11 → 0 ≤ hamiltonianZ0Z1Z.energy z := by
    intro z hz
    rw [hamiltonianZ0Z1Z_energy]
    cases h0 : z 0 <;> cases h1 : z 1
    · simp [Cslib.BitString.signVal_false]
    · simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    · simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    · exfalso; apply hz; ext i; fin_cases i <;> assumption
  have hex_eig : ∀ z : Fin 2 → Bool,
      ∃ j : Fin (Fintype.card (Fin 2 → Bool)),
        sortedEigenvalues hH j = hamiltonianZ0Z1Z.energy z := by
    intro z
    by_contra hnone; push Not at hnone
    have hket0 : Cslib.Quantum.ket z = 0 := by
      rw [← (sortedEigenbasis hH).sum_repr' (Cslib.Quantum.ket z)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (sortedEigenvalues hH j : ℂ) - (hamiltonianZ0Z1Z.energy z : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hnone j))
      have h0 := (mul_eq_zero.mp (hmul j z)).resolve_left hne
      simp [h0]
    have := congrArg (fun v : QubitSpace 2 ↦ v.ofLp z) hket0
    simp [Cslib.Quantum.ket_apply] at this
  have hge_neg2 : ∀ j, -2 ≤ sortedEigenvalues hH j := by
    intro j
    by_contra hlt; push Not at hlt
    have hv0 : sortedEigenbasis hH j = 0 := by
      ext z
      have hz_ge : -2 ≤ hamiltonianZ0Z1Z.energy z := by
        by_cases hz : z = z11
        · rw [hz, he11]
        · linarith [he_ge z hz]
      have hne : (sortedEigenvalues hH j : ℂ) - (hamiltonianZ0Z1Z.energy z : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      have h0 := (mul_eq_zero.mp (hmul j z)).resolve_left hne
      have hval : @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) =
          starRingEnd ℂ ((sortedEigenbasis hH j).ofLp z) := by
        simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
      rw [hval] at h0
      exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h0
    exact (sortedEigenbasis hH).orthonormal.ne_zero j hv0
  obtain ⟨j11, hj11⟩ := hex_eig z11
  have hground : groundEnergy hH = -2 := by
    have h0_eq : sortedEigenvalues hH ⟨0, Fintype.card_pos⟩ = groundEnergy hH :=
      (PaperLib.Quantum.sortedEigenvalues_eq_groundEnergy_iff hH ⟨0, Fintype.card_pos⟩).mpr
        (PaperLib.Quantum.groundMultiplicity_pos hH)
    exact le_antisymm (by rw [← he11, ← hj11]; exact PaperLib.Quantum.groundEnergy_le hH j11)
      (by rw [← h0_eq]; exact hge_neg2 _)
  have hμ : groundMultiplicity hH = 1 := by
    have horth_off : ∀ (j : Fin (Fintype.card (Fin 2 → Bool))) (z : Fin 2 → Bool),
        j.val < groundMultiplicity hH → z ≠ z11 →
          @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) = 0 := by
      intro j z hj hz
      have hj_eq := (sortedEigenvalues_eq_groundEnergy_iff hH j).mpr hj
      have hne : (sortedEigenvalues hH j : ℂ) - (hamiltonianZ0Z1Z.energy z : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]
        refine Complex.ofReal_ne_zero.mpr ?_
        rw [hj_eq, hground]
        linarith [he_ge z hz]
      exact (mul_eq_zero.mp (hmul j z)).resolve_left hne
    have hμ_le1 : groundMultiplicity hH ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hcard4 : Fintype.card (Fin 2 → Bool) = 4 := by simp
      let j0 : Fin (Fintype.card (Fin 2 → Bool)) := ⟨0, by omega⟩
      let j1 : Fin (Fintype.card (Fin 2 → Bool)) := ⟨1, by omega⟩
      have hj01 : j0 ≠ j1 := by simp [j0, j1]
      have hcol : ∀ (j : Fin (Fintype.card (Fin 2 → Bool))), j.val < groundMultiplicity hH →
          sortedEigenbasis hH j =
            (@inner ℂ _ _ (Cslib.Quantum.ket z11) (sortedEigenbasis hH j)) •
              Cslib.Quantum.ket z11 := by
        intro j hj
        ext z
        by_cases hz : z = z11
        · subst hz; simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
        · have h0 := horth_off j z hj hz
          have hval : @inner ℂ _ _ (sortedEigenbasis hH j) (Cslib.Quantum.ket z) =
              starRingEnd ℂ ((sortedEigenbasis hH j).ofLp z) := by
            simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
          rw [hval] at h0
          simp [Cslib.Quantum.ket_apply, hz,
            (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h0]
      have h0 := hcol j0 (by simp [j0]; omega)
      have h1 := hcol j1 (by simp [j1]; omega)
      have horth01 : @inner ℂ _ _ (sortedEigenbasis hH j0) (sortedEigenbasis hH j1) = 0 :=
        (sortedEigenbasis hH).orthonormal.2 hj01
      rw [h0, h1, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        Cslib.Quantum.norm_ket] at horth01
      have hnorm0 : ‖@inner ℂ _ _ (Cslib.Quantum.ket z11) (sortedEigenbasis hH j0)‖ = 1 := by
        have := congrArg (‖·‖) h0
        rw [(sortedEigenbasis hH).orthonormal.1 j0, norm_smul, Cslib.Quantum.norm_ket,
          mul_one] at this
        exact this.symm
      have hnorm1 : ‖@inner ℂ _ _ (Cslib.Quantum.ket z11) (sortedEigenbasis hH j1)‖ = 1 := by
        have := congrArg (‖·‖) h1
        rw [(sortedEigenbasis hH).orthonormal.1 j1, norm_smul, Cslib.Quantum.norm_ket,
          mul_one] at this
        exact this.symm
      have hne0 : @inner ℂ _ _ (Cslib.Quantum.ket z11) (sortedEigenbasis hH j0) ≠ 0 := by
        intro h; rw [h, norm_zero] at hnorm0; norm_num at hnorm0
      have hne1 : @inner ℂ _ _ (Cslib.Quantum.ket z11) (sortedEigenbasis hH j1) ≠ 0 := by
        intro h; rw [h, norm_zero] at hnorm1; norm_num at hnorm1
      simp only [one_pow, RCLike.ofReal_one, mul_one] at horth01
      rcases mul_eq_zero.mp horth01 with hc0 | hc1
      · exact hne0 ((map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp hc0)
      · exact hne1 hc1
    have hpos := groundMultiplicity_pos hH
    omega
  have hgap : spectralGap hH = 2 := by
    have hlt4 : groundMultiplicity hH < Fintype.card (Fin 2 → Bool) := by
      rw [hμ]; simp
    rw [spectralGap_eq_sub hH hlt4, hground]
    have hlam1_ge : 0 ≤ sortedEigenvalues hH ⟨groundMultiplicity hH, hlt4⟩ := by
      by_contra hlt; push Not at hlt
      have hv0 : sortedEigenbasis hH ⟨groundMultiplicity hH, hlt4⟩ = 0 := by
        ext z
        by_cases hz : z = z11
        · subst hz
          have h0 : @inner ℂ _ _ (sortedEigenbasis hH ⟨groundMultiplicity hH, hlt4⟩)
              (Cslib.Quantum.ket z11) = 0 := by
            have hne : (sortedEigenvalues hH ⟨groundMultiplicity hH, hlt4⟩ : ℂ) -
                (hamiltonianZ0Z1Z.energy z11 : ℂ) ≠ 0 := by
              rw [← Complex.ofReal_sub]
              have hne_g : sortedEigenvalues hH ⟨groundMultiplicity hH, hlt4⟩ ≠
                  groundEnergy hH := fun heq ↦
                lt_irrefl _ ((PaperLib.Quantum.sortedEigenvalues_eq_groundEnergy_iff hH _).mp heq)
              exact Complex.ofReal_ne_zero.mpr
                (by rw [he11, ← hground]; exact sub_ne_zero.mpr hne_g)
            exact (mul_eq_zero.mp (hmul _ z11)).resolve_left hne
          have hval : @inner ℂ _ _ (sortedEigenbasis hH ⟨groundMultiplicity hH, hlt4⟩)
              (Cslib.Quantum.ket z11) =
              starRingEnd ℂ ((sortedEigenbasis hH ⟨groundMultiplicity hH, hlt4⟩).ofLp z11) := by
            simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
          rw [hval] at h0
          exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h0
        · have hne : (sortedEigenvalues hH ⟨groundMultiplicity hH, hlt4⟩ : ℂ) -
              (hamiltonianZ0Z1Z.energy z : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_sub]
            exact Complex.ofReal_ne_zero.mpr (by linarith [he_ge z hz])
          have h0 := (mul_eq_zero.mp (hmul _ z)).resolve_left hne
          have hval : @inner ℂ _ _ (sortedEigenbasis hH ⟨groundMultiplicity hH, hlt4⟩)
              (Cslib.Quantum.ket z) =
              starRingEnd ℂ ((sortedEigenbasis hH ⟨groundMultiplicity hH, hlt4⟩).ofLp z) := by
            simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
          rw [hval] at h0
          exact (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h0
      exact (sortedEigenbasis hH).orthonormal.ne_zero _ hv0
    obtain ⟨j01, hj01⟩ := hex_eig (fun i ↦ i == 1)
    have he01 : hamiltonianZ0Z1Z.energy (fun i ↦ i == 1) = 0 := by
      rw [hamiltonianZ0Z1Z_energy]
      simp [Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    have hj01_ge : groundMultiplicity hH ≤ j01.val := by
      by_contra hlt; push Not at hlt
      have := (PaperLib.Quantum.sortedEigenvalues_eq_groundEnergy_iff hH j01).mpr hlt
      linarith [hj01, he01, hground]
    have hlam1_le : sortedEigenvalues hH ⟨groundMultiplicity hH, hlt4⟩ ≤ 0 := by
      have := sortedEigenvalues_monotone hH
        (show (⟨groundMultiplicity hH, hlt4⟩ : Fin _) ≤ j01 from Fin.le_def.mpr hj01_ge)
      linarith [hj01, he01]
    linarith
  have hproj_norm : ∀ ψ : QubitSpace 2,
      ‖groundProjection hH ψ‖ ^ 2 = ‖ψ.ofLp z11‖ ^ 2 := by
    intro ψ
    have hlt4 : 0 < Fintype.card (Fin 2 → Bool) := by simp
    let j0 : Fin (Fintype.card (Fin 2 → Bool)) := ⟨0, hlt4⟩
    have hP0 : groundProjection hH ψ = (@inner ℂ _ _ (sortedEigenbasis hH j0) ψ) •
        sortedEigenbasis hH j0 := by
      rw [← (sortedEigenbasis hH).sum_repr' (groundProjection hH ψ), Finset.sum_eq_single j0]
      · rw [inner_sortedEigenbasis_groundProjection, ite_eq_left (by rw [hμ]; simp [j0])]
      · intro k _ hk
        have hnot : ¬ k.val < groundMultiplicity hH := by
          rw [hμ]; intro hlt; exact hk (Fin.ext (show k.val = j0.val by dsimp only [j0]; omega))
        rw [inner_sortedEigenbasis_groundProjection, ite_eq_right hnot, zero_smul]
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    have hv0 : sortedEigenbasis hH j0 =
        (@inner ℂ _ _ (Cslib.Quantum.ket z11) (sortedEigenbasis hH j0)) •
          Cslib.Quantum.ket z11 := by
      ext z
      by_cases hz : z = z11
      · subst hz; simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
      · have hj0_eq : sortedEigenvalues hH j0 = -2 := by
          rw [← hground]
          exact (sortedEigenvalues_eq_groundEnergy_iff hH j0).mpr (by rw [hμ]; simp [j0])
        have hne : (sortedEigenvalues hH j0 : ℂ) - (hamiltonianZ0Z1Z.energy z : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr (by rw [hj0_eq]; linarith [he_ge z hz])
        have h0 := (mul_eq_zero.mp (hmul j0 z)).resolve_left hne
        have hval : @inner ℂ _ _ (sortedEigenbasis hH j0) (Cslib.Quantum.ket z) =
            starRingEnd ℂ ((sortedEigenbasis hH j0).ofLp z) := by
          simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
        rw [hval] at h0
        simp [Cslib.Quantum.ket_apply, hz,
          (map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp h0]
    have hc_norm : ‖@inner ℂ _ _ (Cslib.Quantum.ket z11) (sortedEigenbasis hH j0)‖ = 1 := by
      have := congrArg (‖·‖) hv0
      rw [(sortedEigenbasis hH).orthonormal.1 j0, norm_smul, Cslib.Quantum.norm_ket,
        mul_one] at this
      exact this.symm
    rw [hP0, norm_smul, (sortedEigenbasis hH).orthonormal.1 j0, mul_one, hv0, inner_smul_left,
      norm_mul, Complex.norm_conj, hc_norm, one_mul]
    have hinner_ket : @inner ℂ _ _ (Cslib.Quantum.ket z11) ψ = ψ.ofLp z11 := by
      simp [PiLp.inner_apply, Cslib.Quantum.ket_apply]
    rw [hinner_ket]
  exact ⟨hground, hμ, hgap, hproj_norm⟩

private lemma oneQubit_circuit_matrix_factor (C : Cslib.Quantum.Circuit 2)
    (hC : ∀ g ∈ C, g.arity ≤ 1) :
    ∃ V₀ V₁ : Matrix.unitaryGroup Bool ℂ,
      ∀ y x : Fin 2 → Bool,
        C.matrix.1 y x =
          V₀.1 (y 0) (x 0) * V₁.1 (y 1) (x 1) := by
  induction C with
  | nil =>
    refine ⟨1, 1, fun y x ↦ ?_⟩
    by_cases h : y = x
    · subst h; simp
    · have hne : y 0 ≠ x 0 ∨ y 1 ≠ x 1 := by
        by_contra hall; push Not at hall
        exact h (by ext i; fin_cases i <;> [exact hall.1; exact hall.2])
      rcases hne with h0 | h1
      · simp [h, h0]
      · simp [h, h1]
  | cons g C ih =>
    obtain ⟨V₀, V₁, hCV⟩ := ih fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg')
    have hg := hC g List.mem_cons_self
    have harity : g.arity = 0 ∨ g.arity = 1 := by omega
    rcases harity with h0 | h1
    · -- `g.arity = 0`: `g.matrix` is a scalar phase `c • 1`.
      let c : ℂ := g.gate.1 (fun i ↦ Fin.elim0 (h0 ▸ i))
        (fun i ↦ Fin.elim0 (h0 ▸ i))
      have hc_unit : starRingEnd ℂ c * c = 1 := by
        have hmem := Matrix.mem_unitaryGroup_iff'.mp g.gate.2
        have hdiag := congrArg (fun M : Matrix (Fin g.arity → Bool) _ ℂ ↦
          M (fun i ↦ Fin.elim0 (h0 ▸ i)) (fun i ↦ Fin.elim0 (h0 ▸ i))) hmem
        simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply] at hdiag
        rw [Finset.sum_eq_single (fun i ↦ Fin.elim0 (h0 ▸ i))] at hdiag
        · exact hdiag
        · intro b _ hb; exfalso; apply hb; ext i; exact Fin.elim0 (h0 ▸ i)
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      let W₀ : Matrix Bool Bool ℂ := V₀.1 * (c • 1)
      have hW₀ : W₀ ∈ Matrix.unitaryGroup Bool ℂ := by
        have hc_mem : (c • (1 : Matrix Bool Bool ℂ)) ∈ Matrix.unitaryGroup Bool ℂ := by
          rw [Matrix.mem_unitaryGroup_iff]
          ext a b
          simp only [star_smul, RCLike.star_def, star_one, Algebra.mul_smul_comm, mul_one,
            Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
          by_cases hab : a = b
          · subst hab; rw [ite_eq_left rfl, mul_one, hc_unit]
          · simp [hab]
        exact Submonoid.mul_mem _ V₀.2 hc_mem
      refine ⟨⟨W₀, hW₀⟩, V₁, fun y x ↦ ?_⟩
      simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single x]
      · rw [hCV y x, Cslib.Quantum.PlacedGate.matrix_apply, ite_eq_left (fun _ _ ↦ rfl)]
        have hEq : (x ∘ g.wires) = (fun i ↦ Fin.elim0 (h0 ▸ i)) := by
          ext i; exact Fin.elim0 (h0 ▸ i)
        rw [hEq]
        simp only [W₀, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · intro z _ hzx
        rw [Cslib.Quantum.PlacedGate.matrix_apply]
        have hno : ¬ ∀ j : Fin 2, (¬∃ i : Fin g.arity, g.wires i = j) → z j = x j := by
          intro hall; apply hzx; ext j
          exact hall j fun ⟨i, _⟩ ↦ Fin.elim0 (h0 ▸ i)
        rw [ite_eq_right hno, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ x) hnot
    · -- `g.arity = 1`: `g.wires` maps `⟨0, _⟩` to either `0` or `1`.
      let i0 : Fin g.arity := ⟨0, by omega⟩
      let G : Matrix Bool Bool ℂ := fun a b ↦
        g.gate.1 (fun _ ↦ a) (fun _ ↦ b)
      have hG : G ∈ Matrix.unitaryGroup Bool ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        have hmem := Matrix.mem_unitaryGroup_iff.mp g.gate.2
        ext a b
        have h := congrArg (fun M : Matrix (Fin g.arity → Bool) _ ℂ ↦
          M (fun _ ↦ a) (fun _ ↦ b)) hmem
        simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] at h
        rw [Matrix.mul_apply, Fintype.sum_bool, add_comm]
        simp only [Matrix.star_apply]
        simp only [Matrix.one_apply, G]
        have heq_f : ∀ f : Fin g.arity → Bool, f = (fun _ ↦ f i0) := by
          intro f; ext i; congr 1; exact Fin.ext (by omega)
        have hsum : ∑ x : Fin g.arity → Bool,
            g.gate.1 (fun _ ↦ a) x *
              star (g.gate.1 (fun _ ↦ b) x) =
            g.gate.1 (fun _ ↦ a) (fun _ ↦ false) *
              star (g.gate.1 (fun _ ↦ b) (fun _ ↦ false)) +
            g.gate.1 (fun _ ↦ a) (fun _ ↦ true) *
              star (g.gate.1 (fun _ ↦ b) (fun _ ↦ true)) := by
          rw [show (Finset.univ : Finset (Fin g.arity → Bool)) =
              {fun _ ↦ false, fun _ ↦ true} from by
            ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            rw [heq_f f]; cases f i0 <;> simp]
          rw [Finset.sum_pair (by intro heq; have := congrFun heq i0; simp at this)]
        have hif : (if (fun _ : Fin g.arity ↦ a) = (fun _ ↦ b) then (1 : ℂ) else 0) =
            if a = b then 1 else 0 :=
          if_congr ⟨fun hab ↦ congrFun hab i0, fun hab ↦ by ext _; exact hab⟩ rfl rfl
        rw [← hsum, h, hif]
      have hw : g.wires i0 = 0 ∨ g.wires i0 = 1 := by
        generalize g.wires i0 = w
        fin_cases w <;> simp
      rcases hw with hw0 | hw1
      · refine ⟨V₀ * ⟨G, hG⟩, V₁, fun y x ↦ ?_⟩
        simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
        have hsupp : ∀ z : Fin 2 → Bool,
            g.matrix.1 z x =
              if z 1 = x 1 then G (z 0) (x 0) else 0 := by
          intro z
          rw [Cslib.Quantum.PlacedGate.matrix_apply]
          have hcond : (∀ j : Fin 2, (¬∃ i : Fin g.arity, g.wires i = j) → z j = x j) ↔
              z 1 = x 1 := by
            constructor
            · intro h; exact h 1 fun ⟨i, hi⟩ ↦ by
                have : i = i0 := Fin.ext (by omega)
                rw [this, hw0] at hi; exact absurd hi (by decide)
            · intro h j hj
              fin_cases j
              · exact False.elim (hj ⟨i0, hw0⟩)
              · simpa using h
          simp only [hcond, G]
          by_cases h11 : z 1 = x 1
          · simp only [h11, ↓reduceIte]
            refine congrArg₂ g.gate.1 ?_ ?_ <;>
              (ext i; have : i = i0 := Fin.ext (by omega); simp [this, hw0])
          · simp [h11]
        simp_rw [hsupp, hCV y]
        rw [sum_fin2_bool]
        cases x 1 <;> simp <;> ring
      · refine ⟨V₀, V₁ * ⟨G, hG⟩, fun y x ↦ ?_⟩
        simp only [Cslib.Quantum.Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
        have hsupp : ∀ z : Fin 2 → Bool,
            g.matrix.1 z x =
              if z 0 = x 0 then G (z 1) (x 1) else 0 := by
          intro z
          rw [Cslib.Quantum.PlacedGate.matrix_apply]
          have hcond : (∀ j : Fin 2, (¬∃ i : Fin g.arity, g.wires i = j) → z j = x j) ↔
              z 0 = x 0 := by
            constructor
            · intro h; exact h 0 fun ⟨i, hi⟩ ↦ by
                have : i = i0 := Fin.ext (by omega)
                rw [this, hw1] at hi; exact absurd hi (by decide)
            · intro h j hj
              fin_cases j
              · simpa using h
              · exact False.elim (hj ⟨i0, hw1⟩)
          simp only [hcond, G]
          by_cases h00 : z 0 = x 0
          · simp only [h00, ↓reduceIte]
            refine congrArg₂ g.gate.1 ?_ ?_ <;>
              (ext i; have : i = i0 := Fin.ext (by omega); simp [this, hw1])
          · simp [h00]
        simp_rw [hsupp, hCV y]
        rw [sum_fin2_bool]
        cases x 0 <;> simp <;> ring

/-- **Refutation of 1-qubit-circuit convergence on `H = Z₀ + Z₁` from the Bell state**
(`imaginarytimeevolution.tex`, lines 113–115): although `H = Z₀ + Z₁` is a 1-local (`B = 1`)
Hamiltonian with spectral gap `Δ = 2` and initial Bell-state overlap `f(0) = 1 / 2 > 0`, EVERY
quantum circuit on 2 qubits built solely from gates of arity `≤ 1` achieves ground-state fidelity
at most `1 / 2`. -/
theorem not_local_circuit_convergence_bell (C : Cslib.Quantum.Circuit 2)
    (hC : ∀ g ∈ C, g.arity ≤ 1) :
    ‖groundProjection hamiltonianZ0Z1.isHermitian_toMatrix (C.eval twoQubitBell)‖ ^ 2 ≤
      1 / 2 := by
  have hG := hamiltonianZ0Z1_ground
  rw [hG.2.2.2]
  obtain ⟨V₀, V₁, hCV⟩ := oneQubit_circuit_matrix_factor C hC
  have heval : (C.eval twoQubitBell).ofLp (fun _ ↦ true) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((V₀ : Matrix Bool Bool ℂ) true false * (V₁ : Matrix Bool Bool ℂ) true false +
         (V₀ : Matrix Bool Bool ℂ) true true * (V₁ : Matrix Bool Bool ℂ) true true) := by
    rw [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply]
    simp only [Matrix.mulVec, dotProduct, hCV, sum_fin2_bool, twoQubitBell_apply,
      show ((0 : Fin 2) == 1) = false from rfl, show ((1 : Fin 2) == 1) = true from rfl,
      show ((0 : Fin 2) == 0) = true from rfl, show ((1 : Fin 2) == 0) = false from rfl,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero]
    ring
  rw [heval, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcs : ∀ a b c d : ℂ, ‖a * b + c * d‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖c‖ ^ 2) * (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
    intro a b c d
    have htri : ‖a * b + c * d‖ ≤ ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ := by
      simpa only [norm_mul] using norm_add_le (a * b) (c * d)
    have hsq1 : ‖a * b + c * d‖ ^ 2 ≤ (‖a‖ * ‖b‖ + ‖c‖ * ‖d‖) ^ 2 := by
      nlinarith [norm_nonneg (a * b + c * d), norm_nonneg a, norm_nonneg b,
        norm_nonneg c, norm_nonneg d]
    nlinarith [sq_nonneg (‖a‖ * ‖d‖ - ‖c‖ * ‖b‖)]
  have hrow : ∀ W : Matrix.unitaryGroup Bool ℂ,
      ‖W.1 true false‖ ^ 2 + ‖W.1 true true‖ ^ 2 = 1 := by
    intro W
    have hmem := Matrix.mem_unitaryGroup_iff.mp W.2
    have hdiag := congrArg (fun M : Matrix Bool Bool ℂ ↦ M true true) hmem
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.star_apply, Fintype.sum_bool] at hdiag
    have hre := congrArg (RCLike.re (K := ℂ)) hdiag
    simp only [map_add, RCLike.re_to_complex, Complex.one_re] at hre
    rw [← hre]
    have hterm : ∀ b : Bool,
        (W.1 true b * star (W.1 true b)).re = ‖W.1 true b‖ ^ 2 := fun b ↦ by
      generalize W.1 true b = z
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hterm, hterm, add_comm]
  have hbound := hcs (V₀.1 true false) (V₁.1 true false) (V₀.1 true true) (V₁.1 true true)
  rw [hrow V₀, hrow V₁, mul_one] at hbound
  linarith

/-- **Positive-measure failure of 1-qubit-circuit convergence** (`imaginarytimeevolution.tex`,
lines 113–115): on the 1-local Hamiltonian `H = Z₀ + Z₁`, the set of unit states on the 2-qubit
sphere for which some 1-qubit circuit achieves ground-state fidelity `≥ 3 / 4` has uniform
spherical probability strictly less than `1`. -/
theorem local_circuit_convergence_prob_lt_one :
    TauCeti.Probability.uniformSphereMeasure (QubitSpace 2)
      {ψ : Metric.sphere (0 : QubitSpace 2) 1 |
        ∃ C : Cslib.Quantum.Circuit 2, (∀ g ∈ C, g.arity ≤ 1) ∧
          (3 / 4 : ℝ) ≤ ‖groundProjection hamiltonianZ0Z1.isHermitian_toMatrix
            (C.eval (ψ : QubitSpace 2))‖ ^ 2} < 1 := by
  set μ := TauCeti.Probability.uniformSphereMeasure (QubitSpace 2)
  have : Nontrivial (QubitSpace 2) :=
    ⟨⟨twoQubitBell, 0, by intro h; have := norm_twoQubitBell; simp [h] at this⟩⟩
  let bellS : Metric.sphere (0 : QubitSpace 2) 1 := ⟨twoQubitBell, by simp [norm_twoQubitBell]⟩
  let B : Set (Metric.sphere (0 : QubitSpace 2) 1) := Metric.ball bellS (1 / 8)
  let G : Set (Metric.sphere (0 : QubitSpace 2) 1) :=
    {ψ | ∃ C : Cslib.Quantum.Circuit 2, (∀ g ∈ C, g.arity ≤ 1) ∧
      (3 / 4 : ℝ) ≤ ‖groundProjection hamiltonianZ0Z1.isHermitian_toMatrix
        (C.eval (ψ : QubitSpace 2))‖ ^ 2}
  have hdisj : Disjoint B G := by
    rw [Set.disjoint_left]
    rintro ψ hψB ⟨C, hC, hfid⟩
    have hdist : ‖(ψ : QubitSpace 2) - twoQubitBell‖ < 1 / 8 := by
      simpa [B, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hψB
    have hG := hamiltonianZ0Z1_ground
    rw [hG.2.2.2] at hfid
    have hbell_fid := not_local_circuit_convergence_bell C hC
    rw [hG.2.2.2] at hbell_fid
    have hbell_norm : ‖(C.eval twoQubitBell).ofLp (fun _ ↦ true)‖ ≤ Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hbell_fid
    have hdiff_norm : ‖(C.eval (ψ : QubitSpace 2)).ofLp (fun _ ↦ true) -
        (C.eval twoQubitBell).ofLp (fun _ ↦ true)‖ < 1 / 8 := by
      have h1 : ‖(C.eval (ψ : QubitSpace 2)).ofLp (fun _ ↦ true) -
          (C.eval twoQubitBell).ofLp (fun _ ↦ true)‖ ≤
          ‖C.eval ((ψ : QubitSpace 2) - twoQubitBell)‖ := by
        have hlin : (C.eval (ψ : QubitSpace 2)).ofLp (fun _ ↦ true) -
            (C.eval twoQubitBell).ofLp (fun _ ↦ true) =
            (C.eval ((ψ : QubitSpace 2) - twoQubitBell)).ofLp (fun _ ↦ true) := by
          rw [map_sub]; rfl
        rw [hlin]
        exact PiLp.norm_apply_le _ _
      rw [Cslib.Quantum.Circuit.norm_eval] at h1
      exact lt_of_le_of_lt h1 hdist
    have htri : ‖(C.eval (ψ : QubitSpace 2)).ofLp (fun _ ↦ true)‖ < Real.sqrt (1 / 2) + 1 / 8 := by
      have hsub := norm_add_le
        ((C.eval (ψ : QubitSpace 2)).ofLp (fun _ ↦ true) -
          (C.eval twoQubitBell).ofLp (fun _ ↦ true))
        ((C.eval twoQubitBell).ofLp (fun _ ↦ true))
      rw [sub_add_cancel] at hsub
      linarith
    have hsq_lt : ‖(C.eval (ψ : QubitSpace 2)).ofLp (fun _ ↦ true)‖ ^ 2 < 3 / 4 := by
      have hsum_lt : Real.sqrt (1 / 2) + 1 / 8 < Real.sqrt (3 / 4) := by
        have h1 : Real.sqrt (1 / 2) < 71 / 100 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 71 / 100)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h2 : (71 / 100 + 1 / 8 : ℝ) < Real.sqrt (3 / 4) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 71 / 100 + 1 / 8)]
          exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
        linarith
      have hlt2 : ‖(C.eval (ψ : QubitSpace 2)).ofLp (fun _ ↦ true)‖ < Real.sqrt (3 / 4) :=
        lt_trans htri hsum_lt
      have := mul_lt_mul'' hlt2 hlt2 (norm_nonneg _) (norm_nonneg _)
      rwa [← sq, Real.mul_self_sqrt (by norm_num)] at this
    linarith
  have hB_pos : 0 < μ B := by
    have hmem : bellS ∈ μ.support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial
    exact (MeasureTheory.Measure.mem_support_iff_forall bellS).mp hmem B
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  have hsub : G ⊆ Bᶜ := hdisj.subset_compl_left
  have hle : μ G ≤ μ Bᶜ := MeasureTheory.measure_mono hsub
  have hcompl : μ Bᶜ = 1 - μ B := by
    rw [MeasureTheory.measure_compl Metric.isOpen_ball.measurableSet
      (MeasureTheory.measure_ne_top _ _), MeasureTheory.measure_univ]
  have hlt1 : μ Bᶜ < 1 := by
    rw [hcompl]
    exact ENNReal.sub_lt_self (by simp) (by simp) hB_pos.ne'
  exact lt_of_le_of_lt hle hlt1

/-! ### Case-2 obstruction for 2-local combinatorial optimisation from `|+⟩^{⊗ 3}` -/

private lemma iteUnnorm_threeQubit (t : ℝ) (x : Fin 3 → Bool) :
    (iteUnnorm hamiltonianThreeQubit.toMatrix t (uniformSuperposition 3)).ofLp x =
      (Real.exp (-t * hamiltonianThreeQubitZ.energy x) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 := by
  rw [iteUnnorm_apply, hamiltonianThreeQubit_toMatrix, exp_smul_diagonal_mulVec,
    uniformSuperposition_apply]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

private lemma iteUnnorm_pauliZZ01 (δ : ℝ) (ψ : QubitSpace 3) (x : Fin 3 → Bool) :
    (iteUnnorm (pauliZZOnQubits 3 0 1) δ ψ).ofLp x =
      (Real.exp (-δ * Cslib.BitString.signVal (Bool.xor (x 0) (x 1))) : ℂ) * ψ.ofLp x := by
  rw [iteUnnorm_apply, pauliZZOnQubits_eq_diagonal (by decide : (0 : Fin 3) ≠ 1),
    exp_smul_diagonal_mulVec]
  congr 1
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Probability of measuring `x 2 = true` on a 3-qubit state `ψ`. -/
private noncomputable def sliceProb2 (ψ : QubitSpace 3) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = true), ‖ψ.ofLp x‖ ^ 2

private lemma sliceProb2_place_qubit01 (U : Cslib.Quantum.Gate 2) (ψ : QubitSpace 3) :
    sliceProb2 (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit01Emb U) ψ) =
      sliceProb2 ψ := by
  let P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun x ↦ if x 2 = true then v.ofLp x else 0)
      map_add' := fun u v ↦ by
        ext x
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext x
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hP_apply : ∀ (v : QubitSpace 3) (x : Fin 3 → Bool),
      (P v).ofLp x = if x 2 = true then v.ofLp x else 0 := fun _ _ ↦ rfl
  have hnorm_sq : ∀ v : QubitSpace 3, sliceProb2 v = ‖P v‖ ^ 2 := by
    intro v
    rw [sliceProb2, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin 3 → Bool ↦ x 2 = true)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ ¬ x 2 = true),
        ‖(P v).ofLp x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hP_apply, (Finset.mem_filter.mp hx).2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [hP_apply, (Finset.mem_filter.mp hx).2]
  rw [hnorm_sq, hnorm_sq]
  have hcomm : P (Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit01Emb U) ψ) =
      Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit01Emb U) (P ψ) := by
    ext x
    simp only [hP_apply, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.place_apply]
    have hcond : ∀ z : Fin 3 → Bool,
        (∀ j : Fin 3, (¬∃ i : Fin 2, qubit01Emb i = j) → x j = z j) ↔ x 2 = z 2 := by
      intro z
      constructor
      · intro h; exact h 2 fun ⟨i, hi⟩ ↦ by
          have : i.val = 2 := by
            change (⟨i.val, by omega⟩ : Fin 3).val = 2
            exact congrArg Fin.val hi
          omega
      · intro h j hj
        fin_cases j
        · exact False.elim (hj ⟨0, rfl⟩)
        · exact False.elim (hj ⟨1, rfl⟩)
        · simpa using h
    simp_rw [hcond]
    by_cases hx2 : x 2 = true
    · simp only [hx2, ↓reduceIte]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz2 : z 2 = true
      · simp [hz2]
      · simp [hz2]
    · simp only [hx2]
      refine (Finset.sum_eq_zero fun z _ ↦ ?_).symm
      by_cases hz2 : z 2 = true
      · simp [hz2]
      · simp [hz2]
  rw [hcomm, (Cslib.Quantum.unitaryEquiv _).norm_map]

private lemma abs_sliceProb2_sub_le {u v : QubitSpace 3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |sliceProb2 u - sliceProb2 v| ≤ 2 * ‖u - v‖ := by
  let P : QubitSpace 3 →ₗ[ℂ] QubitSpace 3 :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun x ↦ if x 2 = true then w.ofLp x else 0)
      map_add' := fun a b ↦ by
        ext x
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext x
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hP_apply : ∀ (w : QubitSpace 3) (x : Fin 3 → Bool),
      (P w).ofLp x = if x 2 = true then w.ofLp x else 0 := fun _ _ ↦ rfl
  have hnorm_sq : ∀ w : QubitSpace 3, sliceProb2 w = ‖P w‖ ^ 2 := by
    intro w
    rw [sliceProb2, EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin 3 → Bool ↦ x 2 = true)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ ¬ x 2 = true),
        ‖(P w).ofLp x‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hP_apply, (Finset.mem_filter.mp hx).2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [hP_apply, (Finset.mem_filter.mp hx).2]
  have hP_le : ∀ w : QubitSpace 3, ‖P w‖ ≤ ‖w‖ := by
    intro w
    have hsq : ‖P w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [hP_apply]
      split_ifs <;> simp
    nlinarith [norm_nonneg (P w), norm_nonneg w]
  rw [hnorm_sq, hnorm_sq, show ‖P u‖ ^ 2 - ‖P v‖ ^ 2 = (‖P u‖ - ‖P v‖) * (‖P u‖ + ‖P v‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h1 : |‖P u‖ - ‖P v‖| ≤ ‖P u - P v‖ := abs_norm_sub_norm_le _ _
  have h2 : ‖P u - P v‖ ≤ ‖u - v‖ := by rw [← map_sub]; exact hP_le (u - v)
  have h3 : ‖P u‖ + ‖P v‖ ≤ 2 := by linarith [hP_le u, hP_le v]
  nlinarith [abs_nonneg (‖P u‖ - ‖P v‖), norm_nonneg (P u), norm_nonneg (P v), norm_nonneg (u - v)]

/-- **Refutation of `O(δ²)` 2-local ITE compilation on combinatorial optimisation from
`|+⟩^{⊗ 3}`** (`imaginarytimeevolution.tex`, lines 107 and 113–115): on the 2-local Pauli-`Z`
Hamiltonian `H = Z₀ Z₂ + Z₁ Z₂ + Z₀ + Z₁` initialized in the exact uniform superposition
`uniformSuperposition 3`, at every evolution time `t > 0`, no 2-qubit unitary placed on qubits
`{0, 1}` (even up to arbitrary global phase) approximates the 2-local ITE step `S = Z₀ Z₁` to
`O(δ²)` error. -/
theorem not_two_local_ite_quadratic_error_from_uniform {t : ℝ} (ht : 0 < t) :
    let ψt := iteState hamiltonianThreeQubit.toMatrix t (uniformSuperposition 3)
    ¬ ∃ C : ℝ, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (U : Cslib.Quantum.Gate 2) (c : ℂ), ‖c‖ = 1 ∧
        ‖c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit01Emb U) ψt -
          iteState (pauliZZOnQubits 3 0 1) δ ψt‖ ≤ C * δ ^ 2 := by
  intro ψt
  set u := iteUnnorm hamiltonianThreeQubit.toMatrix t (uniformSuperposition 3)
  have hψt_norm : ‖ψt‖ = 1 := PaperLib.Quantum.norm_iteState _ t (by
    intro h; have := norm_uniformSuperposition 3; simp [h] at this)
  have hψt_ne : ψt ≠ 0 := by intro h; simp [h] at hψt_norm
  have hsum3 : ∀ f : (Fin 3 → Bool) → ℝ,
      (∑ x : Fin 3 → Bool, f x) =
        (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = false), f x) +
        (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = true), f x) := by
    intro f
    have hfilt : Finset.univ.filter (fun x : Fin 3 → Bool ↦ ¬ x 2 = false) =
        Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = true) := by ext x; simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin 3 → Bool ↦ x 2 = false),
      hfilt]
  -- Explicit slice weights `W0(δ)` and `W1(δ)` for `exp (-δ Z₀ Z₁) u`.
  let W0 : ℝ → ℝ := fun δ ↦
    Real.exp (-2 * δ) * (Real.exp (-8 * t) + Real.exp (8 * t)) + 2 * Real.exp (2 * δ)
  let W1 : ℝ → ℝ := fun δ ↦ 2 * Real.exp (-2 * δ) + 2 * Real.exp (2 * δ)
  have hslice_eval : ∀ δ : ℝ,
      (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = false),
        ‖(iteUnnorm (pauliZZOnQubits 3 0 1) δ u).ofLp x‖ ^ 2) = W0 δ / 8 ∧
      (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = true),
        ‖(iteUnnorm (pauliZZOnQubits 3 0 1) δ u).ofLp x‖ ^ 2) = W1 δ / 8 := by
    intro δ
    have hpt : ∀ x : Fin 3 → Bool,
        ‖(iteUnnorm (pauliZZOnQubits 3 0 1) δ u).ofLp x‖ ^ 2 =
          Real.exp (-2 * δ * Cslib.BitString.signVal (Bool.xor (x 0) (x 1))) *
            Real.exp (-2 * t * hamiltonianThreeQubitZ.energy x) / 8 := by
      intro x
      rw [iteUnnorm_pauliZZ01, iteUnnorm_threeQubit, norm_mul, norm_mul, mul_pow, mul_pow,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow,
        ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (-δ * Cslib.BitString.signVal (Bool.xor (x 0) (x 1))) =
          -2 * δ * Cslib.BitString.signVal (Bool.xor (x 0) (x 1)) := by push_cast; ring
      have h2 : (2 : ℕ) * (-t * hamiltonianThreeQubitZ.energy x) =
          -2 * t * hamiltonianThreeQubitZ.energy x := by push_cast; ring
      rw [h1, h2]; norm_num; ring
    have hsplit_bool : ∀ (b₂ : Bool) (g : (Fin 3 → Bool) → ℝ),
        (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = b₂), g x) =
          g (fun i ↦ match i with | 0 => false | 1 => false | 2 => b₂) +
          g (fun i ↦ match i with | 0 => false | 1 => true | 2 => b₂) +
          g (fun i ↦ match i with | 0 => true | 1 => false | 2 => b₂) +
          g (fun i ↦ match i with | 0 => true | 1 => true | 2 => b₂) := by
      intro b₂ g
      let mk : Bool → Bool → (Fin 3 → Bool) := fun a b i ↦
        match i with | 0 => a | 1 => b | 2 => b₂
      have hEq : (Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = b₂)) =
          {mk false false, mk false true, mk true false, mk true true} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx2
          cases h0 : x 0 <;> cases h1 : x 1
          · left; ext i; fin_cases i <;> assumption
          · right; left; ext i; fin_cases i <;> assumption
          · right; right; left; ext i; fin_cases i <;> assumption
          · right; right; right; ext i; fin_cases i <;> assumption
        · rintro (rfl | rfl | rfl | rfl) <;> rfl
      rw [hEq]
      have hd1 : mk false false ∉ ({mk false true, mk true false, mk true true} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by simpa [mk] using congrFun h 1,
          fun h ↦ by simpa [mk] using congrFun h 0,
          fun h ↦ by simpa [mk] using congrFun h 0⟩
      have hd2 : mk false true ∉ ({mk true false, mk true true} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ by simpa [mk] using congrFun h 0,
          fun h ↦ by simpa [mk] using congrFun h 0⟩
      have hd3 : mk true false ≠ mk true true := fun h ↦ by simpa [mk] using congrFun h 1
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_pair hd3]
      ring
    have he1 : -2 * t * ((1 + 1) * (1 + 1)) = -8 * t := by ring
    have he2 : -2 * t * ((-1 + -1) * (1 + 1)) = 8 * t := by ring
    have he3 : -2 * t * ((1 + -1) * (1 + 1)) = 0 := by ring
    have he4 : -2 * t * ((-1 + 1) * (1 + 1)) = 0 := by ring
    have he5 : -2 * t * ((1 + 1) * (1 + -1)) = 0 := by ring
    have he6 : -2 * t * ((1 + -1) * (1 + -1)) = 0 := by ring
    have he7 : -2 * t * ((-1 + 1) * (1 + -1)) = 0 := by ring
    have he8 : -2 * t * ((-1 + -1) * (1 + -1)) = 0 := by ring
    have hd1 : -2 * δ * -1 = 2 * δ := by ring
    have hd2 : -2 * δ * 1 = -2 * δ := by ring
    constructor
    · rw [hsplit_bool false]
      simp only [hpt, hamiltonianThreeQubitZ_energy, Bool.xor,
        show (false != false) = false from rfl, show (false != true) = true from rfl,
        show (true != false) = true from rfl, show (true != true) = false from rfl,
        Cslib.BitString.signVal_false, Cslib.BitString.signVal_true, W0,
        he1, he2, he3, he4, hd1, hd2, Real.exp_zero]
      ring
    · rw [hsplit_bool true]
      simp only [hpt, hamiltonianThreeQubitZ_energy, Bool.xor,
        show (false != false) = false from rfl, show (false != true) = true from rfl,
        show (true != false) = true from rfl, show (true != true) = false from rfl,
        Cslib.BitString.signVal_false, Cslib.BitString.signVal_true, W1,
        he5, he6, he7, he8, hd1, hd2, Real.exp_zero]
      ring
  have hslice_prob : ∀ δ : ℝ,
      sliceProb2 (iteState (pauliZZOnQubits 3 0 1) δ ψt) = W1 δ / (W0 δ + W1 δ) := by
    intro δ
    have hscale : iteState (pauliZZOnQubits 3 0 1) δ ψt =
        iteState (pauliZZOnQubits 3 0 1) δ u :=
      iteState_iteState _ _ t δ (by
        intro h; have := norm_uniformSuperposition 3; simp [h] at this)
    rw [hscale, sliceProb2]
    have hnorm_tot : ‖iteUnnorm (pauliZZOnQubits 3 0 1) δ u‖ ^ 2 = (W0 δ + W1 δ) / 8 := by
      rw [EuclideanSpace.norm_sq_eq, hsum3, (hslice_eval δ).1, (hslice_eval δ).2]; ring
    have hpos_tot : 0 < W0 δ + W1 δ := by dsimp only [W0, W1]; positivity
    have hsum_step :
        (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = true),
          ‖(iteState (pauliZZOnQubits 3 0 1) δ u).ofLp x‖ ^ 2) =
          (∑ x ∈ Finset.univ.filter (fun x : Fin 3 → Bool ↦ x 2 = true),
            ‖(iteUnnorm (pauliZZOnQubits 3 0 1) δ u).ofLp x‖ ^ 2) /
          ‖iteUnnorm (pauliZZOnQubits 3 0 1) δ u‖ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [iteState_apply, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), mul_pow, inv_pow, div_eq_inv_mul]
    rw [hsum_step, (hslice_eval δ).2, hnorm_tot]
    field_simp [hpos_tot.ne']
  have hslice_zero : sliceProb2 ψt = W1 0 / (W0 0 + W1 0) := by
    have h0 := hslice_prob 0
    rwa [iteState_zero _ hψt_norm] at h0
  have hdiff_exact : ∀ δ : ℝ,
      sliceProb2 (iteState (pauliZZOnQubits 3 0 1) δ ψt) - sliceProb2 ψt =
        16 * Real.sinh (2 * δ) * Real.sinh (4 * t) ^ 2 /
          ((W0 δ + W1 δ) * (W0 0 + W1 0)) := by
    intro δ
    rw [hslice_prob δ, hslice_zero]
    have hpos_d : 0 < W0 δ + W1 δ := by dsimp only [W0, W1]; positivity
    have hpos_0 : 0 < W0 0 + W1 0 := by dsimp only [W0, W1]; positivity
    rw [div_sub_div _ _ hpos_d.ne' hpos_0.ne']
    congr 1
    dsimp only [W0, W1]
    rw [Real.sinh_eq, Real.sinh_eq]
    have h8 : Real.exp (8 * t) = Real.exp (4 * t) * Real.exp (4 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm8 : Real.exp (-8 * t) = Real.exp (-(4 * t)) * Real.exp (-(4 * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod1 : Real.exp (4 * t) * Real.exp (-(4 * t)) = 1 := by rw [← Real.exp_add]; simp
    have hneg2 : Real.exp (-(2 * δ)) = Real.exp (-2 * δ) := by congr 1; ring
    simp only [mul_zero, Real.exp_zero]
    rw [h8, hm8, hneg2]
    linear_combination 4 * (Real.exp (2 * δ) - Real.exp (-2 * δ)) * hprod1
  -- Now refute `O(δ²)` error on `(0, 1)`.
  rintro ⟨C, hC⟩
  have hsinh4_pos : 0 < Real.sinh (4 * t) := by
    rw [Real.sinh_eq]
    have : Real.exp (-(4 * t)) < Real.exp (4 * t) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hW_bound : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      W0 δ + W1 δ ≤ (Real.exp 2) * (Real.exp (-8 * t) + Real.exp (8 * t) + 4) +
        4 * Real.exp 2 := by
    intro δ hδ
    dsimp only [W0, W1]
    have he1 : Real.exp (-2 * δ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [hδ.1, hδ.2])
    have he2 : Real.exp (2 * δ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [hδ.2])
    have hsum_pos : 0 ≤ Real.exp (-8 * t) + Real.exp (8 * t) := by positivity
    have hmul : Real.exp (-2 * δ) * (Real.exp (-8 * t) + Real.exp (8 * t)) ≤
        Real.exp 2 * (Real.exp (-8 * t) + Real.exp (8 * t)) :=
      mul_le_mul_of_nonneg_right he1 hsum_pos
    have hrhs : Real.exp 2 * (Real.exp (-8 * t) + Real.exp (8 * t) + 4) + 4 * Real.exp 2 =
        Real.exp 2 * (Real.exp (-8 * t) + Real.exp (8 * t)) + 8 * Real.exp 2 := by ring
    have he2_nn : 0 ≤ Real.exp 2 := (Real.exp_pos _).le
    rw [hrhs]
    linarith
  let K : ℝ :=
    ((Real.exp 2) * (Real.exp (-8 * t) + Real.exp (8 * t) + 4) + 4 * Real.exp 2) * (W0 0 + W1 0)
  have hK_pos : 0 < K := by dsimp only [K, W0, W1]; positivity
  let c0 : ℝ := 16 * Real.sinh (4 * t) ^ 2 / K
  have hc0_pos : 0 < c0 := div_pos (mul_pos (by norm_num) (sq_pos_of_pos hsinh4_pos)) hK_pos
  let δ : ℝ := min (1 / 2) (c0 / (2 * (|C| + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc0_pos (by positivity))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨U, c, hc, hbound⟩ := hC δ ⟨hδ_pos, hδ_lt1⟩
  have hdiff_ge : c0 * δ ≤
      sliceProb2 (iteState (pauliZZOnQubits 3 0 1) δ ψt) - sliceProb2 ψt := by
    rw [hdiff_exact δ]
    have hsinh_ge : 2 * δ ≤ Real.sinh (2 * δ) := by
      have hmono : MonotoneOn (fun s : ℝ ↦ Real.sinh s - s) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ ↦
            ((Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)).continuousAt.continuousWithinAt)
          (fun s _ ↦ ((Real.hasDerivAt_sinh s).sub
            (hasDerivAt_id s)).differentiableAt.differentiableWithinAt)
          fun s _ ↦ ?_
        have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh s - 1) s :=
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
        rw [hd.deriv]
        linarith [Real.one_le_cosh s]
      have h0 := hmono le_rfl (show (0 : ℝ) ≤ 2 * δ by linarith) (show (0 : ℝ) ≤ 2 * δ by linarith)
      simp only [Real.sinh_zero, sub_zero] at h0
      linarith
    have hden_le : (W0 δ + W1 δ) * (W0 0 + W1 0) ≤ K := by
      have h0pos : 0 < W0 0 + W1 0 := by dsimp only [W0, W1]; positivity
      exact mul_le_mul_of_nonneg_right (hW_bound δ ⟨hδ_pos, hδ_lt1⟩) h0pos.le
    have hden_pos : 0 < (W0 δ + W1 δ) * (W0 0 + W1 0) := by dsimp only [W0, W1]; positivity
    have hnum_ge : 16 * Real.sinh (4 * t) ^ 2 * δ ≤
        16 * Real.sinh (2 * δ) * Real.sinh (4 * t) ^ 2 := by
      nlinarith [sq_nonneg (Real.sinh (4 * t))]
    have hnum_nn : 0 ≤ 16 * Real.sinh (2 * δ) * Real.sinh (4 * t) ^ 2 := by
      nlinarith [hsinh_ge, hδ_pos, sq_nonneg (Real.sinh (4 * t))]
    calc
      c0 * δ = 16 * Real.sinh (4 * t) ^ 2 * δ / K := by dsimp only [c0]; ring
      _ ≤ 16 * Real.sinh (2 * δ) * Real.sinh (4 * t) ^ 2 / ((W0 δ + W1 δ) * (W0 0 + W1 0)) :=
        div_le_div₀ hnum_nn hnum_ge hden_pos hden_le
  have hunit1 : ‖c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit01Emb U) ψt‖ = 1 := by
    rw [norm_smul, hc, one_mul, (Cslib.Quantum.unitaryEquiv _).norm_map, hψt_norm]
  have hunit2 : ‖iteState (pauliZZOnQubits 3 0 1) δ ψt‖ = 1 :=
    PaperLib.Quantum.norm_iteState _ δ hψt_ne
  have hslice_c : sliceProb2
      (c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit01Emb U) ψt) = sliceProb2 ψt := by
    rw [← sliceProb2_place_qubit01 U ψt, sliceProb2, sliceProb2]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  have hdiff_le : sliceProb2 (iteState (pauliZZOnQubits 3 0 1) δ ψt) - sliceProb2 ψt ≤
      2 * ‖c • Cslib.Quantum.unitaryEquiv (Cslib.Quantum.place qubit01Emb U) ψt -
        iteState (pauliZZOnQubits 3 0 1) δ ψt‖ := by
    have habs := abs_sliceProb2_sub_le hunit1 hunit2
    rw [hslice_c, abs_sub_comm] at habs
    exact (le_abs_self _).trans habs
  have hcomb : c0 * δ ≤ 2 * (|C| * δ ^ 2) := by
    have hC_le : C * δ ^ 2 ≤ |C| * δ ^ 2 := by nlinarith [le_abs_self C, sq_nonneg δ]
    linarith
  have h1 : c0 ≤ 2 * |C| * δ := by
    have h2 : c0 * δ ≤ (2 * |C| * δ) * δ := by linarith
    exact le_of_mul_le_mul_right h2 hδ_pos
  have hδ_le : δ ≤ c0 / (2 * (|C| + 1)) := min_le_right _ _
  have h2 : 2 * (|C| + 1) * δ ≤ c0 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C| + 1))).mp hδ_le
    linarith
  nlinarith

/-! ### Unconditional joint non-vacuity witness -/

/-- **Unconditional joint non-vacuity witness**: all standing and local hypotheses of the paper
and of the obstruction theorems hold simultaneously on both `hamiltonianZ0Z1` (with `twoQubitBell`)
and `hamiltonianThreeQubit` (with `uniformSuperposition 3`). -/
theorem standing_hypotheses_nonvacuous :
    (hamiltonianZ0Z1.toMatrix.IsHermitian ∧
      0 < groundMultiplicity hamiltonianZ0Z1.isHermitian_toMatrix ∧
      groundMultiplicity hamiltonianZ0Z1.isHermitian_toMatrix < Fintype.card (Fin 2 → Bool) ∧
      0 < spectralGap hamiltonianZ0Z1.isHermitian_toMatrix ∧
      ‖twoQubitBell‖ = 1 ∧
      groundProjection hamiltonianZ0Z1.isHermitian_toMatrix twoQubitBell ≠ 0) ∧
    (hamiltonianThreeQubit.toMatrix.IsHermitian ∧
      0 < groundMultiplicity hamiltonianThreeQubit.isHermitian_toMatrix ∧
      0 < spectralGap hamiltonianThreeQubit.isHermitian_toMatrix ∧
      ‖uniformSuperposition 3‖ = 1 ∧
      groundProjection hamiltonianThreeQubit.isHermitian_toMatrix
        (uniformSuperposition 3) ≠ 0) := by
  have hZ := hamiltonianZ0Z1_ground
  have hP_bell : groundProjection hamiltonianZ0Z1.isHermitian_toMatrix twoQubitBell ≠ 0 := by
    intro h0
    have hsq := hZ.2.2.2 twoQubitBell
    rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have hval : ‖twoQubitBell.ofLp (fun _ ↦ true)‖ ^ 2 = 1 / 2 := by
      simp only [twoQubitBell_apply, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hP_unif :
      groundProjection hamiltonianThreeQubit.isHermitian_toMatrix (uniformSuperposition 3) ≠ 0 := by
    intro h0
    have hov := pauliZ_uniformSuperposition_groundOverlap hamiltonianThreeQubitZ
    rw [iteFidelity_zero _ (norm_uniformSuperposition 3)] at hov
    change ‖groundProjection hamiltonianThreeQubit.isHermitian_toMatrix
        (uniformSuperposition 3)‖ ^ 2 = _ at hov
    rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hov
    have hpos : (0 : ℝ) <
        (groundMultiplicity hamiltonianThreeQubitZ.toBoundedOrder.isHermitian_toMatrix : ℝ) /
          (2 : ℝ) ^ 3 :=
      div_pos (Nat.cast_pos.mpr (groundMultiplicity_pos _)) (by positivity)
    linarith
  have hgap3 : 0 < spectralGap hamiltonianThreeQubit.isHermitian_toMatrix := by
    set hH3 := hamiltonianThreeQubit.isHermitian_toMatrix
    refine PaperLib.Quantum.spectralGap_pos hH3 ?_
    by_contra hge; push Not at hge
    have hcard : groundMultiplicity hH3 = Fintype.card (Fin 3 → Bool) :=
      le_antisymm (groundMultiplicity_le_card hH3) hge
    -- If every eigenvalue equaled `groundEnergy hH3`, then `H` would be scalar, contradicting
    -- `energy (1,1,0) = -4 ≠ 0 = energy (0,0,1)`.
    have hall : ∀ j : Fin (Fintype.card (Fin 3 → Bool)),
        sortedEigenvalues hH3 j = groundEnergy hH3 := fun j ↦
      (sortedEigenvalues_eq_groundEnergy_iff hH3 j).mpr (by omega)
    have hH_scalar : ∀ v : QubitSpace 3,
        hamiltonianThreeQubit.toMatrix *ᵥ v.ofLp = (groundEnergy hH3 : ℂ) • v.ofLp := by
      intro v
      have hrep := ((sortedEigenbasis hH3).sum_repr' v).symm
      conv_lhs => rw [hrep]
      ext x
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_sum, Matrix.mulVec_smul, PaperLib.Quantum.mulVec_sortedEigenbasis,
        hall, Finset.sum_apply]
      have hsum_eq : (∑ k : Fin (Fintype.card (Fin 3 → Bool)),
          (@inner ℂ _ _ (sortedEigenbasis hH3 k) v) *
            ((groundEnergy hH3 : ℂ) * (sortedEigenbasis hH3 k).ofLp x)) =
          (groundEnergy hH3 : ℂ) *
            (∑ k : Fin (Fintype.card (Fin 3 → Bool)),
              (@inner ℂ _ _ (sortedEigenbasis hH3 k) v) * (sortedEigenbasis hH3 k).ofLp x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq]
      congr 1
      have := congrArg (fun w : QubitSpace 3 ↦ w.ofLp x) hrep.symm
      simpa using this
    let z110 : Fin 3 → Bool := fun i ↦ match i with | 0 => true | 1 => true | 2 => false
    let z001 : Fin 3 → Bool := fun i ↦ match i with | 0 => false | 1 => false | 2 => true
    have h1 := congrArg (fun f : (Fin 3 → Bool) → ℂ ↦ f z110)
      ((hamiltonianThreeQubitZ.mulVec_ket z110).symm.trans (hH_scalar (Cslib.Quantum.ket z110)))
    have h2 := congrArg (fun f : (Fin 3 → Bool) → ℂ ↦ f z001)
      ((hamiltonianThreeQubitZ.mulVec_ket z001).symm.trans (hH_scalar (Cslib.Quantum.ket z001)))
    simp only [Pi.smul_apply, Cslib.Quantum.ket_apply, ↓reduceIte, smul_eq_mul, mul_one] at h1 h2
    have he1 : hamiltonianThreeQubitZ.energy z110 = -4 := by
      rw [hamiltonianThreeQubitZ_energy]
      simp [z110, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]; norm_num
    have he2 : hamiltonianThreeQubitZ.energy z001 = 0 := by
      rw [hamiltonianThreeQubitZ_energy]
      simp [z001, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true]
    have hEq := Complex.ofReal_injective (h1.trans h2.symm)
    linarith
  refine ⟨⟨hamiltonianZ0Z1.isHermitian_toMatrix,
      PaperLib.Quantum.groundMultiplicity_pos _,
      by rw [hZ.2.1]; simp,
      by rw [hZ.2.2.1]; norm_num,
      norm_twoQubitBell,
      hP_bell⟩,
    ⟨hamiltonianThreeQubit.isHermitian_toMatrix,
      PaperLib.Quantum.groundMultiplicity_pos _,
      hgap3,
      norm_uniformSuperposition 3,
      hP_unif⟩⟩

end Papers.arxiv_2506_03014
