module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.MainResults
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source-Note Disproof Witnesses and Non-Vacuity Certificates

This module provides compiling, unconditional witnesses under standard Lean axioms for:

1. **Source note (`main.tex:431`)**: `fidelity_prose_ineq_counterexample` refutes the reversed
   prose inequality `‖|ω⟩ - |τ⟩‖₂ ≤ √(2 - 2|⟨ω|τ⟩|)` on concrete unit states `|0⟩` and `-|0⟩`
   (the sharp repaired direction `√(2 - 2|⟨ω|τ⟩|) ≤ ‖ω - τ‖₂` is proved in
   `sqrt_two_sub_two_norm_inner_le_norm_sub`).
2. **Source note (`main.tex:371,827`)**: `add_adjoint_phase_sign_counterexample` refutes the
   five-step decoding identity written with `ADD†_{A, C_1}` on `n = 2, c₁ = 1, c₂ = 0` even up to
   any global phase `e^{iφ}` (the sharp repaired identity with `ADD(+c₁)` is proved in
   `exact_five_step_cancellation_on_ancZero`).
3. **Joint non-vacuity and non-degeneracy**: `nonvacuity_uniform_and_general_aqft` exhibits
   concrete entangled `n = 2`, `ε = 1/2`, `P = 1`, `E = Fin 4` witnesses jointly satisfying all
   hypotheses of `lemma_aqft_uniform`, `lemma_aqft_backward`, `lemma_fpe`, `lemma_fpeBar`,
   `theorem_aqft_general`, and `remark_randomstate_markov`, together with `qftAB 2 ≠ 1`,
   `qftOn4n 2 ≠ 1`, and `qclaTargetUnitary 2 ≠ 1`.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Disproof Witness for `main.tex:431` (Reversed Fidelity-Norm Inequality) -/

/-- **Counterexample to the reversed inequality in `main.tex:431`**: the prose statement
`‖|ω⟩ - |τ⟩‖₂ ≤ √(2 - 2|⟨ω|τ⟩|)` fails on the unit states `|ω⟩ = |0⟩` and `|τ⟩ = -|0⟩`, where
`√(2 - 2|⟨ω|τ⟩|) = 0 < 2 = ‖|ω⟩ - |τ⟩‖₂`. The sharp repaired direction is proved in
`sqrt_two_sub_two_norm_inner_le_norm_sub`. -/
theorem fidelity_prose_ineq_counterexample :
    ∃ (ω τ : EuclideanSpace ℂ (Fin 1 → Bool)),
      ‖ω‖ = 1 ∧ ‖τ‖ = 1 ∧
        Real.sqrt (2 - 2 * ‖inner ℂ ω τ‖) < ‖ω - τ‖ ∧
        ¬(‖ω - τ‖ ≤ Real.sqrt (2 - 2 * ‖inner ℂ ω τ‖)) := by
  let ω : EuclideanSpace ℂ (Fin 1 → Bool) := ket (fun _ => false)
  let τ : EuclideanSpace ℂ (Fin 1 → Bool) := -ω
  refine ⟨ω, τ, norm_ket _, by simp [τ, ω, norm_ket], ?_, ?_⟩
  · have hinner : ‖inner ℂ ω τ‖ = 1 := by
      simp [τ, inner_neg_right, inner_self_eq_norm_sq_to_K, ω, norm_ket]
    have hdiff : ‖ω - τ‖ = 2 := by
      have hsub : ω - τ = (2 : ℂ) • ω := by simp [τ, two_smul]
      rw [hsub, norm_smul, Complex.norm_ofNat, norm_ket, mul_one]
    rw [hinner, hdiff]
    norm_num
  · have hinner : ‖inner ℂ ω τ‖ = 1 := by
      simp [τ, inner_neg_right, inner_self_eq_norm_sq_to_K, ω, norm_ket]
    have hdiff : ‖ω - τ‖ = 2 := by
      have hsub : ω - τ = (2 : ℂ) • ω := by simp [τ, two_smul]
      rw [hsub, norm_smul, Complex.norm_ofNat, norm_ket, mul_one]
    rw [hinner, hdiff]
    norm_num

/-! ### Disproof Witness for `main.tex:371,827` (`ADD†_{A, C_1}` Sign Discrepancy) -/

/-- **Counterexample to `ADD†_{A, C_1}` in `main.tex:371,827`**: for `n = 2`, `c₁ = 1`, `c₂ = 0`,
the five-step product `ADD†(c₁) · QFS†(c₂) · QFT · ADD(c₂) · QFS(c₁)` differs from `QFT` on
ancilla-zero basis inputs even up to any global phase `e^{iφ}` (producing relative phase
`ω_4^2 = -1` between `|j = 0⟩` and `|j = 1⟩`). The sharp repaired identity with `ADD(+c₁)` is
proved in `exact_five_step_cancellation_on_ancZero`. -/
theorem add_adjoint_phase_sign_counterexample :
    let Uwrong : unitaryGroup (Fin (4 * 2) → Bool) ℂ :=
      star (addConstLSBOn4n 2 1) * (classicalPhaseLSBOn4n 2 0).matrix * qftOn4n 2 *
        addConstMSBOn4n 2 0 * (classicalPhaseMSBOn4n 2 1).matrix
    ∀ φ : ℝ,
      ¬(∀ y x : Fin (4 * 2) → Bool,
          (∀ a ∈ classicalAddAncSet 2, x a = false) →
            (Uwrong : Matrix _ _ ℂ) y x =
              Complex.exp (Complex.I * φ) * (qftOn4n 2 : Matrix _ _ ℂ) y x) := by
  intro Uwrong φ h
  -- Basis states `y0 = |0⟩_A |0⟩_anc`, `x0 = |j=0⟩_A |0⟩_anc`, `x1 = |j=1⟩_A |0⟩_anc` (MSB order)
  let y0 : Fin (4 * 2) → Bool := fun _ => false
  let x0 : Fin (4 * 2) → Bool := fun _ => false
  let x1 : Fin (4 * 2) → Bool := fun q => decide (q.val = 4)
  have hx0_anc : ∀ a ∈ classicalAddAncSet 2, x0 a = false := fun _ _ => rfl
  have hx1_anc : ∀ a ∈ classicalAddAncSet 2, x1 a = false := by
    intro a ha
    have hmod : 1 ≤ a.val % 4 := (mem_classicalAddAncSet_iff 2 a).mp ha
    simp only [x1, decide_eq_false_iff_not]; omega
  -- Helper: evaluate `(Uwrong : Matrix _ _ ℂ) y0 x` for any ancilla-zero `x`
  have hstar_eq : star (addConstLSBOn4n 2 (1 : ZMod (2 ^ 2))) =
      addConstLSBOn4n 2 (-1 : ZMod (2 ^ 2)) := by
    apply Subtype.ext; ext y z
    rw [Unitary.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_apply,
      addConstLSBOn4n_apply, addConstLSBOn4n_apply]
    have hiff :
        (z = fun q => if h : q.val % 4 = 0 then
            addConstPerm 2 (1 : ZMod (2 ^ 2)) (fun k => y ⟨4 * k.val, by omega⟩)
              ⟨q.val / 4, by omega⟩
          else y q) ↔
        (y = fun q => if h : q.val % 4 = 0 then
            addConstPerm 2 (-1 : ZMod (2 ^ 2)) (fun k => z ⟨4 * k.val, by omega⟩)
              ⟨q.val / 4, by omega⟩
          else z q) := by
      have hsym : addConstPerm 2 (-1 : ZMod (2 ^ 2)) = (addConstPerm 2 1).symm := by
        apply Equiv.ext; intro a
        simp only [addConstPerm_apply, addConstPerm_symm_apply, sub_eq_add_neg]
      rw [hsym]
      constructor
      · intro hz; subst hz; funext q
        by_cases h0 : q.val % 4 = 0
        · rw [dite_eq_left h0]
          have h1 : (fun k : Fin 2 =>
              (if h : (4 * k.val) % 4 = 0 then
                addConstPerm 2 (1 : ZMod (2 ^ 2)) (fun j => y ⟨4 * j.val, by omega⟩)
                  ⟨(4 * k.val) / 4, by omega⟩
              else y ⟨4 * k.val, by omega⟩)) =
              addConstPerm 2 (1 : ZMod (2 ^ 2)) (fun j => y ⟨4 * j.val, by omega⟩) := by
            funext k
            rw [dite_eq_left (Nat.mul_mod_right 4 k.val)]
            exact congrArg (addConstPerm 2 (1 : ZMod (2 ^ 2)) (fun j => y ⟨4 * j.val, by omega⟩))
              (Fin.ext (Nat.mul_div_right k.val (by decide)))
          rw [h1, Equiv.symm_apply_apply]
          exact congrArg y (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right h0]; dsimp only; rw [dite_eq_right h0]
      · intro hy; subst hy; funext q
        by_cases h0 : q.val % 4 = 0
        · rw [dite_eq_left h0]
          have h1 : (fun k : Fin 2 =>
              (if h : (4 * k.val) % 4 = 0 then
                (addConstPerm 2 (1 : ZMod (2 ^ 2))).symm (fun j => z ⟨4 * j.val, by omega⟩)
                  ⟨(4 * k.val) / 4, by omega⟩
              else z ⟨4 * k.val, by omega⟩)) =
              (addConstPerm 2 (1 : ZMod (2 ^ 2))).symm (fun j => z ⟨4 * j.val, by omega⟩) := by
            funext k
            rw [dite_eq_left (Nat.mul_mod_right 4 k.val)]
            exact congrArg ((addConstPerm 2 (1 : ZMod (2 ^ 2))).symm
              (fun j => z ⟨4 * j.val, by omega⟩))
              (Fin.ext (Nat.mul_div_right k.val (by decide)))
          rw [h1, Equiv.apply_symm_apply]
          exact congrArg z (Fin.ext (by dsimp only; omega))
        · rw [dite_eq_right h0]; dsimp only; rw [dite_eq_right h0]
    by_cases hcond : z = fun q => if h : q.val % 4 = 0 then
        addConstPerm 2 (1 : ZMod (2 ^ 2)) (fun k => y ⟨4 * k.val, by omega⟩)
          ⟨q.val / 4, by omega⟩ else y q
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), star_one]
    · rw [ite_eq_right hcond, ite_eq_right fun hc => hcond (hiff.mpr hc), star_zero]
  have hUwrong_eval : ∀ x : Fin (4 * 2) → Bool,
      (∀ a ∈ classicalAddAncSet 2, x a = false) →
      (Uwrong : Matrix _ _ ℂ) y0 x =
        (((Real.sqrt (2 ^ 2 : ℕ))⁻¹ : ℝ) : ℂ) *
          ZMod.stdAddChar (2 * bitsEquivZMod 2 (bitRev 2 (layout4nEquiv 2 x).1)) := by
    intro x hx
    -- Use `exact_five_step_cancellation_on_ancZero` with `c₁ = -1` and compare phase factor!
    let Ugood : unitaryGroup (Fin (4 * 2) → Bool) ℂ :=
      addConstLSBOn4n 2 (-1) * (classicalPhaseLSBOn4n 2 0).matrix * qftOn4n 2 *
        addConstMSBOn4n 2 0 * (classicalPhaseMSBOn4n 2 (-1)).matrix
    have hUwrong_eq : Uwrong =
        Ugood * (classicalPhaseMSBOn4n 2 2).matrix := by
      have hphase : (classicalPhaseMSBOn4n 2 (-1)).matrix * (classicalPhaseMSBOn4n 2 2).matrix =
          (classicalPhaseMSBOn4n 2 1).matrix := by
        apply Subtype.ext; ext a b
        rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single b]
        · rw [classicalPhaseMSBOn4n_matrix_apply, classicalPhaseMSBOn4n_matrix_apply,
            classicalPhaseMSBOn4n_matrix_apply, ite_eq_left rfl]
          by_cases hab : a = b
          · subst hab
            rw [ite_eq_left rfl, ite_eq_left rfl, ← AddChar.map_add_eq_mul, ← mul_add]
            congr 1
          · rw [ite_eq_right hab, ite_eq_right hab, zero_mul]
        · intro z _ hz
          rw [classicalPhaseMSBOn4n_matrix_apply, classicalPhaseMSBOn4n_matrix_apply,
            ite_eq_right hz, mul_zero]
        · simp
      simp only [Uwrong, Ugood, hstar_eq, mul_assoc, hphase]
    rw [hUwrong_eq, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · have hgood := exact_five_step_cancellation_on_ancZero 2 (-1) 0 y0 x hx
      rw [show (-0 : ZMod (2 ^ 2)) = 0 by ring] at hgood
      rw [show (Ugood : Matrix _ _ ℂ) y0 x = (qftOn4n 2 : Matrix _ _ ℂ) y0 x from hgood]
      rw [qftOn4n_apply_of_ancZero 2 y0 x hx, ite_eq_left (fun _ _ => rfl),
        classicalPhaseMSBOn4n_matrix_apply, ite_eq_left rfl]
      have hy0_bits : bitsEquivZMod 2 (layout4nEquiv 2 y0).1 = 0 := bitsEquivZMod_false 2
      rw [hy0_bits, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_comm (2 : ZMod (2 ^ 2))]
    · intro z _ hz; rw [classicalPhaseMSBOn4n_matrix_apply, ite_eq_right hz, mul_zero]
    · simp
  have h0 := h y0 x0 hx0_anc
  have h1 := h y0 x1 hx1_anc
  rw [hUwrong_eval x0 hx0_anc, qftOn4n_apply_of_ancZero 2 y0 x0 hx0_anc,
    ite_eq_left (fun _ _ => rfl)] at h0
  rw [hUwrong_eval x1 hx1_anc, qftOn4n_apply_of_ancZero 2 y0 x1 hx1_anc,
    ite_eq_left (fun _ _ => rfl)] at h1
  have hy0_bits : bitsEquivZMod 2 (layout4nEquiv 2 y0).1 = 0 := bitsEquivZMod_false 2
  have hx0_bits : bitsEquivZMod 2 (bitRev 2 (layout4nEquiv 2 x0).1) = 0 := bitsEquivZMod_false 2
  have hx1_bits : bitsEquivZMod 2 (bitRev 2 (layout4nEquiv 2 x1).1) = 1 := by
    apply ZMod.val_injective
    rw [val_bitsEquivZMod_eq_sum, Fin.sum_univ_two]
    have h1v : (1 : ZMod (2 ^ 2)).val = 1 := by decide
    rw [h1v, bitRev_apply, bitRev_apply, layout4nEquiv_fst, layout4nEquiv_fst]
    simp [x1]
  rw [hy0_bits, hx0_bits, zero_mul, mul_zero, AddChar.map_zero_eq_one, mul_one] at h0
  rw [hy0_bits, hx1_bits, zero_mul, mul_one, AddChar.map_zero_eq_one, mul_one] at h1
  have hsqrt_ne : ((((Real.sqrt (2 ^ 2 : ℕ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by positivity
  have hexp1 : Complex.exp (Complex.I * φ) = 1 := by
    have := mul_right_cancel₀ hsqrt_ne (by linear_combination -h0 :
      Complex.exp (Complex.I * φ) * ((((Real.sqrt (2 ^ 2 : ℕ))⁻¹ : ℝ) : ℂ)) =
      1 * ((((Real.sqrt (2 ^ 2 : ℕ))⁻¹ : ℝ) : ℂ)))
    exact this
  rw [hexp1, one_mul] at h1
  have hchar2 : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = 1 := by
    have := mul_left_cancel₀ hsqrt_ne (by linear_combination h1 :
      ((((Real.sqrt (2 ^ 2 : ℕ))⁻¹ : ℝ) : ℂ)) * ZMod.stdAddChar (2 : ZMod (2 ^ 2)) =
      ((((Real.sqrt (2 ^ 2 : ℕ))⁻¹ : ℝ) : ℂ)) * 1)
    exact this
  have hchar2_neg : ZMod.stdAddChar (2 : ZMod (2 ^ 2)) = -1 := by
    rw [stdAddChar_eq_exp_val]
    have hv : (2 : ZMod (2 ^ 2)).val = 2 := by decide
    rw [hv]
    have harg : (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ)) / ((2 ^ 2 : ℕ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hchar2_neg] at hchar2
  norm_num at hchar2

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- **Unconditional non-degenerate joint non-vacuity witness** on `n = 2`, `ε = 1/2`, `P = 1`,
`E = Fin 4` (`Fintype.card E = 4 > 1`):
1. Exhibits an entangled unit state `ψ₂ ∈ uniformStateSetS 2 1` (`S_uni^{(1)}`) together with its
   images in `uniformStateSetT 2 1` (`T_uni^{(1)}`) and `uniformStateSetTBar 2 1`
   (`T̄_uni^{(1)}`).
2. Exhibits an entangled ancilla-zero `4n`-qubit unit state `ψ₄` whose pure density matrix
   `pureState ψ₄` satisfies both `IsDensityMatrix` and `SupportedOnAncZero (classicalAddAncSet 2)`
   for `theorem_aqft_general` and `remark_randomstate_markov`.
3. Proves non-degeneracy of the exact target unitaries (`qftAB 2 ≠ 1`, `qftOn4n 2 ≠ 1`,
   `qclaTargetUnitary 2 ≠ 1`). -/
theorem nonvacuity_uniform_and_general_aqft :
    ∃ (ψ₂ : EuclideanSpace ℂ ((Fin (2 * 2) → Bool) × Fin 4))
      (ψT ψTBar : EuclideanSpace ℂ ((Fin (2 * 2) → Bool) × Fin 4))
      (ψ₄ : EuclideanSpace ℂ ((Fin (4 * 2) → Bool) × Fin 4)),
      ψ₂ ∈ uniformStateSetS 2 (Fin 4) 1 ∧
      ψT ∈ uniformStateSetT 2 (Fin 4) 1 ∧
      ψTBar ∈ uniformStateSetTBar 2 (Fin 4) 1 ∧
      ‖ψ₄‖ = 1 ∧
      IsDensityMatrix (pureState ψ₄) ∧
      DynamicLineCircuit.SupportedOnAncZero (classicalAddAncSet 2) (pureState ψ₄) ∧
      (∀ x e, (∃ a ∈ classicalAddAncSet 2, x a = true) → ψ₄.ofLp (x, e) = 0) ∧
      qftAB 2 ≠ 1 ∧
      qftOn4n 2 ≠ 1 ∧
      qclaTargetUnitary 2 ≠ 1 := by
  -- Entangled maximally mixed-on-A state `ψ₂ = (1/2) ∑_{j : ZMod 4} |bits j⟩_A |0⟩_B |j.val⟩_E`
  let enc2 : Fin 4 → (Fin (2 * 2) → Bool) := fun e =>
    (meshedEquiv 2).symm ((bitsEquivZMod 2).symm (e.val : ZMod (2 ^ 2)), fun _ => false)
  let ψ₂ : EuclideanSpace ℂ ((Fin (2 * 2) → Bool) × Fin 4) :=
    WithLp.toLp 2 fun p => if p.1 = enc2 p.2 then ((2 : ℂ)⁻¹) else 0
  have hψ₂_S : ψ₂ ∈ uniformStateSetS 2 (Fin 4) 1 := by
    rw [mem_uniformStateSetS_iff, mem_stateSetS_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hsq : ‖ψ₂‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
        have hinner : ∀ e : Fin 4, ∑ x : Fin (2 * 2) → Bool, ‖ψ₂.ofLp (x, e)‖ ^ 2 = (1 / 4 : ℝ) :=
          fun e => by
            rw [Finset.sum_eq_single (enc2 e)]
            · simp only [ψ₂, ↓reduceIte, norm_inv, Complex.norm_ofNat]
              norm_num
            · intro x _ hx; simp [ψ₂, hx]
            · simp
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ₂])
    · intro x e hne
      simp only [ψ₂]
      rw [ite_eq_right]
      intro hxeq; subst hxeq
      apply hne
      simp [enc2]
    · intro j ℓ
      have hterm : ∀ (k : ZMod (2 ^ 2)) (e : Fin 4),
          ampS 2 ψ₂ k e = if (e.val : ZMod (2 ^ 2)) = k then (2 : ℂ)⁻¹ else 0 := fun k e => by
        rw [ampS_eq_ofLp]
        simp only [ψ₂]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · have h1 := congrArg (fun z => (meshedEquiv 2 z).1) h
          simp only [enc2, Equiv.apply_symm_apply] at h1
          have h2 := congrArg (bitsEquivZMod 2) h1
          simp only [Equiv.apply_symm_apply] at h2
          exact h2.symm
        · dsimp only [enc2]; rw [h]
      simp_rw [hterm]
      by_cases hjℓ : j = ℓ
      · subst hjℓ
        rw [ite_eq_left rfl]
        have heq : ∃! e : Fin 4, (e.val : ZMod (2 ^ 2)) = j := by
          refine ⟨⟨j.val, j.val_lt⟩, ZMod.natCast_zmod_val j, fun e he => ?_⟩
          apply Fin.ext
          have h1 := congrArg ZMod.val he
          rwa [ZMod.val_natCast_of_lt e.isLt] at h1
        obtain ⟨e₀, he₀, huniq⟩ := heq
        rw [Finset.sum_eq_single e₀]
        · rw [ite_eq_left he₀]
          norm_num [Complex.norm_real]
        · intro e _ hne
          have hne' : (e.val : ZMod (2 ^ 2)) ≠ j := fun hc => hne (huniq e hc)
          rw [ite_eq_right hne', zero_mul]
        · simp
      · rw [ite_eq_right hjℓ]
        have hzero : ∑ e : Fin 4,
            (if (e.val : ZMod (2 ^ 2)) = j then (2 : ℂ)⁻¹ else 0) *
              star (if (e.val : ZMod (2 ^ 2)) = ℓ then (2 : ℂ)⁻¹ else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hj : (e.val : ZMod (2 ^ 2)) = j
          · rw [ite_eq_left hj, ite_eq_right (fun hℓ => hjℓ (hj.symm.trans hℓ)),
              star_zero, mul_zero]
          · rw [ite_eq_right hj, zero_mul]
        rw [hzero, norm_zero]
  have hψT := qfs_hadamard_maps_uniformS_to_uniformT 2 1 hψ₂_S
  have hψTBar := star_qfs_hadamard_maps_uniformS_to_uniformTBar 2 1 hψ₂_S
  -- Entangled ancilla-zero `4n`-qubit state `ψ₄`
  let enc4 : Fin 4 → (Fin (4 * 2) → Bool) := fun e =>
    (layout4nEquiv 2).symm ((bitsEquivZMod 2).symm (e.val : ZMod (2 ^ 2)),
      fun _ => (false, false, false))
  let ψ₄ : EuclideanSpace ℂ ((Fin (4 * 2) → Bool) × Fin 4) :=
    WithLp.toLp 2 fun p => if p.1 = enc4 p.2 then ((2 : ℂ)⁻¹) else 0
  have hψ₄_norm : ‖ψ₄‖ = 1 := by
    have hsq : ‖ψ₄‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      have hinner : ∀ e : Fin 4, ∑ x : Fin (4 * 2) → Bool, ‖ψ₄.ofLp (x, e)‖ ^ 2 = (1 / 4 : ℝ) :=
        fun e => by
          rw [Finset.sum_eq_single (enc4 e)]
          · simp only [ψ₄, ↓reduceIte, norm_inv, Complex.norm_ofNat]
            norm_num
          · intro x _ hx; simp [ψ₄, hx]
          · simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ψ₄])
  have hψ₄_anc : ∀ x e, (∃ a ∈ classicalAddAncSet 2, x a = true) → ψ₄.ofLp (x, e) = 0 := by
    intro x e ⟨a, ha, hxa⟩
    simp only [ψ₄]
    rw [ite_eq_right]
    intro hxeq; subst hxeq
    have hmod : 1 ≤ a.val % 4 := (mem_classicalAddAncSet_iff 2 a).mp ha
    have h2k := congrFun (congrArg Prod.snd ((layout4nEquiv 2).apply_symm_apply
      ((bitsEquivZMod 2).symm (e.val : ZMod (2 ^ 2)), fun _ => (false, false, false))))
      ⟨a.val / 4, by omega⟩
    have ha_false : enc4 e a = false := by
      rcases (show a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 by omega) with h | h | h
      · have hf : (⟨4 * (a.val / 4) + 1, by omega⟩ : Fin (4 * 2)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg Prod.fst h2k
      · have hf : (⟨4 * (a.val / 4) + 2, by omega⟩ : Fin (4 * 2)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg (fun t => t.2.1) h2k
      · have hf : (⟨4 * (a.val / 4) + 3, by omega⟩ : Fin (4 * 2)) = a :=
          Fin.ext (by dsimp only; omega)
        rw [← hf]; exact congrArg (fun t => t.2.2) h2k
    rw [ha_false] at hxa; exact Bool.false_ne_true hxa
  have hψ₄_dm : IsDensityMatrix (pureState ψ₄) := isDensityMatrix_pureState hψ₄_norm
  have hψ₄_supp : DynamicLineCircuit.SupportedOnAncZero (classicalAddAncSet 2) (pureState ψ₄) := by
    rw [DynamicLineCircuit.supportedOnAncZero_iff]
    intro p q hpq
    rw [pureState_apply]
    rcases hpq with h | h
    · rw [hψ₄_anc p.1 p.2 h, zero_mul]
    · rw [hψ₄_anc q.1 q.2 h, star_zero, mul_zero]
  -- Non-degeneracy of target unitaries
  have hqftAB_ne : qftAB 2 ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) (fun _ => false)) (fun _ => false)
    rw [qftAB_eq_reindex, reindexUnitary_apply, Cslib.Quantum.onFirst_apply, ite_eq_left rfl,
      mul_one, qftReversedOnQubits_eq_mul, Submonoid.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single (fun _ => false)] at h00
    · rw [bitRevUnitary_apply, ite_eq_left (by funext i; rfl), one_mul, qftOnQubits_apply] at h00
      have hb0 : bitsEquivZMod 2 (fun _ : Fin 2 => false) = 0 := bitsEquivZMod_false 2
      have hmes0 : (meshedEquiv 2 (fun _ : Fin (2 * 2) => false)).1 = fun _ => false := rfl
      rw [hmes0, hb0, zero_mul, AddChar.map_zero_eq_one, mul_one, OneMemClass.coe_one,
        Matrix.one_apply_eq] at h00
      have hre := congrArg Complex.re h00
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have h2 : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
        rw [show ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h2] at hre
      norm_num at hre
    · intro k _ hk
      rw [bitRevUnitary_apply, ite_eq_right fun heq => hk (by
        funext i
        have hmes0 : (meshedEquiv 2 (fun _ : Fin (2 * 2) => false)).1 = fun _ => false := rfl
        have := congrFun (heq.symm.trans hmes0) i.rev
        simpa [bitRev_apply] using this), zero_mul]
    · simp
  have hqft4n_ne : qftOn4n 2 ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) (fun _ => false)) (fun _ => false)
    rw [qftOn4n_apply_of_ancZero 2 _ _ (fun _ _ => rfl), ite_eq_left (fun _ _ => rfl)] at h00
    have hb0 : bitsEquivZMod 2 (layout4nEquiv 2 (fun _ : Fin (4 * 2) => false)).1 = 0 :=
      bitsEquivZMod_false 2
    rw [hb0, zero_mul, AddChar.map_zero_eq_one, mul_one, OneMemClass.coe_one,
      Matrix.one_apply_eq] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    have h2 : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2] at hre
    norm_num at hre
  have hqcla_ne : qclaTargetUnitary 2 ≠ 1 := by
    intro h
    let xB1 : Fin (5 * 2) → Bool := fun q => decide (q.val = 1)
    have hx := congrFun (congrFun (congrArg Subtype.val h) xB1) xB1
    rw [qclaTargetUnitary_apply, OneMemClass.coe_one, Matrix.one_apply_eq] at hx
    have hneq : xB1 ≠ fun q =>
        if h0 : q.val % 5 = 0 then
          ((bitsEquivZMod 2).symm
            (bitsEquivZMod 2 (fun k => xB1 ⟨5 * k.val, by omega⟩) +
              bitsEquivZMod 2 (fun k => xB1 ⟨5 * k.val + 1, by omega⟩))) ⟨q.val / 5, by omega⟩
        else xB1 q := by
      intro heq
      have h0 := congrFun heq ⟨0, by decide⟩
      rw [dite_eq_left (by decide)] at h0
      have hA : bitsEquivZMod 2 (fun k : Fin 2 => xB1 ⟨5 * k.val, by omega⟩) = 0 := by
        have hfalse : (fun k : Fin 2 => xB1 ⟨5 * k.val, by omega⟩) = fun _ => false := by
          funext k; simp only [xB1, decide_eq_false_iff_not]; omega
        rw [hfalse, bitsEquivZMod_false]
      have hB : bitsEquivZMod 2 (fun k : Fin 2 => xB1 ⟨5 * k.val + 1, by omega⟩) = 1 := by
        apply ZMod.val_injective
        rw [val_bitsEquivZMod_eq_sum, Fin.sum_univ_two]
        have h1v : (1 : ZMod (2 ^ 2)).val = 1 := by decide
        rw [h1v]; simp [xB1]
      rw [hA, hB, zero_add] at h0
      have hbit : ((bitsEquivZMod 2).symm 1 : Fin 2 → Bool) ⟨0, by decide⟩ = true := by
        have hval := congrArg ZMod.val ((bitsEquivZMod 2).apply_symm_apply 1)
        rw [val_bitsEquivZMod_eq_sum, Fin.sum_univ_two] at hval
        have h1v : (1 : ZMod (2 ^ 2)).val = 1 := by decide
        rw [h1v] at hval
        cases hb0 : ((bitsEquivZMod 2).symm 1) 0 <;> cases hb1 : ((bitsEquivZMod 2).symm 1) 1 <;>
          simp [hb0, hb1] at hval ⊢
      change xB1 ⟨0, by decide⟩ = ((bitsEquivZMod 2).symm 1 : Fin 2 → Bool) ⟨0, by decide⟩ at h0
      rw [hbit] at h0
      simp [xB1] at h0
    rw [ite_eq_right hneq] at hx
    exact zero_ne_one hx
  exact ⟨ψ₂, _, _, ψ₄, hψ₂_S, hψT, hψTBar, hψ₄_norm, hψ₄_dm, hψ₄_supp, hψ₄_anc,
    hqftAB_ne, hqft4n_ne, hqcla_ne⟩

end Papers.arxiv_2504_20832
