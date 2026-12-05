module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.CHSH
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CHSH Self-Testing Under Noise (`arXiv:2509.20350`, §3.1)

This module completes Section 3.1 (anti-commutation, single-register localization, register
matching, source-coefficient rigidity, and the full noisy CHSH self-testing theorem) from
Fu, Qin, Xu, and Yao (`arXiv:2509.20350`):

* `prop_chsh_almost_anticommute` (`cor-almost-anti-commute`): player strategy relation and
  approximate anti-commutation `‖{P₀, P₁}‖_2, ‖{Q₀, Q₁}‖_2 ≤ 23 √ε`.
* `lem_chsh_single_observable_localization` (`lem:single-observable-localization`): every
  scaling-rigid qubit observable is `1043 √ε γ`-close to a single-register traceless binary
  observable.
* `lem_chsh_same_register` (`lem:same-register`) and `lem_chsh_register_matching`
  (`lem:register-matching`): all four observables concentrate on a common register `k`.
* `lem_chsh_source_coefficient_rigidity` (`lem:source-coefficient-rigidity`): universal lower
  bound `c₂ ≥ ρ - 2 δ_src` on the second correlation singular value.
* `thm_chsh_self_test` (`chsh-selftest-main-thm`): full noisy CHSH self-testing theorem.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Anti-commutation and player strategy relation (`cor-almost-anti-commute`) -/

section CHSHAntiCommute

/-- Algebraic helper: if `A₀, A₁` are observables within `4 √ε` of `(B₀ ± B₁)/√2` where `B₀, B₁`
are observables with `‖B_j² - 1‖_2 ≤ √(2 ε)`, then `‖{A₀, A₁}‖_2 ≤ 23 √ε`. -/
private theorem anticomm_bound_of_chsh_relation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ A₁ B₀ B₁ : Matrix ι ι ℂ} {ε : ℝ} (_hε : 0 ≤ ε)
    (hA₀ : IsObservable A₀) (hA₁ : IsObservable A₁)
    (hB₀ : IsObservable B₀) (hB₁ : IsObservable B₁)
    (hB₀sq : normFrob (B₀ * B₀ - 1) ≤ Real.sqrt (2 * ε))
    (hB₁sq : normFrob (B₁ * B₁ - 1) ≤ Real.sqrt (2 * ε))
    (h0 : normFrob (A₀ - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ≤ 4 * Real.sqrt ε)
    (h1 : normFrob (A₁ - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (B₀ - B₁)) ≤ 4 * Real.sqrt ε) :
    normFrob (matAnticomm A₀ A₁) ≤ 23 * Real.sqrt ε := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [hs2]
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  set C₀ : Matrix ι ι ℂ := s • (B₀ + B₁)
  set C₁ : Matrix ι ι ℂ := s • (B₀ - B₁)
  have hs_norm : ‖s‖ = (Real.sqrt 2)⁻¹ := by
    simp only [s, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2)]
  have hmul_C (X : Matrix ι ι ℂ) (σ : Bool) :
      normFrob (X * (s • (B₀ + if σ then -B₁ else B₁))) ≤ Real.sqrt 2 * normFrob X := by
    rw [Matrix.mul_smul, normFrob_smul, hs_norm, mul_add]
    have hsum : normFrob (X * B₀ + X * (if σ then -B₁ else B₁)) ≤ 2 * normFrob X := by
      calc normFrob (X * B₀ + X * (if σ then -B₁ else B₁))
          ≤ normFrob (X * B₀) + normFrob (X * (if σ then -B₁ else B₁)) := normFrob_add_le _ _
        _ ≤ normFrob X + normFrob X := by
            refine add_le_add (normFrob_mul_le_of_isObservable_right hB₀ X) ?_
            cases σ
            · simpa using normFrob_mul_le_of_isObservable_right hB₁ X
            · simpa [Matrix.mul_neg, normFrob_neg] using
                normFrob_mul_le_of_isObservable_right hB₁ X
        _ = 2 * normFrob X := by ring
    calc (Real.sqrt 2)⁻¹ * normFrob (X * B₀ + X * (if σ then -B₁ else B₁))
        ≤ (Real.sqrt 2)⁻¹ * (2 * normFrob X) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hs2.le)
      _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2 * normFrob X) := by
          rw [← sq, hs2_sq]
      _ = Real.sqrt 2 * normFrob X := by field_simp [hs2.ne']
  have hprod01 : normFrob (A₀ * A₁ - C₀ * C₁) ≤ (4 + 4 * Real.sqrt 2) * Real.sqrt ε := by
    have hsplit : A₀ * A₁ - C₀ * C₁ = A₀ * (A₁ - C₁) + (A₀ - C₀) * C₁ := by
      simp only [mul_sub, sub_mul]; abel
    rw [hsplit]
    have ht1 : normFrob (A₀ * (A₁ - C₁)) ≤ 4 * Real.sqrt ε :=
      (normFrob_mul_le_of_isObservable_left hA₀ _).trans h1
    have ht2 : normFrob ((A₀ - C₀) * C₁) ≤ 4 * Real.sqrt 2 * Real.sqrt ε := by
      have hC1 : C₁ = s • (B₀ + if true then -B₁ else B₁) := by simp [C₁, sub_eq_add_neg]
      rw [hC1]
      calc normFrob ((A₀ - C₀) * (s • (B₀ + if true then -B₁ else B₁)))
          ≤ Real.sqrt 2 * normFrob (A₀ - C₀) := hmul_C (A₀ - C₀) true
        _ ≤ Real.sqrt 2 * (4 * Real.sqrt ε) := mul_le_mul_of_nonneg_left h0 hs2.le
        _ = 4 * Real.sqrt 2 * Real.sqrt ε := by ring
    exact (normFrob_add_le _ _).trans (by linarith)
  have hprod10 : normFrob (A₁ * A₀ - C₁ * C₀) ≤ (4 + 4 * Real.sqrt 2) * Real.sqrt ε := by
    have hsplit : A₁ * A₀ - C₁ * C₀ = A₁ * (A₀ - C₀) + (A₁ - C₁) * C₀ := by
      simp only [mul_sub, sub_mul]; abel
    rw [hsplit]
    have ht1 : normFrob (A₁ * (A₀ - C₀)) ≤ 4 * Real.sqrt ε :=
      (normFrob_mul_le_of_isObservable_left hA₁ _).trans h0
    have ht2 : normFrob ((A₁ - C₁) * C₀) ≤ 4 * Real.sqrt 2 * Real.sqrt ε := by
      have hC0 : C₀ = s • (B₀ + if false then -B₁ else B₁) := by simp [C₀]
      rw [hC0]
      calc normFrob ((A₁ - C₁) * (s • (B₀ + if false then -B₁ else B₁)))
          ≤ Real.sqrt 2 * normFrob (A₁ - C₁) := hmul_C (A₁ - C₁) false
        _ ≤ Real.sqrt 2 * (4 * Real.sqrt ε) := mul_le_mul_of_nonneg_left h1 hs2.le
        _ = 4 * Real.sqrt 2 * Real.sqrt ε := by ring
    exact (normFrob_add_le _ _).trans (by linarith)
  have hCanti : C₀ * C₁ + C₁ * C₀ = (B₀ * B₀ - 1) - (B₁ * B₁ - 1) := by
    have hs2_inv : s * s = (2 : ℂ)⁻¹ := by
      simp only [s, ← Complex.ofReal_mul]
      have h2 : (2 : ℝ)⁻¹ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ := by
        rw [← mul_inv, ← sq, hs2_sq]
      rw [← h2]; norm_num
    have hsum : (B₀ + B₁) * (B₀ - B₁) + (B₀ - B₁) * (B₀ + B₁) =
        (2 : ℂ) • ((B₀ * B₀ - 1) - (B₁ * B₁ - 1)) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, two_smul]; abel
    calc C₀ * C₁ + C₁ * C₀
        = (s * s) • ((B₀ + B₁) * (B₀ - B₁) + (B₀ - B₁) * (B₀ + B₁)) := by
          simp only [C₀, C₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
      _ = ((2 : ℂ)⁻¹ * (2 : ℂ)) • ((B₀ * B₀ - 1) - (B₁ * B₁ - 1)) := by
          rw [hs2_inv, hsum, smul_smul]
      _ = (B₀ * B₀ - 1) - (B₁ * B₁ - 1) := by norm_num
  have hCanti_norm : normFrob (C₀ * C₁ + C₁ * C₀) ≤ 2 * Real.sqrt 2 * Real.sqrt ε := by
    rw [hCanti, sub_eq_add_neg]
    have h2e : Real.sqrt (2 * ε) = Real.sqrt 2 * Real.sqrt ε := Real.sqrt_mul (by norm_num) ε
    calc normFrob ((B₀ * B₀ - 1) + -(B₁ * B₁ - 1))
        ≤ normFrob (B₀ * B₀ - 1) + normFrob (-(B₁ * B₁ - 1)) := normFrob_add_le _ _
      _ = normFrob (B₀ * B₀ - 1) + normFrob (B₁ * B₁ - 1) := by rw [normFrob_neg]
      _ ≤ Real.sqrt (2 * ε) + Real.sqrt (2 * ε) := add_le_add hB₀sq hB₁sq
      _ = 2 * Real.sqrt 2 * Real.sqrt ε := by rw [h2e]; ring
  have htot : matAnticomm A₀ A₁ =
    (A₀ * A₁ - C₀ * C₁) + (A₁ * A₀ - C₁ * C₀) + (C₀ * C₁ + C₁ * C₀) := by
    rw [matAnticomm_eq]; abel
  rw [htot]
  have hbound : normFrob ((A₀ * A₁ - C₀ * C₁) + (A₁ * A₀ - C₁ * C₀) + (C₀ * C₁ + C₁ * C₀)) ≤
      (8 + 10 * Real.sqrt 2) * Real.sqrt ε := by
    calc normFrob ((A₀ * A₁ - C₀ * C₁) + (A₁ * A₀ - C₁ * C₀) + (C₀ * C₁ + C₁ * C₀))
        ≤ normFrob ((A₀ * A₁ - C₀ * C₁) + (A₁ * A₀ - C₁ * C₀)) +
            normFrob (C₀ * C₁ + C₁ * C₀) := normFrob_add_le _ _
      _ ≤ normFrob (A₀ * A₁ - C₀ * C₁) + normFrob (A₁ * A₀ - C₁ * C₀) +
            normFrob (C₀ * C₁ + C₁ * C₀) := add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ (8 + 10 * Real.sqrt 2) * Real.sqrt ε := by linarith
  have h10s2 : 8 + 10 * Real.sqrt 2 ≤ 23 := by
    have : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [hs2, hs2_sq]
    linarith
  exact hbound.trans (mul_le_mul_of_nonneg_right h10s2 (Real.sqrt_nonneg ε))

/-- **Player strategy relation and approximate anti-commutation** (`cor-almost-anti-commute`,
Proposition 3.3, and `player-strategy-relation`): under near-optimal noisy CHSH violation,
Alice's and Bob's rotated observables satisfy `A_x ≈_{4√ε} (B₀ ± B₁)/√2`,
`B_y ≈_{4√ε} (A₀ ± A₁)/√2`, and `‖{P₀, P₁}‖_2, ‖{Q₀, Q₁}‖_2 ≤ 23 √ε`. -/
theorem prop_chsh_almost_anticommute {n : ℕ} {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    {P Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hP : ∀ x, IsObservable (P x)) (hQ : ∀ y, IsObservable (Q y))
    (htr : chshTraceError P Q ≤ ε_tr) (hε_v : 0 ≤ ε_v)
    (hvio_ge : 2 * Real.sqrt 2 * ρ - ε_v ≤ chshViolation (bipartiteTensorPower n Ψ) P Q)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℝ)
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hV : V ∈ unitaryGroup (Fin 2) ℂ)
    (hc0 : c 0 = 1) (hc_nn : ∀ i : Fin 4, 0 ≤ c i)
    (hci : ∀ i : Fin 4, i ≠ 0 → c i ≤ ρ)
    (hrep : (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
      ((4 : ℂ)⁻¹) • ∑ i : Fin 4, (c i : ℂ) • (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i)) :
    let ε : ℝ := Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2
    let Un := tensorProd (fun _ : Fin n => U)
    let Vn := tensorProd (fun _ : Fin n => V)
    let A : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x => Un * P x * Unᴴ
    let B : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y => (Vn * Q y * Vnᴴ)ᵀ
    0 ≤ ε ∧
    (∀ x, normFrob (A x - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (B false + if x then -B true else B true)) ≤ 4 * Real.sqrt ε) ∧
    (∀ y, normFrob (B y - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (A false + if y then -A true else A true)) ≤ 4 * Real.sqrt ε) ∧
    normFrob (matAnticomm (P false) (P true)) ≤ 23 * Real.sqrt ε ∧
    normFrob (matAnticomm (Q false) (Q true)) ≤ 23 * Real.sqrt ε := by
  intro ε Un Vn A B
  set c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun i => c i
  obtain ⟨hε_nn, hA_sc, hB_sc, hA_bin, hB_bin, hA_al, hB_al⟩ :=
    prop_chsh_observable_scaling hΨ hP hQ htr hε_v hvio_ge U V c hU hV hc0 hc_nn hci hrep
  have hUn : Un ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  have hVn : Vn ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hV
  have hA_obs : ∀ x, IsObservable (A x) := fun x => (hP x).conj_unitary hUn
  have hB_obs : ∀ y, IsObservable (B y) := fun y => ((hQ y).conj_unitary hVn).transpose
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hstep (X Y₀ Y₁ Y₀' Y₁' : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (σ : Bool)
      (hal : normFrob (X - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) •
        (Y₀' + if σ then -Y₁' else Y₁')) ≤ Real.sqrt ε)
      (h0 : normFrob (Y₀' - (ρ : ℂ) • Y₀) ≤ 2 * ρ * Real.sqrt ε)
      (h1 : normFrob (Y₁' - (ρ : ℂ) • Y₁) ≤ 2 * ρ * Real.sqrt ε) :
      normFrob (X - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Y₀ + if σ then -Y₁ else Y₁)) ≤
        4 * Real.sqrt ε := by
    have hsplit : X - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (Y₀ + if σ then -Y₁ else Y₁) =
        (X - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) • (Y₀' + if σ then -Y₁' else Y₁')) +
        (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) •
          ((Y₀' - (ρ : ℂ) • Y₀) + if σ then -(Y₁' - (ρ : ℂ) • Y₁) else (Y₁' - (ρ : ℂ) • Y₁)) := by
      have hcoef : (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) * (ρ : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; field_simp [hs2.ne', hΨ.rho_pos.ne']
      cases σ
      · ext i j
        simp only [Bool.false_eq_true, ite_false, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        calc X i j - ↑(Real.sqrt 2)⁻¹ * (Y₀ i j + Y₁ i j)
            = X i j - (↑(Real.sqrt 2 * ρ)⁻¹ * ↑ρ) * (Y₀ i j + Y₁ i j) := by rw [hcoef]
          _ = _ := by ring
      · ext i j
        simp only [ite_true, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]
        calc X i j - ↑(Real.sqrt 2)⁻¹ * (Y₀ i j + -Y₁ i j)
            = X i j - (↑(Real.sqrt 2 * ρ)⁻¹ * ↑ρ) * (Y₀ i j + -Y₁ i j) := by rw [hcoef]
          _ = _ := by ring
    rw [hsplit]
    have h2 : normFrob ((((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) •
        ((Y₀' - (ρ : ℂ) • Y₀) + if σ then -(Y₁' - (ρ : ℂ) • Y₁) else (Y₁' - (ρ : ℂ) • Y₁))) ≤
        2 * Real.sqrt 2 * Real.sqrt ε := by
      rw [normFrob_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (mul_pos hs2 hΨ.rho_pos))]
      have htri : normFrob ((Y₀' - (ρ : ℂ) • Y₀) +
          if σ then -(Y₁' - (ρ : ℂ) • Y₁) else (Y₁' - (ρ : ℂ) • Y₁)) ≤ 4 * ρ * Real.sqrt ε := by
        calc normFrob ((Y₀' - (ρ : ℂ) • Y₀) +
              if σ then -(Y₁' - (ρ : ℂ) • Y₁) else (Y₁' - (ρ : ℂ) • Y₁))
            ≤ normFrob (Y₀' - (ρ : ℂ) • Y₀) +
              normFrob (if σ then -(Y₁' - (ρ : ℂ) • Y₁) else (Y₁' - (ρ : ℂ) • Y₁)) :=
              normFrob_add_le _ _
          _ ≤ 2 * ρ * Real.sqrt ε + 2 * ρ * Real.sqrt ε := by
              refine add_le_add h0 ?_
              cases σ
              · exact h1
              · simp only [ite_true]; rw [normFrob_neg]; exact h1
          _ = 4 * ρ * Real.sqrt ε := by ring
      calc (Real.sqrt 2 * ρ)⁻¹ * normFrob ((Y₀' - (ρ : ℂ) • Y₀) +
            if σ then -(Y₁' - (ρ : ℂ) • Y₁) else (Y₁' - (ρ : ℂ) • Y₁))
          ≤ (Real.sqrt 2 * ρ)⁻¹ * (4 * ρ * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (mul_pos hs2 hΨ.rho_pos).le)
        _ = (Real.sqrt 2 * ρ)⁻¹ * (2 * (Real.sqrt 2 * Real.sqrt 2) * ρ * Real.sqrt ε) := by
            rw [← sq, hs2_sq]; ring
        _ = 2 * Real.sqrt 2 * Real.sqrt ε := by
            field_simp [hs2.ne', hΨ.rho_pos.ne']
    have h12 : 1 + 2 * Real.sqrt 2 ≤ 4 := by nlinarith [hs2, hs2_sq]
    exact (normFrob_add_le _ _).trans (by nlinarith [Real.sqrt_nonneg ε])
  have hA_rel (x : Bool) : normFrob (A x - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (B false + if x then -B true else B true)) ≤ 4 * Real.sqrt ε :=
    hstep (A x) (B false) (B true) (pauliBasis.noisyObs c' (B false))
      (pauliBasis.noisyObs c' (B true)) x (hA_al x) (hB_sc false) (hB_sc true)
  have hB_rel (y : Bool) : normFrob (B y - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (A false + if y then -A true else A true)) ≤ 4 * Real.sqrt ε :=
    hstep (B y) (A false) (A true) (pauliBasis.noisyObs c' (A false))
      (pauliBasis.noisyObs c' (A true)) y (hB_al y) (hA_sc false) (hA_sc true)
  have hA_anti : normFrob (matAnticomm (A false) (A true)) ≤ 23 * Real.sqrt ε :=
    anticomm_bound_of_chsh_relation hε_nn (hA_obs false) (hA_obs true) (hB_obs false) (hB_obs true)
      (hB_bin false) (hB_bin true) (by simpa using hA_rel false)
      (by simpa [sub_eq_add_neg] using hA_rel true)
  have hB_anti : normFrob (matAnticomm (B false) (B true)) ≤ 23 * Real.sqrt ε :=
    anticomm_bound_of_chsh_relation hε_nn (hB_obs false) (hB_obs true) (hA_obs false) (hA_obs true)
      (hA_bin false) (hA_bin true) (by simpa using hB_rel false)
      (by simpa [sub_eq_add_neg] using hB_rel true)
  have hP_anti : normFrob (matAnticomm (P false) (P true)) =
      normFrob (matAnticomm (A false) (A true)) := by
    have hUn' : Unᴴ * Un = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUn
    have heq : matAnticomm (A false) (A true) = Un * matAnticomm (P false) (P true) * Unᴴ := by
      simp only [matAnticomm_eq, A, mul_add, add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Unᴴ Un, hUn', Matrix.one_mul,
        ← Matrix.mul_assoc Unᴴ Un, hUn', Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hUn]
  have hQ_anti : normFrob (matAnticomm (Q false) (Q true)) =
      normFrob (matAnticomm (B false) (B true)) := by
    have hVn' : Vnᴴ * Vn = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hVn
    have heq : matAnticomm (B false) (B true) = (Vn * matAnticomm (Q false) (Q true) * Vnᴴ)ᵀ := by
      rw [matAnticomm_eq, matAnticomm_eq, mul_add, add_mul, transpose_add, add_comm]
      congr 1 <;>
      · simp only [B, ← transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vnᴴ Vn, hVn', Matrix.one_mul]
    rw [heq, normFrob_transpose, normFrob_conj_unitary hVn]
  exact ⟨hε_nn, hA_rel, hB_rel, hP_anti ▸ hA_anti, hQ_anti ▸ hB_anti⟩

end CHSHAntiCommute

/-! ### Localization, register matching, source rigidity, and main theorem -/

section CHSHRigidity

/-- Every `2 × 2` Hermitian traceless matrix with `Tr̄(O²) = 1` is a traceless binary observable
(in fact `O = TauCeti.pauli v` for a unit vector `v ∈ ℝ³`). -/
theorem qubit_traceless_unit_isTracelessBinary {O : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : O.IsHermitian) (htr : O.trace = 0) (hsq : (normTrace (O * O)).re = 1) :
    IsTracelessBinary O := by
  let v : Fin 3 → ℝ := ![(O 0 1).re, -(O 0 1).im, (O 0 0).re]
  have hO00_im : (O 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
    linarith
  have hO11 : O 1 1 = -O 0 0 := by
    have h := htr
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
    linear_combination h
  have hO10 : O 1 0 = star (O 0 1) := by
    have := congrFun (congrFun hH.eq 1) 0
    simpa [conjTranspose_apply] using this.symm
  have hO_eq : O = TauCeti.pauli v := by
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact Complex.ext rfl hO00_im
    · simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      apply Complex.ext <;> simp
    · change O 1 0 = TauCeti.pauli v 1 0
      rw [hO10]
      simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      apply Complex.ext <;> simp
    · change O 1 1 = TauCeti.pauli v 1 1
      rw [hO11]
      simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact Complex.ext (by simp) (by simp [hO00_im])
  have hv_unit : v ⬝ᵥ v = 1 := by
    have hnf : normFrob O ^ 2 = 1 := by rw [normFrob_sq, hsInner_eq, hH.eq, hsq]
    rw [hO_eq, normFrob_pauli_sq] at hnf
    exact hnf
  refine ⟨⟨hH, ?_⟩, htr⟩
  rw [hO_eq, TauCeti.pauli_mul_self, hv_unit, Complex.ofReal_one, one_smul]

/-- Helper: conjugating a traceless binary matrix by a unitary preserves `IsTracelessBinary`. -/
theorem IsTracelessBinary.conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (hM : IsTracelessBinary M) :
    IsTracelessBinary (U * M * Uᴴ) := by
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (U * M * Uᴴ)ᴴ = U * M * Uᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hM.isBinary.isHermitian.eq,
      Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul, ← Matrix.mul_assoc M M,
      hM.isBinary.mul_self, Matrix.one_mul, hUU]
  · rw [trace_mul_cycle, hUHU, Matrix.one_mul, hM.trace_eq_zero]

/-- Helper: the transpose of a traceless binary matrix is traceless binary. -/
theorem IsTracelessBinary.transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsTracelessBinary M) : IsTracelessBinary Mᵀ := by
  refine ⟨⟨?_, ?_⟩, by rw [trace_transpose, hM.trace_eq_zero]⟩
  · change (Mᵀ)ᴴ = Mᵀ
    ext i j
    have := congrFun (congrFun hM.isBinary.isHermitian.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using this
  · rw [← transpose_mul, hM.isBinary.mul_self, transpose_one]

/-- Helper: `noisyObs` is a contraction in `normFrob` whenever `|c i| ≤ 1` for all `i`. -/
theorem normFrob_noisyObs_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    (B : StandardONB ι) (c : Fin (Fintype.card ι ^ 2) → ℝ) (hc : ∀ i, |c i| ≤ 1)
    {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : M.IsHermitian) :
    normFrob (B.noisyObs c M) ≤ normFrob M := by
  rw [← sq_le_sq₀ (normFrob_nonneg _) (normFrob_nonneg _),
    B.normFrob_sq_eq_sum_pauliCoeff (B.noisyObs_isHermitian c M),
    B.normFrob_sq_eq_sum_pauliCoeff hM]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [B.pauliCoeff_noisyObs, mul_pow, ← prod_eq_prod_pow_coordCount]
  have hprod : |∏ t : Fin n, c (x t)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun t _ => hc (x t))
  have hsq : (∏ t : Fin n, c (x t)) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (∏ t : Fin n, c (x t))]
  nlinarith [sq_nonneg (B.pauliCoeff M x)]

/-- **Single-observable localization** (`lem:single-observable-localization`, Lemma 3.4):
any qubit observable `M` satisfying the scaling, trace, and near-binary bounds from
`prop_chsh_observable_scaling` is `1043 √ε γ`-close (`γ = (1 - ρ)⁻¹`) to a single-register
traceless binary observable `embedAt k M_loc`. -/
theorem lem_chsh_single_observable_localization {n : ℕ} [NeZero n] {ρ ε ε_tr : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    (c : Fin (Fintype.card (Fin 2) ^ 2) → ℝ)
    (hc0 : c StandardONB.zeroIdx = 1)
    (hc_nn : ∀ i, 0 ≤ c i) (hci : ∀ i, i ≠ StandardONB.zeroIdx → c i ≤ ρ)
    {M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hM : IsObservable M)
    (htr : |(normTrace M).re| ≤ ε_tr) (hε_tr : 2 * ε_tr ^ 2 ≤ ρ ^ 2 * ε)
    (hscale : normFrob (pauliBasis.noisyObs c M - (ρ : ℂ) • M) ≤ 2 * ρ * Real.sqrt ε)
    (hbin : normFrob (M * M - 1) ≤ Real.sqrt (2 * ε)) :
    let γ : ℝ := (1 - ρ)⁻¹
    ∃ (k : Fin n) (M_loc : Matrix (Fin 2) (Fin 2) ℂ),
      IsTracelessBinary M_loc ∧
      normFrob (M - embedAt k M_loc) ≤ 1043 * Real.sqrt ε * γ := by
  intro γ
  have h1mρ : 0 < 1 - ρ := by linarith
  have hγ_pos : 0 < γ := inv_pos.mpr h1mρ
  have hγ_ge1 : 1 ≤ γ := by
    have : 1 - ρ ≤ 1 := by linarith
    exact one_le_inv₀ h1mρ |>.mpr this
  set Mbar := pauliBasis.degOneTrunc M
  have hMbar_herm : Mbar.IsHermitian := pauliBasis.degOneTrunc_isHermitian M
  -- Step 1: `‖M - Mbar‖_2 ≤ 3 √ε γ`.
  have hdiff_trunc : normFrob (M - Mbar) ≤ 3 * Real.sqrt ε * γ := by
    rw [← sq_le_sq₀ (normFrob_nonneg _) (by positivity)]
    have hdiff_herm : (M - Mbar).IsHermitian := hM.isHermitian.sub hMbar_herm
    rw [pauliBasis.normFrob_sq_eq_sum_pauliCoeff hdiff_herm]
    have hcoeff (x : Fin n → Fin (Fintype.card (Fin 2) ^ 2)) :
        pauliBasis.pauliCoeff (M - Mbar) x =
          if StandardONB.pauliDeg x = 1 then 0 else pauliBasis.pauliCoeff M x := by
      rw [pauliBasis.pauliCoeff_sub, pauliBasis.pauliCoeff_degOneTrunc]
      split_ifs <;> ring
    simp_rw [hcoeff]
    let z0 : Fin n → Fin (Fintype.card (Fin 2) ^ 2) := fun _ => StandardONB.zeroIdx
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0_deg : StandardONB.pauliDeg z0 = 0 := by
      rw [StandardONB.pauliDeg_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _; simp [z0, StandardONB.zeroIdx_val]
    have hdeg0 : (if StandardONB.pauliDeg z0 = 1 then (0 : ℝ) else pauliBasis.pauliCoeff M z0) ^ 2 ≤
        ε * γ ^ 2 := by
      rw [hz0_deg]; simp only [zero_ne_one, ite_false]
      have h0eq : pauliBasis.pauliCoeff M z0 = (normTrace M).re := by
        rw [StandardONB.pauliCoeff_eq, pauliBasis.tensorElem_zero, Matrix.one_mul]
      rw [h0eq, ← sq_abs]
      have hsq : |(normTrace M).re| ^ 2 ≤ ε_tr ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) htr)).mpr htr
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      have h1 : ε_tr ^ 2 ≤ ε := by nlinarith
      have hγ2 : 1 ≤ γ ^ 2 := by nlinarith
      nlinarith
    have hge2 : ∑ x ∈ Finset.univ.erase z0,
        (if StandardONB.pauliDeg x = 1 then (0 : ℝ) else pauliBasis.pauliCoeff M x) ^ 2 ≤
        4 * ε * γ ^ 2 := by
      have hsc_sq : ∑ x : Fin n → Fin (Fintype.card (Fin 2) ^ 2),
          ((∏ t, c (x t)) - ρ) ^ 2 * pauliBasis.pauliCoeff M x ^ 2 ≤ 4 * ρ ^ 2 * ε := by
        have h1 : (pauliBasis.noisyObs c M - (ρ : ℂ) • M).IsHermitian := by
          refine (pauliBasis.noisyObs_isHermitian c M).sub ?_
          change ((ρ : ℂ) • M)ᴴ = (ρ : ℂ) • M
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.isHermitian.eq]
        have h2 := (sq_le_sq₀ (normFrob_nonneg _) (by positivity)).mpr hscale
        rw [pauliBasis.normFrob_sq_eq_sum_pauliCoeff h1, mul_pow, mul_pow, Real.sq_sqrt hε] at h2
        have hsum_eq : ∑ x, pauliBasis.pauliCoeff (pauliBasis.noisyObs c M - (ρ : ℂ) • M) x ^ 2 =
            ∑ x, ((∏ t, c (x t)) - ρ) ^ 2 * pauliBasis.pauliCoeff M x ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [pauliBasis.pauliCoeff_sub, pauliBasis.pauliCoeff_noisyObs,
            pauliBasis.pauliCoeff_real_smul, ← prod_eq_prod_pow_coordCount]
          ring
        linarith
      have hterm_le (x : Fin n → Fin (Fintype.card (Fin 2) ^ 2)) (hx : x ∈ Finset.univ.erase z0) :
          (ρ * (1 - ρ)) ^ 2 *
            (if StandardONB.pauliDeg x = 1 then (0 : ℝ) else pauliBasis.pauliCoeff M x) ^ 2 ≤
          ((∏ t, c (x t)) - ρ) ^ 2 * pauliBasis.pauliCoeff M x ^ 2 := by
        by_cases hd1 : StandardONB.pauliDeg x = 1
        · simp only [hd1, ite_true, zero_pow two_ne_zero, mul_zero]
          positivity
        · simp only [hd1, ite_false]
          have hxne : x ≠ z0 := (Finset.mem_erase.mp hx).1
          have hcard_ge2 : 2 ≤ (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card := by
            have hne0 : (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card ≠ 0 := by
              intro h0
              apply hxne; funext t
              have hmem := (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h0))
                (Finset.mem_univ t)
              push Not at hmem
              exact Fin.ext (by rw [hmem, StandardONB.zeroIdx_val])
            have hne1 : (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card ≠ 1 := by
              simpa [StandardONB.pauliDeg_eq] using hd1
            omega
          have h1lt : 1 < (Finset.univ.filter fun t : Fin n => (x t).val ≠ 0).card := by omega
          obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := Finset.one_lt_card.mp h1lt
          have ht₁_ne : x t₁ ≠ StandardONB.zeroIdx := fun h =>
            (Finset.mem_filter.mp ht₁).2 (by rw [h, StandardONB.zeroIdx_val])
          have ht₂_ne : x t₂ ≠ StandardONB.zeroIdx := fun h =>
            (Finset.mem_filter.mp ht₂).2 (by rw [h, StandardONB.zeroIdx_val])
          have hprod_le : ∏ t : Fin n, c (x t) ≤ ρ ^ 2 := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₁)]
            have ht2_mem : t₂ ∈ Finset.univ.erase t₁ :=
              Finset.mem_erase.mpr ⟨ht12.symm, Finset.mem_univ t₂⟩
            rw [← Finset.mul_prod_erase _ _ ht2_mem]
            have hrest : ∏ t ∈ (Finset.univ.erase t₁).erase t₂, c (x t) ≤ 1 :=
              Finset.prod_le_one₀ (fun t _ => hc_nn _) fun t _ => by
                by_cases h0 : x t = StandardONB.zeroIdx
                · rw [h0, hc0]
                · exact (hci (x t) h0).trans hρ1.le
            have hnn_rest : 0 ≤ ∏ t ∈ (Finset.univ.erase t₁).erase t₂, c (x t) :=
              Finset.prod_nonneg fun t _ => hc_nn _
            have hc1 : c (x t₁) ≤ ρ := hci _ ht₁_ne
            have hc2 : c (x t₂) ≤ ρ := hci _ ht₂_ne
            have hnn1 : 0 ≤ c (x t₁) := hc_nn _
            have hnn2 : 0 ≤ c (x t₂) := hc_nn _
            calc c (x t₁) * (c (x t₂) * ∏ t ∈ (Finset.univ.erase t₁).erase t₂, c (x t))
                ≤ ρ * (ρ * 1) :=
                  mul_le_mul hc1 (mul_le_mul hc2 hrest hnn_rest hρ.le)
                    (mul_nonneg hnn2 hnn_rest) hρ.le
              _ = ρ ^ 2 := by ring
          have hprod_nn : 0 ≤ ∏ t : Fin n, c (x t) := Finset.prod_nonneg fun t _ => hc_nn _
          have hgap : ρ * (1 - ρ) ≤ ρ - ∏ t : Fin n, c (x t) := by nlinarith
          have hsq_gap : (ρ * (1 - ρ)) ^ 2 ≤ ((∏ t, c (x t)) - ρ) ^ 2 := by
            have h1 : (ρ - ∏ t : Fin n, c (x t)) ^ 2 = ((∏ t, c (x t)) - ρ) ^ 2 := by ring
            rw [← h1]
            exact (sq_le_sq₀ (mul_nonneg hρ.le h1mρ.le)
              (by linarith [mul_pos hρ h1mρ])).mpr hgap
          exact mul_le_mul_of_nonneg_right hsq_gap (sq_nonneg _)
      have hsum_scaled : (ρ * (1 - ρ)) ^ 2 * ∑ x ∈ Finset.univ.erase z0,
          (if StandardONB.pauliDeg x = 1 then (0 : ℝ) else pauliBasis.pauliCoeff M x) ^ 2 ≤
          4 * ρ ^ 2 * ε := by
        rw [Finset.mul_sum]
        calc ∑ x ∈ Finset.univ.erase z0, (ρ * (1 - ρ)) ^ 2 *
              (if StandardONB.pauliDeg x = 1 then (0 : ℝ) else pauliBasis.pauliCoeff M x) ^ 2
            ≤ ∑ x ∈ Finset.univ.erase z0,
              ((∏ t, c (x t)) - ρ) ^ 2 * pauliBasis.pauliCoeff M x ^ 2 :=
              Finset.sum_le_sum hterm_le
          _ ≤ ∑ x : Fin n → Fin (Fintype.card (Fin 2) ^ 2),
              ((∏ t, c (x t)) - ρ) ^ 2 * pauliBasis.pauliCoeff M x ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
          _ ≤ 4 * ρ ^ 2 * ε := hsc_sq
      have hpos : 0 < (ρ * (1 - ρ)) ^ 2 := sq_pos_of_pos (mul_pos hρ h1mρ)
      have hdiv := mul_le_mul_of_nonneg_left hsum_scaled (inv_nonneg.mpr hpos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hdiv
      have hrhs : ((ρ * (1 - ρ)) ^ 2)⁻¹ * (4 * ρ ^ 2 * ε) = 4 * ε * γ ^ 2 := by
        simp only [γ]; field_simp [hρ.ne', h1mρ.ne']
      linarith
    have h9 : (3 * Real.sqrt ε * γ) ^ 2 = 9 * ε * γ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε]; ring
    nlinarith [sq_nonneg γ]
  -- Step 2: write `Mbar = ∑ k, embedAt k (L k)` and apply `degOne_sq_approx_one`.
  obtain ⟨L, hL_props, hMbar_sum⟩ := pauliBasis.degOneTrunc_eq_sum_embedAt M
  have hMbar_norm : normFrob Mbar ≤ 1 :=
    (pauliBasis.normFrob_degOneTrunc_le hM.isHermitian).trans hM.normFrob_le_one
  have hMbar_sq : normFrob (Mbar * Mbar - 1) ≤ 260 * Real.sqrt ε * γ := by
    have hdeg := degOne_sq_approx_one hM L (fun k => (hL_props k).1) (hMbar_sum ▸ hMbar_norm)
    rw [← hMbar_sum] at hdeg
    have hcard : (Fintype.card (Fin 2) : ℝ) + 4 = 6 := by norm_num
    rw [hcard] at hdeg
    have h2e : Real.sqrt (2 * ε) ≤ 2 * Real.sqrt ε := by
      rw [Real.sqrt_mul (by norm_num) ε]
      have hs2 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg ε)
    have h2eγ : Real.sqrt (2 * ε) ≤ 2 * Real.sqrt ε * γ := by
      nlinarith [Real.sqrt_nonneg ε]
    nlinarith
  -- Step 3: normalize each `L k` to a unit traceless Hermitian `O k` and apply `lemma_mgs_one_reg`.
  let a : Fin n → ℝ := fun k => normFrob (L k)
  let O : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    if a k = 0 then pauliZ₂ else (((a k)⁻¹ : ℝ) : ℂ) • L k
  have hO_herm (k : Fin n) : (O k).IsHermitian := by
    simp only [O]
    split_ifs
    · rw [pauliZ₂_eq]; exact TauCeti.isHermitian_pauli _
    · change ((((a k)⁻¹ : ℝ) : ℂ) • L k)ᴴ = _
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hL_props k).1.eq]
  have hO_tr (k : Fin n) : (O k).trace = 0 := by
    simp only [O]
    split_ifs
    · rw [pauliZ₂_eq]; exact TauCeti.trace_pauli _
    · rw [trace_smul, (hL_props k).2, smul_zero]
  have hO_norm (k : Fin n) : (normTrace (O k * O k)).re = 1 := by
    simp only [O]
    split_ifs with h0
    · rw [pauliZ₂_eq, TauCeti.pauli_mul_self]
      have hdot : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      rw [hdot, Complex.ofReal_one, one_smul, normTrace_one, Complex.one_re]
    · have ha_pos : 0 < a k := lt_of_le_of_ne (normFrob_nonneg _) (Ne.symm h0)
      have hnf : normFrob ((((a k)⁻¹ : ℝ) : ℂ) • L k) = 1 := by
        rw [normFrob_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
        exact inv_mul_cancel₀ ha_pos.ne'
      have hsq : normFrob ((((a k)⁻¹ : ℝ) : ℂ) • L k) ^ 2 =
          (normTrace (((((a k)⁻¹ : ℝ) : ℂ) • L k) * ((((a k)⁻¹ : ℝ) : ℂ) • L k))).re := by
        rw [normFrob_sq, hsInner_eq]
        have hh : ((((a k)⁻¹ : ℝ) : ℂ) • L k)ᴴ = (((a k)⁻¹ : ℝ) : ℂ) • L k := by
          rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hL_props k).1.eq]
        rw [hh]
      rw [← hsq, hnf, one_pow]
  have hMbar_aO : Mbar = ∑ k : Fin n, (a k : ℂ) • embedAt k (O k) := by
    rw [show Mbar = pauliBasis.degOneTrunc M from rfl, hMbar_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← embedAt_smul]
    congr 1
    simp only [O]
    split_ifs with h0
    · have hL0 : L k = 0 := (normFrob_eq_zero_iff (L k)).mp h0
      rw [h0, hL0, Complex.ofReal_zero, zero_smul]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
  rw [hMbar_aO] at hMbar_sq
  obtain ⟨k, hk⟩ := lemma_mgs_one_reg a (fun k => normFrob_nonneg _) O hO_herm hO_tr hO_norm
    (by positivity) hMbar_sq
  rw [← hMbar_aO] at hk
  refine ⟨k, O k, qubit_traceless_unit_isTracelessBinary (hO_herm k) (hO_tr k) (hO_norm k), ?_⟩
  calc normFrob (M - embedAt k (O k))
      ≤ normFrob (M - Mbar) + normFrob (Mbar - embedAt k (O k)) := normFrob_sub_le M Mbar _
    _ ≤ 3 * Real.sqrt ε * γ + 4 * (260 * Real.sqrt ε * γ) := add_le_add hdiff_trunc hk
    _ = 1043 * Real.sqrt ε * γ := by ring

/-- Helper: `normFrob (embedAt k₀ M₀ * embedAt k₁ M₁) = normFrob M₀ * normFrob M₁` for `k₀ ≠ k₁`. -/
theorem normFrob_embedAt_mul_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    {k₀ k₁ : Fin n} (hne : k₀ ≠ k₁) (M₀ M₁ : Matrix ι ι ℂ) :
    normFrob (embedAt k₀ M₀ * embedAt k₁ M₁) = normFrob M₀ * normFrob M₁ := by
  rw [← sq_eq_sq₀ (normFrob_nonneg _) (mul_nonneg (normFrob_nonneg _) (normFrob_nonneg _)),
    mul_pow, normFrob_sq, normFrob_sq, normFrob_sq, hsInner_eq, hsInner_eq, hsInner_eq]
  have h1 : (embedAt k₀ M₀ * embedAt k₁ M₁)ᴴ * (embedAt k₀ M₀ * embedAt k₁ M₁) =
      embedAt k₀ (M₀ᴴ * M₀) * embedAt k₁ (M₁ᴴ * M₁) := by
    rw [conjTranspose_mul, embedAt_conjTranspose, embedAt_conjTranspose]
    calc embedAt k₁ M₁ᴴ * embedAt k₀ M₀ᴴ * (embedAt k₀ M₀ * embedAt k₁ M₁)
        = embedAt k₁ M₁ᴴ * (embedAt k₀ M₀ᴴ * embedAt k₀ M₀) * embedAt k₁ M₁ := by
          simp only [Matrix.mul_assoc]
      _ = embedAt k₁ M₁ᴴ * embedAt k₀ (M₀ᴴ * M₀) * embedAt k₁ M₁ := by rw [embedAt_mul_same]
      _ = embedAt k₀ (M₀ᴴ * M₀) * (embedAt k₁ M₁ᴴ * embedAt k₁ M₁) := by
          rw [embedAt_mul_comm hne.symm, Matrix.mul_assoc]
      _ = embedAt k₀ (M₀ᴴ * M₀) * embedAt k₁ (M₁ᴴ * M₁) := by rw [embedAt_mul_same]
  have hnt : normTrace (embedAt k₀ (M₀ᴴ * M₀) * embedAt k₁ (M₁ᴴ * M₁)) =
      normTrace (M₀ᴴ * M₀) * normTrace (M₁ᴴ * M₁) := by
    rw [embedAt_eq, embedAt_eq, tensorProd_mul, normTrace_tensorProd,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    have hk1 : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩
    rw [← Finset.mul_prod_erase _ _ hk1]
    simp only [Function.update_self, Function.update_of_ne hne, Function.update_of_ne hne.symm,
      Matrix.mul_one, Matrix.one_mul]
    have hrest : ∏ t ∈ (Finset.univ.erase k₀).erase k₁,
        normTrace (Function.update (fun _ : Fin n => (1 : Matrix ι ι ℂ)) k₀ (M₀ᴴ * M₀) t *
          Function.update (fun _ : Fin n => (1 : Matrix ι ι ℂ)) k₁ (M₁ᴴ * M₁) t) = 1 :=
      Finset.prod_eq_one fun t ht => by
        have ht1 : t ≠ k₁ := (Finset.mem_erase.mp ht).1
        have ht0 : t ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [ht0, ht1, normTrace_one]
    rw [hrest, mul_one]
  rw [h1, hnt, Complex.mul_re,
    normTrace_im_eq_zero_of_isHermitian (posSemidef_conjTranspose_mul_self M₀).isHermitian,
    normTrace_im_eq_zero_of_isHermitian (posSemidef_conjTranspose_mul_self M₁).isHermitian]
  ring

/-- Helper: `IsObservable (embedAt k M)` whenever `IsBinaryObservable M`. -/
theorem isObservable_embedAt_of_isBinary {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (k : Fin n) {M : Matrix ι ι ℂ} (hM : IsBinaryObservable M) :
    IsObservable (embedAt k M) := by
  refine ⟨embedAt_isHermitian k hM.isHermitian, ?_⟩
  rw [embedAt_mul_same, hM.mul_self, embedAt_one, sub_self]
  exact PosSemidef.zero

/-- **Same-register lemma** (`lem:same-register`, Lemma 3.5): if two observables `D₀, D₁`
anti-commute within `η` and are `δ`-close to single-register binary observables on registers
`k₀, k₁` with `η + 4 δ < 2`, then `k₀ = k₁`. -/
theorem lem_chsh_same_register {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    {D₀ D₁ : Matrix (Fin n → ι) (Fin n → ι) ℂ} {k₀ k₁ : Fin n}
    {M₀ M₁ : Matrix ι ι ℂ} {δ η : ℝ}
    (hD₀ : IsObservable D₀) (hD₁ : IsObservable D₁)
    (hM₀ : IsBinaryObservable M₀) (hM₁ : IsBinaryObservable M₁)
    (hclose₀ : normFrob (D₀ - embedAt k₀ M₀) ≤ δ)
    (hclose₁ : normFrob (D₁ - embedAt k₁ M₁) ≤ δ)
    (hanti : normFrob (matAnticomm D₀ D₁) ≤ η)
    (hsmall : η + 4 * δ < 2) :
    k₀ = k₁ := by
  by_contra hne
  have hE₀ : IsObservable (embedAt k₀ M₀) := isObservable_embedAt_of_isBinary k₀ hM₀
  have hE₁ : IsObservable (embedAt k₁ M₁) := isObservable_embedAt_of_isBinary k₁ hM₁
  have hm1 : normFrob (D₀ * D₁ - embedAt k₀ M₀ * embedAt k₁ M₁) ≤ δ + δ :=
    (fact_approx_multiply hD₀ hE₁).trans (add_le_add hclose₁ hclose₀)
  have hm2 : normFrob (D₁ * D₀ - embedAt k₁ M₁ * embedAt k₀ M₀) ≤ δ + δ :=
    (fact_approx_multiply hD₁ hE₀).trans (add_le_add hclose₀ hclose₁)
  have hdiff : normFrob (matAnticomm D₀ D₁ - matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁)) ≤
      4 * δ := by
    have heq : matAnticomm D₀ D₁ - matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁) =
        (D₀ * D₁ - embedAt k₀ M₀ * embedAt k₁ M₁) +
          (D₁ * D₀ - embedAt k₁ M₁ * embedAt k₀ M₀) := by
      rw [matAnticomm_eq, matAnticomm_eq]; abel
    rw [heq]
    exact (normFrob_add_le _ _).trans (by linarith)
  have hcomm_norm : normFrob (matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁)) = 2 := by
    rw [matAnticomm_eq, embedAt_mul_comm (Ne.symm hne), ← two_smul ℂ, normFrob_smul,
      normFrob_embedAt_mul_of_ne hne]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hn0 : normFrob M₀ = 1 := by
      rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, normFrob_sq, hsInner_eq,
        hM₀.isHermitian.eq, hM₀.mul_self, normTrace_one, Complex.one_re, one_pow]
    have hn1 : normFrob M₁ = 1 := by
      rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, normFrob_sq, hsInner_eq,
        hM₁.isHermitian.eq, hM₁.mul_self, normTrace_one, Complex.one_re, one_pow]
    rw [h2, hn0, hn1]; ring
  have htri : normFrob (matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁)) ≤
      normFrob (matAnticomm D₀ D₁) +
        normFrob (matAnticomm D₀ D₁ - matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁)) := by
    have heq : matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁) =
        matAnticomm D₀ D₁ + -(matAnticomm D₀ D₁ - matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁)) := by
      abel
    have h := normFrob_add_le (matAnticomm D₀ D₁)
      (-(matAnticomm D₀ D₁ - matAnticomm (embedAt k₀ M₀) (embedAt k₁ M₁)))
    rw [← heq, normFrob_neg] at h
    exact h
  linarith

/-- **Register-matching lemma** (`lem:register-matching`, Lemma 3.6): if `A₀` is `δ`-close to
`M₀^{(k₁)}` and `B₀, B₁` are `δ`-close to `N₀^{(k₂)}, N₁^{(k₂)}` (all traceless binary) while
`‖A₀ - (B₀ + B₁)/√2‖_2 ≤ δ'` with `3 δ + δ' < 1`, then `k₁ = k₂`. -/
theorem lem_chsh_register_matching {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    {A₀ B₀ B₁ : Matrix (Fin n → ι) (Fin n → ι) ℂ} {k₁ k₂ : Fin n}
    {M₀ N₀ N₁ : Matrix ι ι ℂ} {δ δ' : ℝ}
    (hM₀ : IsTracelessBinary M₀)
    (hA₀ : normFrob (A₀ - embedAt k₁ M₀) ≤ δ)
    (hB₀ : normFrob (B₀ - embedAt k₂ N₀) ≤ δ)
    (hB₁ : normFrob (B₁ - embedAt k₂ N₁) ≤ δ)
    (hrel : normFrob (A₀ - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) ≤ δ')
    (hsmall : 3 * δ + δ' < 1) :
    k₁ = k₂ := by
  by_contra hne
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set L : Matrix ι ι ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (N₀ + N₁)
  have horth : hsInner (embedAt k₁ M₀) (embedAt k₂ L) = 0 := by
    rw [hsInner_eq, embedAt_conjTranspose, embedAt_eq, embedAt_eq, tensorProd_mul,
      normTrace_tensorProd]
    refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
    simp [Function.update_of_ne hne, hM₀.isBinary.isHermitian.eq, normTrace_eq, hM₀.trace_eq_zero]
  have hge1 : 1 ≤ normFrob (embedAt k₁ M₀ - embedAt k₂ L) := by
    rw [← sq_le_sq₀ zero_le_one (normFrob_nonneg _), normFrob_sub_sq, horth, Complex.zero_re,
      mul_zero, sub_zero, normFrob_embedAt]
    have hM1 : normFrob M₀ ^ 2 = 1 := by
      rw [normFrob_sq, hsInner_eq, hM₀.isBinary.isHermitian.eq, hM₀.isBinary.mul_self,
        normTrace_one, Complex.one_re]
    nlinarith [sq_nonneg (normFrob (embedAt k₂ L))]
  have hclose : normFrob (embedAt k₁ M₀ - embedAt k₂ L) ≤ (1 + Real.sqrt 2) * δ + δ' := by
    have hL_embed : embedAt k₂ L =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (embedAt k₂ N₀ + embedAt k₂ N₁) := by
      simp only [L, embedAt_smul, embedAt_add]
    have hB_diff : normFrob ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (B₀ + B₁) - embedAt k₂ L) ≤
        Real.sqrt 2 * δ := by
      rw [hL_embed, ← smul_sub, normFrob_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs2)]
      have hsum : (B₀ + B₁) - (embedAt k₂ N₀ + embedAt k₂ N₁) =
          (B₀ - embedAt k₂ N₀) + (B₁ - embedAt k₂ N₁) := by abel
      rw [hsum]
      calc (Real.sqrt 2)⁻¹ * normFrob ((B₀ - embedAt k₂ N₀) + (B₁ - embedAt k₂ N₁))
          ≤ (Real.sqrt 2)⁻¹ * (δ + δ) :=
            mul_le_mul_of_nonneg_left ((normFrob_add_le _ _).trans (add_le_add hB₀ hB₁))
              (inv_nonneg.mpr hs2.le)
        _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2 * δ) := by rw [← sq, hs2_sq]; ring
        _ = Real.sqrt 2 * δ := by field_simp [hs2.ne']
    have h1 := normFrob_sub_le (embedAt k₁ M₀) A₀ (embedAt k₂ L)
    have h2 := normFrob_sub_le A₀ ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (B₀ + B₁)) (embedAt k₂ L)
    rw [normFrob_sub_comm (embedAt k₁ M₀) A₀] at h1
    linarith
  have hδ_nn : 0 ≤ δ := (normFrob_nonneg _).trans hA₀
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [hs2, hs2_sq]
  nlinarith

/-- **Source-coefficient rigidity** (`lem:source-coefficient-rigidity`, Lemma 3.7):
if two traceless binary single-qubit observables `M₀, M₁` on register `k` satisfy
`‖noisyObs c' M_j^{(k)} - ρ M_j^{(k)}‖_2 ≤ δ_src` and `‖{M₀, M₁}‖_2 ≤ η_loc ≤ 1`, then
`ρ - δ_src ≤ c 1` and `ρ - 2 δ_src ≤ c 2`. -/
theorem lem_chsh_source_coefficient_rigidity {n : ℕ} (k : Fin n) {ρ δ_src η_loc : ℝ}
    (c : Fin 4 → ℝ) (hc0 : c 0 = 1)
    (hc32 : c 3 ≤ c 2) (hc21 : c 2 ≤ c 1) (hc1ρ : c 1 ≤ ρ)
    (hδ_nn : 0 ≤ δ_src) (hη_le : η_loc ≤ 1)
    {M₀ M₁ : Matrix (Fin 2) (Fin 2) ℂ}
    (hM₀ : IsTracelessBinary M₀) (hM₁ : IsTracelessBinary M₁)
    (hanti : normFrob (matAnticomm M₀ M₁) ≤ η_loc)
    (h0 : normFrob (pauliBasis.noisyObs (fun i : Fin (Fintype.card (Fin 2) ^ 2) => c i)
      (embedAt k M₀) - (ρ : ℂ) • embedAt k M₀) ≤ δ_src)
    (h1 : normFrob (pauliBasis.noisyObs (fun i : Fin (Fintype.card (Fin 2) ^ 2) => c i)
      (embedAt k M₁) - (ρ : ℂ) • embedAt k M₁) ≤ δ_src) :
    ρ - δ_src ≤ c 1 ∧ ρ - 2 * δ_src ≤ c 2 := by
  set c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun i => c i
  have hbloch (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsTracelessBinary M)
      (hM_sc : normFrob (pauliBasis.noisyObs c' (embedAt k M) - (ρ : ℂ) • embedAt k M) ≤ δ_src) :
      ∃ v : Fin 3 → ℝ, M = TauCeti.pauli v ∧ v ⬝ᵥ v = 1 ∧
        (ρ - c 1) ^ 2 * v 0 ^ 2 + (ρ - c 2) ^ 2 * v 1 ^ 2 + (ρ - c 3) ^ 2 * v 2 ^ 2 ≤
          δ_src ^ 2 := by
    let v : Fin 3 → ℝ := ![(M 0 1).re, -(M 0 1).im, (M 0 0).re]
    have hM00_im : (M 0 0).im = 0 := by
      have := congrArg Complex.im (congrFun (congrFun hM.isBinary.isHermitian.eq 0) 0)
      simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at this
      linarith
    have hM11 : M 1 1 = -M 0 0 := by
      have h := hM.trace_eq_zero
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
      linear_combination h
    have hM10 : M 1 0 = star (M 0 1) := by
      have := congrFun (congrFun hM.isBinary.isHermitian.eq 1) 0
      simpa [conjTranspose_apply] using this.symm
    have hM_eq : M = TauCeti.pauli v := by
      ext i j; fin_cases i <;> fin_cases j <;> dsimp only
      · simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact Complex.ext rfl hM00_im
      · simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        apply Complex.ext <;> simp
      · change M 1 0 = TauCeti.pauli v 1 0
        rw [hM10]
        simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        apply Complex.ext <;> simp
      · change M 1 1 = TauCeti.pauli v 1 1
        rw [hM11]
        simp only [TauCeti.pauli_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact Complex.ext (by simp) (by simp [hM00_im])
    have hv_unit : v ⬝ᵥ v = 1 := by
      have hnf : normFrob M ^ 2 = 1 := by
        rw [normFrob_sq, hsInner_eq, hM.isBinary.isHermitian.eq, hM.isBinary.mul_self,
          normTrace_one, Complex.one_re]
      rwa [hM_eq, normFrob_pauli_sq] at hnf
    have hnoisy_embed : pauliBasis.noisyObs c' (embedAt k M) =
        embedAt k (TauCeti.pauli ![c 1 * v 0, c 2 * v 1, c 3 * v 2]) := by
      have hM_sum : M = (v 0 : ℂ) • pauliMat 1 + (v 1 : ℂ) • pauliMat 2 +
          (v 2 : ℂ) • pauliMat 3 := by
        rw [hM_eq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
      have hnoisy_single (j : Fin 4) (hj : j ≠ 0) :
          pauliBasis.noisyObs c' (embedAt k (pauliMat j)) =
            (c j : ℂ) • embedAt k (pauliMat j) := by
        let z0 : Fin n → Fin (Fintype.card (Fin 2) ^ 2) := fun _ => StandardONB.zeroIdx
        let j' : Fin (Fintype.card (Fin 2) ^ 2) := ⟨j.val, by simp [Fintype.card_fin]⟩
        have hte : embedAt k (pauliMat j) = pauliBasis.tensorElem (Function.update z0 k j') := by
          rw [embedAt_eq, StandardONB.tensorElem_eq]
          congr 1; funext t
          by_cases htk : t = k
          · subst htk; simp only [Function.update_self]
            have : j' = j := Fin.ext rfl
            rw [this, pauliBasis_elem]
          · simp [htk, z0, pauliBasis.elem_zeroIdx]
        rw [hte, StandardONB.noisyObs_eq]
        have hcoeff (x : Fin n → Fin (Fintype.card (Fin 2) ^ 2)) :
            pauliBasis.pauliCoeff (pauliBasis.tensorElem (Function.update z0 k j')) x =
              if x = Function.update z0 k j' then 1 else 0 := by
          rw [StandardONB.pauliCoeff_eq]
          have ho := pauliBasis.tensorElem_orthonormal x (Function.update z0 k j')
          by_cases hx : x = Function.update z0 k j'
          · subst hx; simp only [ite_true] at ho ⊢; rw [ho, Complex.one_re]
          · simp only [hx, ite_false] at ho ⊢; rw [ho, Complex.zero_re]
        simp_rw [hcoeff]
        rw [Finset.sum_eq_single (Function.update z0 k j')]
        · simp only [ite_true, mul_one, ← prod_eq_prod_pow_coordCount]
          have hprod : ∏ t : Fin n, c' (Function.update z0 k j' t) = c j := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
            have hrest : ∏ t ∈ Finset.univ.erase k, c' (Function.update z0 k j' t) = 1 :=
              Finset.prod_eq_one fun t ht => by
                have htk : t ≠ k := (Finset.mem_erase.mp ht).1
                simp only [Function.update_of_ne htk, z0]
                have h0 : (⟨(StandardONB.zeroIdx (ι := Fin 2)).val,
                    by simpa [Fintype.card_fin] using
                      (StandardONB.zeroIdx (ι := Fin 2)).isLt⟩ : Fin 4) = 0 :=
                  Fin.ext StandardONB.zeroIdx_val
                change c (StandardONB.zeroIdx (ι := Fin 2)) = 1
                exact (congrArg c h0).trans hc0
            rw [hrest, mul_one]
            rfl
          rw [hprod]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlin_noisy (X Y : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
          pauliBasis.noisyObs c' (X + Y) =
            pauliBasis.noisyObs c' X + pauliBasis.noisyObs c' Y := by
        simp only [StandardONB.noisyObs_eq, pauliBasis.pauliCoeff_add, mul_add, Complex.ofReal_add,
          add_smul, Finset.sum_add_distrib]
      have hsmul_noisy (r : ℝ) (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
          pauliBasis.noisyObs c' ((r : ℂ) • X) = (r : ℂ) • pauliBasis.noisyObs c' X := by
        simp only [StandardONB.noisyObs_eq, pauliBasis.pauliCoeff_real_smul, Finset.smul_sum,
          smul_smul]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; push_cast; ring
      rw [hM_sum, embedAt_add, embedAt_add, embedAt_smul, embedAt_smul, embedAt_smul,
        hlin_noisy, hlin_noisy, hsmul_noisy, hsmul_noisy, hsmul_noisy,
        hnoisy_single 1 (by decide), hnoisy_single 2 (by decide), hnoisy_single 3 (by decide)]
      simp only [smul_smul, ← embedAt_smul, ← embedAt_add]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliMat_one, pauliMat_two, pauliMat_three, TauCeti.pauli_apply,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> ring
    have hdiff_eq : pauliBasis.noisyObs c' (embedAt k M) - (ρ : ℂ) • embedAt k M =
        embedAt k (TauCeti.pauli ![(c 1 - ρ) * v 0, (c 2 - ρ) * v 1, (c 3 - ρ) * v 2]) := by
      rw [hnoisy_embed, hM_eq, ← embedAt_smul, ← embedAt_sub]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TauCeti.pauli_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> ring
    have hsq := (sq_le_sq₀ (normFrob_nonneg _) hδ_nn).mpr hM_sc
    rw [hdiff_eq, normFrob_embedAt, normFrob_pauli_sq] at hsq
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hsq
    refine ⟨v, hM_eq, hv_unit, by linarith⟩
  obtain ⟨α, hM₀_eq, hα_unit, hα_bd⟩ := hbloch M₀ hM₀ h0
  obtain ⟨β, hM₁_eq, hβ_unit, hβ_bd⟩ := hbloch M₁ hM₁ h1
  have hα_sum : α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hα_unit
  have hβ_sum : β 0 ^ 2 + β 1 ^ 2 + β 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hβ_unit
  have hc1_bd : ρ - δ_src ≤ c 1 := by
    have h12 : (ρ - c 1) ^ 2 ≤ (ρ - c 2) ^ 2 := by nlinarith only [hc21, hc1ρ]
    have h13 : (ρ - c 1) ^ 2 ≤ (ρ - c 3) ^ 2 := by nlinarith only [hc32, hc21, hc1ρ]
    have hsq : (ρ - c 1) ^ 2 ≤ δ_src ^ 2 := by
      calc (ρ - c 1) ^ 2 = (ρ - c 1) ^ 2 * (α 0 ^ 2 + α 1 ^ 2 + α 2 ^ 2) := by
            rw [hα_sum, mul_one]
        _ = (ρ - c 1) ^ 2 * α 0 ^ 2 + (ρ - c 1) ^ 2 * α 1 ^ 2 + (ρ - c 1) ^ 2 * α 2 ^ 2 := by ring
        _ ≤ (ρ - c 1) ^ 2 * α 0 ^ 2 + (ρ - c 2) ^ 2 * α 1 ^ 2 + (ρ - c 3) ^ 2 * α 2 ^ 2 := by
            gcongr
        _ ≤ δ_src ^ 2 := hα_bd
    nlinarith only [hsq, hδ_nn, hc1ρ]
  refine ⟨hc1_bd, ?_⟩
  by_contra hlt
  push Not at hlt
  have hg : 0 < ρ - c 2 := by linarith only [hlt, hδ_nn]
  have h23 : (ρ - c 2) ^ 2 ≤ (ρ - c 3) ^ 2 := by nlinarith only [hc32, hg]
  have hδ_lt : δ_src ^ 2 < (1 / 4 : ℝ) * (ρ - c 2) ^ 2 := by nlinarith only [hlt, hδ_nn, hg]
  have hα_tail : α 1 ^ 2 + α 2 ^ 2 < 1 / 4 := by
    have hprod : (ρ - c 2) ^ 2 * (α 1 ^ 2 + α 2 ^ 2) ≤ δ_src ^ 2 := by
      have ht0 : 0 ≤ (ρ - c 1) ^ 2 * α 0 ^ 2 := by positivity
      have ht2 : (ρ - c 2) ^ 2 * α 2 ^ 2 ≤ (ρ - c 3) ^ 2 * α 2 ^ 2 :=
        mul_le_mul_of_nonneg_right h23 (sq_nonneg _)
      linarith only [ht0, ht2, hα_bd]
    nlinarith only [hprod, hδ_lt, sq_pos_of_pos hg]
  have hβ_tail : β 1 ^ 2 + β 2 ^ 2 < 1 / 4 := by
    have hprod : (ρ - c 2) ^ 2 * (β 1 ^ 2 + β 2 ^ 2) ≤ δ_src ^ 2 := by
      have ht0 : 0 ≤ (ρ - c 1) ^ 2 * β 0 ^ 2 := by positivity
      have ht2 : (ρ - c 2) ^ 2 * β 2 ^ 2 ≤ (ρ - c 3) ^ 2 * β 2 ^ 2 :=
        mul_le_mul_of_nonneg_right h23 (sq_nonneg _)
      linarith only [ht0, ht2, hβ_bd]
    nlinarith only [hprod, hδ_lt, sq_pos_of_pos hg]
  have hα0_gt : 3 / 4 < α 0 ^ 2 := by linarith only [hα_sum, hα_tail]
  have hβ0_gt : 3 / 4 < β 0 ^ 2 := by linarith only [hβ_sum, hβ_tail]
  have hab0 : 3 / 4 < |α 0 * β 0| := by
    have hsq : (3 / 4 : ℝ) ^ 2 < |α 0 * β 0| ^ 2 := by
      rw [sq_abs, mul_pow]; nlinarith only [hα0_gt, hβ0_gt]
    nlinarith only [hsq, abs_nonneg (α 0 * β 0)]
  have hab12 : |α 1 * β 1 + α 2 * β 2| < 1 / 4 := by
    have h1 : |α 1 * β 1 + α 2 * β 2| ≤ |α 1 * β 1| + |α 2 * β 2| := abs_add_le _ _
    have h2 : |α 1 * β 1| ≤ (α 1 ^ 2 + β 1 ^ 2) / 2 := by
      rw [abs_mul]; nlinarith only [sq_nonneg (|α 1| - |β 1|), sq_abs (α 1), sq_abs (β 1)]
    have h3 : |α 2 * β 2| ≤ (α 2 ^ 2 + β 2 ^ 2) / 2 := by
      rw [abs_mul]; nlinarith only [sq_nonneg (|α 2| - |β 2|), sq_abs (α 2), sq_abs (β 2)]
    linarith only [h1, h2, h3, hα_tail, hβ_tail]
  have hdot_gt : 1 / 2 < |α ⬝ᵥ β| := by
    have hdot_eq : α ⬝ᵥ β = α 0 * β 0 + (α 1 * β 1 + α 2 * β 2) := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hdot_eq]
    have htri := abs_sub_abs_le_abs_sub (α 0 * β 0) (-(α 1 * β 1 + α 2 * β 2))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  rw [hM₀_eq, hM₁_eq, normFrob_matAnticomm_pauli] at hanti
  linarith

/-- Helper: source-coefficient rigidity and common-register localization for a fixed
Pauli-diagonal representation `(U, V, c)` of `Ψ`. -/
private theorem chsh_self_test_fixed_rep {n : ℕ} [NeZero n] {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    {P Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hP : ∀ x, IsObservable (P x)) (hQ : ∀ y, IsObservable (Q y))
    (htr : chshTraceError P Q ≤ ε_tr) (hε_v : 0 ≤ ε_v)
    (hvio_ge : 2 * Real.sqrt 2 * ρ - ε_v ≤ chshViolation (bipartiteTensorPower n Ψ) P Q)
    (hsmall : Real.sqrt (Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 5000)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℝ)
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hV : V ∈ unitaryGroup (Fin 2) ℂ)
    (hc0 : c 0 = 1) (hc3_nn : 0 ≤ c 3) (hc32 : c 3 ≤ c 2) (hc21 : c 2 ≤ c 1) (hc1ρ : c 1 ≤ ρ)
    (hrep : (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
      ((4 : ℂ)⁻¹) • ∑ i : Fin 4, (c i : ℂ) • (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i)) :
    let γ : ℝ := (1 - ρ)⁻¹
    let ε : ℝ := Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2
    (ρ - 2088 * Real.sqrt ε * γ ≤ c 1 ∧ ρ - 4176 * Real.sqrt ε * γ ≤ c 2) ∧
    ∃ (k : Fin n) (P_loc Q_loc : Bool → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, IsTracelessBinary (P_loc x)) ∧ (∀ y, IsTracelessBinary (Q_loc y)) ∧
      (∀ x, normFrob (P x - embedAt k (P_loc x)) ≤ 1043 * Real.sqrt ε * γ) ∧
      (∀ y, normFrob (Q y - embedAt k (Q_loc y)) ≤ 1043 * Real.sqrt ε * γ) ∧
      normFrob (matAnticomm (P false) (P true)) ≤ 23 * Real.sqrt ε ∧
      normFrob (matAnticomm (Q false) (Q true)) ≤ 23 * Real.sqrt ε := by
  intro γ ε
  have h1mρ : 0 < 1 - ρ := by linarith [hΨ.rho_lt_one]
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith [hΨ.rho_pos])
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hε_tr_le : 2 * ε_tr ^ 2 ≤ ρ ^ 2 * ε := by
    have h1 : ρ ^ 2 * ε = Real.sqrt 2 * ρ * ε_v + 2 * ε_tr ^ 2 := by
      simp only [ε]; field_simp [hΨ.rho_pos.ne']
    have h2 : 0 ≤ Real.sqrt 2 * ρ * ε_v := mul_nonneg (mul_pos hs2 hΨ.rho_pos).le hε_v
    linarith
  have hc_nn : ∀ i : Fin 4, 0 ≤ c i := fun i => by
    fin_cases i <;> dsimp only
    · change 0 ≤ c 0; rw [hc0]; exact zero_le_one
    · change 0 ≤ c 1; linarith
    · change 0 ≤ c 2; linarith
    · exact hc3_nn
  have hci : ∀ i : Fin 4, i ≠ 0 → c i ≤ ρ := fun i hi => by
    fin_cases i <;> dsimp only
    · exact absurd rfl hi
    · exact hc1ρ
    · change c 2 ≤ ρ; linarith
    · change c 3 ≤ ρ; linarith
  set c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun i => c i
  have hc0' : c' StandardONB.zeroIdx = 1 := by
    have h0 : (⟨(StandardONB.zeroIdx (ι := Fin 2)).val,
        by simpa [Fintype.card_fin] using (StandardONB.zeroIdx (ι := Fin 2)).isLt⟩ : Fin 4) = 0 :=
      Fin.ext StandardONB.zeroIdx_val
    change c (StandardONB.zeroIdx (ι := Fin 2)) = 1
    exact (congrArg c h0).trans hc0
  have hc_nn' (i : Fin (Fintype.card (Fin 2) ^ 2)) : 0 ≤ c' i := hc_nn _
  have hci' (i : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i ≠ StandardONB.zeroIdx) : c' i ≤ ρ := by
    have hval : i.val ≠ 0 := fun h0 => hi (Fin.ext (by rw [h0, StandardONB.zeroIdx_val]))
    have hlt : i.val < 4 := by simpa [Fintype.card_fin] using i.isLt
    exact hci ⟨i.val, hlt⟩ fun h => hval (congrArg Fin.val h)
  have hci_abs1 (i : Fin (Fintype.card (Fin 2) ^ 2)) : |c' i| ≤ 1 := by
    rw [abs_of_nonneg (hc_nn' i)]
    by_cases hi : i = StandardONB.zeroIdx
    · rw [hi, hc0']
    · exact (hci' i hi).trans hΨ.rho_lt_one.le
  obtain ⟨hε_nn, hA_sc, hB_sc, hA_bin, hB_bin, _, _⟩ :=
    prop_chsh_observable_scaling hΨ hP hQ htr hε_v hvio_ge U V c hU hV hc0 hc_nn hci hrep
  obtain ⟨_, hA_rel, _, hP_anti, hQ_anti⟩ :=
    prop_chsh_almost_anticommute hΨ hP hQ htr hε_v hvio_ge U V c hU hV hc0 hc_nn hci hrep
  set Un := tensorProd (fun _ : Fin n => U)
  set Vn := tensorProd (fun _ : Fin n => V)
  have hUn : Un ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  have hVn : Vn ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hV
  have hU' : Uᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hU
  have hV' : Vᴴ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hV
  set A : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x => Un * P x * Unᴴ
  set B : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y => (Vn * Q y * Vnᴴ)ᵀ
  have hA_obs : ∀ x, IsObservable (A x) := fun x => (hP x).conj_unitary hUn
  have hB_obs : ∀ y, IsObservable (B y) := fun y => ((hQ y).conj_unitary hVn).transpose
  have htrA (x : Bool) : |(normTrace (A x)).re| ≤ ε_tr := by
    rw [normTrace_conj_unitary hUn]
    have hle := (chshTraceError_le_iff P Q ε_tr).mp htr
    cases x
    · exact hle.1.1
    · exact hle.1.2
  have htrB (y : Bool) : |(normTrace (B y)).re| ≤ ε_tr := by
    rw [normTrace_transpose, normTrace_conj_unitary hVn]
    have hle := (chshTraceError_le_iff P Q ε_tr).mp htr
    cases y
    · exact hle.2.1
    · exact hle.2.2
  obtain ⟨kA0, MA0, hMA0, hclA0⟩ :=
    lem_chsh_single_observable_localization hΨ.rho_pos hΨ.rho_lt_one
    hε_nn c' hc0' hc_nn' hci' (hA_obs false) (htrA false) hε_tr_le (hA_sc false) (hA_bin false)
  obtain ⟨kA1, MA1, hMA1, hclA1⟩ :=
    lem_chsh_single_observable_localization hΨ.rho_pos hΨ.rho_lt_one
    hε_nn c' hc0' hc_nn' hci' (hA_obs true) (htrA true) hε_tr_le (hA_sc true) (hA_bin true)
  obtain ⟨kB0, MB0, hMB0, hclB0⟩ :=
    lem_chsh_single_observable_localization hΨ.rho_pos hΨ.rho_lt_one
    hε_nn c' hc0' hc_nn' hci' (hB_obs false) (htrB false) hε_tr_le (hB_sc false) (hB_bin false)
  obtain ⟨kB1, MB1, hMB1, hclB1⟩ :=
    lem_chsh_single_observable_localization hΨ.rho_pos hΨ.rho_lt_one
    hε_nn c' hc0' hc_nn' hci' (hB_obs true) (htrB true) hε_tr_le (hB_sc true) (hB_bin true)
  have hA_anti : normFrob (matAnticomm (A false) (A true)) ≤ 23 * Real.sqrt ε := by
    have hUn' : Unᴴ * Un = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUn
    have heq : matAnticomm (A false) (A true) = Un * matAnticomm (P false) (P true) * Unᴴ := by
      simp only [matAnticomm_eq, A, mul_add, add_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Unᴴ Un, hUn', Matrix.one_mul,
        ← Matrix.mul_assoc Unᴴ Un, hUn', Matrix.one_mul]
    rw [heq, normFrob_conj_unitary hUn]; exact hP_anti
  have hB_anti : normFrob (matAnticomm (B false) (B true)) ≤ 23 * Real.sqrt ε := by
    have hVn' : Vnᴴ * Vn = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hVn
    have heq : matAnticomm (B false) (B true) = (Vn * matAnticomm (Q false) (Q true) * Vnᴴ)ᵀ := by
      rw [matAnticomm_eq, matAnticomm_eq, mul_add, add_mul, transpose_add, add_comm]
      congr 1 <;>
      · simp only [B, ← transpose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vnᴴ Vn, hVn', Matrix.one_mul]
    rw [heq, normFrob_transpose, normFrob_conj_unitary hVn]; exact hQ_anti
  have hsmall_same : 23 * Real.sqrt ε + 4 * (1043 * Real.sqrt ε * γ) < 2 := by
    have h1 : Real.sqrt ε ≤ Real.sqrt ε * γ := by nlinarith [Real.sqrt_nonneg ε]
    linarith
  have hkA : kA0 = kA1 := lem_chsh_same_register (hA_obs false) (hA_obs true)
    hMA0.isBinary hMA1.isBinary hclA0 hclA1 hA_anti hsmall_same
  have hkB : kB0 = kB1 := lem_chsh_same_register (hB_obs false) (hB_obs true)
    hMB0.isBinary hMB1.isBinary hclB0 hclB1 hB_anti hsmall_same
  subst hkA; subst hkB
  have hsmall_match : 3 * (1043 * Real.sqrt ε * γ) + 4 * Real.sqrt ε < 1 := by
    have h1 : Real.sqrt ε ≤ Real.sqrt ε * γ := by nlinarith [Real.sqrt_nonneg ε]
    linarith
  have hkAB : kA0 = kB0 := lem_chsh_register_matching hMA0 hclA0 hclB0 hclB1
    (by simpa using hA_rel false) hsmall_match
  subst hkAB
  have hMA_anti : normFrob (matAnticomm MA0 MA1) ≤ 4195 * Real.sqrt ε * γ := by
    have hE0 := isObservable_embedAt_of_isBinary kA0 hMA0.isBinary
    have hE1 := isObservable_embedAt_of_isBinary kA0 hMA1.isBinary
    have hm1 : normFrob (A false * A true - embedAt kA0 MA0 * embedAt kA0 MA1) ≤
        1043 * Real.sqrt ε * γ + 1043 * Real.sqrt ε * γ :=
      (fact_approx_multiply (hA_obs false) hE1).trans (add_le_add hclA1 hclA0)
    have hm2 : normFrob (A true * A false - embedAt kA0 MA1 * embedAt kA0 MA0) ≤
        1043 * Real.sqrt ε * γ + 1043 * Real.sqrt ε * γ :=
      (fact_approx_multiply (hA_obs true) hE0).trans (add_le_add hclA0 hclA1)
    have hdiff : normFrob (matAnticomm (A false) (A true) -
        embedAt kA0 (matAnticomm MA0 MA1)) ≤ 4 * (1043 * Real.sqrt ε * γ) := by
      have heq : matAnticomm (A false) (A true) - embedAt kA0 (matAnticomm MA0 MA1) =
          (A false * A true - embedAt kA0 MA0 * embedAt kA0 MA1) +
            (A true * A false - embedAt kA0 MA1 * embedAt kA0 MA0) := by
        rw [matAnticomm_eq, matAnticomm_eq, embedAt_add, embedAt_mul_same, embedAt_mul_same]
        abel
      rw [heq]; exact (normFrob_add_le _ _).trans (by linarith)
    have htri : normFrob (embedAt kA0 (matAnticomm MA0 MA1)) ≤
        normFrob (matAnticomm (A false) (A true)) +
          normFrob (matAnticomm (A false) (A true) - embedAt kA0 (matAnticomm MA0 MA1)) := by
      have heq : embedAt kA0 (matAnticomm MA0 MA1) = matAnticomm (A false) (A true) +
          -(matAnticomm (A false) (A true) - embedAt kA0 (matAnticomm MA0 MA1)) := by abel
      have h := normFrob_add_le (matAnticomm (A false) (A true))
        (-(matAnticomm (A false) (A true) - embedAt kA0 (matAnticomm MA0 MA1)))
      rw [← heq, normFrob_neg] at h
      exact h
    rw [normFrob_embedAt] at htri
    have h1 : Real.sqrt ε ≤ Real.sqrt ε * γ := by nlinarith [Real.sqrt_nonneg ε]
    linarith
  have hsrc_step (x : Bool) (M_loc : Matrix (Fin 2) (Fin 2) ℂ) (hM_loc : IsTracelessBinary M_loc)
      (hcl : normFrob (A x - embedAt kA0 M_loc) ≤ 1043 * Real.sqrt ε * γ) :
      normFrob (pauliBasis.noisyObs c' (embedAt kA0 M_loc) - (ρ : ℂ) • embedAt kA0 M_loc) ≤
        2088 * Real.sqrt ε * γ := by
    have hsplit : pauliBasis.noisyObs c' (embedAt kA0 M_loc) - (ρ : ℂ) • embedAt kA0 M_loc =
        pauliBasis.noisyObs c' (embedAt kA0 M_loc - A x) +
        (pauliBasis.noisyObs c' (A x) - (ρ : ℂ) • A x) +
        (ρ : ℂ) • (A x - embedAt kA0 M_loc) := by
      have hlin : pauliBasis.noisyObs c' (embedAt kA0 M_loc - A x) =
          pauliBasis.noisyObs c' (embedAt kA0 M_loc) - pauliBasis.noisyObs c' (A x) := by
        simp only [StandardONB.noisyObs_eq, pauliBasis.pauliCoeff_sub, mul_sub,
          Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
      rw [hlin, smul_sub]; abel
    rw [hsplit]
    have ht1 : normFrob (pauliBasis.noisyObs c' (embedAt kA0 M_loc - A x)) ≤
        1043 * Real.sqrt ε * γ := by
      have hh : (embedAt kA0 M_loc - A x).IsHermitian :=
        (embedAt_isHermitian kA0 hM_loc.isBinary.isHermitian).sub (hA_obs x).isHermitian
      exact (normFrob_noisyObs_le pauliBasis c' hci_abs1 hh).trans
        (by rw [normFrob_sub_comm]; exact hcl)
    have ht2 : normFrob (pauliBasis.noisyObs c' (A x) - (ρ : ℂ) • A x) ≤
        2 * Real.sqrt ε * γ := by
      have h1 := hA_sc x
      have h2 : ρ ≤ 1 := hΨ.rho_lt_one.le
      nlinarith [Real.sqrt_nonneg ε]
    have ht3 : normFrob ((ρ : ℂ) • (A x - embedAt kA0 M_loc)) ≤ 1043 * Real.sqrt ε * γ := by
      rw [normFrob_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΨ.rho_pos]
      have h1 : ρ * normFrob (A x - embedAt kA0 M_loc) ≤ 1 * (1043 * Real.sqrt ε * γ) :=
        mul_le_mul hΨ.rho_lt_one.le hcl (normFrob_nonneg _) zero_le_one
      linarith
    calc normFrob (pauliBasis.noisyObs c' (embedAt kA0 M_loc - A x) +
            (pauliBasis.noisyObs c' (A x) - (ρ : ℂ) • A x) +
            (ρ : ℂ) • (A x - embedAt kA0 M_loc))
        ≤ normFrob (pauliBasis.noisyObs c' (embedAt kA0 M_loc - A x) +
            (pauliBasis.noisyObs c' (A x) - (ρ : ℂ) • A x)) +
          normFrob ((ρ : ℂ) • (A x - embedAt kA0 M_loc)) := normFrob_add_le _ _
      _ ≤ normFrob (pauliBasis.noisyObs c' (embedAt kA0 M_loc - A x)) +
          normFrob (pauliBasis.noisyObs c' (A x) - (ρ : ℂ) • A x) +
          normFrob ((ρ : ℂ) • (A x - embedAt kA0 M_loc)) :=
          add_le_add (normFrob_add_le _ _) le_rfl
      _ ≤ 2088 * Real.sqrt ε * γ := by linarith
  have hsrc := lem_chsh_source_coefficient_rigidity kA0 c hc0 hc32 hc21 hc1ρ
    (by positivity) (by linarith : 4195 * Real.sqrt ε * γ ≤ 1) hMA0 hMA1 hMA_anti
    (hsrc_step false MA0 hMA0 hclA0) (hsrc_step true MA1 hMA1 hclA1)
  have hconj_embed (W : Matrix (Fin 2) (Fin 2) ℂ) (hW : W ∈ unitaryGroup (Fin 2) ℂ)
      (M : Matrix (Fin 2) (Fin 2) ℂ) :
      (tensorProd (fun _ : Fin n => W))ᴴ * embedAt kA0 M * tensorProd (fun _ : Fin n => W) =
        embedAt kA0 (Wᴴ * M * W) := by
    have hWHW : Wᴴ * W = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW
    rw [embedAt_eq, embedAt_eq, tensorProd_conjTranspose, tensorProd_mul, tensorProd_mul]
    congr 1; funext t
    by_cases ht : t = kA0
    · subst ht; simp
    · simp [ht, hWHW]
  let P_loc : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
    fun x => Uᴴ * (if x then MA1 else MA0) * U
  let Q_loc : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
    fun y => Vᴴ * (if y then MB1 else MB0)ᵀ * V
  have hP_loc_tb (x : Bool) : IsTracelessBinary (P_loc x) := by
    cases x
    · simpa only [P_loc, Bool.false_eq_true, ite_false, conjTranspose_conjTranspose] using
        hMA0.conj_unitary hU'
    · simpa only [P_loc, ite_true, conjTranspose_conjTranspose] using hMA1.conj_unitary hU'
  have hQ_loc_tb (y : Bool) : IsTracelessBinary (Q_loc y) := by
    cases y
    · simpa only [Q_loc, Bool.false_eq_true, ite_false, conjTranspose_conjTranspose] using
        hMB0.transpose.conj_unitary hV'
    · simpa only [Q_loc, ite_true, conjTranspose_conjTranspose] using
        hMB1.transpose.conj_unitary hV'
  have hP_cl (x : Bool) : normFrob (P x - embedAt kA0 (P_loc x)) ≤ 1043 * Real.sqrt ε * γ := by
    have hUn' : Unᴴ ∈ unitaryGroup (Fin n → Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hUn
    have hUn_id : Unᴴ * A x * Un = P x := by
      have h1 : Unᴴ * Un = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUn
      simp only [A, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Unᴴ Un, h1, Matrix.one_mul, Matrix.mul_one]
    have hdiff : P x - embedAt kA0 (P_loc x) =
        Unᴴ * (A x - embedAt kA0 (if x then MA1 else MA0)) * Un := by
      rw [mul_sub, sub_mul, hUn_id, hconj_embed U hU]
    rw [hdiff]
    have hnf := normFrob_conj_unitary hUn' (A x - embedAt kA0 (if x then MA1 else MA0))
    rw [conjTranspose_conjTranspose] at hnf
    rw [hnf]
    cases x
    · exact hclA0
    · exact hclA1
  have hQ_cl (y : Bool) : normFrob (Q y - embedAt kA0 (Q_loc y)) ≤ 1043 * Real.sqrt ε * γ := by
    have hVn' : Vnᴴ ∈ unitaryGroup (Fin n → Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact (mem_unitaryGroup_iff').mp hVn
    have hVn_id : Vnᴴ * (B y)ᵀ * Vn = Q y := by
      have h1 : Vnᴴ * Vn = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hVn
      simp only [B, transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vnᴴ Vn, h1, Matrix.one_mul, Matrix.mul_one]
    have hdiff : Q y - embedAt kA0 (Q_loc y) =
        Vnᴴ * (B y - embedAt kA0 (if y then MB1 else MB0))ᵀ * Vn := by
      rw [transpose_sub, embedAt_transpose, mul_sub, sub_mul, hVn_id, hconj_embed V hV]
    rw [hdiff]
    have hnf := normFrob_conj_unitary hVn' (B y - embedAt kA0 (if y then MB1 else MB0))ᵀ
    rw [conjTranspose_conjTranspose, normFrob_transpose] at hnf
    rw [hnf]
    cases y
    · exact hclB0
    · exact hclB1
  exact ⟨⟨by linarith [hsrc.1], by linarith [hsrc.2]⟩, kA0, P_loc, Q_loc, hP_loc_tb, hQ_loc_tb,
    hP_cl, hQ_cl, hP_anti, hQ_anti⟩

/-- Helper: extract a single-qubit unitary aligning two localized near-anti-commuting observables
to `Z` and `X`. -/
private theorem chsh_extract_zx_unitary {n : ℕ} {ε γ : ℝ} (hγ_ge1 : 1 ≤ γ)
    (k : Fin n) (D : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hD : ∀ x, IsObservable (D x))
    (D_loc : Bool → Matrix (Fin 2) (Fin 2) ℂ) (hD_tb : ∀ x, IsTracelessBinary (D_loc x))
    (hD_cl : ∀ x, normFrob (D x - embedAt k (D_loc x)) ≤ 1043 * Real.sqrt ε * γ)
    (hD_anti : normFrob (matAnticomm (D false) (D true)) ≤ 23 * Real.sqrt ε) :
    ∃ W ∈ unitaryGroup (Fin 2) ℂ,
      normFrob (embedAt k W * D false * (embedAt k W)ᴴ - embedAt k pauliZ₂) ≤
        1043 * Real.sqrt ε * γ ∧
      normFrob (embedAt k W * D true * (embedAt k W)ᴴ - embedAt k pauliX₂) ≤
        5238 * Real.sqrt ε * γ := by
  have hloc_anti :
      normFrob (matAnticomm (D_loc false) (D_loc true)) ≤ 4195 * Real.sqrt ε * γ := by
    have hE0 := isObservable_embedAt_of_isBinary k (hD_tb false).isBinary
    have hE1 := isObservable_embedAt_of_isBinary k (hD_tb true).isBinary
    have hm1 : normFrob (D false * D true - embedAt k (D_loc false) * embedAt k (D_loc true)) ≤
        1043 * Real.sqrt ε * γ + 1043 * Real.sqrt ε * γ :=
      (fact_approx_multiply (hD false) hE1).trans (add_le_add (hD_cl true) (hD_cl false))
    have hm2 : normFrob (D true * D false - embedAt k (D_loc true) * embedAt k (D_loc false)) ≤
        1043 * Real.sqrt ε * γ + 1043 * Real.sqrt ε * γ :=
      (fact_approx_multiply (hD true) hE0).trans (add_le_add (hD_cl false) (hD_cl true))
    have hdiff : normFrob (matAnticomm (D false) (D true) -
        embedAt k (matAnticomm (D_loc false) (D_loc true))) ≤ 4 * (1043 * Real.sqrt ε * γ) := by
      have heq : matAnticomm (D false) (D true) -
          embedAt k (matAnticomm (D_loc false) (D_loc true)) =
          (D false * D true - embedAt k (D_loc false) * embedAt k (D_loc true)) +
            (D true * D false - embedAt k (D_loc true) * embedAt k (D_loc false)) := by
        rw [matAnticomm_eq, matAnticomm_eq, embedAt_add, embedAt_mul_same, embedAt_mul_same]
        abel
      rw [heq]; exact (normFrob_add_le _ _).trans (by linarith)
    have htri : normFrob (embedAt k (matAnticomm (D_loc false) (D_loc true))) ≤
        normFrob (matAnticomm (D false) (D true)) +
          normFrob (matAnticomm (D false) (D true) -
            embedAt k (matAnticomm (D_loc false) (D_loc true))) := by
      have heq : embedAt k (matAnticomm (D_loc false) (D_loc true)) =
          matAnticomm (D false) (D true) +
            -(matAnticomm (D false) (D true) -
              embedAt k (matAnticomm (D_loc false) (D_loc true))) := by abel
      have h := normFrob_add_le (matAnticomm (D false) (D true))
        (-(matAnticomm (D false) (D true) - embedAt k (matAnticomm (D_loc false) (D_loc true))))
      rw [← heq, normFrob_neg] at h
      exact h
    rw [normFrob_embedAt] at htri
    have h1 : Real.sqrt ε ≤ Real.sqrt ε * γ := by nlinarith [Real.sqrt_nonneg ε]
    linarith
  obtain ⟨W, hW, hWZ, hWX⟩ := fact_anti_commute_to_ZX (hD_tb false) (hD_tb true)
  have hWk : embedAt k W ∈ unitaryGroup (Fin n → Fin 2) ℂ := by
    rw [embedAt_eq]
    exact tensorProd_mem_unitaryGroup fun t => by
      by_cases ht : t = k
      · subst ht; simpa using hW
      · simp [ht, one_mem]
  refine ⟨W, hW, ?_, ?_⟩
  · have heq : embedAt k W * D false * (embedAt k W)ᴴ - embedAt k pauliZ₂ =
        embedAt k W * (D false - embedAt k (D_loc false)) * (embedAt k W)ᴴ := by
      rw [mul_sub, sub_mul, embedAt_conjTranspose, embedAt_mul_same, embedAt_mul_same, hWZ]
    rw [heq, normFrob_conj_unitary hWk]
    exact hD_cl false
  · have htri := normFrob_sub_le (embedAt k W * D true * (embedAt k W)ᴴ)
      (embedAt k (W * D_loc true * Wᴴ)) (embedAt k pauliX₂)
    have h1 : normFrob (embedAt k W * D true * (embedAt k W)ᴴ -
        embedAt k (W * D_loc true * Wᴴ)) = normFrob (D true - embedAt k (D_loc true)) := by
      have heq : embedAt k W * D true * (embedAt k W)ᴴ - embedAt k (W * D_loc true * Wᴴ) =
          embedAt k W * (D true - embedAt k (D_loc true)) * (embedAt k W)ᴴ := by
        rw [mul_sub, sub_mul, embedAt_conjTranspose, embedAt_mul_same, embedAt_mul_same]
      rw [heq, normFrob_conj_unitary hWk]
    have h2 : normFrob (embedAt k (W * D_loc true * Wᴴ) - embedAt k pauliX₂) =
        normFrob (W * D_loc true * Wᴴ - pauliX₂) := by
      rw [← embedAt_sub, normFrob_embedAt]
    rw [h1, h2] at htri
    linarith [hD_cl true]

/-- **Noisy CHSH self-testing theorem** (`chsh-selftest-main-thm`, Theorem 3.2):
for any `n ≥ 1`, any `ChshNoiseModel ρ Ψ`, and observables `P, Q` with `chshTraceError P Q ≤ ε_tr`
attaining CHSH violation `≥ 2 √2 ρ - ε_v` and `> 2` (`0 ≤ ε_v`), letting `γ = (1 - ρ)⁻¹` and
`ε = (√2 / ρ) ε_v + (2 / ρ²) ε_tr²`, whenever `√ε · γ ≤ 1 / 5000`:
1. (Source-coefficient rigidity) `quantumMaximalCorrelation Ψ ≥ ρ - 2088 √ε γ`, and for every
   Pauli-diagonal EPR representation `(U, V, c)` of `Ψ` with `c 0 = 1` and
   `ρ ≥ c 1 ≥ c 2 ≥ c 3 ≥ 0`, `c 2 ≥ ρ - 4176 √ε γ` (and such a representation exists).
2. (Register concentration & simple unitaries) There exist a common register `k : Fin n`,
   traceless binary single-qubit observables `P̃₀, P̃₁, Q̃₀, Q̃₁`, and single-qubit unitaries
   `U_A, U_B ∈ U(2)` acting on register `k` such that:
   * `‖P_x - P̃_x^{(k)}‖_2 ≤ 1043 √ε γ` and `‖Q_y - Q̃_y^{(k)}‖_2 ≤ 1043 √ε γ`;
   * `‖U_A^{(k)} P₀ (U_A^{(k)})ᴴ - Z^{(k)}‖_2 ≤ 1043 √ε γ`,
     `‖U_A^{(k)} P₁ (U_A^{(k)})ᴴ - X^{(k)}‖_2 ≤ 5238 √ε γ`;
   * `‖U_B^{(k)} Q₀ (U_B^{(k)})ᴴ - Z^{(k)}‖_2 ≤ 1043 √ε γ`,
     `‖U_B^{(k)} Q₁ (U_B^{(k)})ᴴ - X^{(k)}‖_2 ≤ 5238 √ε γ`. -/
theorem thm_chsh_self_test {n : ℕ} [NeZero n] {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    {P Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hP : ∀ x, IsObservable (P x)) (hQ : ∀ y, IsObservable (Q y))
    (htr : chshTraceError P Q ≤ ε_tr) (hε_v : 0 ≤ ε_v)
    (hvio_ge : 2 * Real.sqrt 2 * ρ - ε_v ≤ chshViolation (bipartiteTensorPower n Ψ) P Q)
    (hvio_gt2 : 2 < chshViolation (bipartiteTensorPower n Ψ) P Q)
    (hsmall : Real.sqrt (Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 5000) :
    let γ : ℝ := (1 - ρ)⁻¹
    let ε : ℝ := Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2
    ρ - 2088 * Real.sqrt ε * γ ≤ quantumMaximalCorrelation Ψ ∧
    (∀ (U V : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℝ),
      U ∈ unitaryGroup (Fin 2) ℂ → V ∈ unitaryGroup (Fin 2) ℂ →
      c 0 = 1 → 0 ≤ c 3 → c 3 ≤ c 2 → c 2 ≤ c 1 → c 1 ≤ ρ →
      (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
        ((4 : ℂ)⁻¹) • ∑ i : Fin 4, (c i : ℂ) • (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i) →
      ρ - 4176 * Real.sqrt ε * γ ≤ c 2) ∧
    (∃ (k : Fin n) (P_loc Q_loc : Bool → Matrix (Fin 2) (Fin 2) ℂ)
        (U_A U_B : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ x, IsTracelessBinary (P_loc x)) ∧ (∀ y, IsTracelessBinary (Q_loc y)) ∧
      (∀ x, normFrob (P x - embedAt k (P_loc x)) ≤ 1043 * Real.sqrt ε * γ) ∧
      (∀ y, normFrob (Q y - embedAt k (Q_loc y)) ≤ 1043 * Real.sqrt ε * γ) ∧
      U_A ∈ unitaryGroup (Fin 2) ℂ ∧ U_B ∈ unitaryGroup (Fin 2) ℂ ∧
      normFrob (embedAt k U_A * P false * (embedAt k U_A)ᴴ - embedAt k pauliZ₂) ≤
        1043 * Real.sqrt ε * γ ∧
      normFrob (embedAt k U_A * P true * (embedAt k U_A)ᴴ - embedAt k pauliX₂) ≤
        5238 * Real.sqrt ε * γ ∧
      normFrob (embedAt k U_B * Q false * (embedAt k U_B)ᴴ - embedAt k pauliZ₂) ≤
        1043 * Real.sqrt ε * γ ∧
      normFrob (embedAt k U_B * Q true * (embedAt k U_B)ᴴ - embedAt k pauliX₂) ≤
        5238 * Real.sqrt ε * γ) := by
  intro γ ε
  have h1mρ : 0 < 1 - ρ := by linarith [hΨ.rho_lt_one]
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith [hΨ.rho_pos])
  have hnotsep : ¬ IsSeparableState Ψ := fun hsep => by
    have hle := chshViolation_le_two_of_isSeparableState
      (isSeparableState_bipartiteTensorPower (n := n) hsep) hP hQ
    linarith
  obtain ⟨U0, V0, c0, hU0, hV0, hc0_0, hc0_1eq, _, hc0_1le, hc0_2le, hc0_3nn, hc0_3le, hns_c2,
    hrep0⟩ := chshNoiseModel_epr_rep hΨ
  have hc0_2nn : 0 ≤ c0 2 := hns_c2 hnotsep
  rw [abs_of_nonneg hc0_2nn] at hc0_2le hc0_3le
  obtain ⟨⟨hc1_ge, _⟩, k, P_loc, Q_loc, hP_tb, hQ_tb, hP_cl, hQ_cl, hP_anti, hQ_anti⟩ :=
    chsh_self_test_fixed_rep hΨ hP hQ htr hε_v hvio_ge hsmall U0 V0 c0 hU0 hV0 hc0_0 hc0_3nn
      hc0_3le hc0_2le hc0_1le hrep0
  obtain ⟨U_A, hU_A, hAZ, hAX⟩ :=
    chsh_extract_zx_unitary hγ_ge1 k P hP P_loc hP_tb hP_cl hP_anti
  obtain ⟨U_B, hU_B, hBZ, hBX⟩ :=
    chsh_extract_zx_unitary hγ_ge1 k Q hQ Q_loc hQ_tb hQ_cl hQ_anti
  exact ⟨hc0_1eq ▸ hc1_ge,
    fun U V c hU hV hc0 hc3 hc32 hc21 hc1ρ hrep =>
      (chsh_self_test_fixed_rep hΨ hP hQ htr hε_v hvio_ge hsmall U V c hU hV hc0 hc3 hc32 hc21
        hc1ρ hrep).1.2,
    k, P_loc, Q_loc, U_A, U_B, hP_tb, hQ_tb, hP_cl, hQ_cl, hU_A, hU_B, hAZ, hAX, hBZ, hBX⟩

end CHSHRigidity

end Papers.arxiv_2509_20350
