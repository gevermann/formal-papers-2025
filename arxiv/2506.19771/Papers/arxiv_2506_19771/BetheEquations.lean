/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, Patrick Azaria,
   "Interplay between Symmetry Breaking and Interactions in a Symmetry Protected Topological
   Phase", arXiv:2506.19771 (v1), https://arxiv.org/abs/2506.19771. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19771.DiracBetheAnsatz
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Field-Level Duality, Charge Conjugation, `N`-Particle Bethe Equations, and Boundary Strings

This module formalizes:
1. Two-particle `LR`/`RL` diagonal jump scattering (`twoParticle_jump_scattering_posG`,
   `twoParticle_jump_scattering_negG`, `PRB.tex:535`).
2. Field-level Massive Thirring Hamiltonian density duality `Ω` (`m₀ ↦ -m₀`,
   `φ_{L,R} ↦ φ_{L,R} + π`, `OBC ↔ \widehat{OBC}`, `PRB.tex:215–230, 468`) and charge
   conjugation `𝒞` (`PRB.tex:162, 571–593`).
3. The `N`-particle Bethe equations `SatisfiesBetheEq` (`BEMT`, `BEMTtr`, `BEMTCC`, `BEMTcctr`),
   reflection/duality/charge-conjugation symmetries, close boundary string poles and scattering
   (`boundaryString_pole_zero`, `closeBoundaryString_scattering`), and the hyperbolic Poisson
   logarithmic-derivative identity (`sinhPhaseQuot_logDeriv`, `PRB.tex:634`).
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2506_19771

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hmul : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (c * (x : ℂ))).scomp x hmul

private lemma csinh_eq (w : ℂ) : Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 :=
  (eq_div_iff two_ne_zero).mpr (by rw [mul_comm, Complex.two_sinh])

private lemma ccosh_eq (w : ℂ) : Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 :=
  (eq_div_iff two_ne_zero).mpr (by rw [mul_comm, Complex.two_cosh])

private lemma cexp_pi_div_two_mul_I :
    Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]; simp

private lemma cexp_neg_pi_div_two_mul_I :
    Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I := by
  rw [show -Complex.I * (Real.pi / 2 : ℂ) = ↑(-(Real.pi / 2)) * Complex.I by
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
    Complex.exp_mul_I]; simp

private lemma cosh_add_pi_div_two_mul_I (z : ℂ) :
    Complex.cosh (z + Complex.I * (Real.pi / 2 : ℂ)) = Complex.I * Complex.sinh z := by
  rw [Complex.cosh_add, mul_comm Complex.I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp [mul_comm]

private lemma cosh_sub_pi_div_two_mul_I (z : ℂ) :
    Complex.cosh (z - Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I * Complex.sinh z := by
  rw [Complex.cosh_sub, mul_comm Complex.I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp [mul_comm]

/-! ### Field-Level Duality `Ω` and Charge Conjugation `𝒞` (`PRB.tex` Eqs. `duality`, `ccbc`) -/

/-- Massive Thirring Hamiltonian density `ℋ(Ψ, g, m₀)` from Eq. (\ref{MThamiltonian}). -/
@[expose] def mtHamiltonianDensity (ψR ψL dψR dψL : ℂ) (m₀ g : ℝ) : ℂ :=
  -Complex.I * (starRingEnd ℂ ψR * dψR - starRingEnd ℂ ψL * dψL) +
    Complex.I * (m₀ : ℂ) * (starRingEnd ℂ ψL * ψR - starRingEnd ℂ ψR * ψL) +
    2 * (g : ℂ) * (starRingEnd ℂ ψR * starRingEnd ℂ ψL * ψL * ψR)

/-- Unfolding lemma for `mtHamiltonianDensity`. -/
theorem mtHamiltonianDensity_def (ψR ψL dψR dψL : ℂ) (m₀ g : ℝ) :
    mtHamiltonianDensity ψR ψL dψR dψL m₀ g =
      -Complex.I * (starRingEnd ℂ ψR * dψR - starRingEnd ℂ ψL * dψL) +
        Complex.I * (m₀ : ℂ) * (starRingEnd ℂ ψL * ψR - starRingEnd ℂ ψR * ψL) +
        2 * (g : ℂ) * (starRingEnd ℂ ψR * starRingEnd ℂ ψL * ψL * ψR) := rfl

/-- Bulk duality symmetry `Ω`: `(Ψ_L, Ψ_R) ↦ (Ψ_L, -Ψ_R)` leaves the Hamiltonian density
invariant when `m₀ ↦ -m₀` (`PRB.tex:215–218`). -/
theorem duality_hamiltonianDensity (ψR ψL dψR dψL : ℂ) (m₀ g : ℝ) :
    mtHamiltonianDensity (-ψR) ψL (-dψR) dψL (-m₀) g =
      mtHamiltonianDensity ψR ψL dψR dψL m₀ g := by
  simp only [mtHamiltonianDensity_def, map_neg, Complex.ofReal_neg]
  ring

/-- Boundary-condition duality (`PRB.tex:218–230`, Eq. `apduality`): under
`(Ψ_L, Ψ_R) ↦ (Ψ_L, -Ψ_R)` and `(φ, φ') ↦ (φ + π, φ' + π)`, the open boundary
conditions (`bcMT`) are preserved identically. -/
theorem duality_boundaryConditions_iff (ψL0 ψR0 ψLL ψRL : ℂ) (φ φ' : ℝ) :
    (ψL0 = Complex.exp (Complex.I * ((φ + Real.pi : ℝ) : ℂ)) * (-ψR0) ∧
      ψLL = -Complex.exp (-Complex.I * ((φ' + Real.pi : ℝ) : ℂ)) * (-ψRL)) ↔
    (ψL0 = Complex.exp (Complex.I * (φ : ℂ)) * ψR0 ∧
      ψLL = -Complex.exp (-Complex.I * (φ' : ℂ)) * ψRL) := by
  have hL : Complex.exp (Complex.I * ((φ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]
    ring
  have hR : Complex.exp (-Complex.I * ((φ' + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (φ' : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, show -Complex.I * (Real.pi : ℂ) =
      ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp
  rw [hL, hR]
  simp only [neg_mul, mul_neg, neg_neg]

/-- Charge conjugation `𝒞` maps `OBC` phases `(φ_L + u - π/2, φ_R + u - π/2)` to
`(-φ_L + u - π/2, -φ_R + u - π/2)` (`PRB.tex:573–578`, Eq. `ccbc`), preserving the anomalous
`u - π/2` term and fixing `(φ_L, φ_R) ∈ (-π, π]²` modulo `2π` iff `(φ_L, φ_R) =
  (0, 0)` or `(π, π)`. -/
theorem chargeConj_obc_fixed_iff {u φL φR : ℝ}
    (hL : φL ∈ Set.Ioc (-Real.pi) Real.pi) (hR : φR ∈ Set.Ioc (-Real.pi) Real.pi) :
    (Complex.exp (Complex.I * ((obcPhases u (-φL) (-φR)).1 : ℂ)) =
        Complex.exp (Complex.I * ((obcPhases u φL φR).1 : ℂ)) ∧
      Complex.exp (-Complex.I * ((obcPhases u (-φL) (-φR)).2 : ℂ)) =
        Complex.exp (-Complex.I * ((obcPhases u φL φR).2 : ℂ))) ↔
    ((φL = 0 ∨ φL = Real.pi) ∧ (φR = 0 ∨ φR = Real.pi)) := by
  have hangle : ∀ φ ∈ Set.Ioc (-Real.pi) Real.pi,
      (Complex.exp (Complex.I * (((-φ + u - Real.pi / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((φ + u - Real.pi / 2 : ℝ) : ℂ)))) ↔
      (φ = 0 ∨ φ = Real.pi) := by
    intro φ hφ
    rw [Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨k, hk⟩
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at him
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hk_eq : (k : ℝ) = -φ / Real.pi := by field_simp [hpi]; linarith
      have hk_ge : (-1 : ℝ) ≤ (k : ℝ) := by
        rw [hk_eq, le_div_iff₀ Real.pi_pos]; linarith [hφ.2]
      have hk_lt : (k : ℝ) < 1 := by
        rw [hk_eq, div_lt_one Real.pi_pos]; linarith [hφ.1]
      have h1 : (-1 : ℤ) ≤ k := Int.cast_le.mp (by simpa using hk_ge)
      have h2 : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using hk_lt)
      have hk_cases : k = 0 ∨ k = -1 := by omega
      rcases hk_cases with rfl | rfl
      · simp at hk_eq; left; linarith
      · simp only [Int.cast_neg, Int.cast_one] at hk_eq
        right
        have hneg : -φ = (-1 : ℝ) * Real.pi := (div_eq_iff hpi).mp hk_eq.symm
        linarith
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · refine ⟨-1, ?_⟩
        push_cast; ring
  have hangleR : ∀ φ ∈ Set.Ioc (-Real.pi) Real.pi,
      (Complex.exp (-Complex.I * (((-φ + u - Real.pi / 2 : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * (((φ + u - Real.pi / 2 : ℝ) : ℂ)))) ↔
      (φ = 0 ∨ φ = Real.pi) := by
    intro φ hφ
    rw [← hangle φ hφ, Complex.exp_eq_exp_iff_exists_int, Complex.exp_eq_exp_iff_exists_int]
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨-k, ?_⟩ <;> simp only [Int.cast_neg] <;>
      linear_combination -hk
  simp only [obcPhases_def]
  exact and_congr (hangle φL hL) (hangleR φR hR)

/-- Diagonal value identity behind the `LR`/`RL` delta-jump source term:
`𝒜 Υ^{LR}(x, x) - 𝒜 Υ^{RL}(x, x) = f₊(x) + f₋(x)`. -/
theorem twoParticle_LR_sub_RL_diag (A_left A_right : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (x : ℝ) :
    twoParticleWave A_left A_right β₁ β₂ m₀ true false x x -
        twoParticleWave A_left A_right β₁ β₂ m₀ false true x x =
      twoParticleRegion A_right A_left β₁ β₂ m₀ true false x x +
        twoParticleRegion A_left A_right β₁ β₂ m₀ true false x x := by
  simp only [twoParticleWave_def, twoParticleUnsym_def, twoParticleRegion_def, sub_self,
    heaviside_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma twoParticleRegion_diag_LR (P Q : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ) (x : ℝ) :
    twoParticleRegion P Q β₁ β₂ m₀ true false x x =
      (P 0 0 * (-Complex.I * Complex.exp ((β₁ - β₂) / 2)) -
        Q 0 0 * (-Complex.I * Complex.exp (-(β₁ - β₂) / 2))) *
        Complex.exp (-Complex.I * m₀ * (Complex.sinh β₁ + Complex.sinh β₂) * (x : ℂ)) +
      (P 1 0 * (Complex.I * Complex.exp (-(β₁ + β₂) / 2)) -
        Q 1 0 * (Complex.I * Complex.exp ((β₁ + β₂) / 2))) *
        Complex.exp (-Complex.I * m₀ * (-Complex.sinh β₁ + Complex.sinh β₂) * (x : ℂ)) +
      (P 0 1 * (Complex.I * Complex.exp ((β₁ + β₂) / 2)) -
        Q 0 1 * (Complex.I * Complex.exp (-(β₁ + β₂) / 2))) *
        Complex.exp (-Complex.I * m₀ * (Complex.sinh β₁ - Complex.sinh β₂) * (x : ℂ)) +
      (P 1 1 * (-Complex.I * Complex.exp (-(β₁ - β₂) / 2)) -
        Q 1 1 * (-Complex.I * Complex.exp ((β₁ - β₂) / 2))) *
        Complex.exp (-Complex.I * m₀ * (-Complex.sinh β₁ - Complex.sinh β₂) * (x : ℂ)) := by
  have hs (s₁ s₂ : ℂ) : -Complex.I * m₀ * (s₁ + s₂) * (x : ℂ) =
      -Complex.I * m₀ * (x : ℂ) * s₁ + -Complex.I * m₀ * (x : ℂ) * s₂ := by ring
  simp only [twoParticleRegion_def, Fin.sum_univ_two, Fin.isValue, mtWave_zero_true,
    mtWave_one_true, mtWave_zero_false, mtWave_one_false, mtWaveL1_def, mtWaveL2_def,
    mtWaveR1_def, mtWaveR2_def]
  rw [show (β₁ - β₂) / 2 = β₁ / 2 + -β₂ / 2 by ring,
    show -(β₁ - β₂) / 2 = -β₁ / 2 + β₂ / 2 by ring,
    show -(β₁ + β₂) / 2 = -β₁ / 2 + -β₂ / 2 by ring, show (β₁ + β₂) / 2 = β₁ / 2 + β₂ / 2 by ring,
    show Complex.sinh β₁ - Complex.sinh β₂ = Complex.sinh β₁ + -Complex.sinh β₂ by ring,
    show -Complex.sinh β₁ - Complex.sinh β₂ = -Complex.sinh β₁ + -Complex.sinh β₂ by ring,
    hs _ _, hs (-Complex.sinh β₁) _, hs _ (-Complex.sinh β₂),
    hs (-Complex.sinh β₁) (-Complex.sinh β₂)]
  simp only [mul_neg, neg_mul, neg_neg, sub_eq_add_neg, Complex.exp_add]; ring

private lemma exp_sum_elim {n : ℕ} (k : ℂ) (c a : Fin n → ℂ)
    (h : ∀ x : ℝ, (∑ i : Fin n, c i * Complex.exp (a i * (x : ℂ))) = 0) :
    ∀ x : ℝ, (∑ i : Fin n, c i * (a i - k) * Complex.exp (a i * (x : ℂ))) = 0 := fun x ↦ by
  have hd : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin n, c i * Complex.exp (a i * (t : ℂ)))
      (∑ i : Fin n, c i * a i * Complex.exp (a i * (x : ℂ))) x :=
    HasDerivAt.fun_sum fun i _ ↦
      ((hasDerivAt_cexp_mul_ofReal (a i) x).const_mul (c i)).congr_deriv (by ring)
  have h0 : deriv (fun t : ℝ ↦ ∑ i : Fin n, c i * Complex.exp (a i * (t : ℂ))) x = 0 := by
    rw [show (fun t : ℝ ↦ ∑ i : Fin n, c i * Complex.exp (a i * (t : ℂ))) = 0 from funext h]; simp
  have hdiff : deriv (fun t : ℝ ↦ ∑ i : Fin n, c i * Complex.exp (a i * (t : ℂ))) x -
      k * (∑ i : Fin n, c i * Complex.exp (a i * (x : ℂ))) = 0 := by rw [h0, h x]; simp
  rw [hd.deriv, Finset.mul_sum, ← Finset.sum_sub_distrib] at hdiff
  refine hdiff.symm ▸ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma exp4_coeff_zero_one (c a : Fin 4 → ℂ)
    (h01 : a 0 ≠ a 1) (h02 : a 0 ≠ a 2) (h03 : a 0 ≠ a 3) (h12 : a 1 ≠ a 2) (h13 : a 1 ≠ a 3)
    (h : ∀ x : ℝ, (∑ i : Fin 4, c i * Complex.exp (a i * (x : ℂ))) = 0) :
    c 0 = 0 ∧ c 1 = 0 := by
  have h0 := exp_sum_elim (a 3) _ a (exp_sum_elim (a 2) _ a (exp_sum_elim (a 1) c a h)) 0
  have h1 := exp_sum_elim (a 3) _ a (exp_sum_elim (a 2) _ a (exp_sum_elim (a 0) c a h)) 0
  simp only [Fin.sum_univ_four, Fin.isValue, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, sub_self, zero_mul, add_zero, zero_add] at h0 h1
  simp only [mul_eq_zero, sub_eq_zero, h01, h02, h03, h01.symm, h12, h13, or_false] at h0 h1
  exact ⟨h0, h1⟩

private lemma cos_sin_of_tan_eq {u g : ℝ} (hg : g ≠ 0) (hu : Real.tan u = 2 / g) :
    (g : ℂ) * Complex.sin (u : ℂ) = 2 * Complex.cos (u : ℂ) := by
  have hcos : Real.cos u ≠ 0 := fun hc ↦
    div_ne_zero two_ne_zero hg (by rw [← hu, Real.tan_eq_sin_div_cos, hc, div_zero])
  have hgsin : g * Real.sin u = 2 * Real.cos u := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hg] at hu; linarith
  simpa [Complex.ofReal_sin, Complex.ofReal_cos] using congrArg ((↑) : ℝ → ℂ) hgsin

private lemma jump_linear_relations (A_left A_right : Fin 2 → Fin 2 → ℂ)
    {β₁ β₂ m₀ : ℂ} {g : ℝ} (hm₀ : m₀ ≠ 0)
    (hs₁ : Complex.sinh β₁ ≠ 0) (hs₂ : Complex.sinh β₂ ≠ 0)
    (hs_sub : Complex.sinh β₁ ≠ Complex.sinh β₂)
    (hs_add : Complex.sinh β₁ ≠ -Complex.sinh β₂)
    (hjump : ∀ x : ℝ,
      let f_minus := twoParticleRegion A_left A_right β₁ β₂ m₀ true false x x
      let f_plus := twoParticleRegion A_right A_left β₁ β₂ m₀ true false x x
      2 * Complex.I * (f_plus - f_minus) + (g : ℂ) * (f_plus + f_minus) = 0) :
    A_right 0 0 * (2 * Complex.cosh ((β₁ - β₂) / 2) -
        Complex.I * (g : ℂ) * Complex.sinh ((β₁ - β₂) / 2)) =
      A_left 0 0 * (2 * Complex.cosh ((β₁ - β₂) / 2) +
        Complex.I * (g : ℂ) * Complex.sinh ((β₁ - β₂) / 2)) ∧
    A_right 1 0 * (2 * Complex.cosh ((β₁ + β₂) / 2) +
        Complex.I * (g : ℂ) * Complex.sinh ((β₁ + β₂) / 2)) =
      A_left 1 0 * (2 * Complex.cosh ((β₁ + β₂) / 2) -
        Complex.I * (g : ℂ) * Complex.sinh ((β₁ + β₂) / 2)) := by
  let a : Fin 4 → ℂ := ![
    -Complex.I * m₀ * (Complex.sinh β₁ + Complex.sinh β₂),
    -Complex.I * m₀ * (-Complex.sinh β₁ + Complex.sinh β₂),
    -Complex.I * m₀ * (Complex.sinh β₁ - Complex.sinh β₂),
    -Complex.I * m₀ * (-Complex.sinh β₁ - Complex.sinh β₂)]
  let z := (β₁ - β₂) / 2; let w := (β₁ + β₂) / 2
  let c₀₀ := 2 * (A_right 0 0 * (2 * Complex.cosh z - Complex.I * (g : ℂ) * Complex.sinh z) -
    A_left 0 0 * (2 * Complex.cosh z + Complex.I * (g : ℂ) * Complex.sinh z))
  let c₁₀ := -2 * (A_right 1 0 * (2 * Complex.cosh w + Complex.I * (g : ℂ) * Complex.sinh w) -
    A_left 1 0 * (2 * Complex.cosh w - Complex.I * (g : ℂ) * Complex.sinh w))
  let c₀₁ := 2 * Complex.I * ((A_right 0 1 - A_left 0 1) *
      (Complex.I * (Complex.exp w + Complex.exp (-w)))) +
    (g : ℂ) * ((A_right 0 1 + A_left 0 1) * (Complex.I * (Complex.exp w - Complex.exp (-w))))
  let c₁₁ := 2 * Complex.I * ((A_right 1 1 - A_left 1 1) *
      (-Complex.I * (Complex.exp (-z) + Complex.exp z))) +
    (g : ℂ) * ((A_right 1 1 + A_left 1 1) * (-Complex.I * (Complex.exp (-z) - Complex.exp z)))
  let c : Fin 4 → ℂ := ![c₀₀, c₁₀, c₀₁, c₁₁]
  have hsum : ∀ x : ℝ, (∑ i : Fin 4, c i * Complex.exp (a i * (x : ℂ))) = 0 := fun x ↦ by
    have hx := hjump x; dsimp only at hx
    rw [twoParticleRegion_diag_LR, twoParticleRegion_diag_LR] at hx
    rw [← hx, Fin.sum_univ_four]
    simp only [c, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [c₀₀, c₁₀, c₀₁, c₁₁]
    rw [show (β₁ - β₂) / 2 = z from rfl, show -(β₁ - β₂) / 2 = -z by dsimp [z]; ring,
      show (β₁ + β₂) / 2 = w from rfl, show -(β₁ + β₂) / 2 = -w by dsimp [w]; ring,
      ccosh_eq z, csinh_eq z, ccosh_eq w, csinh_eq w]
    ring_nf; simp only [Complex.I_sq]; ring
  have hd {u v : ℂ} (h : -Complex.I * m₀ * u = -Complex.I * m₀ * v) : u = v :=
    mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hm₀) h
  obtain ⟨hc00, hc10⟩ := exp4_coeff_zero_one c a
    (fun h ↦ hs₁ (by have := hd h; linear_combination this / 2))
    (fun h ↦ hs₂ (by have := hd h; linear_combination this / 2))
    (fun h ↦ hs_add (by have := hd h; linear_combination this / 2))
    (fun h ↦ hs_sub (by have := hd h; linear_combination -this / 2))
    (fun h ↦ hs₂ (by have := hd h; linear_combination this / 2)) hsum
  exact ⟨by dsimp only [c, c₀₀, z, Matrix.cons_val_zero] at hc00; linear_combination hc00 / 2,
    by dsimp only [c, c₁₀, w, Matrix.cons_val_one, Matrix.cons_val_zero] at hc10
       linear_combination -hc10 / 2⟩

private lemma two_cosh_sub_I_g_sinh {u g : ℝ} (hgs : (g : ℂ) * Complex.sin (u : ℂ) =
    2 * Complex.cos (u : ℂ)) (z : ℂ) :
    Complex.sin (u : ℂ) * (2 * Complex.cosh z - Complex.I * (g : ℂ) * Complex.sinh z) =
      -2 * Complex.I * Complex.sinh (z + Complex.I * (u : ℂ)) := by
  rw [Complex.sinh_add, mul_comm Complex.I (u : ℂ), Complex.cosh_mul_I, Complex.sinh_mul_I]
  rw [show Complex.sin (u : ℂ) * (2 * Complex.cosh z - Complex.I * (g : ℂ) * Complex.sinh z) =
      2 * Complex.sin (u : ℂ) * Complex.cosh z -
        Complex.I * ((g : ℂ) * Complex.sin (u : ℂ)) * Complex.sinh z by ring, hgs]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma two_cosh_add_I_g_sinh {u g : ℝ} (hgs : (g : ℂ) * Complex.sin (u : ℂ) =
    2 * Complex.cos (u : ℂ)) (z : ℂ) :
    Complex.sin (u : ℂ) * (2 * Complex.cosh z + Complex.I * (g : ℂ) * Complex.sinh z) =
      2 * Complex.I * Complex.sinh (z - Complex.I * (u : ℂ)) := by
  have h := two_cosh_sub_I_g_sinh (u := -u) (g := -g) (by
    simp only [Complex.ofReal_neg, Complex.sin_neg, Complex.cos_neg]; linear_combination hgs) z
  simp only [Complex.ofReal_neg, Complex.sin_neg, mul_neg, neg_mul, sub_neg_eq_add] at h
  linear_combination -h

private lemma mul_sinh_of_cosh_rel {a b z : ℂ} {u g : ℝ}
    (hgs : (g : ℂ) * Complex.sin (u : ℂ) = 2 * Complex.cos (u : ℂ))
    (h : a * (2 * Complex.cosh z - Complex.I * (g : ℂ) * Complex.sinh z) =
      b * (2 * Complex.cosh z + Complex.I * (g : ℂ) * Complex.sinh z)) :
    a * Complex.sinh (z + Complex.I * (u : ℂ)) = -b * Complex.sinh (z - Complex.I * (u : ℂ)) := by
  have h1' : Complex.sin (u : ℂ) * (2 * Complex.cosh z - Complex.I * (g : ℂ) * Complex.sinh z) * a =
      Complex.sin (u : ℂ) * (2 * Complex.cosh z + Complex.I * (g : ℂ) * Complex.sinh z) * b := by
    linear_combination congrArg (Complex.sin (u : ℂ) * ·) h
  rw [two_cosh_sub_I_g_sinh hgs, two_cosh_add_I_g_sinh hgs] at h1'
  exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)
    (by linear_combination h1')

private lemma twoParticle_jump_scattering_mul (A_left A_right : Fin 2 → Fin 2 → ℂ)
    {β₁ β₂ m₀ : ℂ} {u g : ℝ} (hm₀ : m₀ ≠ 0) (hg : g ≠ 0) (hu : Real.tan u = 2 / g)
    (hs₁ : Complex.sinh β₁ ≠ 0) (hs₂ : Complex.sinh β₂ ≠ 0)
    (hs_sub : Complex.sinh β₁ ≠ Complex.sinh β₂)
    (hs_add : Complex.sinh β₁ ≠ -Complex.sinh β₂)
    (hjump : ∀ x : ℝ,
      let f_minus := twoParticleRegion A_left A_right β₁ β₂ m₀ true false x x
      let f_plus := twoParticleRegion A_right A_left β₁ β₂ m₀ true false x x
      2 * Complex.I * (f_plus - f_minus) + (g : ℂ) * (f_plus + f_minus) = 0) :
    A_right 0 0 * Complex.sinh ((β₁ - β₂ + 2 * Complex.I * (u : ℂ)) / 2) =
      -A_left 0 0 * Complex.sinh ((β₁ - β₂ - 2 * Complex.I * (u : ℂ)) / 2) ∧
    A_right 1 0 * Complex.sinh ((β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2) =
      -A_left 1 0 * Complex.sinh ((β₁ + β₂ + 2 * Complex.I * (u : ℂ)) / 2) := by
  have hgs := cos_sin_of_tan_eq hg hu
  obtain ⟨hr11, hr21⟩ := jump_linear_relations A_left A_right hm₀ hs₁ hs₂ hs_sub hs_add hjump
  have hm1 := mul_sinh_of_cosh_rel hgs hr11
  have hm2 := mul_sinh_of_cosh_rel (u := -u) (g := -g) (by
    simp only [Complex.ofReal_neg, Complex.sin_neg, Complex.cos_neg]; linear_combination hgs)
    (by simpa [sub_eq_add_neg, mul_neg] using hr21)
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add] at hm2
  refine ⟨?_, ?_⟩
  · simpa [show (β₁ - β₂) / 2 + Complex.I * ↑u = (β₁ - β₂ + 2 * Complex.I * ↑u) / 2 by ring,
      show (β₁ - β₂) / 2 - Complex.I * ↑u = (β₁ - β₂ - 2 * Complex.I * ↑u) / 2 by ring] using hm1
  · rw [show (β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2 =
        (β₁ + β₂) / 2 + -(Complex.I * (u : ℂ)) by ring,
      show (β₁ + β₂ + 2 * Complex.I * (u : ℂ)) / 2 = (β₁ + β₂) / 2 + Complex.I * (u : ℂ) by ring]
    exact hm2

private lemma div_eq_neg_div_of {a b c d : ℂ} (h : a * c = -b * d) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / b = -d / c := by rw [div_eq_div_iff hb hc]; linear_combination h

private lemma symm_div_eq_neg_div {a b c d : ℂ} (h : a * c = -b * d) (ha : a ≠ 0) (hd : d ≠ 0) :
    b / a = -c / d := by rw [div_eq_div_iff ha hd]; linear_combination h

/-- Exact two-particle scattering amplitude ratios (`sol11` and `sol21`) and `(-1)*(-1) = +1`
cancellation from the `+g` `LR`/`RL` delta-jump condition `2i(f₊ - f₋) + g(f₊ + f₋) = 0` with
`tan u = 2 / g` (`PRB.tex:535`). -/
theorem twoParticle_jump_scattering_posG (A_left A_right : Fin 2 → Fin 2 → ℂ)
    {β₁ β₂ m₀ : ℂ} {u g : ℝ} (hm₀ : m₀ ≠ 0) (hg : g ≠ 0) (hu : Real.tan u = 2 / g)
    (hs₁ : Complex.sinh β₁ ≠ 0) (hs₂ : Complex.sinh β₂ ≠ 0)
    (hs_sub : Complex.sinh β₁ ≠ Complex.sinh β₂)
    (hs_add : Complex.sinh β₁ ≠ -Complex.sinh β₂)
    (hA11L : A_left 0 0 ≠ 0) (hA21L : A_left 1 0 ≠ 0)
    (hd11p : Complex.sinh ((β₁ - β₂ + 2 * Complex.I * (u : ℂ)) / 2) ≠ 0)
    (hd11m : Complex.sinh ((β₁ - β₂ - 2 * Complex.I * (u : ℂ)) / 2) ≠ 0)
    (hd21m : Complex.sinh ((β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2) ≠ 0)
    (hjump : ∀ x : ℝ,
      let f_minus := twoParticleRegion A_left A_right β₁ β₂ m₀ true false x x
      let f_plus := twoParticleRegion A_right A_left β₁ β₂ m₀ true false x x
      2 * Complex.I * (f_plus - f_minus) + (g : ℂ) * (f_plus + f_minus) = 0) :
    A_right 0 0 / A_left 0 0 =
        -Complex.sinh ((β₁ - β₂ - 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ - β₂ + 2 * Complex.I * (u : ℂ)) / 2) ∧
    A_right 1 0 / A_left 1 0 =
        -Complex.sinh ((β₁ + β₂ + 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2) ∧
    (A_left 0 0 / A_right 0 0) * (A_right 1 0 / A_left 1 0) =
      (Complex.sinh ((β₁ - β₂ + 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ - β₂ - 2 * Complex.I * (u : ℂ)) / 2)) *
        (Complex.sinh ((β₁ + β₂ + 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2)) := by
  obtain ⟨h11, h21⟩ := twoParticle_jump_scattering_mul A_left A_right hm₀ hg hu hs₁ hs₂
    hs_sub hs_add hjump
  have hA11R : A_right 0 0 ≠ 0 :=
    left_ne_zero_of_mul (a := A_right 0 0) (b := Complex.sinh ((β₁ - β₂ + 2 * Complex.I * ↑u) / 2))
      (by rw [h11]; exact mul_ne_zero (neg_ne_zero.mpr hA11L) hd11m)
  have hsol11 := div_eq_neg_div_of h11 hA11L hd11p
  have hsol21 := div_eq_neg_div_of h21 hA21L hd21m
  have hinv11 := symm_div_eq_neg_div h11 hA11R hd11m
  refine ⟨hsol11, hsol21, ?_⟩
  rw [hinv11, hsol21, div_mul_div_comm, div_mul_div_comm, neg_mul, mul_neg, neg_neg]

/-- Exact two-particle scattering amplitude ratios and `BEMT` (`PRB.tex:548`) scattering factor
from the `-g` sign `2i(f₊ - f₋) - g(f₊ + f₋) = 0` (`tan (-u) = 2 / (-g)`). -/
theorem twoParticle_jump_scattering_negG (A_left A_right : Fin 2 → Fin 2 → ℂ)
    {β₁ β₂ m₀ : ℂ} {u g : ℝ} (hm₀ : m₀ ≠ 0) (hg : g ≠ 0) (hu : Real.tan u = 2 / g)
    (hs₁ : Complex.sinh β₁ ≠ 0) (hs₂ : Complex.sinh β₂ ≠ 0)
    (hs_sub : Complex.sinh β₁ ≠ Complex.sinh β₂)
    (hs_add : Complex.sinh β₁ ≠ -Complex.sinh β₂)
    (hA11L : A_left 0 0 ≠ 0) (hA21L : A_left 1 0 ≠ 0)
    (hd11m : Complex.sinh ((β₁ - β₂ - 2 * Complex.I * (u : ℂ)) / 2) ≠ 0)
    (hd21p : Complex.sinh ((β₁ + β₂ + 2 * Complex.I * (u : ℂ)) / 2) ≠ 0)
    (hd21m : Complex.sinh ((β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2) ≠ 0)
    (hjump : ∀ x : ℝ,
      let f_minus := twoParticleRegion A_left A_right β₁ β₂ m₀ true false x x
      let f_plus := twoParticleRegion A_right A_left β₁ β₂ m₀ true false x x
      2 * Complex.I * (f_plus - f_minus) - (g : ℂ) * (f_plus + f_minus) = 0) :
    A_right 0 0 / A_left 0 0 =
        -Complex.sinh ((β₁ - β₂ + 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ - β₂ - 2 * Complex.I * (u : ℂ)) / 2) ∧
    A_right 1 0 / A_left 1 0 =
        -Complex.sinh ((β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ + β₂ + 2 * Complex.I * (u : ℂ)) / 2) ∧
    (A_right 0 0 / A_left 0 0) * (A_left 1 0 / A_right 1 0) =
      (Complex.sinh ((β₁ - β₂ + 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ - β₂ - 2 * Complex.I * (u : ℂ)) / 2)) *
        (Complex.sinh ((β₁ + β₂ + 2 * Complex.I * (u : ℂ)) / 2) /
          Complex.sinh ((β₁ + β₂ - 2 * Complex.I * (u : ℂ)) / 2)) := by
  have hu' : Real.tan (-u) = 2 / (-g) := by rw [Real.tan_neg, hu]; ring
  have hjump' : ∀ x : ℝ,
      let f_minus := twoParticleRegion A_left A_right β₁ β₂ m₀ true false x x
      let f_plus := twoParticleRegion A_right A_left β₁ β₂ m₀ true false x x
      2 * Complex.I * (f_plus - f_minus) + ((-g : ℝ) : ℂ) * (f_plus + f_minus) = 0 := fun x ↦ by
    simpa [sub_eq_add_neg] using hjump x
  obtain ⟨h11, h21⟩ := twoParticle_jump_scattering_mul A_left A_right hm₀ (neg_ne_zero.mpr hg) hu'
    hs₁ hs₂ hs_sub hs_add hjump'
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add,
    show β₁ - β₂ + -(2 * Complex.I * ↑u) = β₁ - β₂ - 2 * Complex.I * ↑u by ring,
    show β₁ + β₂ + -(2 * Complex.I * ↑u) = β₁ + β₂ - 2 * Complex.I * ↑u by ring] at h11 h21
  have hA21R : A_right 1 0 ≠ 0 :=
    left_ne_zero_of_mul (a := A_right 1 0) (b := Complex.sinh ((β₁ + β₂ + 2 * Complex.I * ↑u) / 2))
      (by rw [h21]; exact mul_ne_zero (neg_ne_zero.mpr hA21L) hd21m)
  have hsol11 := div_eq_neg_div_of h11 hA11L hd11m
  have hsol21 := div_eq_neg_div_of h21 hA21L hd21p
  have hinv21 := symm_div_eq_neg_div h21 hA21R hd21m
  refine ⟨hsol11, hsol21, ?_⟩
  rw [hsol11, hinv21, div_mul_div_comm, div_mul_div_comm, neg_mul, mul_neg, neg_neg]

/-! ### 5. `N`-particle Bethe equations, symmetries, boundary strings, and log kernel -/

/-- Boundary factor in the `N`-particle Bethe equations (`PRB.tex` Eqs. `BEMT`–`BEMTcctr`):
`cosh ((β + iφ + iu) / 2) / cosh ((β - iφ - iu) / 2)` (`true`) or `sinh / sinh` (`false`). -/
def betheBoundaryFactor (coshMode : Bool) (φ u β : ℂ) : ℂ :=
  if coshMode then
    Complex.cosh ((β + Complex.I * φ + Complex.I * u) / 2) /
      Complex.cosh ((β - Complex.I * φ - Complex.I * u) / 2)
  else
    Complex.sinh ((β + Complex.I * φ + Complex.I * u) / 2) /
      Complex.sinh ((β - Complex.I * φ - Complex.I * u) / 2)

/-- Unfolding lemma for `betheBoundaryFactor`. -/
theorem betheBoundaryFactor_def (coshMode : Bool) (φ u β : ℂ) :
    betheBoundaryFactor coshMode φ u β = if coshMode then
      Complex.cosh ((β + Complex.I * φ + Complex.I * u) / 2) /
        Complex.cosh ((β - Complex.I * φ - Complex.I * u) / 2)
    else
      Complex.sinh ((β + Complex.I * φ + Complex.I * u) / 2) /
        Complex.sinh ((β - Complex.I * φ - Complex.I * u) / 2) := by rfl

@[simp] theorem betheBoundaryFactor_true (φ u β : ℂ) : betheBoundaryFactor true φ u β =
    Complex.cosh ((β + Complex.I * φ + Complex.I * u) / 2) /
      Complex.cosh ((β - Complex.I * φ - Complex.I * u) / 2) := by rfl

@[simp] theorem betheBoundaryFactor_false (φ u β : ℂ) : betheBoundaryFactor false φ u β =
    Complex.sinh ((β + Complex.I * φ + Complex.I * u) / 2) /
      Complex.sinh ((β - Complex.I * φ - Complex.I * u) / 2) := by rfl

/-- Two-particle bulk scattering factor in `PRB.tex` Eqs. (`\ref{BEMT}`)–(`\ref{BEMTcctr}`). -/
def betheScatteringFactor (u β₁ β₂ : ℂ) : ℂ :=
  (Complex.sinh ((β₁ - β₂ + 2 * Complex.I * u) / 2) /
      Complex.sinh ((β₁ - β₂ - 2 * Complex.I * u) / 2)) *
    (Complex.sinh ((β₁ + β₂ + 2 * Complex.I * u) / 2) /
      Complex.sinh ((β₁ + β₂ - 2 * Complex.I * u) / 2))

/-- Unfolding lemma for `betheScatteringFactor`. -/
theorem betheScatteringFactor_def (u β₁ β₂ : ℂ) : betheScatteringFactor u β₁ β₂ =
    (Complex.sinh ((β₁ - β₂ + 2 * Complex.I * u) / 2) /
        Complex.sinh ((β₁ - β₂ - 2 * Complex.I * u) / 2)) *
      (Complex.sinh ((β₁ + β₂ + 2 * Complex.I * u) / 2) /
        Complex.sinh ((β₁ + β₂ - 2 * Complex.I * u) / 2)) := by rfl

/-- `N`-particle Bethe equations covering `BEMT` (`true, true`), `BEMTtr` (`true, false`),
`BEMTCC` (`false, true`), and `BEMTcctr` (`false, false`). -/
def SatisfiesBetheEq (origSector coshBoundary : Bool) {N : ℕ} (m₀ L u φL φR : ℝ)
    (β : Fin N → ℂ) : Prop :=
  let s : ℂ := if origSector then 1 else -1
  ∀ i : Fin N,
    Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh (β i)) =
      betheBoundaryFactor coshBoundary (s * (φL : ℂ)) (u : ℂ) (β i) *
        betheBoundaryFactor coshBoundary (s * (φR : ℂ)) (u : ℂ) (β i) *
        ∏ j ∈ Finset.univ.erase i, betheScatteringFactor (u : ℂ) (β i) (β j)

/-- Unfolding lemma for `SatisfiesBetheEq`. -/
theorem satisfiesBetheEq_def (origSector coshBoundary : Bool) {N : ℕ} (m₀ L u φL φR : ℝ)
    (β : Fin N → ℂ) :
    SatisfiesBetheEq origSector coshBoundary m₀ L u φL φR β ↔
      let s : ℂ := if origSector then 1 else -1
      ∀ i : Fin N,
        Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh (β i)) =
          betheBoundaryFactor coshBoundary (s * (φL : ℂ)) (u : ℂ) (β i) *
            betheBoundaryFactor coshBoundary (s * (φR : ℂ)) (u : ℂ) (β i) *
            ∏ j ∈ Finset.univ.erase i, betheScatteringFactor (u : ℂ) (β i) (β j) := by
  exact Iff.rfl

/-- One-particle specialization (`N = 1`) of `SatisfiesBetheEq`. -/
theorem satisfiesBetheEq_one_iff (origSector coshBoundary : Bool) (m₀ L u φL φR : ℝ)
    (β : Fin 1 → ℂ) :
    SatisfiesBetheEq origSector coshBoundary m₀ L u φL φR β ↔
      let s : ℂ := if origSector then 1 else -1
      Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh (β 0)) =
        betheBoundaryFactor coshBoundary (s * (φL : ℂ)) (u : ℂ) (β 0) *
          betheBoundaryFactor coshBoundary (s * (φR : ℂ)) (u : ℂ) (β 0) := by
  simp only [satisfiesBetheEq_def, Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.erase_singleton, Finset.prod_empty, mul_one]

/-- Connecting `oneParticle_betheEq_of_bc` with `SatisfiesBetheEq` for `N = 1`: `obcPhases`
yields `BEMT` (`coshBoundary = true`) and `dualObcPhases` yields `BEMTtr` (`false`). -/
theorem oneParticle_obc_satisfiesBetheEq {A₁ A₂ β₀ : ℂ} {m₀ L u φL φR : ℝ}
    (hA : A₁ ≠ 0 ∨ A₂ ≠ 0) (coshBoundary : Bool)
    (hden₀ : Complex.cosh ((β₀ - Complex.I * ((if coshBoundary then obcPhases u φL φR else
        dualObcPhases u φL φR).1 : ℂ) - Complex.I * (Real.pi / 2)) / 2) ≠ 0)
    (hdenL : Complex.cosh ((β₀ - Complex.I * ((if coshBoundary then obcPhases u φL φR else
        dualObcPhases u φL φR).2 : ℂ) - Complex.I * (Real.pi / 2)) / 2) ≠ 0)
    (h0 : chi1pL A₁ A₂ β₀ (m₀ : ℂ) 0 = Complex.exp (Complex.I * ((if coshBoundary then
        obcPhases u φL φR else dualObcPhases u φL φR).1 : ℂ)) * chi1pR A₁ A₂ β₀ (m₀ : ℂ) 0)
    (hL : chi1pL A₁ A₂ β₀ (m₀ : ℂ) L = -Complex.exp (-Complex.I * ((if coshBoundary then
        obcPhases u φL φR else dualObcPhases u φL φR).2 : ℂ)) * chi1pR A₁ A₂ β₀ (m₀ : ℂ) L) :
    SatisfiesBetheEq true coshBoundary m₀ L u φL φR (fun _ : Fin 1 ↦ β₀) := by
  rw [satisfiesBetheEq_one_iff]
  have hbe := oneParticle_betheEq_of_bc hA hden₀ hdenL h0 hL
  cases coshBoundary with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hbe ⊢
    simpa [betheBoundaryFactor_false, one_mul] using hbe.trans (oneParticle_dualObc_rhs β₀ u φL φR)
  | true =>
    simp only [↓reduceIte] at hbe ⊢
    simpa [betheBoundaryFactor_true, one_mul] using hbe.trans (oneParticle_obc_rhs β₀ u φL φR)

private lemma betheBoundaryFactor_neg (coshMode : Bool) (φ u β : ℂ) :
    betheBoundaryFactor coshMode φ u (-β) = (betheBoundaryFactor coshMode φ u β)⁻¹ := by
  have e1 : (-β + Complex.I * φ + Complex.I * u) / 2 =
      -((β - Complex.I * φ - Complex.I * u) / 2) := by ring
  have e2 : (-β - Complex.I * φ - Complex.I * u) / 2 =
      -((β + Complex.I * φ + Complex.I * u) / 2) := by ring
  cases coshMode <;> simp only [betheBoundaryFactor_true, betheBoundaryFactor_false, inv_div,
    e1, e2, Complex.cosh_neg, Complex.sinh_neg, neg_div_neg_eq]

private lemma betheScatteringFactor_neg (u β₁ β₂ : ℂ) :
    betheScatteringFactor u (-β₁) (-β₂) = (betheScatteringFactor u β₁ β₂)⁻¹ := by
  simp only [betheScatteringFactor_def, mul_inv, inv_div,
    show (-β₁ - -β₂ + 2 * Complex.I * u) / 2 = -((β₁ - β₂ - 2 * Complex.I * u) / 2) by ring,
    show (-β₁ - -β₂ - 2 * Complex.I * u) / 2 = -((β₁ - β₂ + 2 * Complex.I * u) / 2) by ring,
    show (-β₁ + -β₂ + 2 * Complex.I * u) / 2 = -((β₁ + β₂ - 2 * Complex.I * u) / 2) by ring,
    show (-β₁ + -β₂ - 2 * Complex.I * u) / 2 = -((β₁ + β₂ + 2 * Complex.I * u) / 2) by ring,
    Complex.sinh_neg, neg_div_neg_eq]

/-- Reflection symmetry `β_i ↦ -β_i` of the `N`-particle Bethe equations (`PRB.tex:601`). -/
theorem satisfiesBetheEq_reflection (origSector coshBoundary : Bool) {N : ℕ} (m₀ L u φL φR : ℝ)
    (β : Fin N → ℂ) :
    SatisfiesBetheEq origSector coshBoundary m₀ L u φL φR (fun i ↦ -β i) ↔
      SatisfiesBetheEq origSector coshBoundary m₀ L u φL φR β := by
  refine forall_congr' fun i ↦ ?_
  have hlhs : Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh (-β i)) =
      (Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh (β i)))⁻¹ := by
    rw [Complex.sinh_neg, mul_neg, Complex.exp_neg]
  dsimp only
  simp only [hlhs, betheBoundaryFactor_neg, betheScatteringFactor_neg, Finset.prod_inv_distrib,
    ← mul_inv, inv_inj]

private lemma sinh_add_pi_div_two_mul_I (z : ℂ) :
    Complex.sinh (z + Complex.I * (Real.pi / 2 : ℂ)) = Complex.I * Complex.cosh z := by
  rw [Complex.sinh_add, mul_comm Complex.I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp [mul_comm]

private lemma sinh_sub_pi_div_two_mul_I (z : ℂ) :
    Complex.sinh (z - Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I * Complex.cosh z := by
  rw [Complex.sinh_sub, mul_comm Complex.I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp [mul_comm]

private lemma sinh_add_pi_mul_I (z : ℂ) :
    Complex.sinh (z + Real.pi * Complex.I) = -Complex.sinh z := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp

/-- Shifting a rapidity onto the `iπ` line (`β = α + iπ`) exchanges `cosh` and `sinh` boundary
factors (`betheBoundaryFactor true ↔ false`). -/
theorem betheBoundary_iPiLine (coshMode : Bool) (φ u α : ℂ) :
    betheBoundaryFactor coshMode φ u (α + Real.pi * Complex.I) =
      betheBoundaryFactor (!coshMode) φ u α := by
  have h1 : (α + Real.pi * Complex.I + Complex.I * φ + Complex.I * u) / 2 =
      (α + Complex.I * φ + Complex.I * u) / 2 + Complex.I * (Real.pi / 2 : ℂ) := by ring
  have h2 : (α + Real.pi * Complex.I - Complex.I * φ - Complex.I * u) / 2 =
      (α - Complex.I * φ - Complex.I * u) / 2 + Complex.I * (Real.pi / 2 : ℂ) := by ring
  cases coshMode <;> simp only [betheBoundaryFactor_false, betheBoundaryFactor_true,
    Bool.not_false, Bool.not_true, h1, h2, sinh_add_pi_div_two_mul_I, cosh_add_pi_div_two_mul_I,
    mul_div_mul_left _ _ Complex.I_ne_zero]

private lemma betheBoundaryFactor_add_pi (coshMode : Bool) (φ u β : ℂ) :
    betheBoundaryFactor coshMode (φ + Real.pi) u β = -betheBoundaryFactor (!coshMode) φ u β := by
  have h1 : (β + Complex.I * (φ + Real.pi) + Complex.I * u) / 2 =
      (β + Complex.I * φ + Complex.I * u) / 2 + Complex.I * (Real.pi / 2 : ℂ) := by ring
  have h2 : (β - Complex.I * (φ + Real.pi) - Complex.I * u) / 2 =
      (β - Complex.I * φ - Complex.I * u) / 2 - Complex.I * (Real.pi / 2 : ℂ) := by ring
  cases coshMode <;> simp only [betheBoundaryFactor_false, betheBoundaryFactor_true,
    Bool.not_false, Bool.not_true, h1, h2, sinh_add_pi_div_two_mul_I, sinh_sub_pi_div_two_mul_I,
    cosh_add_pi_div_two_mul_I, cosh_sub_pi_div_two_mul_I, neg_mul, div_neg,
    mul_div_mul_left _ _ Complex.I_ne_zero]

private lemma betheBoundaryFactor_sub_pi (coshMode : Bool) (φ u β : ℂ) :
    betheBoundaryFactor coshMode (φ - Real.pi) u β = -betheBoundaryFactor (!coshMode) φ u β := by
  have h := betheBoundaryFactor_add_pi (!coshMode) (φ - Real.pi) u β
  simp only [sub_add_cancel, Bool.not_not] at h; rw [h, neg_neg]

/-- Shifting `(φ_L, φ_R) ↦ (φ_L + π, φ_R + π)` (`OBC ↔ \widehat{OBC}`) swaps `coshBoundary`. -/
theorem satisfiesBetheEq_shift_phi_pi (origSector coshBoundary : Bool) {N : ℕ}
    (m₀ L u φL φR : ℝ) (β : Fin N → ℂ) :
    SatisfiesBetheEq origSector coshBoundary m₀ L u (φL + Real.pi) (φR + Real.pi) β ↔
      SatisfiesBetheEq origSector (!coshBoundary) m₀ L u φL φR β := by
  refine forall_congr' fun i ↦ ?_
  cases origSector
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, Complex.ofReal_add]
    rw [show -(↑φL + ↑Real.pi : ℂ) = -↑φL - ↑Real.pi by ring,
      show -(↑φR + ↑Real.pi : ℂ) = -↑φR - ↑Real.pi by ring,
      betheBoundaryFactor_sub_pi, betheBoundaryFactor_sub_pi, neg_mul_neg]
  · simp only [↓reduceIte, one_mul, Complex.ofReal_add]
    rw [betheBoundaryFactor_add_pi, betheBoundaryFactor_add_pi, neg_mul_neg]

/-- Negating the bare mass `m₀ ↦ -m₀` and shifting rapidities `β_i ↦ β_i + iπ` swaps
`coshBoundary` (`PRB.tex:566`). -/
theorem satisfiesBetheEq_neg_mass_shift_rapidity (origSector coshBoundary : Bool) {N : ℕ}
    (m₀ L u φL φR : ℝ) (β : Fin N → ℂ) :
    SatisfiesBetheEq origSector coshBoundary (-m₀) L u φL φR
        (fun i ↦ β i + Real.pi * Complex.I) ↔
      SatisfiesBetheEq origSector (!coshBoundary) m₀ L u φL φR β := by
  refine forall_congr' fun i ↦ ?_
  have hlhs : Complex.exp (2 * Complex.I * ((-m₀ : ℝ) : ℂ) * (L : ℂ) *
        Complex.sinh (β i + Real.pi * Complex.I)) =
      Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh (β i)) := by
    rw [sinh_add_pi_mul_I, Complex.ofReal_neg]; congr 1; ring
  have hsc (j : Fin N) : betheScatteringFactor (u : ℂ) (β i + Real.pi * Complex.I)
      (β j + Real.pi * Complex.I) = betheScatteringFactor (u : ℂ) (β i) (β j) := by
    rw [betheScatteringFactor_def, betheScatteringFactor_def,
      show (β i + Real.pi * Complex.I - (β j + Real.pi * Complex.I) + 2 * Complex.I * ↑u) / 2 =
        (β i - β j + 2 * Complex.I * ↑u) / 2 by ring,
      show (β i + Real.pi * Complex.I - (β j + Real.pi * Complex.I) - 2 * Complex.I * ↑u) / 2 =
        (β i - β j - 2 * Complex.I * ↑u) / 2 by ring,
      show (β i + Real.pi * Complex.I + (β j + Real.pi * Complex.I) + 2 * Complex.I * ↑u) / 2 =
        (β i + β j + 2 * Complex.I * ↑u) / 2 + Real.pi * Complex.I by ring,
      show (β i + Real.pi * Complex.I + (β j + Real.pi * Complex.I) - 2 * Complex.I * ↑u) / 2 =
        (β i + β j - 2 * Complex.I * ↑u) / 2 + Real.pi * Complex.I by ring,
      sinh_add_pi_mul_I, sinh_add_pi_mul_I, neg_div_neg_eq]
  dsimp only
  rw [hlhs, betheBoundary_iPiLine, betheBoundary_iPiLine, Finset.prod_congr rfl fun j _ ↦ hsc j]

/-- Duality transformation `(m₀, φ_{L,R}, β_i) ↦ (-m₀, φ_{L,R} + π, β_i + iπ)` preserves the
Bethe equations (`PRB.tex:607`). -/
theorem satisfiesBetheEq_duality (origSector coshBoundary : Bool) {N : ℕ} (m₀ L u φL φR : ℝ)
    (β : Fin N → ℂ) :
    SatisfiesBetheEq origSector coshBoundary (-m₀) L u (φL + Real.pi) (φR + Real.pi)
        (fun i ↦ β i + Real.pi * Complex.I) ↔
      SatisfiesBetheEq origSector coshBoundary m₀ L u φL φR β :=
  (satisfiesBetheEq_shift_phi_pi origSector coshBoundary (-m₀) L u φL φR _).trans (by
    simpa using satisfiesBetheEq_neg_mass_shift_rapidity origSector (!coshBoundary) m₀ L u φL φR β)

/-- Charge-conjugation transformation `(φ_L, φ_R) ↦ (-φ_L, -φ_R)` swaps `origSector`
(`BEMT ↔ BEMTCC` and `BEMTtr ↔ BEMTcctr`, `PRB.tex:573–590`). -/
theorem satisfiesBetheEq_chargeConj (origSector coshBoundary : Bool) {N : ℕ} (m₀ L u φL φR : ℝ)
    (β : Fin N → ℂ) :
    SatisfiesBetheEq origSector coshBoundary m₀ L u (-φL) (-φR) β ↔
      SatisfiesBetheEq (!origSector) coshBoundary m₀ L u φL φR β := by
  refine forall_congr' fun i ↦ ?_; cases origSector <;> simp [Complex.ofReal_neg]

/-- Close boundary strings `β_± = ±i(u - φ_b) + iπ` hit a pole (`β_+`) and zero (`β_-`) of the
`BEMTCC` boundary factor while `|exp (2im₀L sinh β_±)| = exp (±2m₀L sin(u - φ_b))` tends to
`+∞` (resp. `0`) as `L → +∞` (`PRB.tex:883`). -/
theorem boundaryString_pole_zero {m₀ u φb : ℝ} (hm₀ : 0 < m₀) (hlo : 0 < u - φb)
    (hhi : u - φb < Real.pi) :
    let βp : ℂ := Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I
    let βm : ℂ := -Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I
    Complex.cosh ((βp + Complex.I * (φb : ℂ) - Complex.I * (u : ℂ)) / 2) = 0 ∧
    Complex.cosh ((βm - Complex.I * (φb : ℂ) + Complex.I * (u : ℂ)) / 2) = 0 ∧
    (∀ L : ℝ, ‖Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh βp)‖ =
      Real.exp (2 * m₀ * L * Real.sin (u - φb))) ∧
    (∀ L : ℝ, ‖Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh βm)‖ =
      Real.exp (-2 * m₀ * L * Real.sin (u - φb))) ∧
    Filter.Tendsto (fun L : ℝ ↦
      ‖Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh βp)‖)
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun L : ℝ ↦
      ‖Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * Complex.sinh βm)‖)
      Filter.atTop (𝓝 0) := by
  dsimp only
  have hpi2 : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hs_p : Complex.sinh (Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I) =
      -Complex.I * (Real.sin (u - φb) : ℂ) := by
    rw [sinh_add_pi_mul_I, mul_comm Complex.I, Complex.sinh_mul_I, ← Complex.ofReal_sin]; ring
  have hs_m : Complex.sinh (-Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I) =
      Complex.I * (Real.sin (u - φb) : ℂ) := by
    rw [sinh_add_pi_mul_I, show -Complex.I * ((u - φb : ℝ) : ℂ) =
        ((-(u - φb) : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_neg]; ring,
      Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_neg, Complex.ofReal_neg]; ring
  have hnorm_p (L : ℝ) : ‖Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) *
      Complex.sinh (Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I))‖ =
      Real.exp (2 * m₀ * L * Real.sin (u - φb)) := by
    rw [hs_p, show 2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * (-Complex.I * (Real.sin (u - φb) : ℂ)) =
        ((2 * m₀ * L * Real.sin (u - φb) : ℝ) : ℂ) by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination -(2 * (m₀ : ℂ) * (L : ℂ) * (Real.sin (u - φb) : ℂ)) * Complex.I_sq,
      Complex.norm_exp_ofReal]
  have hnorm_m (L : ℝ) : ‖Complex.exp (2 * Complex.I * (m₀ : ℂ) * (L : ℂ) *
      Complex.sinh (-Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I))‖ =
      Real.exp (-2 * m₀ * L * Real.sin (u - φb)) := by
    rw [hs_m, show 2 * Complex.I * (m₀ : ℂ) * (L : ℂ) * (Complex.I * (Real.sin (u - φb) : ℂ)) =
        ((-2 * m₀ * L * Real.sin (u - φb) : ℝ) : ℂ) by
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      linear_combination (2 * (m₀ : ℂ) * (L : ℂ) * (Real.sin (u - φb) : ℂ)) * Complex.I_sq,
      Complex.norm_exp_ofReal]
  have hc_pos : 0 < 2 * m₀ * Real.sin (u - φb) :=
    mul_pos (mul_pos two_pos hm₀) (Real.sin_pos_of_pos_of_lt_pi hlo hhi)
  refine ⟨by rw [show (Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I +
      Complex.I * (φb : ℂ) - Complex.I * (u : ℂ)) / 2 =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]; ring, hpi2],
    by rw [show (-Complex.I * ((u - φb : ℝ) : ℂ) + Real.pi * Complex.I -
      Complex.I * (φb : ℂ) + Complex.I * (u : ℂ)) / 2 =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]; ring, hpi2],
    hnorm_p, hnorm_m, ?_, ?_⟩
  · simp_rw [hnorm_p]
    exact Real.tendsto_exp_atTop.comp
      ((Filter.tendsto_id.const_mul_atTop hc_pos).congr fun _ ↦ by dsimp; ring)
  · simp_rw [hnorm_m]
    exact Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)).congr fun _ ↦ by
        dsimp; ring)

/-- Adding a close boundary string `β_b = σi(u - φ_b) + iπ` (`σ = ±1`) to `β_i = α_i + iπ`
turns `betheScatteringFactor u β_i β_b` into the `(u + φ_b)` and `(3u - φ_b)` boundary-string
factors of Eq. (\ref{gsdenbs}) (`PRB.tex:886`). -/
theorem closeBoundaryString_scattering (u φb αi σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    let βb : ℂ := σ * Complex.I * (u - φb) + Real.pi * Complex.I
    betheScatteringFactor u (αi + Real.pi * Complex.I) βb =
      (Complex.sinh ((αi + Complex.I * (u + φb)) / 2) /
          Complex.sinh ((αi - Complex.I * (u + φb)) / 2)) *
        (Complex.sinh ((αi + Complex.I * (3 * u - φb)) / 2) /
          Complex.sinh ((αi - Complex.I * (3 * u - φb)) / 2)) := by
  dsimp only; rw [betheScatteringFactor_def]
  rcases hσ with rfl | rfl
  · rw [show (αi + Real.pi * Complex.I - (1 * Complex.I * (u - φb) + Real.pi * Complex.I) +
        2 * Complex.I * u) / 2 = (αi + Complex.I * (u + φb)) / 2 by ring,
      show (αi + Real.pi * Complex.I - (1 * Complex.I * (u - φb) + Real.pi * Complex.I) -
        2 * Complex.I * u) / 2 = (αi - Complex.I * (3 * u - φb)) / 2 by ring,
      show (αi + Real.pi * Complex.I + (1 * Complex.I * (u - φb) + Real.pi * Complex.I) +
        2 * Complex.I * u) / 2 = (αi + Complex.I * (3 * u - φb)) / 2 + Real.pi * Complex.I by ring,
      show (αi + Real.pi * Complex.I + (1 * Complex.I * (u - φb) + Real.pi * Complex.I) -
        2 * Complex.I * u) / 2 = (αi - Complex.I * (u + φb)) / 2 + Real.pi * Complex.I by ring]
    simp only [sinh_add_pi_mul_I, neg_div_neg_eq]; ring
  · rw [show (αi + Real.pi * Complex.I - (-1 * Complex.I * (u - φb) + Real.pi * Complex.I) +
        2 * Complex.I * u) / 2 = (αi + Complex.I * (3 * u - φb)) / 2 by ring,
      show (αi + Real.pi * Complex.I - (-1 * Complex.I * (u - φb) + Real.pi * Complex.I) -
        2 * Complex.I * u) / 2 = (αi - Complex.I * (u + φb)) / 2 by ring,
      show (αi + Real.pi * Complex.I + (-1 * Complex.I * (u - φb) + Real.pi * Complex.I) +
        2 * Complex.I * u) / 2 = (αi + Complex.I * (u + φb)) / 2 + Real.pi * Complex.I by ring,
      show (αi + Real.pi * Complex.I + (-1 * Complex.I * (u - φb) + Real.pi * Complex.I) -
        2 * Complex.I * u) / 2 = (αi - Complex.I * (3 * u - φb)) / 2 + Real.pi * Complex.I by ring]
    simp only [sinh_add_pi_mul_I, neg_div_neg_eq]; ring

/-- Phase quotient `q(y, t) = sinh ((t + i y) / 2) / sinh ((t - i y) / 2)` from
`φ(x, y) = i log q(y, x)` (`PRB.tex:619`). -/
def sinhPhaseQuot (y t : ℝ) : ℂ :=
  Complex.sinh (((t : ℂ) + Complex.I * (y : ℂ)) / 2) /
    Complex.sinh (((t : ℂ) - Complex.I * (y : ℂ)) / 2)

/-- Unfolding lemma for `sinhPhaseQuot`. -/
theorem sinhPhaseQuot_def (y t : ℝ) : sinhPhaseQuot y t =
    Complex.sinh (((t : ℂ) + Complex.I * (y : ℂ)) / 2) /
      Complex.sinh (((t : ℂ) - Complex.I * (y : ℂ)) / 2) := by rfl

private lemma sinh_half_re_im (x y : ℝ) :
    (Complex.sinh (((x : ℂ) + Complex.I * (y : ℂ)) / 2)).re =
      Real.sinh (x / 2) * Real.cos (y / 2) ∧
    (Complex.sinh (((x : ℂ) + Complex.I * (y : ℂ)) / 2)).im =
      Real.cosh (x / 2) * Real.sin (y / 2) := by
  rw [show ((x : ℂ) + Complex.I * (y : ℂ)) / 2 =
      ((x / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
    Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  exact ⟨by ring, by ring⟩

private lemma sinh_half_ne_zero {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) (x : ℝ) :
    Complex.sinh (((x : ℂ) + Complex.I * (y : ℂ)) / 2) ≠ 0 ∧
    Complex.sinh (((x : ℂ) - Complex.I * (y : ℂ)) / 2) ≠ 0 := by
  have hpos : 0 < Real.cosh (x / 2) * Real.sin (y / 2) :=
    mul_pos (Real.cosh_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  refine ⟨fun h ↦ hpos.ne' (by simpa [(sinh_half_re_im x y).2] using congrArg Complex.im h),
    fun h ↦ hpos.ne' ?_⟩
  have him := congrArg Complex.im h
  rw [show ((x : ℂ) - Complex.I * (y : ℂ)) / 2 =
    ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) / 2 by rw [Complex.ofReal_neg]; ring,
    (sinh_half_re_im x (-y)).2, neg_div, Real.sin_neg, Complex.zero_im] at him
  linarith

private lemma hasDerivAt_sinhPhaseQuot {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) (x : ℝ) :
    HasDerivAt (sinhPhaseQuot y)
      ((-Complex.I * Complex.sin (y : ℂ) / 2) /
        (Complex.sinh (((x : ℂ) - Complex.I * (y : ℂ)) / 2)) ^ 2) x := by
  have hca : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + Complex.I * (y : ℂ)) / 2) (1 / 2) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt.add_const (Complex.I * (y : ℂ))).div_const (2 : ℂ)
  have hcb : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - Complex.I * (y : ℂ)) / 2) (1 / 2) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt.sub_const (Complex.I * (y : ℂ))).div_const (2 : ℂ)
  have ha : HasDerivAt (fun t : ℝ ↦ Complex.sinh (((t : ℂ) + Complex.I * (y : ℂ)) / 2))
      (Complex.cosh (((x : ℂ) + Complex.I * (y : ℂ)) / 2) * (1 / 2)) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using (Complex.hasDerivAt_sinh _).scomp x hca
  have hb : HasDerivAt (fun t : ℝ ↦ Complex.sinh (((t : ℂ) - Complex.I * (y : ℂ)) / 2))
      (Complex.cosh (((x : ℂ) - Complex.I * (y : ℂ)) / 2) * (1 / 2)) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using (Complex.hasDerivAt_sinh _).scomp x hcb
  refine (ha.div hb (sinh_half_ne_zero hy0 hy2 x).2).congr_deriv ?_
  have hsub := Complex.sinh_sub (((x : ℂ) - Complex.I * (y : ℂ)) / 2)
    (((x : ℂ) + Complex.I * (y : ℂ)) / 2)
  rw [show ((x : ℂ) - Complex.I * (y : ℂ)) / 2 - ((x : ℂ) + Complex.I * (y : ℂ)) / 2 =
      -((y : ℂ) * Complex.I) by ring, Complex.sinh_neg, Complex.sinh_mul_I] at hsub
  congr 1; linear_combination -hsub / 2

/-- Exact logarithmic derivative identity `i * q'(y, x) / q(y, x) = K_y(x)` (`PRB.tex:634`) for
all `x : ℝ` and `0 < y < 2π`. -/
theorem sinhPhaseQuot_logDeriv {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) (x : ℝ) :
    Complex.I * (deriv (sinhPhaseQuot y) x / sinhPhaseQuot y x) =
      (Fourier.hyperbolicPoissonKernel y x : ℂ) := by
  obtain ⟨hna, hnb⟩ := sinh_half_ne_zero hy0 hy2 x
  have hden : Real.cosh x - Real.cos y ≠ 0 := by
    have := Fourier.cos_lt_one_of_mem_Ioo hy0 hy2; linarith [Real.one_le_cosh x]
  set sa := Complex.sinh (((x : ℂ) + Complex.I * (y : ℂ)) / 2)
  set sb := Complex.sinh (((x : ℂ) - Complex.I * (y : ℂ)) / 2)
  have hprod : ((Real.cosh x - Real.cos y : ℝ) : ℂ) = 2 * sa * sb := by
    have hadd := Complex.cosh_add (((x : ℂ) + Complex.I * (y : ℂ)) / 2)
      (((x : ℂ) - Complex.I * (y : ℂ)) / 2)
    have hsub := Complex.cosh_sub (((x : ℂ) + Complex.I * (y : ℂ)) / 2)
      (((x : ℂ) - Complex.I * (y : ℂ)) / 2)
    rw [show ((x : ℂ) + Complex.I * (y : ℂ)) / 2 + ((x : ℂ) - Complex.I * (y : ℂ)) / 2 =
        (x : ℂ) by ring, ← Complex.ofReal_cosh] at hadd
    rw [show ((x : ℂ) + Complex.I * (y : ℂ)) / 2 - ((x : ℂ) - Complex.I * (y : ℂ)) / 2 =
        (y : ℂ) * Complex.I by ring, Complex.cosh_mul_I, ← Complex.ofReal_cos] at hsub
    rw [Complex.ofReal_sub]; linear_combination hadd - hsub
  rw [(hasDerivAt_sinhPhaseQuot hy0 hy2 x).deriv, sinhPhaseQuot_def,
    Fourier.hyperbolicPoissonKernel_def, Complex.ofReal_div, Complex.ofReal_sin]
  have h1 : Complex.I * (-Complex.I * Complex.sin (y : ℂ) / 2 / sb ^ 2 / (sa / sb)) =
      Complex.sin (y : ℂ) / (2 * sa * sb) := by
    field_simp [hna, hnb]
    ring_nf; simp [Complex.I_sq]
  exact h1.trans (by rw [← hprod])

/-- Shifted kernel log-derivative identity `y ↦ y + π` giving `hyperbolicAltKernel y x` for
`-π < y < π` (`PRB.tex:634`). -/
theorem sinhPhaseQuot_shift_pi_logDeriv {y : ℝ} (hlo : -Real.pi < y) (hhi : y < Real.pi)
    (x : ℝ) :
    Complex.I * (deriv (sinhPhaseQuot (y + Real.pi)) x / sinhPhaseQuot (y + Real.pi) x) =
      (Fourier.hyperbolicAltKernel y x : ℂ) := by
  rw [sinhPhaseQuot_logDeriv (by linarith) (by linarith) x,
    Fourier.hyperbolicPoissonKernel_def, Fourier.hyperbolicAltKernel_def,
    Real.sin_add_pi, Real.cos_add_pi]
  congr 1; ring

/-- Actual complex-logarithm derivative `i * d/dt log(q(y, t))|_x = K_y(x)` for `0 < y < 2π`
and `x ≠ 0` (avoiding the branch cut at `x = 0` when `y ≠ π`). -/
theorem sinhPhaseQuot_deriv_log {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) {x : ℝ}
    (hx : x ≠ 0) :
    Complex.I * deriv (fun t : ℝ ↦ Complex.log (sinhPhaseQuot y t)) x =
      (Fourier.hyperbolicPoissonKernel y x : ℂ) := by
  by_cases hy : y = Real.pi
  · subst hy
    have hconst (t : ℝ) : sinhPhaseQuot Real.pi t = -1 := by
      rw [sinhPhaseQuot_def, show ((t : ℂ) + Complex.I * (Real.pi : ℂ)) / 2 =
          ((t / 2 : ℝ) : ℂ) + Complex.I * (Real.pi / 2 : ℂ) by
        simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
        show ((t : ℂ) - Complex.I * (Real.pi : ℂ)) / 2 =
          ((t / 2 : ℝ) : ℂ) - Complex.I * (Real.pi / 2 : ℂ) by
        simp only [Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
        sinh_add_pi_div_two_mul_I, sinh_sub_pi_div_two_mul_I, neg_mul, div_neg,
        mul_div_mul_left _ _ Complex.I_ne_zero]
      have hc : Complex.cosh ((t / 2 : ℝ) : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
      rw [div_self hc]
    simp [hconst, Fourier.hyperbolicPoissonKernel_pi]
  · set z := Complex.sinh (((x : ℂ) + Complex.I * (y : ℂ)) / 2)
    set w := Complex.sinh (((x : ℂ) - Complex.I * (y : ℂ)) / 2)
    have hcos : Real.cos (y / 2) ≠ 0 := fun hc ↦ hy (by
      have h := Real.strictAntiOn_cos.injOn ⟨by linarith, by linarith⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (hc.trans Real.cos_pi_div_two.symm)
      linarith)
    have hzw := sinh_half_re_im x y
    have hzw' : w.re = Real.sinh (x / 2) * Real.cos (y / 2) ∧
        w.im = -(Real.cosh (x / 2) * Real.sin (y / 2)) := by
      have h := sinh_half_re_im x (-y)
      rw [show ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) / 2 =
        ((x : ℂ) - Complex.I * (y : ℂ)) / 2 by rw [Complex.ofReal_neg]; ring,
        neg_div, Real.cos_neg, Real.sin_neg] at h
      simpa [w, mul_neg] using h
    have hre : z.re ≠ 0 := by
      rw [hzw.1]; exact mul_ne_zero (Real.sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)) hcos
    have him : z.im ≠ 0 := by
      rw [hzw.2]; exact mul_ne_zero (Real.cosh_pos _).ne'
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have hslit : sinhPhaseQuot y x ∈ Complex.slitPlane := Or.inr <| by
      rw [sinhPhaseQuot_def, Complex.div_im]
      change z.im * w.re / Complex.normSq w - z.re * w.im / Complex.normSq w ≠ 0
      rw [← sub_div, hzw'.1, hzw'.2, hzw.1, hzw.2,
        show Real.cosh (x / 2) * Real.sin (y / 2) * (Real.sinh (x / 2) * Real.cos (y / 2)) -
          Real.sinh (x / 2) * Real.cos (y / 2) * -(Real.cosh (x / 2) * Real.sin (y / 2)) =
          2 * z.re * z.im by rw [hzw.1, hzw.2]; ring]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hre) him)
        (Complex.normSq_pos.mpr (sinh_half_ne_zero hy0 hy2 x).2).ne'
    have hd := ((Complex.hasDerivAt_log hslit).scomp x (hasDerivAt_sinhPhaseQuot hy0 hy2 x)).deriv
    dsimp only [Function.comp_def] at hd; simp only [smul_eq_mul] at hd
    rw [hd, show ((-Complex.I * Complex.sin (y : ℂ) / 2) /
          (Complex.sinh (((x : ℂ) - Complex.I * (y : ℂ)) / 2)) ^ 2) * (sinhPhaseQuot y x)⁻¹ =
        deriv (sinhPhaseQuot y) x / sinhPhaseQuot y x by
      rw [(hasDerivAt_sinhPhaseQuot hy0 hy2 x).deriv]; ring]
    exact sinhPhaseQuot_logDeriv hy0 hy2 x

end Papers.arxiv_2506_19771

end
