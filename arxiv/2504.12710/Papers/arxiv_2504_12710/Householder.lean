module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Yang, Lihao Xu, Guojing Tian,
   Xiaoming Sun, "Quantum circuit synthesis with qudit phase gadget method", arXiv:2504.12710,
   https://arxiv.org/abs/2504.12710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12710.LowerBound
public import Papers.arxiv_2504_12710.StatePrep

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Quantum Householder Reflections and General Qudit Unitary Synthesis (Section 4.2, Lemmas 4–5)

This module formalizes Section 4.2 of arXiv:2504.12710: quantum Householder reflections
`M(v; φ) = I + (e^{iφ} - 1) |v⟩⟨v|`, Bullock–O'Leary–Brennen's constructive decomposition of any
`N × N` unitary into `N` QHRs (Lemma 4), general `n`-qudit unitary synthesis via `2 d^n` state
preparation circuits and `d^n` diagonal unitaries (Lemma 5, in both uniform and fixed-`d` forms
as well as the connectivity-restricted variant), and intended-domain non-vacuity witnesses for all
headline theorems of the paper.

## Main definitions

* `qhr` — quantum Householder reflection `M(v; φ) = I + (e^{iφ} - 1) |v⟩⟨v|` as an element of
  `Matrix.unitaryGroup α ℂ` for any unit vector `v : EuclideanSpace ℂ α`.

## Main results

* `qhr_eq_conj_statePrep` — `M(v; φ) = S_v (I + (e^{iφ} - 1) |x₀⟩⟨x₀|) S_v⁻¹` whenever
  `S_v |x₀⟩ = v`.
* `lemma4_unitary_eq_prod_qhr` — Lemma 4 (`main.tex:648-650`): every `N × N` unitary `U`
  decomposes as a product `M(v₁; φ₁) ⋯ M(v_N; φ_N)` of `N` QHRs.
* `lemma4_quditUnitary_eq_prod_qhr` — specialization to `n`-qudit unitaries (`d^n` QHRs).
* `lemma5_unitary_synthesis` / `lemma5_unitary_synthesis_uniform` /
  `lemma5_unitary_synthesis_fixed_d` — Lemma 5 (`main.tex:654-656`): general `n`-qudit unitary
  synthesis with `m` clean ancillas.
* `connectivity_unitary_synthesis` — connectivity-restricted general `n`-qudit unitary synthesis
  on any connected interaction graph `G` with `O(d^(2n - 1) log d)` nearest-neighbor gates.
* `witness_intended_domain_nonvacuity` — non-degenerate intended-domain witness (`d = 3`, `n = 2`,
  connected graph `P₂`, nontrivial unitaries and state) confirming all headline theorems are
  non-vacuous.
-/

namespace Papers.arxiv_2504_12710

open scoped BigOperators Matrix ComplexConjugate

public section

/-! ### 1. Quantum Householder Reflections `M(v; φ)` -/

/-- Quantum Householder reflection `M(v; φ) = I + (e^{iφ} - 1) |v⟩⟨v|` on a finite-dimensional
complex Hilbert space `EuclideanSpace ℂ α`, for any unit vector `v` (`‖v‖ = 1`) and real angle
`φ : ℝ`. -/
noncomputable def qhr {α : Type*} [Fintype α] [DecidableEq α]
    (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) (φ : ℝ) : Matrix.unitaryGroup α ℂ :=
  ⟨1 + (Complex.exp (Complex.I * (φ : ℂ)) - 1) •
      Matrix.of (fun i j ↦ v.ofLp i * starRingEnd ℂ (v.ofLp j)), by
    let P : Matrix α α ℂ := Matrix.of fun i j ↦ v.ofLp i * starRingEnd ℂ (v.ofLp j)
    let c : ℂ := Complex.exp (Complex.I * (φ : ℂ)) - 1
    have hP_herm : star P = P := by
      ext i j
      simp only [P, Matrix.star_apply, Matrix.of_apply, RCLike.star_def, map_mul,
        starRingEnd_self_apply]
      ring
    have hnorm_sum : ∑ k : α, starRingEnd ℂ (v.ofLp k) * v.ofLp k = (1 : ℂ) := by
      have h1 : ∀ k : α, starRingEnd ℂ (v.ofLp k) * v.ofLp k = ((‖v.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
        intro k
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum]
      have hsq : ∑ k : α, ‖v.ofLp k‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq v
        rw [hv, one_pow] at h
        simpa only [Real.norm_eq_abs, sq_abs] using h.symm
      rw [hsq, Complex.ofReal_one]
    have hP_idem : P * P = P := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.of_apply]
      have hfac : ∑ k : α, v.ofLp i * starRingEnd ℂ (v.ofLp k) *
          (v.ofLp k * starRingEnd ℂ (v.ofLp j)) =
          (v.ofLp i * starRingEnd ℂ (v.ofLp j)) *
            ∑ k : α, starRingEnd ℂ (v.ofLp k) * v.ofLp k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfac, hnorm_sum, mul_one]
    have hc_star : starRingEnd ℂ c = Complex.exp (-(Complex.I * (φ : ℂ))) - 1 := by
      simp only [c, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      congr 2; ring
    have hc_eq : c + starRingEnd ℂ c + c * starRingEnd ℂ c = 0 := by
      rw [hc_star]
      have hmul : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      dsimp only [c]
      linear_combination hmul
    rw [Matrix.mem_unitaryGroup_iff]
    change (1 + c • P) * star (1 + c • P) = 1
    rw [star_add, star_one, star_smul, hP_herm]
    have hexp : (1 + c • P) * (1 + star c • P) =
        1 + (c + star c + c * star c) • P := by
      calc (1 + c • P) * (1 + star c • P)
          = 1 * 1 + 1 * (star c • P) + (c • P) * 1 + (c • P) * (star c • P) := by
              rw [add_mul, mul_add, mul_add]; abel
        _ = 1 + star c • P + c • P + (c * star c) • (P * P) := by
              rw [one_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = 1 + (c + star c + c * star c) • P := by
              rw [hP_idem, add_smul, add_smul]; abel
    rw [hexp]
    have hc0 : c + star c + c * star c = 0 := hc_eq
    rw [hc0, zero_smul, add_zero]⟩

theorem qhr_apply {α : Type*} [Fintype α] [DecidableEq α]
    (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) (φ : ℝ) (i j : α) :
    (qhr v hv φ : Matrix α α ℂ) i j =
      (if i = j then 1 else 0) +
        (Complex.exp (Complex.I * (φ : ℂ)) - 1) * (v.ofLp i * starRingEnd ℂ (v.ofLp j)) := by
  simp only [qhr, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]

theorem qhr_zero {α : Type*} [Fintype α] [DecidableEq α]
    (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) : qhr v hv 0 = 1 := by
  ext i j
  rw [qhr_apply]
  simp [Matrix.one_apply]

theorem unitaryEquiv_qhr_apply {α : Type*} [Fintype α] [DecidableEq α]
    (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) (φ : ℝ) (w : EuclideanSpace ℂ α) :
    Cslib.Quantum.unitaryEquiv (qhr v hv φ) w =
      w + ((Complex.exp (Complex.I * (φ : ℂ)) - 1) *
        ∑ j : α, starRingEnd ℂ (v.ofLp j) * w.ofLp j) • v := by
  ext i
  simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct, qhr_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Conjugation identity (`main.tex:652`)**:
If `S |x₀⟩ = v`, then `M(v; φ) = S · diag(e^{iφ δ_{x,x₀}}) · S⁻¹`. -/
theorem qhr_eq_conj_statePrep {α : Type*} [Fintype α] [DecidableEq α]
    (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) (φ : ℝ)
    (x₀ : α) (S : Matrix.unitaryGroup α ℂ)
    (hS : Cslib.Quantum.unitaryEquiv S (Cslib.Quantum.ket x₀) = v) :
    qhr v hv φ = S * diagUnitary (fun x : α ↦ if x = x₀ then φ else 0) * S⁻¹ := by
  have hScol : ∀ i : α, (S : Matrix α α ℂ) i x₀ = v.ofLp i := fun i ↦ by
    have hi := congrArg (fun u : EuclideanSpace ℂ α ↦ u.ofLp i) hS
    simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
      Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] using hi
  have hSinv_eq : ((S⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) = star (S : Matrix α α ℂ) := rfl
  have hSinv_row : ∀ j : α,
      ((S⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) x₀ j = starRingEnd ℂ (v.ofLp j) := by
    intro j
    rw [hSinv_eq, Matrix.star_apply, RCLike.star_def, hScol j]
  have hSSinv : (S : Matrix α α ℂ) * ((S⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) = 1 := by
    rw [hSinv_eq]
    exact Matrix.mem_unitaryGroup_iff.mp S.2
  ext i j
  rw [qhr_apply]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, diagUnitary_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsplit : ∀ k : α,
      (S : Matrix α α ℂ) i k * Complex.exp (Complex.I * ((if k = x₀ then φ else 0 : ℝ) : ℂ)) *
        ((S⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) k j =
      (S : Matrix α α ℂ) i k * ((S⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) k j +
        if k = x₀ then
          (Complex.exp (Complex.I * (φ : ℂ)) - 1) *
            ((S : Matrix α α ℂ) i x₀ * ((S⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) x₀ j)
        else 0 := by
    intro k
    by_cases hk : k = x₀
    · subst hk; simp; ring
    · simp [hk]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hScol i, hSinv_row j]
  have h1 : ∑ k : α, (S : Matrix α α ℂ) i k *
      ((S⁻¹ : Matrix.unitaryGroup α ℂ) : Matrix α α ℂ) k j =
      if i = j then 1 else 0 := by
    have hij := congrFun (congrFun hSSinv i) j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hij
  rw [h1]

/-! ### 2. Lemma 4: Decomposition of Any `N × N` Unitary into `N` QHRs (Bullock et al. §3.B) -/

/-- Any unit vector `u : EuclideanSpace ℂ (Fin (N + 1))` is the image of `|0⟩` under a single
quantum Householder reflection `M(v; φ)`. -/
theorem exists_qhr_map_ket_zero {N : ℕ} (u : EuclideanSpace ℂ (Fin (N + 1))) (hu : ‖u‖ = 1) :
    ∃ (v : EuclideanSpace ℂ (Fin (N + 1))) (hv : ‖v‖ = 1) (φ : ℝ),
      Cslib.Quantum.unitaryEquiv (qhr v hv φ) (Cslib.Quantum.ket 0) = u := by
  let e₀ : EuclideanSpace ℂ (Fin (N + 1)) := Cslib.Quantum.ket 0
  have he₀_norm : ‖e₀‖ = 1 := Cslib.Quantum.norm_ket 0
  by_cases hue : u = e₀
  · refine ⟨e₀, he₀_norm, 0, ?_⟩
    rw [qhr_zero, Cslib.Quantum.unitaryEquiv_one, hue]
  · let w : EuclideanSpace ℂ (Fin (N + 1)) := u - e₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hue
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_norm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_norm_pos.ne'
    let v : EuclideanSpace ℂ (Fin (N + 1)) := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
        inv_mul_cancel₀ hw_norm_pos.ne']
    let z : ℂ := u.ofLp 0
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      apply hue
      have hsq_u : ∑ i : Fin (N + 1), ‖u.ofLp i‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u
        rw [hu, one_pow] at h
        simpa only [Real.norm_eq_abs, sq_abs] using h.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))] at hsq_u
      have hz_norm : ‖u.ofLp 0‖ ^ 2 = 1 := by change ‖z‖ ^ 2 = 1; rw [hz1]; norm_num
      have hrest0 : ∑ i ∈ Finset.univ.erase (0 : Fin (N + 1)), ‖u.ofLp i‖ ^ 2 = 0 := by linarith
      have hall0 : ∀ i ∈ Finset.univ.erase (0 : Fin (N + 1)), ‖u.ofLp i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hrest0
      ext i
      by_cases hi : i = 0
      · subst hi; simpa [e₀, Cslib.Quantum.ket_apply] using hz1
      · have h0 := hall0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        have hu0 : u.ofLp i = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u.ofLp i)])
        simp [e₀, Cslib.Quantum.ket_apply, hi, hu0]
    have hstar_ne : starRingEnd ℂ z - 1 ≠ 0 := by
      intro h
      have h' : starRingEnd ℂ (z - 1) = 0 := by simpa using h
      exact hz_ne_one (sub_eq_zero.mp ((map_eq_zero (starRingEnd ℂ)).mp h'))
    let ζ : ℂ := -(z - 1) / (starRingEnd ℂ z - 1)
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      rw [norm_div, norm_neg]
      have hceq : ‖starRingEnd ℂ z - 1‖ = ‖z - 1‖ := by
        rw [show starRingEnd ℂ z - 1 = starRingEnd ℂ (z - 1) by simp, Complex.norm_conj]
      rw [hceq, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz_ne_one))]
    let φ : ℝ := ζ.arg
    have hexp_φ : Complex.exp (Complex.I * (φ : ℂ)) = ζ := by
      rw [mul_comm]
      have h := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ_norm, Complex.ofReal_one, one_mul] at h
      exact h
    -- Compute `‖w‖^2 = 2 - 2 Re z = -((z - 1) + (star z - 1))`.
    have hw_sq : ((‖w‖ ^ 2 : ℝ) : ℂ) = -((z - 1) + (starRingEnd ℂ z - 1)) := by
      have hsq_u : ∑ i : Fin (N + 1), ‖u.ofLp i‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u
        rw [hu, one_pow] at h
        simpa only [Real.norm_eq_abs, sq_abs] using h.symm
      have hsq_w : ‖w‖ ^ 2 = ∑ i : Fin (N + 1), ‖w.ofLp i‖ ^ 2 := by
        have h := EuclideanSpace.norm_sq_eq w
        simpa only [Real.norm_eq_abs, sq_abs] using h
      have hsplit_w : ∑ i : Fin (N + 1), ‖w.ofLp i‖ ^ 2 =
          ‖z - 1‖ ^ 2 + ∑ i ∈ Finset.univ.erase (0 : Fin (N + 1)), ‖u.ofLp i‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp only [w, e₀, WithLp.ofLp_sub, Pi.sub_apply, Cslib.Quantum.ket_apply, hne,
          ↓reduceIte, sub_zero]
      have hsplit_u : ∑ i ∈ Finset.univ.erase (0 : Fin (N + 1)), ‖u.ofLp i‖ ^ 2 =
          1 - ‖z‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))] at hsq_u
        linarith
      have hreal : (‖w‖ ^ 2 : ℝ) = ‖z - 1‖ ^ 2 + (1 - ‖z‖ ^ 2) := by
        rw [hsq_w, hsplit_w, hsplit_u]
      have hrealC : ((‖w‖ ^ 2 : ℝ) : ℂ) =
          ((‖z - 1‖ ^ 2 : ℝ) : ℂ) + (1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
        exact_mod_cast hreal
      rw [hrealC, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj, ← Complex.mul_conj]
      simp only [map_sub, map_one]
      ring
    refine ⟨v, hv_norm, φ, ?_⟩
    rw [unitaryEquiv_qhr_apply, hexp_φ]
    have hinner : ∑ j : Fin (N + 1), starRingEnd ℂ (v.ofLp j) * e₀.ofLp j =
        ((‖w‖⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ z - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
      have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
          starRingEnd ℂ (v.ofLp j) * e₀.ofLp j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          simp [e₀, Cslib.Quantum.ket_apply, (Finset.mem_erase.mp hj).1]
      rw [hrest, add_zero]
      simp [v, w, e₀, z, Cslib.Quantum.ket_apply]
    have hζ_sub : ζ - 1 = ((‖w‖ ^ 2 : ℝ) : ℂ) / (starRingEnd ℂ z - 1) := by
      dsimp only [ζ]
      rw [hw_sq]
      field_simp [hstar_ne]
      ring
    have hcoeff : ((ζ - 1) * ∑ j : Fin (N + 1), starRingEnd ℂ (v.ofLp j) * e₀.ofLp j) *
        ((‖w‖⁻¹ : ℝ) : ℂ) = 1 := by
      rw [hinner, hζ_sub]
      push_cast
      field_simp [hstar_ne, hw_norm_ne]
    calc e₀ + ((ζ - 1) * ∑ j : Fin (N + 1), starRingEnd ℂ (v.ofLp j) * e₀.ofLp j) • v
        = e₀ + (((ζ - 1) * ∑ j : Fin (N + 1), starRingEnd ℂ (v.ofLp j) * e₀.ofLp j) *
            ((‖w‖⁻¹ : ℝ) : ℂ)) • w := by
          dsimp only [v]; rw [smul_smul]
      _ = e₀ + (1 : ℂ) • w := by rw [hcoeff]
      _ = u := by simp [w]

/-- **Lemma 4 (`main.tex:648-650`, Bullock et al. §3.B)**:
Every `N × N` unitary matrix `U : Matrix.unitaryGroup (Fin N) ℂ` can be decomposed as an ordered
product `M(v₁; φ₁) M(v₂; φ₂) ⋯ M(v_N; φ_N)` of `N` quantum Householder reflections. -/
theorem lemma4_unitary_eq_prod_qhr : ∀ (N : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ),
    ∃ (vs : Fin N → EuclideanSpace ℂ (Fin N)) (hvs : ∀ k, ‖vs k‖ = 1) (φs : Fin N → ℝ),
      U = (List.finRange N).foldr (fun k acc ↦ qhr (vs k) (hvs k) (φs k) * acc) 1 := by
  intro N
  induction N with
  | zero =>
    intro U
    refine ⟨Fin.elim0, fun k ↦ k.elim0, Fin.elim0, ?_⟩
    ext i; exact i.elim0
  | succ N ih =>
    intro U
    let u₀ : EuclideanSpace ℂ (Fin (N + 1)) := Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket 0)
    have hu₀ : ‖u₀‖ = 1 := by
      dsimp only [u₀]; rw [LinearIsometryEquiv.norm_map, Cslib.Quantum.norm_ket]
    rcases exists_qhr_map_ket_zero u₀ hu₀ with ⟨v₀, hv₀, φ₀, hM₀⟩
    let U' : Matrix.unitaryGroup (Fin (N + 1)) ℂ := (qhr v₀ hv₀ φ₀)⁻¹ * U
    have hU'_col0 : ∀ i : Fin (N + 1),
        (U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) i 0 = if i = 0 then 1 else 0 := by
      have hket : Cslib.Quantum.unitaryEquiv U' (Cslib.Quantum.ket 0) = Cslib.Quantum.ket 0 := by
        dsimp only [U']
        rw [Cslib.Quantum.unitaryEquiv_mul]
        change Cslib.Quantum.unitaryEquiv (qhr v₀ hv₀ φ₀)⁻¹ u₀ = Cslib.Quantum.ket 0
        rw [← hM₀, ← Cslib.Quantum.unitaryEquiv_mul, inv_mul_cancel, Cslib.Quantum.unitaryEquiv_one]
      intro i
      have hi := congrArg (fun x : EuclideanSpace ℂ (Fin (N + 1)) ↦ x.ofLp i) hket
      simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] using hi
    have hU'_row0 : ∀ j : Fin (N + 1),
        (U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j = if j = 0 then 1 else 0 := by
      have hrow : ∑ j : Fin (N + 1),
          ‖(U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j‖ ^ 2 = 1 := by
        have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U'.2) 0) 0
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte,
          RCLike.star_def] at hunit
        have h1 : ∀ j : Fin (N + 1),
            (U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j *
              starRingEnd ℂ ((U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j) =
              ((‖(U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1, ← Complex.ofReal_sum] at hunit
        exact_mod_cast hunit
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))] at hrow
      have h00 : ‖(U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 0‖ ^ 2 = 1 := by
        rw [hU'_col0 0]; norm_num
      have hrest0 : ∑ j ∈ Finset.univ.erase (0 : Fin (N + 1)),
          ‖(U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j‖ ^ 2 = 0 := by
        linarith
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hrest0
      intro j
      by_cases hj : j = 0
      · subst hj; simpa using hU'_col0 0
      · have h0 := hall0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have huj : (U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j = 0 :=
          norm_eq_zero.mp
            (by nlinarith [norm_nonneg ((U' : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) 0 j)])
        simp [hj, huj]
    -- Extract the bottom-right `N × N` unitary block `U_sub`.
    let U_sub : Matrix.unitaryGroup (Fin N) ℂ :=
      ⟨Matrix.of fun i j ↦ (U' : Matrix _ _ ℂ) i.succ j.succ, by
        rw [Matrix.mem_unitaryGroup_iff]
        have hunit := Matrix.mem_unitaryGroup_iff.mp U'.2
        ext i j
        have hij := congrFun (congrFun hunit i.succ) j.succ
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Matrix.of_apply,
          RCLike.star_def, Fin.sum_univ_succ, hU'_col0 i.succ, hU'_col0 j.succ,
          Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add, Fin.succ_inj] at hij ⊢
        exact hij⟩
    rcases ih U_sub with ⟨ws, hws, ψs, hdecomp⟩
    -- Lift each `w_k : EuclideanSpace ℂ (Fin N)` to `Fin (N + 1)` by prepending `0`.
    let padVec : EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin (N + 1)) := fun w ↦
      WithLp.toLp 2 (Fin.cons 0 w.ofLp)
    have hpad_norm : ∀ w : EuclideanSpace ℂ (Fin N), ‖padVec w‖ = ‖w‖ := by
      intro w
      have h1 : ‖padVec w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [padVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          norm_zero, zero_pow two_ne_zero, zero_add]
      nlinarith [norm_nonneg (padVec w), norm_nonneg w]
    -- Block-diagonal lift of an `N × N` unitary to `(N + 1) × (N + 1)`.
    let blkLift : Matrix.unitaryGroup (Fin N) ℂ → Matrix.unitaryGroup (Fin (N + 1)) ℂ := fun A ↦
      ⟨Matrix.of fun i j ↦
        Fin.cases (if j = 0 then 1 else 0)
          (fun i' ↦ Fin.cases 0 (fun j' ↦ (A : Matrix _ _ ℂ) i' j') j) i, by
        rw [Matrix.mem_unitaryGroup_iff]
        have hA := Matrix.mem_unitaryGroup_iff.mp A.2
        ext i j
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Matrix.of_apply,
          RCLike.star_def, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp
          · simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j')]
        · simp [Fin.succ_ne_zero]
        · have hij := congrFun (congrFun hA i') j'
          simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, RCLike.star_def] at hij
          simpa [Fin.succ_inj] using hij⟩
    have hblk_one : blkLift 1 = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases (by simp [blkLift])
          (fun j' ↦ by simp [blkLift, Matrix.one_apply, Fin.succ_ne_zero,
            Ne.symm (Fin.succ_ne_zero j')]) j
      · simp [blkLift, Fin.succ_ne_zero]
      · simp [blkLift, Matrix.one_apply, Fin.succ_inj]
    have hblk_mul : ∀ A B : Matrix.unitaryGroup (Fin N) ℂ,
        blkLift (A * B) = blkLift A * blkLift B := by
      intro A B
      ext i j
      simp only [Submonoid.coe_mul, Matrix.mul_apply, blkLift, Matrix.of_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases (by simp) (fun j' ↦ by simp [Fin.succ_ne_zero]) j
      · simp
      · simp
    have hblk_qhr : ∀ (w : EuclideanSpace ℂ (Fin N)) (hw : ‖w‖ = 1) (φ : ℝ),
        qhr (padVec w) (by rw [hpad_norm, hw]) φ = blkLift (qhr w hw φ) := by
      intro w hw φ
      ext i j
      rw [qhr_apply]
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · refine Fin.cases (by simp [padVec, blkLift])
          (fun j' ↦ by simp [padVec, blkLift, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j')]) j
      · simp [padVec, blkLift, Fin.succ_ne_zero]
      · simp [padVec, blkLift, qhr_apply, Fin.succ_inj]
    have hU'_eq : U' = blkLift U_sub := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · simpa [blkLift] using hU'_row0 j
      · simpa [blkLift, Fin.succ_ne_zero] using hU'_col0 i'.succ
      · simp [blkLift, U_sub]
    let vs : Fin (N + 1) → EuclideanSpace ℂ (Fin (N + 1)) := Fin.cons v₀ (fun k ↦ padVec (ws k))
    have hvs : ∀ k : Fin (N + 1), ‖vs k‖ = 1 :=
      Fin.cases hv₀ fun k ↦ by
        dsimp only [vs]
        rw [Fin.cons_succ, hpad_norm, hws k]
    let φs : Fin (N + 1) → ℝ := Fin.cons φ₀ ψs
    refine ⟨vs, hvs, φs, ?_⟩
    have hq_succ : ∀ k : Fin N,
        qhr (vs k.succ) (hvs k.succ) (φs k.succ) = blkLift (qhr (ws k) (hws k) (ψs k)) := by
      intro k
      rw [← hblk_qhr (ws k) (hws k) (ψs k)]
      ext i j
      simp only [qhr_apply, vs, φs, Fin.cons_succ]
    have hfold_lift : ∀ L : List (Fin N),
        L.foldr (fun (k : Fin N) (acc : Matrix.unitaryGroup (Fin (N + 1)) ℂ) ↦
            qhr (vs k.succ) (hvs k.succ) (φs k.succ) * acc)
          (1 : Matrix.unitaryGroup (Fin (N + 1)) ℂ) =
        blkLift (L.foldr (fun (k : Fin N) (acc : Matrix.unitaryGroup (Fin N) ℂ) ↦
            qhr (ws k) (hws k) (ψs k) * acc) (1 : Matrix.unitaryGroup (Fin N) ℂ)) := by
      intro L; induction L with
      | nil => simp [hblk_one]
      | cons k ks ihk =>
        simp only [List.foldr_cons, ihk, ← hblk_mul, hq_succ k]
    have hfinRange : List.finRange (N + 1) = 0 :: (List.finRange N).map Fin.succ :=
      List.finRange_succ
    rw [hfinRange, List.foldr_cons, List.foldr_map]
    have hq0 : qhr (vs 0) (hvs 0) (φs 0) = qhr v₀ hv₀ φ₀ := by
      ext i j; simp only [qhr_apply, vs, φs, Fin.cons_zero]
    rw [hq0]
    change U = qhr v₀ hv₀ φ₀ *
      (List.finRange N).foldr (fun (k : Fin N) (acc : Matrix.unitaryGroup (Fin (N + 1)) ℂ) ↦
        qhr (vs k.succ) (hvs k.succ) (φs k.succ) * acc)
        (1 : Matrix.unitaryGroup (Fin (N + 1)) ℂ)
    rw [hfold_lift, ← hdecomp, ← hU'_eq]
    dsimp only [U']
    rw [mul_inv_cancel_left]

/-- **Lemma 4 (Qudit-register specialization)**:
Every `n`-qudit unitary `U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ` decomposes as a product of
`d^n` quantum Householder reflections `M(v₁; φ₁) ⋯ M(v_{d^n}; φ_{d^n})`. -/
theorem lemma4_quditUnitary_eq_prod_qhr {d n : ℕ} [NeZero d]
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ) :
    ∃ (vs : Fin (d ^ n) → QuditState d n) (hvs : ∀ k, ‖vs k‖ = 1) (φs : Fin (d ^ n) → ℝ),
      U = (List.finRange (d ^ n)).foldr (fun k acc ↦ qhr (vs k) (hvs k) (φs k) * acc) 1 := by
  have hcard : Fintype.card (Fin n → ZMod d) = d ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  let e : (Fin n → ZMod d) ≃ Fin (d ^ n) :=
    (Fintype.equivFin (Fin n → ZMod d)).trans (finCongr hcard)
  let reindexU : Matrix.unitaryGroup (Fin n → ZMod d) ℂ → Matrix.unitaryGroup (Fin (d ^ n)) ℂ :=
    fun A ↦ ⟨Matrix.reindex e e A.1, by
      rw [Matrix.mem_unitaryGroup_iff]
      have hA := Matrix.mem_unitaryGroup_iff.mp A.2
      ext i j
      have hij := congrFun (congrFun hA (e.symm i)) (e.symm j)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply, RCLike.star_def] at hij ⊢
      exact (Equiv.sum_comp e.symm fun x ↦ (A : Matrix _ _ ℂ) (e.symm i) x *
        starRingEnd ℂ ((A : Matrix _ _ ℂ) (e.symm j) x)).trans (by simpa using hij)⟩
  rcases lemma4_unitary_eq_prod_qhr (d ^ n) (reindexU U) with ⟨ws, hws, φs, hdecomp⟩
  let vs : Fin (d ^ n) → QuditState d n := fun k ↦ WithLp.toLp 2 (fun x ↦ (ws k).ofLp (e x))
  have hvs : ∀ k, ‖vs k‖ = 1 := fun k ↦ by
    have hsq : ‖vs k‖ ^ 2 = ‖ws k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e fun i ↦ ‖(ws k).ofLp i‖ ^ 2
    rw [hws k, one_pow] at hsq
    nlinarith [norm_nonneg (vs k)]
  refine ⟨vs, hvs, φs, ?_⟩
  have hre_one : reindexU 1 = 1 := by
    ext i j; simp [reindexU, Matrix.one_apply]
  have hre_mul : ∀ A B : Matrix.unitaryGroup (Fin n → ZMod d) ℂ,
      reindexU (A * B) = reindexU A * reindexU B := by
    intro A B; ext i j
    simp only [reindexU, Submonoid.coe_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun x ↦ (A : Matrix _ _ ℂ) (e.symm i) x *
      (B : Matrix _ _ ℂ) x (e.symm j)).symm
  have hre_qhr : ∀ k : Fin (d ^ n),
      reindexU (qhr (vs k) (hvs k) (φs k)) = qhr (ws k) (hws k) (φs k) := by
    intro k; ext i j
    simp [reindexU, qhr_apply, vs]
  have hre_fold : ∀ L : List (Fin (d ^ n)),
      reindexU (L.foldr (fun k acc ↦ qhr (vs k) (hvs k) (φs k) * acc) 1) =
      L.foldr (fun k acc ↦ qhr (ws k) (hws k) (φs k) * acc) 1 := by
    intro L; induction L with
    | nil => exact hre_one
    | cons k ks ihk => simp only [List.foldr_cons, hre_mul, hre_qhr, ihk]
  have hre_eq : reindexU U =
      reindexU ((List.finRange (d ^ n)).foldr (fun k acc ↦ qhr (vs k) (hvs k) (φs k) * acc) 1) := by
    rw [hre_fold]; exact hdecomp
  ext y x
  have hxy := congrFun (congrFun (congrArg Subtype.val hre_eq) (e y)) (e x)
  simpa [reindexU] using hxy

/-! ### 3. Lemma 5: General Qudit Unitary Synthesis (Low-Depth & Connectivity-Restricted) -/

/-- **Lemma 5 (Integer Depth/Size Form, Section 4.2)**:
For prime `d`, `1 ≤ n`, and `m : ℕ` clean ancillas, every `n`-qudit unitary `U` is cleanly
implemented by a circuit of `SUM_d` and single-qudit gates with:
* depth `≤ 5120000 * B * d^n * (d^(n - 1) / (n + m)) + 5440000 * d^n * n^2 * B^2`, and
* size `≤ 15000 * B * d^(2 * n - 1)`,
where `B = max 1 (Nat.clog 2 d)`. -/
theorem lemma5_unitary_synthesis {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n) (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C U ∧
      QuditCircuit.depth C ≤
        5120000 * max 1 (Nat.clog 2 d) * d ^ n * (d ^ (n - 1) / (n + m)) +
        5440000 * d ^ n * n ^ 2 * (max 1 (Nat.clog 2 d)) ^ 2 ∧
      QuditCircuit.size C ≤ 15000 * max 1 (Nat.clog 2 d) * d ^ (2 * n - 1) := by
  let B := max 1 (Nat.clog 2 d)
  have hB1 : 1 ≤ B := le_max_left _ _
  rcases lemma4_quditUnitary_eq_prod_qhr U with ⟨vs, hvs, φs, hdecomp⟩
  -- Implement each QHR `M(vs k; φs k) = S_{vs k} · D_{φs k} · S_{vs k}⁻¹`.
  have hqhr : ∀ k : Fin (d ^ n),
      ∃ Ck : QuditCircuit d (n + m),
        ImplementsUnitaryOnData Ck (qhr (vs k) (hvs k) (φs k)) ∧
        QuditCircuit.depth Ck ≤
          5120000 * B * (d ^ (n - 1) / (n + m)) + 5440000 * n ^ 2 * B ^ 2 ∧
        QuditCircuit.size Ck ≤ 15000 * B * d ^ (n - 1) := by
    intro k
    rcases corollary1_statePrep_unitary (m := m) hn (Equiv.refl (Fin n)) (vs k) with
      ⟨CS, hCS_impl, hCS_D, hCS_Z⟩
    let Dφ := diagUnitary (fun x : Fin n → ZMod d ↦ if x = 0 then φs k else 0)
    rcases lowDepth_diagUnitary_synthesis (m := m) hn Dφ (isDiagonalMatrix_diagUnitary _) with
      ⟨CD, hCD_impl, hCD_D, hCD_Z⟩
    let Ck := QuditCircuit.adjoint CS ++ CD ++ CS
    refine ⟨Ck, ?_, ?_, ?_⟩
    · have h1 := implementsUnitaryOnData_adjoint hCS_impl
      have h2 := implementsUnitaryOnData_append
        (implementsUnitaryOnData_append h1 hCD_impl) hCS_impl
      have hconj := qhr_eq_conj_statePrep (vs k) (hvs k) (φs k) 0
        (statePrepUnitary (Equiv.refl (Fin n)) (vs k))
        (statePrepUnitary_ket_zero (Equiv.refl (Fin n)) (vs k) (hvs k))
      rw [hconj]
      simpa only [mul_assoc] using h2
    · have hda := QuditCircuit.depth_adjoint CS
      change CS.depth ≤ 1260000 * B * (d ^ (n - 1) / (n + m)) + 1340000 * n ^ 2 * B ^ 2 at hCS_D
      change CD.depth ≤ 74000 * (d ^ (n - 1) / (n + m) + n * B) at hCD_D
      have h1 : n * B ≤ n ^ 2 * B ^ 2 := by
        rw [sq, sq]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left n hn) (Nat.le_mul_of_pos_left B hB1)
      have h2 : d ^ (n - 1) / (n + m) ≤ B * (d ^ (n - 1) / (n + m)) :=
        Nat.le_mul_of_pos_left _ hB1
      simp only [Ck, QuditCircuit.depth_append, hda, mul_assoc] at hCS_D hCD_D ⊢
      omega
    · have hza := QuditCircuit.size_adjoint_le CS
      change CS.size ≤ 3400 * B * d ^ (n - 1) at hCS_Z
      have h1 : d ^ (n - 1) ≤ B * d ^ (n - 1) := Nat.le_mul_of_pos_left _ hB1
      simp only [Ck, QuditCircuit.size_append, mul_assoc] at hCS_Z ⊢
      omega
  choose Cq hCq_impl hCq_D hCq_Z using hqhr
  -- Reverse-order concatenation: `eval (A ++ B) = eval B * eval A`, so `(L.reverse).flatMap Cq`
  -- implements `L.foldr (fun k acc ↦ qhr k * acc) 1`.
  let Cfull : QuditCircuit d (n + m) := (List.finRange (d ^ n)).reverse.flatMap Cq
  have hflat_D : ∀ L : List (Fin (d ^ n)),
      QuditCircuit.depth (L.flatMap Cq) = (L.map fun k ↦ QuditCircuit.depth (Cq k)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, QuditCircuit.depth_append, ih, List.map_cons, List.sum_cons]
  have hflat_Z : ∀ L : List (Fin (d ^ n)),
      QuditCircuit.size (L.flatMap Cq) = (L.map fun k ↦ QuditCircuit.size (Cq k)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, QuditCircuit.size_append, ih, List.map_cons, List.sum_cons]
  have hlist_bound : ∀ (L : List (Fin (d ^ n))) (f : Fin (d ^ n) → ℕ) (M : ℕ),
      (∀ a ∈ L, f a ≤ M) → (L.map f).sum ≤ L.length * M := by
    intro L f M hf
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hf a List.mem_cons_self
      have hl := ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
      have : (l.length + 1) * M = l.length * M + M := by ring
      omega
  refine ⟨Cfull, ?_, ?_, ?_⟩
  · have hind : ∀ L : List (Fin (d ^ n)),
        ImplementsUnitaryOnData (L.reverse.flatMap Cq)
          (L.foldr (fun k acc ↦ qhr (vs k) (hvs k) (φs k) * acc) 1) := by
      intro L; induction L with
      | nil => exact implementsUnitaryOnData_nil
      | cons k ks ih =>
        rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.foldr_cons]
        exact implementsUnitaryOnData_append ih (hCq_impl k)
    rw [hdecomp]
    exact hind (List.finRange (d ^ n))
  · rw [hflat_D]
    have hle := hlist_bound (List.finRange (d ^ n)).reverse (fun k ↦ QuditCircuit.depth (Cq k))
      (5120000 * B * (d ^ (n - 1) / (n + m)) + 5440000 * n ^ 2 * B ^ 2)
      (fun k _ ↦ hCq_D k)
    have hlen : (List.finRange (d ^ n)).reverse.length = d ^ n := by simp
    rw [hlen] at hle
    calc ((List.finRange (d ^ n)).reverse.map fun k ↦ QuditCircuit.depth (Cq k)).sum
        ≤ d ^ n * (5120000 * B * (d ^ (n - 1) / (n + m)) + 5440000 * n ^ 2 * B ^ 2) := hle
      _ = 5120000 * B * d ^ n * (d ^ (n - 1) / (n + m)) + 5440000 * d ^ n * n ^ 2 * B ^ 2 := by
          ring
  · rw [hflat_Z]
    have hle := hlist_bound (List.finRange (d ^ n)).reverse (fun k ↦ QuditCircuit.size (Cq k))
      (15000 * B * d ^ (n - 1)) (fun k _ ↦ hCq_Z k)
    have hlen : (List.finRange (d ^ n)).reverse.length = d ^ n := by simp
    rw [hlen] at hle
    have hpow : d ^ n * d ^ (n - 1) = d ^ (2 * n - 1) := by
      rw [← pow_add]; congr 1; omega
    calc ((List.finRange (d ^ n)).reverse.map fun k ↦ QuditCircuit.size (Cq k)).sum
        ≤ d ^ n * (15000 * B * d ^ (n - 1)) := hle
      _ = 15000 * B * (d ^ n * d ^ (n - 1)) := by ring
      _ = 15000 * B * d ^ (2 * n - 1) := by rw [hpow]

/-- **Lemma 5 (Uniform-in-`(d, n, m)` Real Form, Section 4.2)**:
For every prime `d`, `1 ≤ n`, `m : ℕ`, and `n`-qudit unitary `U`, there exists a clean-ancilla
circuit implementing `U` in depth
`≤ 22000000 * (d^(2n - 1) * log₂ d / (n + m) + n^2 * d^n * (log₂ d)^2)` and size
`≤ 30000 * d^(2n - 1) * log₂ d`. -/
theorem lemma5_unitary_synthesis_uniform {d n m : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n) (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ) :
    ∃ C : QuditCircuit d (n + m),
      ImplementsUnitaryOnData C U ∧
      (QuditCircuit.depth C : ℝ) ≤
        22000000 * ((d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ) +
          (n : ℝ) ^ 2 * (d : ℝ) ^ n * (Real.logb 2 (d : ℝ)) ^ 2) ∧
      (QuditCircuit.size C : ℝ) ≤ 30000 * (d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  rcases lemma5_unitary_synthesis (m := m) hn U with ⟨C, hImpl, hD, hZ⟩
  refine ⟨C, hImpl, ?_, ?_⟩
  · have hlog := max_one_clog_le_two_mul_logb hd2
    have hB0 : (0 : ℝ) ≤ (max 1 (Nat.clog 2 d) : ℝ) := by positivity
    have hdiv : ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) ≤ (d : ℝ) ^ (n - 1) / (n + m : ℝ) := by
      have hnm_pos : (0 : ℝ) < (n + m : ℝ) := by positivity
      rw [le_div_iff₀ hnm_pos]
      have hnat : ((d ^ (n - 1) / (n + m) * (n + m) : ℕ) : ℝ) ≤ ((d ^ (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (d ^ (n - 1)) (n + m)
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hnat
    have hpow : (d : ℝ) ^ n * (d : ℝ) ^ (n - 1) = (d : ℝ) ^ (2 * n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hterm1 : (max 1 (Nat.clog 2 d) : ℝ) * (d : ℝ) ^ n * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) ≤
        2 * ((d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) := by
      have h1 : (max 1 (Nat.clog 2 d) : ℝ) * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) ≤
          (2 * Real.logb 2 (d : ℝ)) * ((d : ℝ) ^ (n - 1) / (n + m : ℝ)) :=
        mul_le_mul hlog hdiv (Nat.cast_nonneg _) (by linarith)
      have hdn0 : (0 : ℝ) ≤ (d : ℝ) ^ n := by positivity
      calc (max 1 (Nat.clog 2 d) : ℝ) * (d : ℝ) ^ n * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ)
          = (d : ℝ) ^ n * ((max 1 (Nat.clog 2 d) : ℝ) * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ)) := by
              ring
        _ ≤ (d : ℝ) ^ n * ((2 * Real.logb 2 (d : ℝ)) * ((d : ℝ) ^ (n - 1) / (n + m : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hdn0
        _ = 2 * (((d : ℝ) ^ n * (d : ℝ) ^ (n - 1)) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) := by ring
        _ = 2 * ((d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) := by rw [hpow]
    have hterm2 : ((max 1 (Nat.clog 2 d) : ℝ)) ^ 2 ≤ 4 * (Real.logb 2 (d : ℝ)) ^ 2 := by nlinarith
    have hDr : (QuditCircuit.depth C : ℝ) ≤
        5120000 * (max 1 (Nat.clog 2 d) : ℝ) * (d : ℝ) ^ n * ((d ^ (n - 1) / (n + m) : ℕ) : ℝ) +
        5440000 * (d : ℝ) ^ n * (n : ℝ) ^ 2 * (max 1 (Nat.clog 2 d) : ℝ) ^ 2 := by
      exact_mod_cast hD
    have hdn20 : (0 : ℝ) ≤ (d : ℝ) ^ n * (n : ℝ) ^ 2 := by positivity
    have hmul2 : (d : ℝ) ^ n * (n : ℝ) ^ 2 * (max 1 (Nat.clog 2 d) : ℝ) ^ 2 ≤
        (d : ℝ) ^ n * (n : ℝ) ^ 2 * (4 * (Real.logb 2 (d : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hterm2 hdn20
    have hdiv0 : 0 ≤ (d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ) := by
      have : 0 ≤ Real.logb 2 (d : ℝ) := by linarith
      positivity
    nlinarith
  · have hlog := max_one_clog_le_two_mul_logb hd2
    have hZr : (QuditCircuit.size C : ℝ) ≤
        15000 * (max 1 (Nat.clog 2 d) : ℝ) * (d : ℝ) ^ (2 * n - 1) := by
      exact_mod_cast hZ
    have hd0 : (0 : ℝ) ≤ (d : ℝ) ^ (2 * n - 1) := by positivity
    nlinarith

/-- **Lemma 5 (Fixed-Prime-`d` Form, `main.tex:654-656`)**:
For each fixed prime qudit dimension `d`, there exists `C_d > 0` (independent of `n`, `m`, and
`U`) such that every `n`-qudit unitary `U` (`1 ≤ n`) is cleanly implemented with `m` ancillas in
depth `≤ C_d * (d^(2n - 1) * log₂ d / (n + m) + n^2 * d^n * log₂ d)`. -/
theorem lemma5_unitary_synthesis_fixed_d {d : ℕ} [Fact (Nat.Prime d)] :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (n m : ℕ) (_hn : 1 ≤ n) (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ),
        ∃ C : QuditCircuit d (n + m),
          ImplementsUnitaryOnData C U ∧
          (QuditCircuit.depth C : ℝ) ≤
            C_d * ((d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ) +
              (n : ℝ) ^ 2 * (d : ℝ) ^ n * Real.logb 2 (d : ℝ)) := by
  have hd2 : 2 ≤ d := (Fact.out : Nat.Prime d).two_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le_logb : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.logb, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hd2)
  refine ⟨22000000 * Real.logb 2 (d : ℝ), by positivity, fun n m hn U ↦ ?_⟩
  rcases lemma5_unitary_synthesis_uniform (m := m) hn U with ⟨C, hImpl, hD, _⟩
  refine ⟨C, hImpl, ?_⟩
  have hterm0 : 0 ≤ (d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ) := by positivity
  have hle1 : 22000000 * ((d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) ≤
      22000000 * Real.logb 2 (d : ℝ) *
        ((d : ℝ) ^ (2 * n - 1) * Real.logb 2 (d : ℝ) / (n + m : ℝ)) := by
    nlinarith
  nlinarith

/-- **Connectivity-Restricted General Qudit Unitary Synthesis (Section 4.2, `main.tex:659`)**:
For prime `d`, `1 ≤ n`, and any connected interaction graph `G : SimpleGraph (Fin n)`, every
`n`-qudit unitary `U` is synthesized without ancillas using ONLY `G`-nearest-neighbor `SUM_d`
gates and single-qudit gates with:
* `sumCount C ≤ 168 * max 1 (Nat.clog 2 d) * d^(2 * n - 1)`,
* `size C ≤ 690 * max 1 (Nat.clog 2 d) * d^(2 * n - 1)`, and
* `QuditCircuit.eval C = U`. -/
theorem connectivity_unitary_synthesis {d n : ℕ} [Fact (Nat.Prime d)]
    (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ) :
    ∃ C : QuditCircuit d n,
      QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) C ∧
      QuditCircuit.sumCount C ≤ 168 * max 1 (Nat.clog 2 d) * d ^ (2 * n - 1) ∧
      QuditCircuit.size C ≤ 690 * max 1 (Nat.clog 2 d) * d ^ (2 * n - 1) ∧
      QuditCircuit.eval C = U := by
  let B := max 1 (Nat.clog 2 d)
  have hB1 : 1 ≤ B := le_max_left _ _
  rcases lemma4_quditUnitary_eq_prod_qhr U with ⟨vs, hvs, φs, hdecomp⟩
  have hqhr : ∀ k : Fin (d ^ n),
      ∃ Ck : QuditCircuit d n,
        QuditCircuit.AllGates (QuditGate.IsNearestNeighbor G) Ck ∧
        QuditCircuit.sumCount Ck ≤ 168 * B * d ^ (n - 1) ∧
        QuditCircuit.size Ck ≤ 690 * B * d ^ (n - 1) ∧
        QuditCircuit.eval Ck = qhr (vs k) (hvs k) (φs k) := by
    intro k
    rcases connectivity_statePrep_unitary hn G hG (vs k) with
      ⟨e, CS, hCS_nn, hCS_sum, hCS_size, hCS_eval⟩
    let Dφ := diagUnitary (fun x : Fin n → ZMod d ↦ if x = 0 then φs k else 0)
    rcases connectivity_diagUnitary_synthesis hn G hG Dφ (isDiagonalMatrix_diagUnitary _) with
      ⟨CD, hCD_nn, hCD_sum, hCD_size, hCD_eval⟩
    let Ck := QuditCircuit.adjoint CS ++ CD ++ CS
    refine ⟨Ck, ?_, ?_, ?_, ?_⟩
    · exact QuditCircuit.allGates_append
        (QuditCircuit.allGates_append (QuditCircuit.allGates_adjoint_nearestNeighbor hCS_nn) hCD_nn)
        hCS_nn
    · have hsa := QuditCircuit.sumCount_adjoint CS
      change CS.sumCount ≤ 72 * B * d ^ (n - 1) at hCS_sum
      have h1 : d ^ (n - 1) ≤ B * d ^ (n - 1) := Nat.le_mul_of_pos_left _ hB1
      simp only [Ck, QuditCircuit.sumCount_append, hsa, mul_assoc] at hCS_sum ⊢
      omega
    · have hza := QuditCircuit.size_adjoint_le CS
      change CS.size ≤ 160 * B * d ^ (n - 1) at hCS_size
      have h1 : d ^ (n - 1) ≤ B * d ^ (n - 1) := Nat.le_mul_of_pos_left _ hB1
      simp only [Ck, QuditCircuit.size_append, mul_assoc] at hCS_size ⊢
      omega
    · have hconj := qhr_eq_conj_statePrep (vs k) (hvs k) (φs k) 0 (statePrepUnitary e (vs k))
        (statePrepUnitary_ket_zero e (vs k) (hvs k))
      simp only [Ck, Dφ, QuditCircuit.eval_append, QuditCircuit.eval_adjoint, hCS_eval, hCD_eval,
        hconj, mul_assoc]
  choose Cq hCq_nn hCq_sum hCq_size hCq_eval using hqhr
  let Cfull : QuditCircuit d n := (List.finRange (d ^ n)).reverse.flatMap Cq
  have hflat_sum : ∀ L : List (Fin (d ^ n)),
      QuditCircuit.sumCount (L.flatMap Cq) = (L.map fun k ↦ QuditCircuit.sumCount (Cq k)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, QuditCircuit.sumCount_append, ih, List.map_cons, List.sum_cons]
  have hflat_size : ∀ L : List (Fin (d ^ n)),
      QuditCircuit.size (L.flatMap Cq) = (L.map fun k ↦ QuditCircuit.size (Cq k)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, QuditCircuit.size_append, ih, List.map_cons, List.sum_cons]
  have hlist_bound : ∀ (L : List (Fin (d ^ n))) (f : Fin (d ^ n) → ℕ) (M : ℕ),
      (∀ a ∈ L, f a ≤ M) → (L.map f).sum ≤ L.length * M := by
    intro L f M hf
    induction L with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hf a List.mem_cons_self
      have hl := ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
      have : (l.length + 1) * M = l.length * M + M := by ring
      omega
  have hpow : d ^ n * d ^ (n - 1) = d ^ (2 * n - 1) := by
    rw [← pow_add]; congr 1; omega
  have hlen : (List.finRange (d ^ n)).reverse.length = d ^ n := by simp
  refine ⟨Cfull, ?_, ?_, ?_, ?_⟩
  · rw [QuditCircuit.allGates_iff]
    intro L hL g hg
    rcases List.mem_flatMap.mp hL with ⟨k, _, hk⟩
    exact (QuditCircuit.allGates_iff _ _).mp (hCq_nn k) L hk g hg
  · rw [hflat_sum]
    have hle := hlist_bound (List.finRange (d ^ n)).reverse (fun k ↦ QuditCircuit.sumCount (Cq k))
      (168 * B * d ^ (n - 1)) (fun k _ ↦ hCq_sum k)
    rw [hlen] at hle
    calc ((List.finRange (d ^ n)).reverse.map fun k ↦ QuditCircuit.sumCount (Cq k)).sum
        ≤ d ^ n * (168 * B * d ^ (n - 1)) := hle
      _ = 168 * B * (d ^ n * d ^ (n - 1)) := by ring
      _ = 168 * B * d ^ (2 * n - 1) := by rw [hpow]
  · rw [hflat_size]
    have hle := hlist_bound (List.finRange (d ^ n)).reverse (fun k ↦ QuditCircuit.size (Cq k))
      (690 * B * d ^ (n - 1)) (fun k _ ↦ hCq_size k)
    rw [hlen] at hle
    calc ((List.finRange (d ^ n)).reverse.map fun k ↦ QuditCircuit.size (Cq k)).sum
        ≤ d ^ n * (690 * B * d ^ (n - 1)) := hle
      _ = 690 * B * (d ^ n * d ^ (n - 1)) := by ring
      _ = 690 * B * d ^ (2 * n - 1) := by rw [hpow]
  · have hind : ∀ L : List (Fin (d ^ n)),
        QuditCircuit.eval (L.reverse.flatMap Cq) =
        L.foldr (fun k acc ↦ qhr (vs k) (hvs k) (φs k) * acc) 1 := by
      intro L; induction L with
      | nil => simp
      | cons k ks ih =>
        rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.foldr_cons, QuditCircuit.eval_append, ih, hCq_eval k]
    rw [hdecomp]
    exact hind (List.finRange (d ^ n))

/-! ### 4. Intended-Domain Non-Degenerate Non-Vacuity Witnesses -/

/-- **Non-degenerate intended-domain witness** (`d = 3`, `n = 2`, path graph `P₂`, nontrivial
non-identity diagonal unitary, nontrivial non-identity general unitary `M(ψ; π/2)`, non-basis unit
state `twoQutritExampleState`, and non-trivial `d = 3, n = 3, D = 1` lower-bound regime) proving
that all headline theorems of the formalization have non-degenerate, non-subsingleton domains. -/
theorem witness_intended_domain_nonvacuity :
    ∃ (U_diag U_gen : Matrix.unitaryGroup (Fin 2 → ZMod 3) ℂ)
      (G : SimpleGraph (Fin 2)),
      Nat.Prime 3 ∧
      IsDiagonalMatrix (U_diag : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) ∧
      U_diag ≠ 1 ∧
      ¬ IsDiagonalMatrix (U_gen : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) ∧
      G.Connected ∧
      ‖twoQutritExampleState‖ = 1 ∧
      (quditStateHaarMeasure 3 3).toSphere Set.univ ≠ 0 ∧
      2 + 3 * (3 * (2 ^ 1 - 1)) < 2 * 3 ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let U_diag : Matrix.unitaryGroup (Fin 2 → ZMod 3) ℂ :=
    diagUnitary fun x : Fin 2 → ZMod 3 ↦ if x 0 = 1 then Real.pi else 0
  have hdiag : IsDiagonalMatrix (U_diag : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) :=
    isDiagonalMatrix_diagUnitary _
  have hdiag_ne : U_diag ≠ 1 := by
    intro h
    have h1 := congrFun (congrFun (congrArg Subtype.val h) ![1, 0]) ![1, 0]
    simp only [U_diag, diagUnitary_apply, ↓reduceIte, Matrix.cons_val_zero,
      OneMemClass.coe_one, Matrix.one_apply] at h1
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hexp] at h1
    norm_num at h1
  let hψ : ‖twoQutritExampleState‖ = 1 := example_twoQutrit_tree.1
  let U_gen : Matrix.unitaryGroup (Fin 2 → ZMod 3) ℂ :=
    qhr twoQutritExampleState hψ Real.pi
  have hgen_nondiag : ¬ IsDiagonalMatrix (U_gen : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) := by
    intro hd
    have h0 := (isDiagonalMatrix_iff _).mp hd ![0, 0] ![1, 0] (by decide)
    rw [qhr_apply] at h0
    have hne : (![0, 0] : Fin 2 → ZMod 3) ≠ ![1, 0] := by decide
    simp only [hne, ↓reduceIte, zero_add] at h0
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hexp] at h0
    have h3_0 : (0 : ZMod 3).val = 0 := rfl
    have h3_1 : (1 : ZMod 3).val = 1 := rfl
    have hv0 : twoQutritExampleState.ofLp ![0, 0] = (7 / 10 : ℂ) := by
      rw [twoQutritExampleState_apply, h3_0]; rfl
    have hv1 : twoQutritExampleState.ofLp ![1, 0] = (3 / 10 : ℂ) := by
      rw [twoQutritExampleState_apply, h3_0, h3_1]; rfl
    rw [hv0, hv1] at h0
    norm_num at h0
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable huv
  exact ⟨U_diag, U_gen, G, by decide, hdiag, hdiag_ne, hgen_nondiag, hG, hψ,
    toSphere_quditStateHaarMeasure_univ_ne_zero 3 3, by norm_num⟩

/-! ### 5. Unitary Gate-Count Lower Bound Witness (Section 4.2, `main.tex:659`) -/

private inductive UnitaryGateOp (d n : ℕ) where
  | single (w : Fin n)
  | sum (c t : Fin n)
  deriving DecidableEq

private noncomputable instance instFintypeUnitaryGateOp (d n : ℕ) :
    Fintype (UnitaryGateOp d n) :=
  Fintype.ofEquiv (Fin n ⊕ Fin n × Fin n)
    { toFun := fun s ↦ match s with | Sum.inl w => .single w | Sum.inr (c, t) => .sum c t
      invFun := fun g ↦ match g with | .single w => Sum.inl w | .sum c t => Sum.inr (c, t)
      left_inv := fun s ↦ by cases s <;> rfl
      right_inv := fun g ↦ by cases g <;> rfl }

private noncomputable def unitaryOpMat {d n : ℕ} (op : UnitaryGateOp d n)
    (M : ZMod d → ZMod d → ℂ) : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ :=
  match op with
  | .single w => Matrix.of fun y x ↦ if ∀ i, i ≠ w → y i = x i then M (y w) (x w) else 0
  | .sum c t => Matrix.of fun y x ↦
      if y = Function.update x t (x t + x c) then 1 else 0

private noncomputable def evalUnitaryOpProd {d n : ℕ} [NeZero d] :
    (L : ℕ) → (Fin L → Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) →
      Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ
  | 0, _ => 1
  | L + 1, Ms => Ms (Fin.last L) * evalUnitaryOpProd L (fun i ↦ Ms i.castSucc)

private noncomputable def evalUnitaryOpList {d n : ℕ} [NeZero d] :
    List (UnitaryGateOp d n × (ZMod d → ZMod d → ℂ)) →
      Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ
  | [] => 1
  | (op, M) :: rest => evalUnitaryOpList rest * unitaryOpMat op M

private theorem evalUnitaryOpList_append {d n : ℕ} [NeZero d]
    (l₁ l₂ : List (UnitaryGateOp d n × (ZMod d → ZMod d → ℂ))) :
    evalUnitaryOpList (l₁ ++ l₂) = evalUnitaryOpList l₂ * evalUnitaryOpList l₁ := by
  induction l₁ with
  | nil => simp [evalUnitaryOpList]
  | cons a l₁ ih =>
    rcases a with ⟨op, M⟩
    simp only [List.cons_append, evalUnitaryOpList, ih, mul_assoc]

private theorem evalUnitaryOpList_eq_prod {d n : ℕ} [NeZero d]
    (l : List (UnitaryGateOp d n × (ZMod d → ZMod d → ℂ))) :
    evalUnitaryOpList l =
      evalUnitaryOpProd l.length
        (fun i ↦ unitaryOpMat (l[i.1]'i.2).1 (l[i.1]'i.2).2) := by
  induction l using List.reverseRecOn with
  | nil => simp [evalUnitaryOpList, evalUnitaryOpProd]
  | append_singleton l a ih =>
    rcases a with ⟨op, M⟩
    rw [evalUnitaryOpList_append, ih]
    simp only [evalUnitaryOpList, one_mul]
    have hlen : (l ++ [(op, M)]).length = l.length + 1 := by simp
    have hgen : ∀ (m : ℕ) (hm : (l ++ [(op, M)]).length = m),
        unitaryOpMat op M *
          evalUnitaryOpProd l.length (fun i ↦ unitaryOpMat (l[i.1]'i.2).1 (l[i.1]'i.2).2) =
        evalUnitaryOpProd m (fun i ↦
          unitaryOpMat ((l ++ [(op, M)])[i.1]'(hm ▸ i.2)).1
            ((l ++ [(op, M)])[i.1]'(hm ▸ i.2)).2) := by
      intro m hm
      have hm' : m = l.length + 1 := hm.symm.trans hlen
      subst hm'
      simp only [evalUnitaryOpProd]
      congr 1
      · have hidx : (l ++ [(op, M)])[l.length]'(by simp) = (op, M) := by simp
        change unitaryOpMat op M = unitaryOpMat ((l ++ [(op, M)])[l.length]'(by simp)).1
          ((l ++ [(op, M)])[l.length]'(by simp)).2
        rw [hidx]
      · congr 1
        apply funext; intro i
        have hlt : i.1 < (l ++ [(op, M)]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hidx : (l ++ [(op, M)])[i.1]'hlt = l[i.1]'i.2 :=
          List.getElem_append_left i.2
        change unitaryOpMat (l[i.1]'i.2).1 (l[i.1]'i.2).2 =
          unitaryOpMat ((l ++ [(op, M)])[i.1]'hlt).1 ((l ++ [(op, M)])[i.1]'hlt).2
        rw [hidx]
    exact hgen (l ++ [(op, M)]).length rfl

private theorem eval_circuit_eq_evalUnitaryOpProd {d n : ℕ} [NeZero d] (C : QuditCircuit d n) :
    ∃ (T : Fin (QuditCircuit.size C) → UnitaryGateOp d n)
      (P : Fin (QuditCircuit.size C) → (ZMod d → ZMod d → ℂ)),
      (C.eval : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) =
        evalUnitaryOpProd (QuditCircuit.size C) (fun i ↦ unitaryOpMat (T i) (P i)) := by
  have hgate : ∀ g : QuditGate d n, ∃ (op : UnitaryGateOp d n) (M : ZMod d → ZMod d → ℂ),
      (g.eval : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) = unitaryOpMat op M := by
    intro g
    cases g with
    | single w U =>
      refine ⟨.single w, fun a b ↦ (U : Matrix _ _ ℂ) a b, ?_⟩
      ext y x
      rw [QuditGate.eval_single, placeSingle_apply]
      simp [unitaryOpMat]
    | sum c t hne =>
      refine ⟨.sum c t, 0, ?_⟩
      ext y x
      rw [QuditGate.eval_sum]
      have h := congrArg (fun v : QuditState d n ↦ v.ofLp y)
        (unitaryEquiv_sumGateMat_ket c t hne x)
      simpa only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec, dotProduct,
        Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, unitaryOpMat, Matrix.of_apply] using h
  have hlayer : ∀ L : QuditLayer d n,
      ∃ l : List (UnitaryGateOp d n × (ZMod d → ZMod d → ℂ)),
        l.length = L.gates.length ∧
        (L.eval : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) = evalUnitaryOpList l := by
    intro L
    rcases L with ⟨gs, hdisj⟩
    induction gs with
    | nil =>
      refine ⟨[], rfl, ?_⟩
      rw [QuditLayer.eval_mk_nil]
      rfl
    | cons g gs ih =>
      have hdisj' : gs.Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support :=
        (List.pairwise_cons.mp hdisj).2
      rcases ih hdisj' with ⟨l, hlen, heval⟩
      rcases hgate g with ⟨op, M, hg⟩
      refine ⟨(op, M) :: l, by simp [hlen], ?_⟩
      rw [QuditLayer.eval_gates_cons g gs hdisj, Submonoid.coe_mul, heval, hg]
      rfl
  have hcirc : ∀ C' : QuditCircuit d n,
      ∃ l : List (UnitaryGateOp d n × (ZMod d → ZMod d → ℂ)),
        l.length = QuditCircuit.size C' ∧
        (C'.eval : Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ) = evalUnitaryOpList l := by
    intro C'
    induction C' with
    | nil =>
      refine ⟨[], by simp, ?_⟩
      rw [QuditCircuit.eval_nil]
      rfl
    | cons L rest ih =>
      rcases hlayer L with ⟨l₁, hlen₁, hev₁⟩
      rcases ih with ⟨l₂, hlen₂, hev₂⟩
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [List.length_append, hlen₁, hlen₂, QuditCircuit.size_cons]
      · rw [QuditCircuit.eval_cons, Submonoid.coe_mul, hev₁, hev₂, evalUnitaryOpList_append]
  rcases hcirc C with ⟨l, hlen, hev⟩
  refine ⟨fun i ↦ (l[i.1]'(by rw [hlen]; exact i.2)).1,
    fun i ↦ (l[i.1]'(by rw [hlen]; exact i.2)).2, ?_⟩
  rw [hev, evalUnitaryOpList_eq_prod]
  revert hlen; generalize QuditCircuit.size C = S; rintro rfl
  rfl

private theorem differentiable_evalUnitaryOpProd {d n : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (L : ℕ) (Ms : Fin L → E → Matrix (Fin n → ZMod d) (Fin n → ZMod d) ℂ),
      (∀ i y x, Differentiable ℝ (fun p ↦ Ms i p y x)) →
      ∀ y x, Differentiable ℝ (fun p ↦ evalUnitaryOpProd L (fun i ↦ Ms i p) y x)
  | 0, _, _, y, x => by
    simp only [evalUnitaryOpProd]; exact differentiable_const _
  | L + 1, Ms, hMs, y, x => by
    simp only [evalUnitaryOpProd, Matrix.mul_apply]
    exact Differentiable.fun_sum fun z _ ↦
      (hMs (Fin.last L) y z).mul
        (differentiable_evalUnitaryOpProd L (fun i ↦ Ms i.castSucc)
          (fun i ↦ hMs i.castSucc) z x)

private theorem differentiable_finset_prod {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun p ↦ ∏ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod : (fun p ↦ ∏ i ∈ insert a s, f i p) =
        fun p ↦ f a p * ∏ i ∈ s, f i p :=
      funext fun p ↦ Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem differentiable_matrix_det {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E → Matrix ι ι ℂ) (hM : ∀ i j, Differentiable ℝ (fun p ↦ M p i j)) :
    Differentiable ℝ (fun p ↦ (M p).det) := by
  simp_rw [Matrix.det_apply]
  refine Differentiable.fun_sum fun σ _ ↦ ?_
  have hprod : Differentiable ℝ (fun p ↦ ∏ i : ι, M p (σ i) i) :=
    differentiable_finset_prod Finset.univ (fun i p ↦ M p (σ i) i) fun i _ ↦ hM (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using hprod
  · simpa using hprod.neg

/-- **Unitary Gate-Count Lower Bound Witness (Section 4.2, `main.tex:659`)**:
Whenever `2 * d^2 * Smax < d^(2 * n)` (`1 ≤ d`), there exists an `n`-qudit unitary
`U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ` that CANNOT be implemented by any `n`-qudit circuit
of size `≤ Smax` (using arbitrary single-qudit gates and `SUM_d`). -/
theorem exists_unitary_not_synthesizable_of_size_lt {d n Smax : ℕ} [NeZero d]
    (hdim : 2 * d ^ 2 * Smax < d ^ (2 * n)) :
    ∃ U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ,
      ∀ C : QuditCircuit d n, QuditCircuit.size C ≤ Smax → C.eval ≠ U := by
  have hcard : Fintype.card (Fin n → ZMod d) = d ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  let e : (Fin n → ZMod d) ≃ Fin (d ^ n) :=
    (Fintype.equivFin (Fin n → ZMod d)).trans (finCongr hcard)
  let N := d ^ n
  let skewOf : (Fin N → Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun M ↦
    Matrix.of fun i j ↦
      if i.1 < j.1 then ((M i j : ℝ) : ℂ) + Complex.I * ((M j i : ℝ) : ℂ)
      else if i = j then Complex.I * ((M i i : ℝ) : ℂ)
      else -((M j i : ℝ) : ℂ) + Complex.I * ((M i j : ℝ) : ℂ)
  let extract : Matrix (Fin N) (Fin N) ℂ → (Fin N → Fin N → ℝ) := fun B i j ↦
    if i.1 < j.1 then (B i j).re
    else if i = j then (B i i).im
    else (B j i).im
  have hskew : ∀ M, star (skewOf M) = -skewOf M := by
    intro M; ext i j
    simp only [Matrix.star_apply, Matrix.neg_apply, skewOf, Matrix.of_apply, RCLike.star_def]
    by_cases h1 : i.1 < j.1
    · have h2 : ¬ (j.1 < i.1) := by omega
      have h3 : j ≠ i := fun h ↦ by subst h; omega
      simp only [h1, h2, h3, ↓reduceIte, map_add, map_neg, map_mul, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    · by_cases h2 : i = j
      · subst h2
        simp only [lt_irrefl, ↓reduceIte, map_mul, Complex.conj_I, Complex.conj_ofReal]
        ring
      · have h3 : j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h ↦ h2 (Fin.ext h)
          omega
        simp only [h1, h2, h3, ↓reduceIte, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
  have hextract_skew : ∀ M, extract (skewOf M) = M := by
    intro M; ext i j
    simp only [extract, skewOf, Matrix.of_apply]
    by_cases h1 : i.1 < j.1
    · simp [h1]
    · by_cases h2 : i = j
      · subst h2; simp
      · have h3 : j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h ↦ h2 (Fin.ext h)
          omega
        simp [h1, h2, h3]
  -- Cayley transform `M ↦ (1 + A)(1 - A)⁻¹ ∈ U(N)` with `det(U + 1) ≠ 0` and
  -- `(U - 1)(U + 1)⁻¹ = A`.
  have hcayley : ∀ M : Fin N → Fin N → ℝ,
      ∃ U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ,
        let Um : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e e (U : Matrix _ _ ℂ)
        (Um + 1).det ≠ 0 ∧ extract ((Um - 1) * (Um + 1)⁻¹) = M := by
    intro M
    let A : Matrix (Fin N) (Fin N) ℂ := skewOf M
    have hAstar : star A = -A := hskew M
    have hdet1 : (1 - A).det ≠ 0 := by
      intro hdet0
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
      have hAv : A.mulVec v = v := by
        have h1 : v - A.mulVec v = 0 := by
          simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv0
        exact (sub_eq_zero.mp h1).symm
      have hsum : ∑ i : Fin N, starRingEnd ℂ (v i) * v i = 0 := by
        have h1 : ∑ i : Fin N, starRingEnd ℂ (v i) * (A.mulVec v) i =
            -(starRingEnd ℂ (∑ i : Fin N, starRingEnd ℂ (v i) * (A.mulVec v) i)) := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul,
            starRingEnd_self_apply]
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : A j i = -starRingEnd ℂ (A i j) := by
            have := congrFun (congrFun hAstar i) j
            simp only [Matrix.star_apply, Matrix.neg_apply, RCLike.star_def] at this
            have := congrArg (starRingEnd ℂ) this
            simpa only [starRingEnd_self_apply, map_neg] using this
          rw [hij, map_neg, starRingEnd_self_apply]; ring
        rw [hAv] at h1
        have hreal : starRingEnd ℂ (∑ i : Fin N, starRingEnd ℂ (v i) * v i) =
            ∑ i : Fin N, starRingEnd ℂ (v i) * v i := by
          simp only [map_sum, map_mul, starRingEnd_self_apply, mul_comm]
        rw [hreal] at h1
        have h2 : (2 : ℂ) * ∑ i : Fin N, starRingEnd ℂ (v i) * v i = 0 := by
          linear_combination h1
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hreal0 : ∑ i : Fin N, ‖v i‖ ^ 2 = 0 := by
        have hc : ∀ i : Fin N, starRingEnd ℂ (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hc, ← Complex.ofReal_sum] at hsum
        exact_mod_cast hsum
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hreal0
      apply hv_ne; ext i
      exact norm_eq_zero.mp (by nlinarith [hall i (Finset.mem_univ i), norm_nonneg (v i)])
    have hdet2 : (1 + A).det ≠ 0 := by
      have h1 : (1 + A).det = starRingEnd ℂ (1 - A).det := by
        have hs : star (1 - A) = 1 + A := by rw [star_sub, star_one, hAstar, sub_neg_eq_add]
        rw [← hs]
        exact Matrix.det_conjTranspose (1 - A)
      rw [h1]
      exact fun h ↦ hdet1 ((map_eq_zero (starRingEnd ℂ)).mp h)
    have h1A_u : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr hdet1
    have h2A_u : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr hdet2
    have hcomm : (1 + A) * (1 - A)⁻¹ = (1 - A)⁻¹ * (1 + A) := by
      have h1 : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
        rw [sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one]
        abel
      calc (1 + A) * (1 - A)⁻¹
          = (1 - A)⁻¹ * ((1 - A) * (1 + A)) * (1 - A)⁻¹ := by
              rw [← mul_assoc, Matrix.nonsing_inv_mul _ h1A_u, one_mul]
        _ = (1 - A)⁻¹ * ((1 + A) * (1 - A)) * (1 - A)⁻¹ := by rw [h1]
        _ = (1 - A)⁻¹ * (1 + A) := by
              rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ h1A_u, mul_one]
    let Um : Matrix (Fin N) (Fin N) ℂ := (1 + A) * (1 - A)⁻¹
    have hstar_inv : star (1 - A)⁻¹ = (1 + A)⁻¹ := by
      have hstar_eq : star (1 - A) = 1 + A := by rw [star_sub, star_one, hAstar, sub_neg_eq_add]
      have hprod : star (1 - A)⁻¹ * (1 + A) = 1 := by
        rw [← hstar_eq, ← star_mul, Matrix.mul_nonsing_inv _ h1A_u, star_one]
      calc star (1 - A)⁻¹
          = star (1 - A)⁻¹ * ((1 + A) * (1 + A)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ h2A_u, mul_one]
        _ = (star (1 - A)⁻¹ * (1 + A)) * (1 + A)⁻¹ := by rw [mul_assoc]
        _ = (1 + A)⁻¹ := by rw [hprod, one_mul]
    have hUm_unit : Um * star Um = 1 := by
      dsimp only [Um]
      rw [star_mul, hstar_inv, star_add, star_one, hAstar, ← sub_eq_add_neg, hcomm, mul_assoc,
        ← mul_assoc (1 + A), Matrix.mul_nonsing_inv _ h2A_u, one_mul,
        Matrix.nonsing_inv_mul _ h1A_u]
    have hUplus : Um + 1 = (2 : ℂ) • (1 - A)⁻¹ := by
      dsimp only [Um]
      calc (1 + A) * (1 - A)⁻¹ + 1
          = (1 + A) * (1 - A)⁻¹ + (1 - A) * (1 - A)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ h1A_u]
        _ = ((1 + A) + (1 - A)) * (1 - A)⁻¹ := by rw [← add_mul]
        _ = (2 : ℂ) • (1 - A)⁻¹ := by
              have h2 : (1 + A) + (1 - A) = (2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
                ext i j; simp [add_assoc]; ring
              rw [h2, Matrix.smul_mul, one_mul]
    have hUminus : Um - 1 = (2 : ℂ) • (A * (1 - A)⁻¹) := by
      dsimp only [Um]
      calc (1 + A) * (1 - A)⁻¹ - 1
          = (1 + A) * (1 - A)⁻¹ - (1 - A) * (1 - A)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ h1A_u]
        _ = ((1 + A) - (1 - A)) * (1 - A)⁻¹ := by rw [← sub_mul]
        _ = (2 : ℂ) • (A * (1 - A)⁻¹) := by
              have h2 : (1 + A) - (1 - A) = (2 : ℂ) • A := by
                ext i j; simp; ring
              rw [h2, Matrix.smul_mul]
    have hUplus_det : (Um + 1).det ≠ 0 := by
      rw [hUplus, Matrix.det_smul, Fintype.card_fin]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      have h := congrArg Matrix.det (Matrix.mul_nonsing_inv (1 - A) h1A_u)
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact right_ne_zero_of_mul_eq_one h
    have hUplus_inv : (Um + 1)⁻¹ = ((2 : ℂ)⁻¹) • (1 - A) := by
      have hprod : (((2 : ℂ)⁻¹) • (1 - A)) * (Um + 1) = 1 := by
        rw [hUplus, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (by norm_num),
          one_smul, Matrix.mul_nonsing_inv _ h1A_u]
      calc (Um + 1)⁻¹
          = ((((2 : ℂ)⁻¹) • (1 - A)) * (Um + 1)) * (Um + 1)⁻¹ := by rw [hprod, one_mul]
        _ = ((2 : ℂ)⁻¹) • (1 - A) := by
              rw [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hUplus_det), mul_one]
    have hinv_cayley : (Um - 1) * (Um + 1)⁻¹ = A := by
      rw [hUminus, hUplus_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (by norm_num), one_smul, mul_assoc, Matrix.nonsing_inv_mul _ h1A_u, mul_one]
    let U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ := ⟨Matrix.reindex e.symm e.symm Um, by
      rw [Matrix.mem_unitaryGroup_iff]
      ext x y
      have hxy := congrFun (congrFun hUm_unit (e x)) (e y)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply, RCLike.star_def, Equiv.symm_symm] at hxy ⊢
      exact (Equiv.sum_comp e fun i ↦ Um (e x) i * starRingEnd ℂ (Um (e y) i)).trans
        (by simpa [e.injective.eq_iff] using hxy)⟩
    have hU_re : Matrix.reindex e e (U : Matrix _ _ ℂ) = Um := by
      ext i j; simp [U]
    refine ⟨U, ?_, ?_⟩
    · simpa only [hU_re] using hUplus_det
    · simpa only [hU_re, hinv_cayley] using hextract_skew M
  -- Cover all unitaries of size `≤ Smax` by finitely many differentiable rational images in `F`.
  let E := Fin Smax → (ZMod d → ZMod d → ℂ)
  let F := Fin N → Fin N → ℝ
  let Idx := (L : Fin (Smax + 1)) × (Fin L.1 → UnitaryGateOp d n)
  let evalM : Idx → E → Matrix (Fin N) (Fin N) ℂ := fun ⟨L, T⟩ P ↦
    Matrix.reindex e e (evalUnitaryOpProd L.1 fun i ↦ unitaryOpMat (T i) (P ⟨i.1, by omega⟩))
  let dom : Idx → Set E := fun idx ↦ { P : E | (evalM idx P + 1).det ≠ 0 }
  let chart : Idx → E → F := fun idx P ↦
    extract ((evalM idx P - 1) * (evalM idx P + 1)⁻¹)
  let μ : MeasureTheory.Measure F := (Module.finBasis ℝ F).addHaar
  have : μ.IsAddHaarMeasure := isAddHaarMeasure_basis_addHaar _
  have hfin : Module.finrank ℝ E < Module.finrank ℝ F := by
    have hE : Module.finrank ℝ E = 2 * d ^ 2 * Smax := by
      dsimp only [E]
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      have hmat : Module.finrank ℝ (ZMod d → ZMod d → ℂ) = 2 * d ^ 2 := by
        simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ZMod.card, Complex.finrank_real_complex]
        ring
      rw [hmat]; ring
    have hF : Module.finrank ℝ F = d ^ (2 * n) := by
      dsimp only [F, N]
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Module.finrank_self, mul_one]
      rw [← pow_add, two_mul]
    rw [hE, hF]; exact hdim
  have hnull : μ (⋃ idx : Idx, chart idx '' dom idx) = 0 := by
    refine MeasureTheory.measure_iUnion_null fun idx ↦ ?_
    rcases idx with ⟨L, T⟩
    have heval_diff : ∀ i j : Fin N, Differentiable ℝ (fun P : E ↦ evalM ⟨L, T⟩ P i j) := by
      intro i j
      simp only [evalM, Matrix.reindex_apply, Matrix.submatrix_apply]
      refine differentiable_evalUnitaryOpProd L.1
        (fun k (P : E) ↦ unitaryOpMat (T k) (P ⟨k.1, by omega⟩)) (fun k y x ↦ ?_) _ _
      cases hTk : T k with
      | single w =>
        simp only [unitaryOpMat, Matrix.of_apply]
        split_ifs
        · let Lp : E →L[ℝ] ℂ :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod d ↦ ℂ) (x w)).comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod d ↦ ZMod d → ℂ) (y w)).comp
                (ContinuousLinearMap.proj (R := ℝ)
                  (φ := fun _ : Fin Smax ↦ ZMod d → ZMod d → ℂ) (⟨k.1, by omega⟩ : Fin Smax)))
          exact Lp.differentiable
        · exact differentiable_const 0
      | sum c t =>
        simp only [unitaryOpMat, Matrix.of_apply]
        exact differentiable_const _
    have hplus_diff : ∀ i j : Fin N, Differentiable ℝ (fun P : E ↦ (evalM ⟨L, T⟩ P + 1) i j) :=
      fun i j ↦ (heval_diff i j).add (differentiable_const _)
    have hminus_diff : ∀ i j : Fin N, Differentiable ℝ (fun P : E ↦ (evalM ⟨L, T⟩ P - 1) i j) :=
      fun i j ↦ (heval_diff i j).sub (differentiable_const _)
    have hdet_diff : Differentiable ℝ (fun P : E ↦ (evalM ⟨L, T⟩ P + 1).det) :=
      differentiable_matrix_det _ hplus_diff
    have hadj_diff : ∀ i j : Fin N,
        Differentiable ℝ (fun P : E ↦ (evalM ⟨L, T⟩ P + 1).adjugate i j) := by
      intro i j
      simp_rw [Matrix.adjugate_apply]
      refine differentiable_matrix_det _ fun a b ↦ ?_
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact differentiable_const _
      · exact hplus_diff a b
    have hinv_diffOn : ∀ i j : Fin N,
        DifferentiableOn ℝ (fun P : E ↦ (evalM ⟨L, T⟩ P + 1)⁻¹ i j) (dom ⟨L, T⟩) := by
      intro i j
      have hrew : (fun P : E ↦ (evalM ⟨L, T⟩ P + 1)⁻¹ i j) =
          fun P : E ↦ ((evalM ⟨L, T⟩ P + 1).det)⁻¹ * (evalM ⟨L, T⟩ P + 1).adjugate i j := by
        ext P
        simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      rw [hrew]
      exact (hdet_diff.differentiableOn.inv fun P hP ↦ hP).mul (hadj_diff i j).differentiableOn
    have hprod_diffOn : ∀ i j : Fin N,
        DifferentiableOn ℝ (fun P : E ↦ ((evalM ⟨L, T⟩ P - 1) * (evalM ⟨L, T⟩ P + 1)⁻¹) i j)
          (dom ⟨L, T⟩) := by
      intro i j
      simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun k _ ↦
        (hminus_diff i k).differentiableOn.mul (hinv_diffOn k j)
    have hchart_diffOn : DifferentiableOn ℝ (chart ⟨L, T⟩) (dom ⟨L, T⟩) := by
      rw [differentiableOn_pi]
      intro i
      rw [differentiableOn_pi]
      intro j
      simp only [chart, extract]
      split_ifs
      · exact Complex.reCLM.differentiable.comp_differentiableOn (hprod_diffOn i j)
      · exact Complex.imCLM.differentiable.comp_differentiableOn (hprod_diffOn i i)
      · exact Complex.imCLM.differentiable.comp_differentiableOn (hprod_diffOn j i)
    exact hchart_diffOn.addHaar_image_eq_zero_of_finrank_lt_finrank μ hfin
  have huniv_ne : μ Set.univ ≠ 0 :=
    isOpen_univ.measure_ne_zero μ Set.univ_nonempty
  have hex : ∃ M : F, M ∉ ⋃ idx : Idx, chart idx '' dom idx := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set F) ⊆ ⋃ idx : Idx, chart idx '' dom idx := fun M _ ↦ hall M
    exact huniv_ne (MeasureTheory.measure_mono_null hsub hnull)
  rcases hex with ⟨M, hM_not⟩
  rcases hcayley M with ⟨U, hUdet, hUext⟩
  refine ⟨U, fun C hsize heval ↦ hM_not ?_⟩
  rcases eval_circuit_eq_evalUnitaryOpProd C with ⟨T, P, hTP⟩
  let idx : Idx := ⟨⟨QuditCircuit.size C, Nat.lt_succ_of_le hsize⟩, T⟩
  let P' : E := fun i ↦ if h : i.1 < QuditCircuit.size C then P ⟨i.1, h⟩ else 0
  have hev : evalM idx P' = Matrix.reindex e e (U : Matrix _ _ ℂ) := by
    dsimp only [evalM, idx]
    rw [← heval, hTP]
    congr 2; ext i; simp [P', i.2]
  exact Set.mem_iUnion.mpr ⟨idx, P',
    show (evalM idx P' + 1).det ≠ 0 by rw [hev]; exact hUdet,
    show extract ((evalM idx P' - 1) * (evalM idx P' + 1)⁻¹) = M by rw [hev]; exact hUext⟩

/-- **Refutation of an `O(d^{n-1})` general-unitary gate bound (`main.tex:659`)**:
For every qudit dimension `2 ≤ d` and every constant `K : ℕ`, there exist `n ≥ 1` and an
`n`-qudit unitary `U` not implementable by any circuit of size `≤ K * d^(n - 1)` (even with
unrestricted connectivity and arbitrary single-qudit gates). -/
theorem not_connectivity_unitary_O_d_pow_n_sub_one {d : ℕ} [NeZero d] (hd : 2 ≤ d) (K : ℕ) :
    ∃ (n : ℕ), 1 ≤ n ∧ ∃ U : Matrix.unitaryGroup (Fin n → ZMod d) ℂ,
      ∀ C : QuditCircuit d n, QuditCircuit.size C ≤ K * d ^ (n - 1) → C.eval ≠ U := by
  let n : ℕ := 2 * K + 3
  have hn : 1 ≤ n := by omega
  have hlt_pow : 2 * K + 1 < d ^ (n - 2) := by
    have h1 : 2 * K + 1 < 2 ^ (2 * K + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * K + 1) ≤ d ^ (2 * K + 1) := Nat.pow_le_pow_left hd _
    have h3 : n - 2 = 2 * K + 1 := by omega
    rw [h3]; omega
  have hdim : 2 * d ^ 2 * (K * d ^ (n - 1)) < d ^ (2 * n) := by
    have h1 : 2 * d ^ 2 * (K * d ^ (n - 1)) = (2 * K) * d ^ (n + 1) := by
      have : d ^ 2 * d ^ (n - 1) = d ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      calc 2 * d ^ 2 * (K * d ^ (n - 1)) = (2 * K) * (d ^ 2 * d ^ (n - 1)) := by ring
        _ = (2 * K) * d ^ (n + 1) := by rw [this]
    have h2 : d ^ (2 * n) = d ^ (n - 2) * d ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    have h3 : d ^ (n + 1) ≤ d ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (2 * K) * d ^ (n + 1) < d ^ (n - 2) * d ^ (n + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    have h5 : d ^ (n - 2) * d ^ (n + 1) ≤ d ^ (n - 2) * d ^ (n + 2) :=
      Nat.mul_le_mul_left _ h3
    omega
  rcases exists_unitary_not_synthesizable_of_size_lt hdim with ⟨U, hU⟩
  exact ⟨n, hn, U, hU⟩

end

end Papers.arxiv_2504_12710
