module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24982.CliffordAction

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eighth-Root Global Phase and Canonical Form of Clifford Circuits

This module proves that any scalar Clifford operator is an eighth root of unity
(`clifford_global_phase_eighth_root`) and establishes the full canonical decomposition
`clifford_canonical_form` used for Theorem 5 of `arXiv:2512.24982`.
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Eighth-root-of-unity global phase theorem for Clifford circuits -/

/-- The subring `ℚ(√2, i) ⊆ ℂ`. -/
def InQSqrt2I (z : ℂ) : Prop :=
  ∃ a b c d : ℚ,
    z = ((a : ℂ) + (b : ℂ) * (Real.sqrt 2 : ℂ)) +
      ((c : ℂ) + (d : ℂ) * (Real.sqrt 2 : ℂ)) * Complex.I

private lemma inQSqrt2I_zero : InQSqrt2I 0 := ⟨0, 0, 0, 0, by simp⟩
private lemma inQSqrt2I_one : InQSqrt2I 1 := ⟨1, 0, 0, 0, by simp⟩
private lemma inQSqrt2I_I : InQSqrt2I Complex.I := ⟨0, 0, 1, 0, by simp⟩
private lemma inQSqrt2I_inv_sqrt2 : InQSqrt2I ((Real.sqrt 2 : ℂ)⁻¹) := by
  refine ⟨0, 1 / 2, 0, 0, ?_⟩
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast; simp only [zero_add, zero_mul, add_zero]
  field_simp [hne]; exact hsq.symm

private lemma inQSqrt2I_neg {z : ℂ} (hz : InQSqrt2I z) : InQSqrt2I (-z) := by
  obtain ⟨a, b, c, d, rfl⟩ := hz
  refine ⟨-a, -b, -c, -d, ?_⟩; push_cast; ring

private lemma inQSqrt2I_add {z w : ℂ} (hz : InQSqrt2I z) (hw : InQSqrt2I w) :
    InQSqrt2I (z + w) := by
  obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := hz
  obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := hw
  refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, ?_⟩; push_cast; ring

private lemma inQSqrt2I_mul {z w : ℂ} (hz : InQSqrt2I z) (hw : InQSqrt2I w) :
    InQSqrt2I (z * w) := by
  obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := hz
  obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := hw
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨a₁ * a₂ + 2 * b₁ * b₂ - c₁ * c₂ - 2 * d₁ * d₂,
    a₁ * b₂ + b₁ * a₂ - c₁ * d₂ - d₁ * c₂,
    a₁ * c₂ + 2 * b₁ * d₂ + c₁ * a₂ + 2 * d₁ * b₂,
    a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂, ?_⟩
  push_cast
  ring_nf
  simp only [Complex.I_sq, hsq]
  ring

private lemma inQSqrt2I_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, InQSqrt2I (f i)) : InQSqrt2I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [inQSqrt2I_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact inQSqrt2I_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma clifford_entries_inQSqrt2I {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) (y w : Fin n → Bool) :
    InQSqrt2I (C.matrix.1 y w) := by
  induction C generalizing y w with
  | nil =>
    simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
    split_ifs <;> [exact inQSqrt2I_one; exact inQSqrt2I_zero]
  | cons g C ih =>
    rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
    refine inQSqrt2I_sum _ _ fun u _ ↦
      inQSqrt2I_mul (ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg')) y u) ?_
    have hg := hC g List.mem_cons_self
    rw [mem_cliffordGateSet_iff] at hg
    rcases g with ⟨arity, gate, wires⟩
    simp only [Sigma.mk.injEq] at hg
    rcases hg with ⟨rfl, hgate⟩ | ⟨rfl, hgate⟩ | ⟨rfl, hgate⟩
    · rw [heq_eq_eq] at hgate; subst hgate
      rw [PlacedGate.matrix_apply, Gate.hadamard_apply]
      simp only [Complex.ofReal_inv]
      split_ifs
      · simpa only [neg_one_mul] using inQSqrt2I_neg inQSqrt2I_inv_sqrt2
      · simpa only [one_mul] using inQSqrt2I_inv_sqrt2
      · exact inQSqrt2I_zero
    · rw [heq_eq_eq] at hgate; subst hgate
      rw [PlacedGate.matrix_apply, phaseS_apply]
      split_ifs
      · exact inQSqrt2I_I
      · exact inQSqrt2I_one
      · exact inQSqrt2I_zero
      · exact inQSqrt2I_zero
    · rw [heq_eq_eq] at hgate; subst hgate
      rw [PlacedGate.matrix_apply, Gate.cnot_apply]
      split_ifs <;> [exact inQSqrt2I_one; exact inQSqrt2I_zero; exact inQSqrt2I_zero]

private lemma clifford_det_pow_four {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) : (C.matrix.1.det) ^ 4 = 1 := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.det_mul, mul_pow, ih
      (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg')), one_mul]
    have hg := hC g List.mem_cons_self
    rw [mem_cliffordGateSet_iff] at hg
    rcases g with ⟨arity, gate, wires⟩
    simp only [Sigma.mk.injEq] at hg
    have hpow4 : (PlacedGate.mk arity gate wires).matrix ^ 4 = 1 := by
      rcases hg with ⟨rfl, hgate⟩ | ⟨rfl, hgate⟩ | ⟨rfl, hgate⟩
      · rw [heq_eq_eq] at hgate; subst hgate
        have hH2 : Gate.hadamard * Gate.hadamard = 1 := by
          apply Subtype.ext; ext y w
          have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
            rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ u : Fin 1 → Bool, f u =
              f (fun _ ↦ false) + f (fun _ ↦ true) := by
            intro f
            let e : Bool ≃ (Fin 1 → Bool) :=
              { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0,
                left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
            rw [← Fintype.sum_equiv e (fun b ↦ f (e b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
            rfl
          rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply, hsum1]
          simp only [Gate.hadamard_apply]
          have hyw : y = w ↔ y 0 = w 0 :=
            ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
          rw [if_congr hyw rfl rfl]
          cases y 0 <;> cases w 0 <;> simp <;> ring_nf <;> rw [hsq] <;> ring
        change place wires Gate.hadamard ^ 4 = 1
        rw [← map_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq Gate.hadamard, hH2, one_pow,
          map_one]
      · rw [heq_eq_eq] at hgate; subst hgate
        have hS4 : phaseS ^ 4 = 1 := by
          have h : phaseS ^ 4 = (phaseS * phaseS) * (phaseS * phaseS) := by
            rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
          rw [h, phaseS_mul_self]
          apply Subtype.ext; ext y w
          rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
            Finset.sum_eq_single w]
          · by_cases h' : y = w
            · subst h'; simp only [Gate.pauliZ_apply, ↓reduceIte]; cases y 0 <;> simp
            · have hyw : y 0 ≠ w 0 := fun h0 ↦ h' (funext fun i ↦ by rw [Fin.eq_zero i, h0])
              simp [Gate.pauliZ_apply, h', hyw]
          · intro u _ hu
            have huw : u 0 ≠ w 0 := fun h0 ↦ hu (funext fun i ↦ by rw [Fin.eq_zero i, h0])
            rw [Gate.pauliZ_apply u w, ite_eq_right huw, mul_zero]
          · intro h'; exact absurd (Finset.mem_univ w) h'
        change place wires phaseS ^ 4 = 1
        rw [← map_pow, hS4, map_one]
      · rw [heq_eq_eq] at hgate; subst hgate
        have hC2 : Gate.cnot * Gate.cnot = 1 := by
          apply Subtype.ext; ext y w
          rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
            Finset.sum_eq_single (Function.update w 1 (w 1 ^^ w 0))]
          · simp only [Gate.cnot_apply, ↓reduceIte, mul_one, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            have hinv : Function.update (Function.update w 1 (w 1 ^^ w 0)) 1
                ((w 1 ^^ w 0) ^^ w 0) = w := by
              funext i; fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
            rw [hinv]
          · intro u _ hu; rw [Gate.cnot_apply u w, ite_eq_right hu, mul_zero]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        change place wires Gate.cnot ^ 4 = 1
        rw [← map_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq Gate.cnot, hC2, one_pow,
          map_one]
    rw [← Matrix.det_pow, ← SubmonoidClass.coe_pow, hpow4, OneMemClass.coe_one, Matrix.det_one]

/-- No primitive 16th root of unity (`ζ^8 = -1`) belongs to `ℚ(√2, i)`. -/
private lemma not_inQSqrt2I_of_pow_eight_eq_neg_one {ζ : ℂ} (h8 : ζ ^ 8 = -1) :
    ¬InQSqrt2I ζ := by
  intro ⟨a, b, c, d, hζ⟩
  -- Compute `ζ.re = a + b√2` and `‖ζ‖ = 1`, and `(ζ^2).re = ±1/√2`.
  have hre : ζ.re = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
    rw [hζ]; simp
  have him : ζ.im = (c : ℝ) + (d : ℝ) * Real.sqrt 2 := by
    rw [hζ]; simp
  have hnorm1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have hn : ‖ζ‖ ^ 8 = 1 := by
      have := congrArg norm h8
      simpa [norm_pow] using this
    have hnn : ‖ζ‖ = 1 := by
      have h0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
      nlinarith [sq_nonneg (‖ζ‖ - 1), sq_nonneg (‖ζ‖ ^ 2 - 1), sq_nonneg (‖ζ‖ ^ 4 - 1),
        show ‖ζ‖ ^ 8 = ((‖ζ‖ ^ 2) ^ 2) ^ 2 by ring]
    have hsq := Complex.normSq_apply ζ
    rw [Complex.normSq_eq_norm_sq, hnn, one_pow] at hsq
    linarith
  have hζ4 : ζ ^ 4 = Complex.I ∨ ζ ^ 4 = -Complex.I := by
    have hfac : (ζ ^ 4 - Complex.I) * (ζ ^ 4 + Complex.I) = 0 := by
      calc (ζ ^ 4 - Complex.I) * (ζ ^ 4 + Complex.I) = ζ ^ 8 - Complex.I ^ 2 := by ring
        _ = -1 - (-1) := by rw [h8, Complex.I_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hζ2_re : (ζ ^ 2).re = (Real.sqrt 2)⁻¹ ∨ (ζ ^ 2).re = -(Real.sqrt 2)⁻¹ := by
    rcases hζ4 with h4 | h4
    · let r : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I)
      have hr2 : r ^ 2 = Complex.I := by
        dsimp only [r]; ring_nf; rw [hsq2, Complex.I_sq]; ring
      have hfac : (ζ ^ 2 - r) * (ζ ^ 2 + r) = 0 := by
        calc (ζ ^ 2 - r) * (ζ ^ 2 + r) = ζ ^ 4 - r ^ 2 := by ring
          _ = 0 := by rw [h4, hr2, sub_self]
      rcases mul_eq_zero.mp hfac with h | h
      · left; rw [sub_eq_zero.mp h]; simp [r, ← Complex.ofReal_inv]
      · right; rw [eq_neg_of_add_eq_zero_left h]; simp [r, ← Complex.ofReal_inv]
    · let r : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (1 - Complex.I)
      have hr2 : r ^ 2 = -Complex.I := by
        dsimp only [r]; ring_nf; rw [hsq2, Complex.I_sq]; ring
      have hfac : (ζ ^ 2 - r) * (ζ ^ 2 + r) = 0 := by
        calc (ζ ^ 2 - r) * (ζ ^ 2 + r) = ζ ^ 4 - r ^ 2 := by ring
          _ = 0 := by rw [h4, hr2, sub_self]
      rcases mul_eq_zero.mp hfac with h | h
      · left; rw [sub_eq_zero.mp h]; simp [r, ← Complex.ofReal_inv]
      · right; rw [eq_neg_of_add_eq_zero_left h]; simp [r, ← Complex.ofReal_inv]
  have hre2 : (ζ ^ 2).re = ζ.re ^ 2 - ζ.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_inv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; exact hsqrt2_sq.symm
  -- Hence `(2a + 2b√2)^2 = 2 ± √2`, contradicting `irrational_sqrt_two`!
  let p : ℚ := 2 * a
  let q : ℚ := 2 * b
  have hpq : ((p : ℝ) + (q : ℝ) * Real.sqrt 2) ^ 2 = 2 + Real.sqrt 2 ∨
      ((p : ℝ) + (q : ℝ) * Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 := by
    have h2u : (2 * ζ.re) ^ 2 = 2 + 2 * (ζ ^ 2).re := by linarith
    have h2u' : 2 * ζ.re = (p : ℝ) + (q : ℝ) * Real.sqrt 2 := by
      simp only [p, q, hre]; push_cast; ring
    rw [h2u'] at h2u
    rcases hζ2_re with h | h
    · left; rw [h, hsqrt2_inv] at h2u; linarith
    · right; rw [h, hsqrt2_inv] at h2u; linarith
  have hcontra : ∀ s : ℚ, s = 1 ∨ s = -1 →
      ((p : ℝ) + (q : ℝ) * Real.sqrt 2) ^ 2 = 2 + (s : ℝ) * Real.sqrt 2 → False := by
    intro s hs heq
    have hexp : ((p ^ 2 + 2 * q ^ 2 - 2 : ℚ) : ℝ) = ((s - 2 * p * q : ℚ) : ℝ) * Real.sqrt 2 := by
      push_cast
      have h := heq
      ring_nf at h
      rw [hsqrt2_sq] at h
      linarith
    have hcoeff0 : s - 2 * p * q = 0 := by
      by_contra hne
      have hrat : Real.sqrt 2 = ((p ^ 2 + 2 * q ^ 2 - 2) / (s - 2 * p * q) : ℚ) := by
        have hneR : ((s - 2 * p * q : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
        rw [Rat.cast_div]
        exact (eq_div_iff hneR).mpr (by rw [mul_comm]; exact hexp.symm)
      exact irrational_sqrt_two.ne_rat ((p ^ 2 + 2 * q ^ 2 - 2) / (s - 2 * p * q)) hrat
    have hsum2 : p ^ 2 + 2 * q ^ 2 = 2 := by
      rw [hcoeff0, Rat.cast_zero, zero_mul] at hexp
      have h0 : p ^ 2 + 2 * q ^ 2 - 2 = 0 := Rat.cast_injective (α := ℝ) (by simpa using hexp)
      linarith
    have h2pq : 2 * p * q = s := by linarith
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hdiff_sq : (p ^ 2 - 2 * q ^ 2) ^ 2 = 2 := by
      calc (p ^ 2 - 2 * q ^ 2) ^ 2 = (p ^ 2 + 2 * q ^ 2) ^ 2 - 2 * (2 * p * q) ^ 2 := by ring
        _ = 2 ^ 2 - 2 * s ^ 2 := by rw [hsum2, h2pq]
        _ = 2 := by rw [hs2]; norm_num
    have hsqrt_rat : Real.sqrt 2 = (|p ^ 2 - 2 * q ^ 2| : ℚ) := by
      have hnn : (0 : ℝ) ≤ ((|p ^ 2 - 2 * q ^ 2| : ℚ) : ℝ) := by positivity
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) hnn]
      have habs : (|p ^ 2 - 2 * q ^ 2| : ℚ) ^ 2 = 2 := by rw [sq_abs]; exact hdiff_sq
      exact_mod_cast habs.symm
    exact irrational_sqrt_two.ne_rat |p ^ 2 - 2 * q ^ 2| hsqrt_rat
  rcases hpq with h | h
  · exact hcontra 1 (Or.inl rfl) (by simpa using h)
  · exact hcontra (-1) (Or.inr rfl) (by push_cast; linarith)

/-- Every scalar Clifford matrix `λ • 1` has `λ = exp(i π / 4)^r` for some `r : Fin 8`. -/
theorem clifford_global_phase_eighth_root {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) {c : ℂ}
    (hscalar : C.matrix.1 = c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) :
    ∃ r : Fin 8, c = Complex.exp (Complex.I * Real.pi / 4) ^ r.1 := by
  have hc_in : InQSqrt2I c := by
    have h := clifford_entries_inQSqrt2I hC (fun _ ↦ false) (fun _ ↦ false)
    simpa [hscalar] using h
  have hdet4 : c ^ (2 ^ (n + 2)) = 1 := by
    have hd := clifford_det_pow_four hC
    rw [hscalar, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul] at hd
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    rw [hcard, show 2 ^ n * 4 = 2 ^ (n + 2) by ring] at hd
    exact hd
  -- By strong induction on `m`, `InQSqrt2I z ∧ z ^ (2 ^ m) = 1 → z ^ 8 = 1`.
  have hpow8 : ∀ (m : ℕ) (z : ℂ), InQSqrt2I z → z ^ (2 ^ m) = 1 → z ^ 8 = 1 := by
    intro m
    induction m with
    | zero => intro z _ h; simp only [pow_zero, pow_one] at h; rw [h]; norm_num
    | succ m ih =>
      intro z hz hpow
      by_cases hm : m < 3
      · have hdvd : 2 ^ (m + 1) ∣ 8 := by interval_cases m <;> decide
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, pow_mul, hpow, one_pow]
      · have hsq : (z ^ 2) ^ (2 ^ m) = 1 := by
          rw [← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by ring]; exact hpow
        have h16 : (z ^ 2) ^ 8 = 1 := ih (z ^ 2) (by rw [sq]; exact inQSqrt2I_mul hz hz) hsq
        have hfac : (z ^ 8 - 1) * (z ^ 8 + 1) = 0 := by
          calc (z ^ 8 - 1) * (z ^ 8 + 1) = (z ^ 2) ^ 8 - 1 := by ring
            _ = 0 := by rw [h16, sub_self]
        rcases mul_eq_zero.mp hfac with h1 | hneg
        · exact sub_eq_zero.mp h1
        · exact absurd hz (not_inQSqrt2I_of_pow_eight_eq_neg_one (eq_neg_of_add_eq_zero_left hneg))
  have hc8 : c ^ 8 = 1 := hpow8 (n + 2) c hc_in hdet4
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  have hω2 : ω ^ 2 = Complex.I := by
    dsimp only [ω]; rw [sq, ← Complex.exp_add]
    have h : Complex.I * Real.pi / 4 + Complex.I * Real.pi / 4 = Real.pi / 2 * Complex.I := by ring
    rw [h, Complex.exp_mul_I]; simp
  have hprod : (c - ω ^ 0) * (c - ω ^ 1) * (c - ω ^ 2) * (c - ω ^ 3) *
      (c - ω ^ 4) * (c - ω ^ 5) * (c - ω ^ 6) * (c - ω ^ 7) = c ^ 8 - 1 := by
    have hω4 : ω ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hω2, Complex.I_sq]
    have hω5 : ω ^ 5 = -ω := by rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, hω4]; ring
    have hω6 : ω ^ 6 = -Complex.I := by rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, hω4, hω2]; ring
    have hω3 : ω ^ 3 = Complex.I * ω := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hω2]; ring
    have hω7 : ω ^ 7 = -Complex.I * ω := by
      rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, hω4, hω3]; ring
    rw [pow_zero, pow_one, hω2, hω3, hω4, hω5, hω6, hω7]
    calc (c - 1) * (c - ω) * (c - Complex.I) * (c - Complex.I * ω) *
          (c - -1) * (c - -ω) * (c - -Complex.I) * (c - -Complex.I * ω)
        = ((c ^ 2 - 1) * (c ^ 2 - Complex.I ^ 2)) *
          ((c ^ 2 - ω ^ 2) * (c ^ 2 - Complex.I ^ 2 * ω ^ 2)) := by ring
      _ = ((c ^ 2 - 1) * (c ^ 2 + 1)) * ((c ^ 2 - Complex.I) * (c ^ 2 + Complex.I)) := by
            rw [Complex.I_sq, hω2]; ring
      _ = (c ^ 4 - 1) * (c ^ 4 - Complex.I ^ 2) := by ring
      _ = c ^ 8 - 1 := by rw [Complex.I_sq]; ring
  rw [hc8, sub_self] at hprod
  simp only [mul_eq_zero, sub_eq_zero] at hprod
  rcases hprod with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩
  · exact ⟨4, h⟩
  · exact ⟨5, h⟩
  · exact ⟨6, h⟩
  · exact ⟨7, h⟩

/-! ### Full Clifford canonical form decomposition -/

/-- Matrix of a symmetric binary phase circuit `Φ(Q) = S_{diag Q} * CNOT(L⁻¹) * (∏ CZ_{pairs}) *
CNOT(L)` realizing `SymplecticMat.ofPhase Q hsym`. -/
private theorem exists_phase_clifford_of_symm {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Q.transpose = Q) :
    ∃ (dS : Finset (Fin n)) (L : GL (Fin n) (ZMod 2)) (pairs : List (Fin n × Fin n))
      (hne : ∀ p ∈ pairs, p.1 ≠ p.2),
      (pairs.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      2 * pairs.length ≤ n ∧
      ∃ C : Circuit n,
        Circuit.IsOver cliffordGateSet C ∧
        C.matrix =
          Circuit.matrix (dS.toList.map placedS) *
          (cnotUnitary L⁻¹ *
            ((pairs.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne p hp)) czGate).prod) *
            cnotUnitary L) ∧
        HasSymplecticAction C.matrix (SymplecticMat.ofPhase Q hsym) := by
  classical
  let dS : Finset (Fin n) := Finset.univ.filter fun i ↦ Q i i = 1
  let Qdiag : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ if i = j then Q i i else 0
  let Q0 : Matrix (Fin n) (Fin n) (ZMod 2) := Q + Qdiag
  have h2z : ∀ z : ZMod 2, z + z = 0 := by decide
  have hQ0_sym : Q0.transpose = Q0 := by
    ext i j; have h := congrFun (congrFun hsym i) j
    simp only [Q0, Qdiag, Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply] at h ⊢
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij, h]
  have hQ0_diag : ∀ i, Q0 i i = 0 := fun i ↦ by simp [Q0, Qdiag, h2z]
  obtain ⟨L, pairs, hne, hpw, hlen, hcong⟩ := alternating_congruence Q0 hQ0_sym hQ0_diag
  obtain ⟨CL, hCL_over, hCL_mat⟩ := exists_cnotCircuit_of_invertible L
  obtain ⟨CLinv, hCLinv_over, hCLinv_mat⟩ := exists_cnotCircuit_of_invertible L⁻¹
  let Ccz : Circuit n := (pairs.attach.reverse.map fun ⟨p, hp⟩ ↦
    circuitCZ p.1 p.2 (hne p hp)).flatten
  let CS : Circuit n := dS.toList.map placedS
  let C : Circuit n := CL ++ Ccz ++ CLinv ++ CS
  have hCcz_over : Circuit.IsOver cliffordGateSet Ccz := by
    intro g hg; obtain ⟨L', hL', hgL'⟩ := List.mem_flatten.mp hg
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hL'
    exact circuitCZ_isOver _ _ _ g hgL'
  have hCS_over : Circuit.IsOver cliffordGateSet CS := by
    intro g hg; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; exact placedS_mem_clifford q
  have hCcz_mat : Ccz.matrix =
      (pairs.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne p hp)) czGate).prod := by
    have haux : ∀ (ps : List (Fin n × Fin n)) (hne' : ∀ p ∈ ps, p.1 ≠ p.2),
        Circuit.matrix ((ps.attach.reverse.map fun ⟨p,
          hp⟩ ↦ circuitCZ p.1 p.2 (hne' p hp)).flatten) =
          (ps.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne' p hp)) czGate).prod := by
      intro ps; induction ps with
      | nil => intro _; simp
      | cons p ps ih =>
        intro hne'
        have hsplit : ((p :: ps).attach.reverse.map fun ⟨q, hq⟩ ↦
            circuitCZ q.1 q.2 (hne' q hq)).flatten =
            (ps.attach.reverse.map fun ⟨q, hq⟩ ↦
              circuitCZ q.1 q.2 (hne' q (List.mem_cons_of_mem _ hq))).flatten ++
            circuitCZ p.1 p.2 (hne' p List.mem_cons_self) := by
          simp only [List.attach_cons, List.reverse_cons, List.map_append, List.map_singleton,
            List.flatten_append, List.flatten_singleton, List.map_reverse, List.map_map]
          rfl
        rw [hsplit, Circuit.matrix_append, circuitCZ_matrix,
          ih (fun q hq ↦ hne' q (List.mem_cons_of_mem _ hq)), List.attach_cons,
          List.map_cons, List.prod_cons, List.map_map]
        rfl
    exact haux pairs hne
  have hCcz_symp : HasSymplecticAction Ccz.matrix
      (SymplecticMat.ofPhase (matchingMatrix pairs) (by
        have hsym_p : ∀ (ps : List (Fin n × Fin n)),
            (matchingMatrix ps).transpose = matchingMatrix ps := by
          intro ps; induction ps with
          | nil => simp [matchingMatrix_nil]
          | cons p ps ih =>
            rw [matchingMatrix_cons, Matrix.transpose_add, ih]
            congr 1; ext i j
            simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply]
            have e1 : (p.1 = j ∧ p.2 = i) ↔ (p.2 = i ∧ p.1 = j) := and_comm
            have e2 : (p.2 = j ∧ p.1 = i) ↔ (p.1 = i ∧ p.2 = j) := and_comm
            rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, add_comm]
        exact hsym_p pairs)) := by
    rw [hCcz_mat]
    have haux : ∀ (ps : List (Fin n × Fin n)) (hne' : ∀ p ∈ ps, p.1 ≠ p.2)
        (hsym' : (matchingMatrix ps).transpose = matchingMatrix ps),
        HasSymplecticAction
          ((ps.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne' p hp)) czGate).prod)
          (SymplecticMat.ofPhase (matchingMatrix ps) hsym') := by
      intro ps; induction ps with
      | nil =>
        intro _ _
        simp only [List.attach_nil, List.map_nil, List.prod_nil]
        convert hasSymplecticAction_one using 1
        ext i j
        · simp
        · simp
        · simp [matchingMatrix_nil]
        · simp
      | cons p ps ih =>
        intro hne' hsym'
        have hsym_ps : (matchingMatrix ps).transpose = matchingMatrix ps := by
          ext i j
          have h1 : ∀ l : List (Fin n × Fin n), (matchingMatrix l).transpose =
            matchingMatrix l := by
            intro l; induction l with
            | nil => simp [matchingMatrix_nil]
            | cons q l ihl =>
              rw [matchingMatrix_cons, Matrix.transpose_add, ihl]; congr 1
              ext u v; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single,
                Matrix.of_apply]
              have e1 : (q.1 = v ∧ q.2 = u) ↔ (q.2 = u ∧ q.1 = v) := and_comm
              have e2 : (q.2 = v ∧ q.1 = u) ↔ (q.1 = u ∧ q.2 = v) := and_comm
              rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, add_comm]
          exact congrFun (congrFun (h1 ps) i) j
        have hhm := hasSymplecticAction_mul
          (hasSymplecticAction_cz p.1 p.2 (hne' p List.mem_cons_self))
          (ih (fun q hq ↦ hne' q (List.mem_cons_of_mem _ hq)) hsym_ps)
        have hprod_eq :
            ((p :: ps).attach.map fun ⟨q, hq⟩ ↦ place (wire2 q.1 q.2 (hne' q hq)) czGate).prod =
            place (wire2 p.1 p.2 (hne' p List.mem_cons_self)) czGate *
            (ps.attach.map fun ⟨q, hq⟩ ↦
              place (wire2 q.1 q.2 (hne' q (List.mem_cons_of_mem _ hq))) czGate).prod := by
          simp only [List.attach_cons, List.map_cons, List.prod_cons, List.map_map]; rfl
        rw [hprod_eq]
        convert hhm using 1
        ext i j
        · simp
        · simp
        · simp [matchingMatrix_cons]
        · simp
    exact haux pairs hne _
  have hQdiag_sym : Qdiag.transpose = Qdiag := by
    ext i j; simp only [Qdiag, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hCS_symp : HasSymplecticAction CS.matrix (SymplecticMat.ofPhase Qdiag hQdiag_sym) := by
    have haux : ∀ (l : List (Fin n)), l.Nodup →
        HasSymplecticAction (Circuit.matrix (l.map placedS))
          (SymplecticMat.ofPhase (Matrix.of fun i j ↦ if i = j ∧ i ∈ l then 1 else 0) (by
            ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
            by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h])) := by
      intro l; induction l with
      | nil =>
        intro _
        simp only [List.map_nil, Circuit.matrix_nil]
        convert hasSymplecticAction_one using 1
        ext <;> simp
      | cons a l ih =>
        intro hnd
        obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, Circuit.matrix_cons]
        have hm := hasSymplecticAction_mul (ih hlnd) (hasSymplecticAction_placedS a)
        convert hm using 1
        ext i j
        · simp
        · simp
        · simp only [SymplecticMat.mul_E, SymplecticMat.ofPhase_A, SymplecticMat.ofPhase_E,
            SymplecticMat.ofPhase_D, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply,
            Matrix.of_apply, Matrix.single]
          by_cases hij : i = j
          · subst hij
            by_cases hia : i = a
            · subst hia; simp [hanl]
            · simp [hia, Ne.symm hia]
          · have hnot : ¬(a = i ∧ a = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
            simp [hij, hnot]
        · simp
    have h1 := haux dS.toList (Finset.nodup_toList dS)
    convert h1 using 1
    ext i j
    · simp
    · simp
    · simp only [SymplecticMat.ofPhase_E, Qdiag, Matrix.of_apply, Finset.mem_toList]
      by_cases hij : i = j
      · subst hij
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases hz2 (Q i i) with h0 | h1'
        · simp [dS, h0]
        · simp [dS, h1']
      · simp [hij]
    · simp
  refine ⟨dS, L, pairs, hne, hpw, hlen, C,
    isOver_append (isOver_append (isOver_append
      (isOver_mono cnotGateSet_subset_clifford hCL_over) hCcz_over)
      (isOver_mono cnotGateSet_subset_clifford hCLinv_over)) hCS_over, ?_, ?_⟩
  · simp only [C, CS, Circuit.matrix_append, hCL_mat, hCLinv_mat, hCcz_mat, mul_assoc]
  · simp only [C, Circuit.matrix_append, hCL_mat, hCLinv_mat]
    have h1 := hasSymplecticAction_mul hCS_symp
      (hasSymplecticAction_mul (hasSymplecticAction_cnotUnitary L⁻¹)
        (hasSymplecticAction_mul hCcz_symp (hasSymplecticAction_cnotUnitary L)))
    convert h1 using 1
    ext i j
    · simp [← Matrix.mul_assoc]
    · simp
    · simp only [SymplecticMat.mul_A, SymplecticMat.mul_E,
        SymplecticMat.ofPhase_A, SymplecticMat.ofPhase_B, SymplecticMat.ofPhase_E,
        SymplecticMat.ofPhase_D, SymplecticMat.ofCNOT_A, SymplecticMat.ofCNOT_B,
        SymplecticMat.ofCNOT_E, SymplecticMat.ofCNOT_D, Matrix.mul_zero, Matrix.zero_mul,
        add_zero, zero_add, Matrix.one_mul]
      have hL1 : (L⁻¹).val * L.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
      have hL2 : (L⁻¹).inv = L.val := rfl
      rw [hL1, Matrix.mul_one, hL2, ← Matrix.mul_assoc]
      have hQ0_eq : L.val.transpose * matchingMatrix pairs * L.val = Q0 := hcong
      have hQsum : Qdiag + Q0 = Q := by
        ext a b; dsimp only [Q0]
        rw [Matrix.add_apply, Matrix.add_apply, add_left_comm, h2z, add_zero]
      rw [hQ0_eq, hQsum]
    · simp only [SymplecticMat.mul_B, SymplecticMat.mul_D,
        SymplecticMat.ofPhase_B, SymplecticMat.ofPhase_E, SymplecticMat.ofPhase_D,
        SymplecticMat.ofCNOT_B, SymplecticMat.ofCNOT_E, SymplecticMat.ofCNOT_D,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
      have hL2 : (L⁻¹).inv = L.val := rfl
      rw [hL2, ← Matrix.transpose_mul, L.inv_val, Matrix.transpose_one]

/-- Symplectic action of `H^{\otimes J}` (`J.toList.map placedH`). -/
private theorem hasSymplecticAction_hadamard_subset {n : ℕ} (J : Finset (Fin n)) :
    HasSymplecticAction (Circuit.matrix (J.toList.map placedH))
      ((SymplecticMat.one n).mulHadamardLeft J) := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      HasSymplecticAction (Circuit.matrix (l.map placedH))
        ((SymplecticMat.one n).mulHadamardLeft l.toFinset) := by
    intro l; induction l with
    | nil =>
      intro _
      simp only [List.map_nil, Circuit.matrix_nil]
      convert hasSymplecticAction_one using 1
      ext <;> simp
    | cons a l ih =>
      intro hnd
      obtain ⟨hanl, hlnd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, Circuit.matrix_cons]
      have hm := hasSymplecticAction_mul (ih hlnd) (hasSymplecticAction_placedH a)
      convert hm using 1
      ext i j <;> (
        simp only [SymplecticMat.mul_A, SymplecticMat.mul_B, SymplecticMat.mul_E,
          SymplecticMat.mul_D, SymplecticMat.mulHadamardLeft_A, SymplecticMat.mulHadamardLeft_B,
          SymplecticMat.mulHadamardLeft_E, SymplecticMat.mulHadamardLeft_D,
          SymplecticMat.one_A, SymplecticMat.one_B, SymplecticMat.one_E, SymplecticMat.one_D,
          Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Matrix.zero_apply, List.toFinset_cons, Finset.mem_insert, Finset.mem_singleton]
        by_cases hia : i = a
        · subst hia
          have hnil : i ∉ l.toFinset := by simpa using hanl
          rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · simp [hnil]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · by_cases hil : i ∈ l.toFinset <;> simp [hia, hil]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h)
  have h := haux J.toList (Finset.nodup_toList J)
  simpa using h

/-- **Clifford Canonical Form (self-contained, Section 4.1)**: Every `n`-qubit Clifford circuit `C`
decomposes into an eighth-root-of-unity global phase `exp(i π / 4)^r`, a Pauli string
`pauliXZ a b`, a Hadamard subset `H_J`, two symmetric phase layers (each a depth-1 `S` subset
times a CNOT-conjugated disjoint `CZ` matching of `≤ n / 2` pairs, the second conjugated by
`H^{\otimes n}`), and a single invertible CNOT layer `cnotUnitary A'`. -/
theorem clifford_canonical_form {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) :
    ∃ (r : Fin 8) (a b : Fin n → ZMod 2)
      (J d₁ d₂ : Finset (Fin n)) (A' L₁ L₂ : GL (Fin n) (ZMod 2))
      (p₁ p₂ : List (Fin n × Fin n))
      (hne₁ : ∀ p ∈ p₁, p.1 ≠ p.2) (hne₂ : ∀ p ∈ p₂, p.1 ≠ p.2),
      (p₁.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (p₂.Pairwise fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      2 * p₁.length ≤ n ∧ 2 * p₂.length ≤ n ∧
      C.matrix.1 =
        (Complex.exp (Complex.I * Real.pi / 4) ^ r.1) •
        (pauliXZ a b *
          Circuit.matrix (J.toList.map placedH) *
          Circuit.matrix (d₁.toList.map placedS) *
          (cnotUnitary L₁⁻¹ *
            (p₁.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne₁ p hp)) czGate).prod *
            cnotUnitary L₁) *
          cnotUnitary A' *
          Circuit.matrix ((Finset.univ : Finset (Fin n)).toList.map placedH) *
          Circuit.matrix (d₂.toList.map placedS) *
          (cnotUnitary L₂⁻¹ *
            (p₂.attach.map fun ⟨p, hp⟩ ↦ place (wire2 p.1 p.2 (hne₂ p hp)) czGate).prod *
            cnotUnitary L₂) *
          Circuit.matrix ((Finset.univ : Finset (Fin n)).toList.map placedH)).1 := by
  classical
  obtain ⟨M, hM⟩ := clifford_symplectic_action hC
  obtain ⟨J, hA'u⟩ := M.exists_hadamard_invertible_topLeft
  let M' := M.mulHadamardLeft J
  let A' : GL (Fin n) (ZMod 2) := hA'u.unit
  have hA'val : A'.val = M'.A := rfl
  let P₁ : Matrix (Fin n) (Fin n) (ZMod 2) := M'.E * A'.inv
  let Q₁ : Matrix (Fin n) (Fin n) (ZMod 2) := A'.inv * M'.B
  have hP₁_sym : P₁.transpose = P₁ := by
    have h := M'.sym_AE
    calc P₁.transpose = (A'.inv).transpose * M'.E.transpose := Matrix.transpose_mul _ _
      _ = (A'.inv).transpose * (M'.E.transpose * A'.val) * A'.inv := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, A'.val_inv, Matrix.mul_one]
      _ = (A'.inv).transpose * (M'.A.transpose * M'.E) * A'.inv := by
            rw [hA'val]; congr 2; simpa [Matrix.transpose_mul] using h
      _ = (A'.inv).transpose * A'.val.transpose * M'.E * A'.inv := by
        simp [hA'val, Matrix.mul_assoc]
      _ = P₁ := by rw [← Matrix.transpose_mul, A'.val_inv, Matrix.transpose_one, Matrix.one_mul]
  have hQ₁_sym : Q₁.transpose = Q₁ := by
    have h := M'.sym_AB
    calc Q₁.transpose = M'.B.transpose * (A'.inv).transpose := Matrix.transpose_mul _ _
      _ = A'.inv * (A'.val * M'.B.transpose) * (A'.inv).transpose := by
            rw [← Matrix.mul_assoc A'.inv, A'.inv_val, Matrix.one_mul]
      _ = A'.inv * (M'.B * M'.A.transpose) * (A'.inv).transpose := by
            rw [hA'val]; congr 2; simpa [Matrix.transpose_mul] using h.symm
      _ = A'.inv * M'.B * (A'.val.transpose * (A'.inv).transpose) := by
            simp [hA'val, Matrix.mul_assoc]
      _ = Q₁ := by rw [← Matrix.transpose_mul, A'.inv_val, Matrix.transpose_one, Matrix.mul_one]
  -- Construct canonical circuits for `Φ(P₁)`, `Φ(Q₁)`, `CNOT(A')`, `H_J`, `H^{\otimes n}`.
  obtain ⟨d₁, L₁, p₁, hne₁, hpw₁, hlen₁, CP₁, hCP₁_over, hCP₁_mat, hCP₁_symp⟩ :=
    exists_phase_clifford_of_symm P₁ hP₁_sym
  obtain ⟨d₂, L₂, p₂, hne₂, hpw₂, hlen₂, CQ₁, hCQ₁_over, hCQ₁_mat, hCQ₁_symp⟩ :=
    exists_phase_clifford_of_symm Q₁ hQ₁_sym
  obtain ⟨CA, hCA_over, hCA_mat⟩ := exists_cnotCircuit_of_invertible A'
  let CHJ : Circuit n := J.toList.map placedH
  let CHall : Circuit n := (Finset.univ : Finset (Fin n)).toList.map placedH
  have hCHJ_over : Circuit.IsOver cliffordGateSet CHJ := fun g hg ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; exact placedH_mem_clifford q
  have hCHall_over : Circuit.IsOver cliffordGateSet CHall := fun g hg ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg; exact placedH_mem_clifford q
  -- Canonical unitary `U_can` (assembled in circuit order so `Circuit.matrix C_can = U_can`).
  let C_can : Circuit n := CHall ++ CQ₁ ++ CHall ++ CA ++ CP₁ ++ CHJ
  have hC_can_over : Circuit.IsOver cliffordGateSet C_can :=
    isOver_append (isOver_append (isOver_append (isOver_append (isOver_append
      hCHall_over hCQ₁_over) hCHall_over) (isOver_mono cnotGateSet_subset_clifford hCA_over))
      hCP₁_over) hCHJ_over
  -- Show `C_can.matrix` has the EXACT SAME symplectic matrix `M` as `C`!
  have hC_can_symp : HasSymplecticAction C_can.matrix M := by
    simp only [C_can, Circuit.matrix_append, hCA_mat]
    have hH_all := hasSymplecticAction_hadamard_subset (Finset.univ : Finset (Fin n))
    have hH_J := hasSymplecticAction_hadamard_subset J
    have hm := hasSymplecticAction_mul hH_J
      (hasSymplecticAction_mul hCP₁_symp
        (hasSymplecticAction_mul (hasSymplecticAction_cnotUnitary A')
          (hasSymplecticAction_mul hH_all (hasSymplecticAction_mul hCQ₁_symp hH_all))))
    convert hm using 1
    -- Verify the block product equals `M`!
    have hH2_symp : ∀ (M0 : SymplecticMat n), (M0.mulHadamardLeft J).mulHadamardLeft J = M0 := by
      intro M0; ext i j <;> (
        simp only [SymplecticMat.mulHadamardLeft_A, SymplecticMat.mulHadamardLeft_B,
          SymplecticMat.mulHadamardLeft_E, SymplecticMat.mulHadamardLeft_D, Matrix.of_apply]
        by_cases h : i ∈ J <;> simp [h])
    have h2z : ∀ X : Matrix (Fin n) (Fin n) (ZMod 2), X + X = 0 := fun X ↦ by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hD' : M'.D = A'.inv.transpose + P₁ * M'.B := by
      have h := M'.orth_col
      have h1 : A'.val.transpose * M'.D = 1 + M'.E.transpose * M'.B := by
        have := congrArg (· + M'.E.transpose * M'.B) h
        simpa [hA'val, add_assoc, h2z] using this
      calc M'.D = (A'.inv.transpose * A'.val.transpose) * M'.D := by
              rw [← Matrix.transpose_mul, A'.val_inv, Matrix.transpose_one, Matrix.one_mul]
        _ = A'.inv.transpose * (1 + M'.E.transpose * M'.B) := by rw [Matrix.mul_assoc, h1]
        _ = A'.inv.transpose + P₁.transpose * M'.B := by
              simp [P₁, Matrix.mul_add, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = A'.inv.transpose + P₁ * M'.B := by rw [hP₁_sym]
    -- Show the right-hand product without `H_J` equals `M'`, then left-multiplying by `H_J` gives
    -- `M`!
    have hprod_M' :
        (SymplecticMat.ofPhase P₁ hP₁_sym).mul
          ((SymplecticMat.ofCNOT A').mul
            (((SymplecticMat.one n).mulHadamardLeft Finset.univ).mul
              ((SymplecticMat.ofPhase Q₁ hQ₁_sym).mul
                ((SymplecticMat.one n).mulHadamardLeft Finset.univ)))) = M' := by
      have hHuniv : (SymplecticMat.one n).mulHadamardLeft Finset.univ =
          ⟨0, 1, 1, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩ := by
        ext i j <;> simp [Matrix.one_apply]
      rw [hHuniv]
      ext i j
      · simp [hA'val]
      · simp [Q₁]
      · simp [P₁]
      · simp only [SymplecticMat.mul_B, SymplecticMat.mul_D,
          SymplecticMat.ofPhase_A, SymplecticMat.ofPhase_B,
          SymplecticMat.ofPhase_E, SymplecticMat.ofPhase_D, SymplecticMat.ofCNOT_A,
          SymplecticMat.ofCNOT_B, SymplecticMat.ofCNOT_E, SymplecticMat.ofCNOT_D,
          Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
        rw [hD', add_comm]
        simp only [Q₁, ← Matrix.mul_assoc, A'.val_inv, Matrix.mul_one]
    have hmulHJ : ((SymplecticMat.one n).mulHadamardLeft J).mul M' = M'.mulHadamardLeft J := by
      ext i j <;> (
        simp only [SymplecticMat.mul_A, SymplecticMat.mul_B, SymplecticMat.mul_E,
          SymplecticMat.mul_D, SymplecticMat.mulHadamardLeft_A, SymplecticMat.mulHadamardLeft_B,
          SymplecticMat.mulHadamardLeft_E, SymplecticMat.mulHadamardLeft_D,
          SymplecticMat.one_A, SymplecticMat.one_B, SymplecticMat.one_E, SymplecticMat.one_D,
          Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
        by_cases hi : i ∈ J
        · rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · simp [hi]
          · intro k _ hk; simp [hi, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
          · intro k _ hk; simp [hi, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · simp [hi]
          · intro k _ hk; simp [hi, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
          · intro k _ hk; simp [hi, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h)
    rw [hprod_M', hmulHJ]
    exact (hH2_symp M).symm
  -- Build a Clifford circuit `C_can_inv` for `C_can.matrix⁻¹`!
  have hinv_cliff : ∀ {C0 : Circuit n}, Circuit.IsOver cliffordGateSet C0 →
      ∃ C0inv : Circuit n, Circuit.IsOver cliffordGateSet C0inv ∧ C0inv.matrix = C0.matrix⁻¹ := by
    intro C0 h0
    induction C0 with
    | nil => exact ⟨[], isOver_nil _, by simp⟩
    | cons g C0 ih =>
      obtain ⟨C0inv, h0inv, h0mat⟩ := ih (fun g' hg' ↦ h0 g' (List.mem_cons_of_mem _ hg'))
      have hg := h0 g List.mem_cons_self
      have hg_inv : ∃ Cg : Circuit n, Circuit.IsOver cliffordGateSet Cg ∧
          Cg.matrix = g.matrix⁻¹ := by
        rcases eq_placedClifford_of_mem_clifford hg with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, t, hct, rfl⟩
        · refine ⟨[placedH q], isOver_cons (placedH_mem_clifford q) (isOver_nil _), ?_⟩
          rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedH_matrix]
          apply eq_inv_of_mul_eq_one_left
          have hH2 : Gate.hadamard * Gate.hadamard = 1 := by
            apply Subtype.ext; ext y w
            have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
              rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
            have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ u : Fin 1 → Bool, f u =
                f (fun _ ↦ false) + f (fun _ ↦ true) := by
              intro f
              let e : Bool ≃ (Fin 1 → Bool) :=
                { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0, left_inv := fun _ ↦ rfl,
                  right_inv := fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
              rw [← Fintype.sum_equiv e (fun b ↦ f (e b)) f (fun _ ↦ rfl), Fintype.sum_bool,
                add_comm]
              rfl
            rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply, hsum1]
            simp only [Gate.hadamard_apply]
            have hyw : y = w ↔ y 0 = w 0 :=
              ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
            rw [if_congr hyw rfl rfl]
            cases y 0 <;> cases w 0 <;> simp <;> ring_nf <;> rw [hsq] <;> ring
          rw [← map_mul, hH2, map_one]
        · refine ⟨circuitSdg q, circuitSdg_isOver _, ?_⟩
          rw [circuitSdg_matrix, placedS_matrix]
          apply eq_inv_of_mul_eq_one_left
          rw [← map_mul, phaseSdg_mul_phaseS, map_one]
        · refine ⟨[placedCNOT c t hct],
            isOver_cons (placedCNOT_mem_clifford c t hct) (isOver_nil _), ?_⟩
          rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedCNOT_matrix]
          apply eq_inv_of_mul_eq_one_left
          have hC2 : Gate.cnot * Gate.cnot = 1 := by
            apply Subtype.ext; ext y w
            rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
              Finset.sum_eq_single (Function.update w 1 (w 1 ^^ w 0))]
            · simp only [Gate.cnot_apply, ↓reduceIte, mul_one, Function.update_self,
                Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
              have hinv : Function.update (Function.update w 1 (w 1 ^^ w 0)) 1
                  ((w 1 ^^ w 0) ^^ w 0) = w := by
                funext i; fin_cases i <;> simp [Function.update_self, Function.update_of_ne]
              rw [hinv]
            · intro u _ hu; rw [Gate.cnot_apply u w, ite_eq_right hu, mul_zero]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [← map_mul, hC2, map_one]
      obtain ⟨Cg, hCg_over, hCg_mat⟩ := hg_inv
      refine ⟨C0inv ++ Cg, isOver_append h0inv hCg_over, ?_⟩
      rw [Circuit.matrix_append, hCg_mat, h0mat, Circuit.matrix_cons, _root_.mul_inv_rev]
  obtain ⟨C_can_inv, hC_can_inv_over, hC_can_inv_mat⟩ := hinv_cliff hC_can_over
  -- Let `W = C.matrix * C_can.matrix⁻¹`; show `W * P(x, z) * W⁻¹ = ± P(x, z)`!
  let W : unitaryGroup (Fin n → Bool) ℂ := C.matrix * C_can.matrix⁻¹
  have hW_conj (x z : Fin n → ZMod 2) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      W.1 * (pauliXZ x z).1 * (W⁻¹).1 = s • (pauliXZ x z).1 := by
    -- First find `x₀, z₀` mapped by `M` to `(x, z)` using `M⁻¹` (`[[Dᵀ, Bᵀ], [Eᵀ, Aᵀ]]`).
    let x₀ : Fin n → ZMod 2 := M.D.transpose *ᵥ x + M.B.transpose *ᵥ z
    let z₀ : Fin n → ZMod 2 := M.E.transpose *ᵥ x + M.A.transpose *ᵥ z
    have hMx : M.A *ᵥ x₀ + M.B *ᵥ z₀ = x := by
      have hBA : M.A * M.B.transpose + M.B * M.A.transpose = 0 := by
        have h := M.sym_AB
        have h2z : ∀ X : Matrix (Fin n) (Fin n) (ZMod 2), X + X = 0 := fun X ↦ by
          ext i j; exact CharTwo.add_self_eq_zero _
        simpa [Matrix.transpose_mul, h2z] using congrArg (M.A * M.B.transpose + ·) h
      calc M.A *ᵥ x₀ + M.B *ᵥ z₀
          = (M.A * M.D.transpose + M.B * M.E.transpose) *ᵥ x +
            (M.A * M.B.transpose + M.B * M.A.transpose) *ᵥ z := by
              simp only [x₀, z₀, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]; abel
        _ = x := by rw [M.orth_row, hBA, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    have hMz : M.E *ᵥ x₀ + M.D *ᵥ z₀ = z := by
      have hED : M.E * M.D.transpose + M.D * M.E.transpose = 0 := by
        have h := M.sym_ED
        have h2z : ∀ X : Matrix (Fin n) (Fin n) (ZMod 2), X + X = 0 := fun X ↦ by
          ext i j; exact CharTwo.add_self_eq_zero _
        simpa [Matrix.transpose_mul, h2z] using congrArg (M.E * M.D.transpose + ·) h
      have hDA : M.E * M.B.transpose + M.D * M.A.transpose = 1 := by
        have h := congrArg Matrix.transpose M.orth_row
        simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, add_comm] using h
      calc M.E *ᵥ x₀ + M.D *ᵥ z₀
          = (M.E * M.D.transpose + M.D * M.E.transpose) *ᵥ x +
            (M.E * M.B.transpose + M.D * M.A.transpose) *ᵥ z := by
              simp only [x₀, z₀, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]; abel
        _ = z := by rw [hED, hDA, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    obtain ⟨c₁, hc₁⟩ := hM x₀ z₀
    obtain ⟨c₂, hc₂⟩ := hC_can_symp x₀ z₀
    rw [hMx, hMz] at hc₁ hc₂
    have hc₂_ne : c₂ ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hc₂
      have h1 : (pauliXZ x₀ z₀).1 = 0 := by
        calc (pauliXZ x₀ z₀).1
            = (C_can.matrix⁻¹).1 * (C_can.matrix.1 * (pauliXZ x₀ z₀).1 * (C_can.matrix⁻¹).1) *
                C_can.matrix.1 := by
                  simp only [← Submonoid.coe_mul, mul_assoc, inv_mul_cancel, inv_mul_cancel_left,
                    mul_one]
          _ = 0 := by rw [hc₂, Matrix.mul_zero, Matrix.zero_mul]
      have h00 := congrFun (congrFun h1 (vecBoolToZMod2.symm x₀)) (fun _ ↦ false)
      simp only [pauliXZ_apply, Matrix.zero_apply, Equiv.apply_symm_apply] at h00
      have hfalse0 : vecBoolToZMod2 (fun _ : Fin n ↦ false) = 0 := rfl
      rw [hfalse0, zero_add, ite_eq_left rfl] at h00
      exact pow_ne_zero _ (by norm_num) h00
    let s : ℂ := c₁ * c₂⁻¹
    have hconj : W.1 * (pauliXZ x z).1 * (W⁻¹).1 = s • (pauliXZ x z).1 := by
      have hW_val : W.1 = C.matrix.1 * (C_can.matrix⁻¹).1 := rfl
      have hWinv_val : (W⁻¹).1 = C_can.matrix.1 * (C.matrix⁻¹).1 := by
        simp [W, _root_.mul_inv_rev, Submonoid.coe_mul]
      have hP0 : (C_can.matrix⁻¹).1 * (pauliXZ x z).1 * C_can.matrix.1 =
          c₂⁻¹ • (pauliXZ x₀ z₀).1 := by
        have h := congrArg (fun M => c₂⁻¹ • ((C_can.matrix⁻¹).1 * M * C_can.matrix.1)) hc₂
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc₂_ne,
          one_smul] at h
        rw [← h]
        simp only [← Submonoid.coe_mul, mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one]
      rw [hW_val, hWinv_val]
      calc C.matrix.1 * (C_can.matrix⁻¹).1 * (pauliXZ x z).1 * (C_can.matrix.1 * (C.matrix⁻¹).1)
          = C.matrix.1 * ((C_can.matrix⁻¹).1 * (pauliXZ x z).1 * C_can.matrix.1) *
              (C.matrix⁻¹).1 := by simp only [Matrix.mul_assoc]
        _ = c₂⁻¹ • (C.matrix.1 * (pauliXZ x₀ z₀).1 * (C.matrix⁻¹).1) := by
              rw [hP0, Matrix.mul_smul, Matrix.smul_mul]
        _ = s • (pauliXZ x z).1 := by rw [hc₁, smul_smul, mul_comm c₂⁻¹ c₁]
    -- Show `s^2 = 1` by squaring both sides (`pauliXZ x z ^ 2 = ± 1`)!
    have hs2 : s ^ 2 = 1 := by
      have hsqP : (pauliXZ x z * pauliXZ x z).1 =
          ((-1 : ℂ) ^ (∑ i : Fin n, z i * x i).val) • (1 : Matrix _ _ ℂ) := by
        rw [pauliXZ_mul]
        have hx2 : x + x = 0 := funext fun i ↦ CharTwo.add_self_eq_zero _
        have hz2 : z + z = 0 := funext fun i ↦ CharTwo.add_self_eq_zero _
        rw [hx2, hz2, pauliXZ_zero]; rfl
      have hLHS : (W.1 * (pauliXZ x z).1 * (W⁻¹).1) * (W.1 * (pauliXZ x z).1 * (W⁻¹).1) =
          ((-1 : ℂ) ^ (∑ i : Fin n, z i * x i).val) • (1 : Matrix _ _ ℂ) := by
        have h1 : (W.1 * (pauliXZ x z).1 * (W⁻¹).1) * (W.1 * (pauliXZ x z).1 * (W⁻¹).1) =
            W.1 * ((pauliXZ x z).1 * (pauliXZ x z).1) * (W⁻¹).1 := by
          have hWW : (W⁻¹).1 * W.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
          calc _ = W.1 * (pauliXZ x z).1 * ((W⁻¹).1 * W.1) * (pauliXZ x z).1 * (W⁻¹).1 := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [h1, ← Submonoid.coe_mul, hsqP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          ← Submonoid.coe_mul, mul_inv_cancel]; rfl
      have hRHS : (s • (pauliXZ x z).1) * (s • (pauliXZ x z).1) =
          (s ^ 2 * (-1 : ℂ) ^ (∑ i : Fin n, z i * x i).val) • (1 : Matrix _ _ ℂ) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Submonoid.coe_mul, hsqP, smul_smul]
        congr 1; ring
      rw [hconj] at hLHS
      have heq := hLHS.symm.trans hRHS
      have h00 := congrFun (congrFun heq (fun _ ↦ false)) (fun _ ↦ false)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      have hne : (-1 : ℂ) ^ (∑ i : Fin n, z i * x i).val ≠ 0 := pow_ne_zero _ (by norm_num)
      exact mul_right_cancel₀ hne (by simpa [one_mul] using h00.symm)
    have hs_pm : s = 1 ∨ s = -1 := by
      have hfac : (s - 1) * (s + 1) = 0 := by
        calc (s - 1) * (s + 1) = s ^ 2 - 1 := by ring
          _ = 0 := by rw [hs2, sub_self]
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    exact ⟨s, hs_pm, hconj⟩
  -- Read off the Pauli signs `b q` (from `W X_q W⁻¹ = (-1)^{b q} X_q`) and `a q` (from `W Z_q W⁻¹ =
  -- (-1)^{a q} Z_q`).
  choose sX hsX_pm hsX_eq using fun q : Fin n ↦ hW_conj (Pi.single q 1) 0
  choose sZ hsZ_pm hsZ_eq using fun q : Fin n ↦ hW_conj 0 (Pi.single q 1)
  let b : Fin n → ZMod 2 := fun q ↦ if sX q = -1 then 1 else 0
  let a : Fin n → ZMod 2 := fun q ↦ if sZ q = -1 then 1 else 0
  have hsX_val (q : Fin n) : sX q = (-1 : ℂ) ^ (b q).val := by
    have h1v : (1 : ZMod 2).val = 1 := rfl
    have h1ne : (1 : ℂ) ≠ -1 := by norm_num
    rcases hsX_pm q with h | h <;> simp [b, h, h1ne, h1v]
  have hsZ_val (q : Fin n) : sZ q = (-1 : ℂ) ^ (a q).val := by
    have h1v : (1 : ZMod 2).val = 1 := rfl
    have h1ne : (1 : ℂ) ≠ -1 := by norm_num
    rcases hsZ_pm q with h | h <;> simp [a, h, h1ne, h1v]
  -- Build a Clifford circuit `CPauli` implementing `pauliXZ a b`!
  have hex_pauli_circ : ∀ (x z : Fin n → ZMod 2),
      ∃ CP : Circuit n, Circuit.IsOver cliffordGateSet CP ∧ CP.matrix = pauliXZ x z := by
    intro x z
    let CX : Circuit n := (((List.finRange n).filter fun q ↦ decide (x q = 1)).map circuitX).flatten
    let CZ : Circuit n := (((List.finRange n).filter fun q ↦ decide (z q = 1)).map circuitZ).flatten
    refine ⟨CZ ++ CX, isOver_append ?_ ?_, ?_⟩
    · intro g hg; obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hL; exact circuitZ_isOver q g hgL
    · intro g hg; obtain ⟨L, hL, hgL⟩ := List.mem_flatten.mp hg
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hL; exact circuitX_isOver q g hgL
    · have hCZ_mat : CZ.matrix = pauliXZ 0 z := by
        have haux : ∀ l : List (Fin n), l.Nodup →
            Circuit.matrix (((l.filter fun q ↦ decide (z q = 1)).map circuitZ).flatten) =
              pauliXZ 0 (fun q ↦ if q ∈ l then z q else 0) := by
          intro l; induction l with
          | nil =>
            intro _
            change (1 : unitaryGroup _ ℂ) = pauliXZ 0 0
            exact pauliXZ_zero.symm
          | cons q l ih =>
            intro hnd; obtain ⟨hqnl, hlnd⟩ := List.nodup_cons.mp hnd
            rw [List.filter_cons]
            by_cases hz1 : z q = 1
            · simp only [decide_eq_true hz1, ↓reduceIte, List.map_cons, List.flatten_cons,
                Circuit.matrix_append, ih hlnd, circuitZ_matrix, ← pauliXZ_singleZ]
              apply Subtype.ext; rw [pauliXZ_mul]; simp only [Pi.zero_apply, mul_zero,
                Finset.sum_const_zero, ZMod.val_zero, pow_zero, one_smul, add_zero]
              congr 2; funext i; by_cases hiq : i = q
              · subst hiq; simp [hqnl, hz1]
              · simp [hiq]
            · have hz0 : z q = 0 :=
                ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (z q)).resolve_right hz1
              simp only [decide_eq_false hz1, Bool.false_eq_true, ↓reduceIte, ih hlnd]
              congr 1; funext i; by_cases hiq : i = q
              · subst hiq; simp [hqnl, hz0]
              · simp [hiq]
        simpa [CZ] using haux (List.finRange n) (List.nodup_finRange n)
      have hCX_mat : CX.matrix = pauliXZ x 0 := by
        have haux : ∀ l : List (Fin n), l.Nodup →
            Circuit.matrix (((l.filter fun q ↦ decide (x q = 1)).map circuitX).flatten) =
              pauliXZ (fun q ↦ if q ∈ l then x q else 0) 0 := by
          intro l; induction l with
          | nil =>
            intro _
            change (1 : unitaryGroup _ ℂ) = pauliXZ 0 0
            exact pauliXZ_zero.symm
          | cons q l ih =>
            intro hnd; obtain ⟨hqnl, hlnd⟩ := List.nodup_cons.mp hnd
            rw [List.filter_cons]
            by_cases hx1 : x q = 1
            · simp only [decide_eq_true hx1, ↓reduceIte, List.map_cons, List.flatten_cons,
                Circuit.matrix_append, ih hlnd, circuitX_matrix, ← pauliXZ_singleX]
              apply Subtype.ext; rw [pauliXZ_mul]; simp only [Pi.zero_apply, zero_mul,
                Finset.sum_const_zero, ZMod.val_zero, pow_zero, one_smul, add_zero]
              congr 2; funext i; by_cases hiq : i = q
              · subst hiq; simp [hqnl, hx1]
              · simp [hiq]
            · have hx0 : x q = 0 :=
                ((by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (x q)).resolve_right hx1
              simp only [decide_eq_false hx1, Bool.false_eq_true, ↓reduceIte, ih hlnd]
              congr 1; funext i; by_cases hiq : i = q
              · subst hiq; simp [hqnl, hx0]
              · simp [hiq]
        simpa [CX] using haux (List.finRange n) (List.nodup_finRange n)
      rw [Circuit.matrix_append, hCX_mat, hCZ_mat]
      apply Subtype.ext; rw [pauliXZ_mul]; simp
  obtain ⟨CP, hCP_over, hCP_mat⟩ := hex_pauli_circ a b
  obtain ⟨CPinv, hCPinv_over, hCPinv_mat⟩ := hinv_cliff hCP_over
  -- Now `W' := (pauliXZ a b)⁻¹ * W` commutes with all `X_q` and `Z_q`!
  let C_scal : Circuit n := C_can_inv ++ C ++ CPinv
  have hC_scal_over : Circuit.IsOver cliffordGateSet C_scal :=
    isOver_append (isOver_append hC_can_inv_over hC) hCPinv_over
  have hC_scal_mat : C_scal.matrix = (pauliXZ a b)⁻¹ * W := by
    simp [C_scal, W, Circuit.matrix_append, hC_can_inv_mat, hCPinv_mat, hCP_mat, mul_assoc]
  have hcommX (q : Fin n) :
      C_scal.matrix.1 * (pauliXZ (Pi.single q 1) 0).1 =
        (pauliXZ (Pi.single q 1) 0).1 * C_scal.matrix.1 := by
    -- `W * X_q = sX q • (X_q * W)` and `(pauliXZ a b) * X_q = (-1)^{b q} • (X_q * pauliXZ a b)`.
    have hWX : W.1 * (pauliXZ (Pi.single q 1) 0).1 =
        sX q • ((pauliXZ (Pi.single q 1) 0).1 * W.1) := by
      have h := congrArg (· * W.1) (hsX_eq q)
      have hWW : (W⁻¹).1 * W.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
      simpa only [Matrix.mul_assoc, hWW, Matrix.mul_one, Matrix.smul_mul] using h
    have hPX : (pauliXZ a b).1 * (pauliXZ (Pi.single q 1) 0).1 =
        sX q • ((pauliXZ (Pi.single q 1) 0).1 * (pauliXZ a b).1) := by
      rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, pauliXZ_mul, pauliXZ_mul, hsX_val q]
      have hsum1 : (∑ i : Fin n, b i * (Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) i) = b q := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ q) h
      simp [hsum1, add_comm]
    have hPinvX : ((pauliXZ a b)⁻¹).1 * (pauliXZ (Pi.single q 1) 0).1 =
        sX q • ((pauliXZ (Pi.single q 1) 0).1 * ((pauliXZ a b)⁻¹).1) := by
      have h1 := congrArg (fun M ↦ ((pauliXZ a b)⁻¹).1 * M * ((pauliXZ a b)⁻¹).1) hPX
      have hPP : ((pauliXZ a b)⁻¹).1 * (pauliXZ a b).1 = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
      have hPP' : (pauliXZ a b).1 * ((pauliXZ a b)⁻¹).1 = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
      have hL : ((pauliXZ a b)⁻¹).1 * ((pauliXZ a b).1 * (pauliXZ (Pi.single q 1) 0).1) *
          ((pauliXZ a b)⁻¹).1 = (pauliXZ (Pi.single q 1) 0).1 * ((pauliXZ a b)⁻¹).1 := by
        calc _ = (((pauliXZ a b)⁻¹).1 * (pauliXZ a b).1) * (pauliXZ (Pi.single q 1) 0).1 *
              ((pauliXZ a b)⁻¹).1 := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPP, Matrix.one_mul]
      have hR : ((pauliXZ a b)⁻¹).1 * (sX q • ((pauliXZ (Pi.single q 1) 0).1 * (pauliXZ a b).1)) *
          ((pauliXZ a b)⁻¹).1 = sX q • (((pauliXZ a b)⁻¹).1 * (pauliXZ (Pi.single q 1) 0).1) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc _ = ((pauliXZ a b)⁻¹).1 * (pauliXZ (Pi.single q 1) 0).1 *
              ((pauliXZ a b).1 * ((pauliXZ a b)⁻¹).1) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPP', Matrix.mul_one]
      rw [hL, hR] at h1
      have h2 := congrArg (sX q • ·) h1
      rw [smul_smul] at h2
      have hsq : sX q * sX q = 1 := by rcases hsX_pm q with h | h <;> simp [h]
      rw [hsq, one_smul] at h2
      exact h2.symm
    rw [hC_scal_mat, Submonoid.coe_mul, Matrix.mul_assoc, hWX, Matrix.mul_smul,
      ← Matrix.mul_assoc, hPinvX, Matrix.smul_mul, smul_smul]
    have hsq : sX q * sX q = 1 := by rcases hsX_pm q with h | h <;> simp [h]
    rw [hsq, one_smul, Matrix.mul_assoc]
  have hcommZ (q : Fin n) :
      C_scal.matrix.1 * (pauliXZ 0 (Pi.single q 1)).1 =
        (pauliXZ 0 (Pi.single q 1)).1 * C_scal.matrix.1 := by
    have hWZ : W.1 * (pauliXZ 0 (Pi.single q 1)).1 =
        sZ q • ((pauliXZ 0 (Pi.single q 1)).1 * W.1) := by
      have h := congrArg (· * W.1) (hsZ_eq q)
      have hWW : (W⁻¹).1 * W.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
      simpa only [Matrix.mul_assoc, hWW, Matrix.mul_one, Matrix.smul_mul] using h
    have hPZ : (pauliXZ a b).1 * (pauliXZ 0 (Pi.single q 1)).1 =
        sZ q • ((pauliXZ 0 (Pi.single q 1)).1 * (pauliXZ a b).1) := by
      rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, pauliXZ_mul, pauliXZ_mul, hsZ_val q]
      have hsum1 : (∑ i : Fin n, (Pi.single q (1 : ZMod 2) : Fin n → ZMod 2) i * a i) = a q := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [hsum1, smul_smul]
      have hsq : (-1 : ℂ) ^ (a q).val * (-1 : ℂ) ^ (a q).val = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simp [hsq, add_comm]
    have hPinvZ : ((pauliXZ a b)⁻¹).1 * (pauliXZ 0 (Pi.single q 1)).1 =
        sZ q • ((pauliXZ 0 (Pi.single q 1)).1 * ((pauliXZ a b)⁻¹).1) := by
      have h1 := congrArg (fun M ↦ ((pauliXZ a b)⁻¹).1 * M * ((pauliXZ a b)⁻¹).1) hPZ
      have hPP : ((pauliXZ a b)⁻¹).1 * (pauliXZ a b).1 = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
      have hPP' : (pauliXZ a b).1 * ((pauliXZ a b)⁻¹).1 = 1 := by
        rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
      have hL : ((pauliXZ a b)⁻¹).1 * ((pauliXZ a b).1 * (pauliXZ 0 (Pi.single q 1)).1) *
          ((pauliXZ a b)⁻¹).1 = (pauliXZ 0 (Pi.single q 1)).1 * ((pauliXZ a b)⁻¹).1 := by
        calc _ = (((pauliXZ a b)⁻¹).1 * (pauliXZ a b).1) * (pauliXZ 0 (Pi.single q 1)).1 *
              ((pauliXZ a b)⁻¹).1 := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPP, Matrix.one_mul]
      have hR : ((pauliXZ a b)⁻¹).1 * (sZ q • ((pauliXZ 0 (Pi.single q 1)).1 * (pauliXZ a b).1)) *
          ((pauliXZ a b)⁻¹).1 = sZ q • (((pauliXZ a b)⁻¹).1 * (pauliXZ 0 (Pi.single q 1)).1) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc _ = ((pauliXZ a b)⁻¹).1 * (pauliXZ 0 (Pi.single q 1)).1 *
              ((pauliXZ a b).1 * ((pauliXZ a b)⁻¹).1) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hPP', Matrix.mul_one]
      rw [hL, hR] at h1
      have h2 := congrArg (sZ q • ·) h1
      rw [smul_smul] at h2
      have hsq : sZ q * sZ q = 1 := by rcases hsZ_pm q with h | h <;> simp [h]
      rw [hsq, one_smul] at h2
      exact h2.symm
    rw [hC_scal_mat, Submonoid.coe_mul, Matrix.mul_assoc, hWZ, Matrix.mul_smul,
      ← Matrix.mul_assoc, hPinvZ, Matrix.smul_mul, smul_smul]
    have hsq : sZ q * sZ q = 1 := by rcases hsZ_pm q with h | h <;> simp [h]
    rw [hsq, one_smul, Matrix.mul_assoc]
  obtain ⟨c, hscalar⟩ := scalar_of_commute_pauliXZ C_scal.matrix.1 hcommX hcommZ
  obtain ⟨r, rfl⟩ := clifford_global_phase_eighth_root hC_scal_over hscalar
  refine ⟨r, a, b, J, d₁, d₂, A', L₁, L₂, p₁, p₂, hne₁, hne₂, hpw₁, hpw₂, hlen₁, hlen₂, ?_⟩
  -- Recover `C.matrix = (ω^r • 1) * pauliXZ a b * C_can.matrix`!
  have hC_eq : C.matrix.1 =
      (Complex.exp (Complex.I * Real.pi / 4) ^ r.1) • ((pauliXZ a b * C_can.matrix).1) := by
    have hmul : C.matrix = pauliXZ a b * C_scal.matrix * C_can.matrix := by
      rw [hC_scal_mat]; simp [W, mul_assoc]
    rw [hmul, Submonoid.coe_mul, Submonoid.coe_mul, hscalar, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Submonoid.coe_mul]
  rw [hC_eq]
  congr 1
  simp only [C_can, Circuit.matrix_append, hCA_mat, hCP₁_mat, hCQ₁_mat, CHJ, CHall, mul_assoc]

end Papers.arxiv_2512_24982
