module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Linden, Ronald de Wolf, "Adaptive
   quantum phase estimation can be better than non-adaptive", arXiv:2511.05372,
   https://arxiv.org/abs/2511.05372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05372.DeferredMeasurement
public import Papers.arxiv_2511_05372.NonAdaptiveReduction
import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Standard Phase Estimation, Cat-State Flattening, and Maximum Separation Bounds

This module formalizes Sections 1.1, 1.2, and 4 of Noah Linden and Ronald de Wolf, *Adaptive
quantum phase estimation can be better than non-adaptive* (`arXiv:2511.05372`):

- **Standard QPE & Cat-State Flattening (Sections 1.1–1.2)**:
  - `qpeState`, `qpe_product_state_factorization` (eqs. (1)–(2)), and `qpe_exact_kBit_recovery`.
  - `catState`, `catCNOTUnitary`, and `catState_phase_action` (parallelizing `U_φ` via cat states).
  - `nonAdaptive_exact_kBit_upper_bound`: exact (`0`-error) non-adaptive recovery of any `k`-bit
    phase set using `2^k - 1` parallel queries.
- **Upper Bounds on Adaptive Advantage (Section 4)**:
  - `nonAdaptive_qpe_tail_bound`: Nielsen–Chuang eq. (5.35) tail bound `≤ 2 · 2^k / 2^t`.
  - `nonAdaptive_general_phaseSet_upper_bound`: `2^t - 1` non-adaptive queries identify any phase
    set with `minPhaseGap F ≥ 2^{-k}` with error at most `2 · 2^k / 2^t` (`t ≥ k + 2`).
  - `max_separation_kBit_phaseSet` and `max_separation_general_phaseSet`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder Kronecker BigOperators
open Cslib.Quantum

section StandardQPEAndFlattening

/-- The standard `k`-qubit phase-estimation state `2^{-k/2} ∑_{j=0}^{2^k - 1} e^{2π i j φ} |j⟩`
(Section 1.1, eq. (1)). -/
noncomputable def qpeState (k : ℕ) (φ : ℝ) : EuclideanSpace ℂ (Fin (2 ^ k)) :=
  WithLp.toLp 2 fun j : Fin (2 ^ k) ↦
    ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * φ)

/-- Coordinate evaluation of `qpeState`. -/
@[simp] theorem qpeState_apply (k : ℕ) (φ : ℝ) (j : Fin (2 ^ k)) :
    (qpeState k φ).ofLp j = ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * φ) := by
  unfold qpeState; rfl

/-- `qpeState k φ` is normalized for every `k` and `φ`. -/
theorem norm_qpeState (k : ℕ) (φ : ℝ) : ‖qpeState k φ‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsq : ‖qpeState k φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [qpeState_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_phaseExp, mul_one, inv_pow,
      Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (qpeState k φ)]

/-- Binary expansion identity: `∑_{m < k} (if n.testBit m then 2^m else 0) = n` for `n < 2^k`. -/
private theorem sum_testBit_two_pow : ∀ (k n : ℕ), n < 2 ^ k →
    ∑ m : Fin k, (if n.testBit m.1 then 2 ^ m.1 else 0) = n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simp only [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ k ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    have hdiv_lt : n / 2 < 2 ^ k := by rw [pow_succ] at hn; omega
    have hbit0 : (if n.testBit (0 : Fin (k + 1)).1 = true then
        2 ^ (0 : Fin (k + 1)).1 else 0) = n % 2 := by
      simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0]
      · simp [h1]
    have htail : ∑ m : Fin k,
          (if n.testBit (m.succ).1 = true then 2 ^ (m.succ).1 else 0) =
        2 * ∑ m : Fin k, (if (n / 2).testBit m.1 = true then 2 ^ m.1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ]
      split_ifs <;> ring
    rw [hbit0, htail, ih (n / 2) hdiv_lt]
    omega

/-- **Section 1.1 (eqs. (1)–(2))**: product-state factorization of the `k`-qubit phase-estimation
state via the binary expansion of `j : Fin (2^k)`. -/
theorem qpe_product_state_factorization (k : ℕ) (φ : ℝ) (j : Fin (2 ^ k)) :
    (qpeState k φ).ofLp j =
      ∏ m : Fin k,
        ((Real.sqrt 2 : ℂ)⁻¹ *
          (if j.1.testBit m.1 then phaseExp ((2 : ℝ) ^ m.1 * φ) else 1)) := by
  rw [qpeState_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hsqrt : ((Real.sqrt 2 : ℂ)⁻¹) ^ k = ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) := by
    rw [inv_pow]
    congr 1
    norm_cast
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
      ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  rw [hsqrt]
  congr 1
  have hprod : ∏ m : Fin k, (if j.1.testBit m.1 then phaseExp ((2 : ℝ) ^ m.1 * φ) else 1) =
      ∏ m : Fin k, phaseExp (((if j.1.testBit m.1 then 2 ^ m.1 else 0 : ℕ) : ℝ) * φ) := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hb : j.1.testBit m.1 <;> simp [hb]
  rw [hprod]
  have hsum_exp : ∀ (S : Finset (Fin k)) (f : Fin k → ℝ),
      ∏ m ∈ S, phaseExp (f m) = phaseExp (∑ m ∈ S, f m) := by
    classical
    intro S f
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, phaseExp_add]
  rw [hsum_exp, ← Finset.sum_mul]
  congr 2
  have hbin := sum_testBit_two_pow k j.1 j.2
  exact_mod_cast hbin.symm

/-- **Section 1.1 (line 88)**: applying the inverse QFT `(qftMatrix k)ᴴ` to `qpeState k (a / 2^k)`
recovers `|a⟩` with probability `1`. -/
theorem qpe_exact_kBit_recovery (k : ℕ) (a : Fin (2 ^ k)) :
    applyMatrix (qftMatrix k)ᴴ (qpeState k ((a.1 : ℝ) / (2 : ℝ) ^ k)) = ket a := by
  have hfwd : qpeState k ((a.1 : ℝ) / (2 : ℝ) ^ k) = applyMatrix (qftMatrix k) (ket a) := by
    ext j
    rw [qpeState_apply, applyMatrix_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single a]
    · simp only [ket_apply, ↓reduceIte, mul_one, qftMatrix_apply]
      congr 2
      push_cast; ring
    · intro b _ hb
      simp only [ket_apply, hb, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hfwd, ← applyMatrix_mul]
  have hU := Matrix.mem_unitaryGroup_iff'.mp (qftMatrix_mem_unitaryGroup k)
  rw [Matrix.star_eq_conjTranspose] at hU
  rw [hU, applyMatrix_one]

/-- The `p`-qubit cat state `(|0^p⟩ + |1^p⟩) / √2` (Section 1.2). -/
noncomputable def catState (p : ℕ) : EuclideanSpace ℂ (Fin p → Bool) :=
  WithLp.toLp 2 fun x : Fin p → Bool ↦
    if x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) then ((Real.sqrt 2 : ℂ)⁻¹) else 0

/-- `catState p` is normalized whenever `1 ≤ p`. -/
theorem norm_catState {p : ℕ} (hp : 1 ≤ p) : ‖catState p‖ = 1 := by
  have hne : (fun _ : Fin p ↦ false) ≠ (fun _ : Fin p ↦ true) := fun h ↦ by
    have := congr_fun h ⟨0, hp⟩
    simp at this
  have hsq : ‖catState p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ ({(fun _ ↦ false), (fun _ ↦ true)} :
      Finset (Fin p → Bool)))]
    · rw [Finset.sum_pair hne]
      simp only [catState, true_or, or_true, ↓reduceIte, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [catState, hx.1, hx.2]
  nlinarith [norm_nonneg (catState p)]

/-- Involution on `Fin p → Bool` implementing the fanout of `p - 1` CNOT gates controlled on
qubit `0` (Section 1.2). -/
def catCNOTPerm (p : ℕ) (hp : 1 ≤ p) : Equiv.Perm (Fin p → Bool) where
  toFun x i := if i.1 = 0 then x i else xor (x ⟨0, hp⟩) (x i)
  invFun x i := if i.1 = 0 then x i else xor (x ⟨0, hp⟩) (x i)
  left_inv x := by
    funext i
    by_cases hi : i.1 = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      cases x ⟨0, hp⟩ <;> cases x i <;> rfl
  right_inv x := by
    funext i
    by_cases hi : i.1 = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      cases x ⟨0, hp⟩ <;> cases x i <;> rfl

/-- Unitary matrix implementing the `p - 1` CNOT fanout from qubit `0` (Section 1.2). -/
noncomputable def catCNOTUnitary (p : ℕ) (hp : 1 ≤ p) :
    Matrix (Fin p → Bool) (Fin p → Bool) ℂ :=
  Matrix.of fun x y ↦ if catCNOTPerm p hp y = x then 1 else 0

/-- `catCNOTUnitary p hp` is unitary. -/
theorem catCNOTUnitary_mem_unitaryGroup (p : ℕ) (hp : 1 ≤ p) :
    catCNOTUnitary p hp ∈ Matrix.unitaryGroup (Fin p → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, catCNOTUnitary, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (catCNOTPerm p hp x)]
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hne : catCNOTPerm p hp y ≠ catCNOTPerm p hp x :=
        fun h ↦ hxy ((catCNOTPerm p hp).injective h.symm)
      simp [hxy, hne]
  · intro z _ hz
    simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Section 1.2 (cat-state flattening)**: applying `U_φ^{⊗ p}` to the `p`-qubit cat state and
inverting the `p - 1` CNOTs prepares `(U_φ^p |+⟩) ⊗ |0^{p-1}⟩` in parallel. -/
theorem catState_phase_action {p : ℕ} (hp : 1 ≤ p) (φ : ℝ) :
    applyMatrix (catCNOTUnitary p hp)
        (applyMatrix (parallelPhaseGate p φ) (catState p)) =
      WithLp.toLp 2 fun x : Fin p → Bool ↦
        if ∀ i : Fin p, i.1 ≠ 0 → x i = false then
          ((Real.sqrt 2 : ℂ)⁻¹) * (if x ⟨0, hp⟩ then phaseExp ((p : ℝ) * φ) else 1)
        else 0 := by
  have hwt0 : hammingWeight (fun _ : Fin p ↦ false) = 0 := by
    rw [hammingWeight_eq]; simp
  have hwt1 : hammingWeight (fun _ : Fin p ↦ true) = p := by
    rw [hammingWeight_eq]; simp
  ext x
  rw [applyMatrix_apply, Matrix.mulVec, dotProduct]
  have hsum : ∑ y : Fin p → Bool,
      catCNOTUnitary p hp x y * (applyMatrix (parallelPhaseGate p φ) (catState p)).ofLp y =
      (applyMatrix (parallelPhaseGate p φ) (catState p)).ofLp ((catCNOTPerm p hp).symm x) := by
    rw [Finset.sum_eq_single ((catCNOTPerm p hp).symm x)]
    · simp [catCNOTUnitary]
    · intro y _ hy
      have hne : catCNOTPerm p hp y ≠ x := fun h ↦ hy (by rw [← h, Equiv.symm_apply_apply])
      simp [catCNOTUnitary, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, applyMatrix_parallelPhaseGate]
  simp only [catState, WithLp.ofLp_toLp]
  let y := (catCNOTPerm p hp).symm x
  change phaseExp ((hammingWeight y : ℝ) * φ) *
      (if y = (fun _ ↦ false) ∨ y = (fun _ ↦ true) then ((Real.sqrt 2 : ℂ)⁻¹) else 0) =
      if ∀ i : Fin p, i.1 ≠ 0 → x i = false then
        ((Real.sqrt 2 : ℂ)⁻¹) * (if x ⟨0, hp⟩ then phaseExp ((p : ℝ) * φ) else 1)
      else 0
  by_cases htail : ∀ i : Fin p, i.1 ≠ 0 → x i = false
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htail)]
    cases hx0 : x ⟨0, hp⟩
    · have hy0 : y = (fun _ ↦ false) := by
        funext i
        dsimp [y, catCNOTPerm]
        by_cases hi : i.1 = 0
        · have : i = ⟨0, hp⟩ := Fin.ext hi
          subst this; simp [hx0]
        · simp [hi, hx0, htail i hi]
      rw [hy0, hwt0]
      simp
    · have hy1 : y = (fun _ ↦ true) := by
        funext i
        dsimp [y, catCNOTPerm]
        by_cases hi : i.1 = 0
        · have : i = ⟨0, hp⟩ := Fin.ext hi
          subst this; simp [hx0]
        · simp [hi, hx0, htail i hi]
      rw [hy1, hwt1]
      simp [mul_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htail)]
    push Not at htail
    rcases htail with ⟨i, hi0, hxi⟩
    have hnot0 : y ≠ (fun _ ↦ false) := by
      intro hy
      have h0 : x ⟨0, hp⟩ = false := by
        have := congr_fun hy ⟨0, hp⟩
        simpa [y, catCNOTPerm] using this
      have hi := congr_fun hy i
      simp only [y, catCNOTPerm, Equiv.coe_fn_symm_mk, hi0, ↓reduceIte, h0, Bool.false_xor] at hi
      exact hxi hi
    have hnot1 : y ≠ (fun _ ↦ true) := by
      intro hy
      have h0 : x ⟨0, hp⟩ = true := by
        have := congr_fun hy ⟨0, hp⟩
        simpa [y, catCNOTPerm] using this
      have hi := congr_fun hy i
      simp only [y, catCNOTPerm, Equiv.coe_fn_symm_mk, hi0, ↓reduceIte, h0, Bool.true_xor] at hi
      cases hx : x i <;> simp_all
    simp [hnot0, hnot1]

/-- **Sections 1.2 and 4**: for any nonempty finite set `F` of exact `k`-bit phases, flattened
parallel phase estimation recovers every `φ ∈ F` with error probability `0` using `2^k - 1`
parallel applications of `U_φ`. -/
theorem nonAdaptive_exact_kBit_upper_bound {F : Finset ℝ} {k : ℕ}
    (hFne : F.Nonempty) (hFbit : ∀ φ ∈ F, IsKBitPhase k φ) :
    ∃ alg : NonAdaptiveAlgorithm F (2 ^ k - 1) Unit, alg.HasErrorAtMost 0 := by
  classical
  have hlen : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.one_le_pow k 2 (by norm_num))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let β : EuclideanSpace ℂ (Fin ((2 ^ k - 1) + 1)) :=
    WithLp.toLp 2 fun _ ↦ ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹)
  have hβ : ‖β‖ = 1 := by
    have hsq : ‖β‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [β, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hlen, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ hpos.ne'
    nlinarith [norm_nonneg β]
  let u : Fin (2 ^ k) → EuclideanSpace ℂ (Fin ((2 ^ k - 1) + 1)) := fun a ↦
    WithLp.toLp 2 fun j ↦
      ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ k)
  have hsq_inv : ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) =
      (((2 : ℝ) ^ k : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    push_cast; rfl
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin ((2 ^ k - 1) + 1),
        inner ℂ ((u a).ofLp j) ((u b).ofLp j) =
          (((2 : ℝ) ^ k : ℂ)⁻¹) *
            phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k) := by
      intro j
      simp only [u, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
      rw [← Complex.star_def, star_phaseExp]
      calc
        ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (b.1 : ℝ) / (2 : ℝ) ^ k) *
            (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) *
              phaseExp (-((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ k)))
          = (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹)) *
              (phaseExp ((j.1 : ℝ) * (b.1 : ℝ) / (2 : ℝ) ^ k) *
                phaseExp (-((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ k))) := by ring
        _ = (((2 : ℝ) ^ k : ℂ)⁻¹) *
              phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k) := by
            rw [hsq_inv, ← phaseExp_add]
            congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    let e : Fin ((2 ^ k - 1) + 1) ≃ Fin (2 ^ k) := finCongr hlen
    have hsum_re : ∑ j : Fin ((2 ^ k - 1) + 1),
          phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k) =
        ∑ j : Fin (2 ^ k),
          phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ k) := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [e]
    rw [hsum_re]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, phaseExp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      exact inv_mul_cancel₀ (by positivity)
    · simp only [hab, ↓reduceIte]
      have hndiv : ¬ (((2 ^ k : ℕ) : ℤ) ∣ ((b.1 : ℤ) - (a.1 : ℤ))) := by
        rintro ⟨q, hq⟩
        have h1 : (a.1 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast a.2
        have h2 : (b.1 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast b.2
        have hne : (b.1 : ℤ) - (a.1 : ℤ) ≠ 0 := fun h0 ↦ hab (Fin.ext (by omega))
        have hq0 : q = 0 := by nlinarith
        subst hq0; exact hne (by simpa using hq)
      have hz := sum_phaseExp_div_eq_zero (M := 2 ^ k) (by positivity) hndiv
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hz
      rw [hz, mul_zero]
  let f₀ : F := ⟨hFne.choose, hFne.choose_spec⟩
  let decode : Option (Fin (2 ^ k)) → F := fun o ↦
    match o with
    | some a => if h : (a.1 : ℝ) / (2 : ℝ) ^ k ∈ F then ⟨(a.1 : ℝ) / (2 : ℝ) ^ k, h⟩ else f₀
    | none => f₀
  let M : POVM F (Fin ((2 ^ k - 1) + 1)) := (povmOfOrthonormal u hu).map decode
  let alg : NonAdaptiveAlgorithm F (2 ^ k - 1) Unit :=
    NonAdaptiveAlgorithm.ofReduced β hβ M f₀
  refine ⟨alg, ?_⟩
  rw [NonAdaptiveAlgorithm.hasErrorAtMost_iff]
  rintro ⟨φ, hφ⟩
  rw [NonAdaptiveAlgorithm.errorProb_eq, NonAdaptiveAlgorithm.ofReduced_outcomeProb]
  rcases (isKBitPhase_iff k φ).mp (hFbit φ hφ) with ⟨a, rfl⟩
  have hmap : M.prob (reducedPhaseState (2 ^ k - 1) β ((a.1 : ℝ) / (2 : ℝ) ^ k))
      ⟨(a.1 : ℝ) / (2 : ℝ) ^ k, hφ⟩ =
      ∑ o ∈ Finset.univ.filter (fun o ↦ decode o = ⟨(a.1 : ℝ) / (2 : ℝ) ^ k, hφ⟩),
        (povmOfOrthonormal u hu).prob
          (reducedPhaseState (2 ^ k - 1) β ((a.1 : ℝ) / (2 : ℝ) ^ k)) o := by
    simp only [M, POVM.prob, POVM.map_effect, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [hmap]
  have hdec : decode (some a) = ⟨(a.1 : ℝ) / (2 : ℝ) ^ k, hφ⟩ := by
    apply Subtype.ext; simp [decode, hφ]
  have hmem : (some a : Option (Fin (2 ^ k))) ∈
      Finset.univ.filter (fun o ↦ decode o = ⟨(a.1 : ℝ) / (2 : ℝ) ^ k, hφ⟩) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec⟩
  have hge := Finset.single_le_sum
    (fun o _ ↦ (povmOfOrthonormal u hu).prob_nonneg
      (reducedPhaseState (2 ^ k - 1) β ((a.1 : ℝ) / (2 : ℝ) ^ k)) o) hmem
  rw [povmOfOrthonormal_prob_some] at hge
  have hinner : inner ℂ (u a) (reducedPhaseState (2 ^ k - 1) β ((a.1 : ℝ) / (2 : ℝ) ^ k)) = 1 := by
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin ((2 ^ k - 1) + 1),
        inner ℂ ((u a).ofLp j)
          ((reducedPhaseState (2 ^ k - 1) β ((a.1 : ℝ) / (2 : ℝ) ^ k)).ofLp j) =
        (((2 : ℝ) ^ k : ℂ)⁻¹) := by
      intro j
      simp only [u, β, reducedPhaseState_apply, RCLike.inner_apply, map_mul, map_inv₀,
        Complex.conj_ofReal]
      rw [← Complex.star_def, star_phaseExp]
      calc
        ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * ((a.1 : ℝ) / (2 : ℝ) ^ k)) *
            (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) *
              phaseExp (-((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ k)))
          = (((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ k) : ℂ)⁻¹)) *
              (phaseExp ((j.1 : ℝ) * ((a.1 : ℝ) / (2 : ℝ) ^ k)) *
                phaseExp (-((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ k))) := by ring
        _ = (((2 : ℝ) ^ k : ℂ)⁻¹) := by
            rw [hsq_inv, ← phaseExp_add]
            have h0 : (j.1 : ℝ) * ((a.1 : ℝ) / (2 : ℝ) ^ k) +
                -((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ k) = 0 := by ring
            rw [h0, phaseExp_zero, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  rw [hinner, norm_one, one_pow] at hge
  linarith

end StandardQPEAndFlattening

section Section4TailBoundAndMaxSeparation

/-- **Section 4 (Nielsen–Chuang eq. (5.35))**: for any `k, t : ℕ` with `k + 2 ≤ t` and any phase
`φ : ℝ`, the `t`-bit QPE probability distribution over `y : Fin (2^t)` places total mass at most
`2 · 2^k / 2^t` on outcomes with `2^{-(k + 1)} ≤ circDist φ (y / 2^t)`. -/
theorem nonAdaptive_qpe_tail_bound {k t : ℕ} (ht : k + 2 ≤ t) (φ : ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ t) ↦
        1 / (2 : ℝ) ^ (k + 1) ≤ circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t)),
      ‖(((2 ^ t : ℕ) : ℂ)⁻¹) * ∑ j : Fin (2 ^ t),
        phaseExp ((j.1 : ℝ) * (φ - (y.1 : ℝ) / (2 : ℝ) ^ t))‖ ^ 2 ≤
      2 * (2 : ℝ) ^ k / (2 : ℝ) ^ t := by
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hpointwise : ∀ y : Fin (2 ^ t),
      let d := circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t)
      0 < d →
      ‖(((2 ^ t : ℕ) : ℂ)⁻¹) * ∑ j : Fin (2 ^ t),
        phaseExp ((j.1 : ℝ) * (φ - (y.1 : ℝ) / (2 : ℝ) ^ t))‖ ^ 2 ≤
        1 / (4 * ((2 : ℝ) ^ t * d) ^ 2) := by
    intro y d hd
    let q : ℤ := round (φ - (y.1 : ℝ) / (2 : ℝ) ^ t)
    let δ : ℝ := φ - (y.1 : ℝ) / (2 : ℝ) ^ t - (q : ℝ)
    have hd_eq : d = |δ| := circDist_eq φ ((y.1 : ℝ) / (2 : ℝ) ^ t)
    have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round _
    have hsum_eq : ∑ j : Fin (2 ^ t), phaseExp ((j.1 : ℝ) * (φ - (y.1 : ℝ) / (2 : ℝ) ^ t)) =
        ∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : (j.1 : ℝ) * (φ - (y.1 : ℝ) / (2 : ℝ) ^ t) =
          (j.1 : ℝ) * δ + ((j.1 : ℤ) * q : ℤ) := by dsimp [δ]; push_cast; ring
      rw [harg, phaseExp_add, phaseExp_int, mul_one, phaseExp_pow]
    rw [hsum_eq]
    have hgeom : (∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1) * (phaseExp δ - 1) =
        (phaseExp δ) ^ (2 ^ t) - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (phaseExp δ) ^ j)]
      exact geom_sum_mul (phaseExp δ) (2 ^ t)
    have hnum_le : ‖(phaseExp δ) ^ (2 ^ t) - 1‖ ≤ 2 := by
      calc
        ‖(phaseExp δ) ^ (2 ^ t) - 1‖ ≤ ‖(phaseExp δ) ^ (2 ^ t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_phaseExp, one_pow, norm_one]; norm_num
    have hden_ge : 4 * d ≤ ‖phaseExp δ - 1‖ := by
      have hsq : ‖phaseExp δ - 1‖ ^ 2 = (2 * Real.sin (Real.pi * |δ|)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (phaseExp δ - 1).re = Real.cos (2 * Real.pi * δ) - 1 := by simp
        have him : (phaseExp δ - 1).im = Real.sin (2 * Real.pi * δ) := by simp
        rw [hre, him]
        have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * δ)
        have hcos : Real.cos (2 * Real.pi * δ) = 1 - 2 * Real.sin (Real.pi * |δ|) ^ 2 := by
          have h1 : Real.cos (2 * Real.pi * δ) = Real.cos (2 * Real.pi * |δ|) := by
            rcases abs_cases δ with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]
            · rw [h, mul_neg, Real.cos_neg]
          rw [h1, show 2 * Real.pi * |δ| = 2 * (Real.pi * |δ|) by ring, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (Real.pi * |δ|)]
        nlinarith
      have hsin_nn : 0 ≤ Real.sin (Real.pi * |δ|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      have hnorm_eq : ‖phaseExp δ - 1‖ = 2 * Real.sin (Real.pi * |δ|) := by
        nlinarith [norm_nonneg (phaseExp δ - 1)]
      have hjordan : 2 / Real.pi * (Real.pi * |δ|) ≤ Real.sin (Real.pi * |δ|) :=
        Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
      have h2d : 2 * |δ| ≤ Real.sin (Real.pi * |δ|) := by
        have hcancel : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp
        linarith
      rw [hnorm_eq, hd_eq]
      linarith
    have hsum_le : ‖∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1‖ ≤ 1 / (2 * d) := by
      have hprod : 4 * d * ‖∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1‖ ≤ 2 := by
        calc
          4 * d * ‖∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1‖
            ≤ ‖phaseExp δ - 1‖ * ‖∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1‖ := by gcongr
          _ = ‖(∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1) * (phaseExp δ - 1)‖ := by
              rw [norm_mul, mul_comm]
          _ = ‖(phaseExp δ) ^ (2 ^ t) - 1‖ := by rw [hgeom]
          _ ≤ 2 := hnum_le
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
      linarith
    rw [norm_mul, norm_inv, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    calc
      ((2 : ℝ) ^ t)⁻¹ ^ 2 * ‖∑ j : Fin (2 ^ t), (phaseExp δ) ^ j.1‖ ^ 2
        ≤ ((2 : ℝ) ^ t)⁻¹ ^ 2 * (1 / (2 * d)) ^ 2 := by gcongr
      _ = 1 / (4 * ((2 : ℝ) ^ t * d) ^ 2) := by
          have h1 : (2 : ℝ) ^ t ≠ 0 := h2t_pos.ne'
          have h2 : d ≠ 0 := hd.ne'
          field_simp
          ring
  let e : ℕ := 2 ^ (t - k - 1)
  have he2 : 2 ≤ e := by
    dsimp [e]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t - k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  let y₀ : ℤ := round (φ * (2 : ℝ) ^ t)
  have hy₀_err : |φ * (2 : ℝ) ^ t - (y₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  let sOf : Fin (2 ^ t) → ℤ := fun y ↦
    (y.1 : ℤ) + round (φ - (y.1 : ℝ) / (2 : ℝ) ^ t) * (2 ^ t : ℕ) - y₀
  have hsOf_inj : Function.Injective sOf := by
    intro y₁ y₂ h
    have hdvd : ((2 ^ t : ℕ) : ℤ) ∣ (y₁.1 : ℤ) - (y₂.1 : ℤ) := by
      refine ⟨round (φ - (y₂.1 : ℝ) / (2 : ℝ) ^ t) - round (φ - (y₁.1 : ℝ) / (2 : ℝ) ^ t), ?_⟩
      dsimp [sOf] at h
      push_cast at h ⊢
      linarith
    rcases hdvd with ⟨q, hq⟩
    have h1 : (y₁.1 : ℤ) < (2 ^ t : ℕ) := by exact_mod_cast y₁.2
    have h2 : (y₂.1 : ℤ) < (2 ^ t : ℕ) := by exact_mod_cast y₂.2
    have hq0 : q = 0 := by nlinarith
    subst hq0
    exact Fin.ext (by omega)
  let bad := Finset.univ.filter fun y : Fin (2 ^ t) ↦
    1 / (2 : ℝ) ^ (k + 1) ≤ circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t)
  have hsOf_dist : ∀ y : Fin (2 ^ t),
      (2 : ℝ) ^ t * circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t) =
        |(φ * (2 : ℝ) ^ t - (y₀ : ℝ)) - (sOf y : ℝ)| := by
    intro y
    rw [circDist_eq]
    calc
      (2 : ℝ) ^ t * |φ - (y.1 : ℝ) / (2 : ℝ) ^ t - (round (φ - (y.1 : ℝ) / (2 : ℝ) ^ t) : ℝ)|
        = |(2 : ℝ) ^ t| *
            |φ - (y.1 : ℝ) / (2 : ℝ) ^ t - (round (φ - (y.1 : ℝ) / (2 : ℝ) ^ t) : ℝ)| := by
            rw [abs_of_pos h2t_pos]
      _ = |(2 : ℝ) ^ t *
            (φ - (y.1 : ℝ) / (2 : ℝ) ^ t - (round (φ - (y.1 : ℝ) / (2 : ℝ) ^ t) : ℝ))| := by
            rw [← abs_mul]
      _ = |(φ * (2 : ℝ) ^ t - (y₀ : ℝ)) - (sOf y : ℝ)| := by
            congr 1
            dsimp [sOf]
            push_cast
            have hne : (2 : ℝ) ^ t ≠ 0 := h2t_pos.ne'
            field_simp
            ring
  have hbad_ge : ∀ y ∈ bad, e ≤ (sOf y).natAbs := by
    intro y hy
    have hcd : 1 / (2 : ℝ) ^ (k + 1) ≤ circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t) :=
      (Finset.mem_filter.mp hy).2
    have he_eq : (e : ℝ) = (2 : ℝ) ^ t * (1 / (2 : ℝ) ^ (k + 1)) := by
      dsimp [e]
      have hpow : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - k - 1) * (2 : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; push_cast
      have : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      field_simp
    have h1 : (e : ℝ) ≤ (2 : ℝ) ^ t * circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t) := by
      rw [he_eq]; exact mul_le_mul_of_nonneg_left hcd h2t_pos.le
    rw [hsOf_dist] at h1
    have htri : |(φ * (2 : ℝ) ^ t - (y₀ : ℝ)) - (sOf y : ℝ)| ≤
        |φ * (2 : ℝ) ^ t - (y₀ : ℝ)| + |(sOf y : ℝ)| := abs_sub _ _
    have habs_cast : |(sOf y : ℝ)| = ((sOf y).natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have h2 : (e : ℝ) - 1 / 2 ≤ ((sOf y).natAbs : ℝ) := by linarith
    have h3 : (e : ℤ) ≤ ((sOf y).natAbs : ℤ) := by
      by_contra hlt
      push Not at hlt
      have : ((sOf y).natAbs : ℝ) ≤ (e : ℝ) - 1 := by
        have : ((sOf y).natAbs : ℤ) + 1 ≤ (e : ℤ) := hlt
        have : ((sOf y).natAbs : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast this
        linarith
      linarith
    exact_mod_cast h3
  have hbad_term : ∀ y ∈ bad,
      ‖(((2 ^ t : ℕ) : ℂ)⁻¹) * ∑ j : Fin (2 ^ t),
          phaseExp ((j.1 : ℝ) * (φ - (y.1 : ℝ) / (2 : ℝ) ^ t))‖ ^ 2 ≤
        (1 / 4 : ℝ) * (1 / (((sOf y).natAbs - 1 : ℕ) : ℝ) - 1 / ((sOf y).natAbs : ℝ)) := by
    intro y hy
    have hcd : 1 / (2 : ℝ) ^ (k + 1) ≤ circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t) :=
      (Finset.mem_filter.mp hy).2
    have hpw := hpointwise y (lt_of_lt_of_le (by positivity) hcd)
    let n : ℕ := (sOf y).natAbs
    have hn2 : 2 ≤ n := le_trans he2 (hbad_ge y hy)
    have hn1 : 1 ≤ n := by omega
    have hdist_lb : (n : ℝ) - 1 / 2 ≤ (2 : ℝ) ^ t * circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t) := by
      rw [hsOf_dist]
      have habs_cast : |(sOf y : ℝ)| = (n : ℝ) := by
        dsimp [n]; rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have htri := abs_sub_abs_le_abs_sub (sOf y : ℝ) (φ * (2 : ℝ) ^ t - (y₀ : ℝ))
      rw [abs_sub_comm (sOf y : ℝ)] at htri
      linarith
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    have hsq_lb : ((n - 1 : ℕ) : ℝ) * (n : ℝ) ≤
        ((2 : ℝ) ^ t * circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t)) ^ 2 := by
      have hn_nn : 0 ≤ (n : ℝ) - 1 / 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have h1 : ((n : ℝ) - 1 / 2) ^ 2 ≤
          ((2 : ℝ) ^ t * circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t)) ^ 2 := by gcongr
      rw [hsub]
      nlinarith
    have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * (n : ℝ) := by
      have hpos1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    refine hpw.trans ?_
    have hstep : 1 / (4 * ((2 : ℝ) ^ t * circDist φ ((y.1 : ℝ) / (2 : ℝ) ^ t)) ^ 2) ≤
        1 / (4 * (((n - 1 : ℕ) : ℝ) * (n : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    refine hstep.trans_eq ?_
    change 1 / (4 * (((n - 1 : ℕ) : ℝ) * (n : ℝ))) =
      (1 / 4 : ℝ) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ))
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n - 1)).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
    rw [hsub]
    ring
  let dsup : ℕ := bad.sup (fun y ↦ (sOf y).natAbs)
  let B : ℕ := e + dsup
  have hterm_sum : ∑ y ∈ bad,
        ‖(((2 ^ t : ℕ) : ℂ)⁻¹) * ∑ j : Fin (2 ^ t),
          phaseExp ((j.1 : ℝ) * (φ - (y.1 : ℝ) / (2 : ℝ) ^ t))‖ ^ 2 ≤
      ∑ y ∈ bad,
        (1 / 4 : ℝ) * (1 / (((sOf y).natAbs - 1 : ℕ) : ℝ) - 1 / ((sOf y).natAbs : ℝ)) :=
    Finset.sum_le_sum hbad_term
  have himg_sub : bad.image sOf ⊆
      (Finset.Icc e B).image (fun n : ℕ ↦ (n : ℤ)) ∪
        (Finset.Icc e B).image (fun n : ℕ ↦ -(n : ℤ)) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
    have hge := hbad_ge y hy
    have hle : (sOf y).natAbs ≤ B := by
      have : (sOf y).natAbs ≤ dsup := Finset.le_sup (f := fun y ↦ (sOf y).natAbs) hy
      dsimp [B]; omega
    have hmem : (sOf y).natAbs ∈ Finset.Icc e B := Finset.mem_Icc.mpr ⟨hge, hle⟩
    rcases Int.natAbs_eq (sOf y) with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(sOf y).natAbs, hmem, hpos.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(sOf y).natAbs, hmem, hneg.symm⟩)
  have hf_nn : ∀ s : ℤ,
      0 ≤ (1 / 4 : ℝ) * (if 2 ≤ s.natAbs then
        (1 / ((s.natAbs - 1 : ℕ) : ℝ) - 1 / (s.natAbs : ℝ)) else 0) := by
    intro s
    split_ifs with h
    · have h1 : (0 : ℝ) < ((s.natAbs - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : ((s.natAbs - 1 : ℕ) : ℝ) ≤ (s.natAbs : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      have h3 : 1 / (s.natAbs : ℝ) ≤ 1 / ((s.natAbs - 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le h1 h2
      linarith
    · norm_num
  have hsum_img :
      ∑ y ∈ bad, (1 / 4 : ℝ) * (1 / (((sOf y).natAbs - 1 : ℕ) : ℝ) - 1 / ((sOf y).natAbs : ℝ)) =
      ∑ s ∈ bad.image sOf,
        (1 / 4 : ℝ) * (if 2 ≤ s.natAbs then
          (1 / ((s.natAbs - 1 : ℕ) : ℝ) - 1 / (s.natAbs : ℝ)) else 0) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hsOf_inj h)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have h2 : 2 ≤ (sOf y).natAbs := le_trans he2 (hbad_ge y hy)
    simp [h2]
  have htel_aux : ∀ d : ℕ,
      ∑ n ∈ Finset.Icc e (e + d), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / ((e - 1 : ℕ) : ℝ) - 1 / ((e + d : ℕ) : ℝ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hIcc : Finset.Icc e (e + (d + 1)) =
          insert (e + d + 1) (Finset.Icc e (e + d)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : e + d + 1 ∉ Finset.Icc e (e + d) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hsub : e + d + 1 - 1 = e + d := Nat.add_sub_cancel _ 1
      rw [hsub]
      have heq : e + (d + 1) = e + d + 1 := by omega
      rw [heq]
      ring
  have htel : ∑ n ∈ Finset.Icc e B, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
      1 / ((e - 1 : ℕ) : ℝ) - 1 / (B : ℝ) := htel_aux dsup
  have hbound_union :
      ∑ s ∈ bad.image sOf,
        (1 / 4 : ℝ) * (if 2 ≤ s.natAbs then
          (1 / ((s.natAbs - 1 : ℕ) : ℝ) - 1 / (s.natAbs : ℝ)) else 0) ≤
      (1 / 2 : ℝ) * (1 / ((e - 1 : ℕ) : ℝ)) := by
    let F_s : ℤ → ℝ := fun s ↦
      (1 / 4 : ℝ) * (if 2 ≤ s.natAbs then
        (1 / ((s.natAbs - 1 : ℕ) : ℝ) - 1 / (s.natAbs : ℝ)) else 0)
    have h1 : ∑ s ∈ bad.image sOf, F_s s ≤
        ∑ s ∈ (Finset.Icc e B).image (fun n : ℕ ↦ (n : ℤ)) ∪
          (Finset.Icc e B).image (fun n : ℕ ↦ -(n : ℤ)), F_s s :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun s _ _ ↦ hf_nn s
    have h2 : ∑ s ∈ (Finset.Icc e B).image (fun n : ℕ ↦ (n : ℤ)) ∪
          (Finset.Icc e B).image (fun n : ℕ ↦ -(n : ℤ)), F_s s ≤
        (∑ s ∈ (Finset.Icc e B).image (fun n : ℕ ↦ (n : ℤ)), F_s s) +
          (∑ s ∈ (Finset.Icc e B).image (fun n : ℕ ↦ -(n : ℤ)), F_s s) := by
      have hcap : 0 ≤ ∑ s ∈ (Finset.Icc e B).image (fun n : ℕ ↦ (n : ℤ)) ∩
          (Finset.Icc e B).image (fun n : ℕ ↦ -(n : ℤ)), F_s s :=
        Finset.sum_nonneg fun s _ ↦ hf_nn s
      linarith [Finset.sum_union_inter (s₁ := (Finset.Icc e B).image (fun n : ℕ ↦ (n : ℤ)))
        (s₂ := (Finset.Icc e B).image (fun n : ℕ ↦ -(n : ℤ))) (f := F_s)]
    have hpos_sum : ∑ s ∈ (Finset.Icc e B).image (fun n : ℕ ↦ (n : ℤ)), F_s s =
        (1 / 4 : ℝ) * (1 / ((e - 1 : ℕ) : ℝ) - 1 / (B : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h), ← Finset.mul_sum, ← htel]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := le_trans he2 (Finset.mem_Icc.mp hn).1
      simp [hn2]
    have hneg_sum : ∑ s ∈ (Finset.Icc e B).image (fun n : ℕ ↦ -(n : ℤ)), F_s s =
        (1 / 4 : ℝ) * (1 / ((e - 1 : ℕ) : ℝ) - 1 / (B : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_injective h)),
        ← Finset.mul_sum, ← htel]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := le_trans he2 (Finset.mem_Icc.mp hn).1
      simp [hn2]
    have hB_nn : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  have hfinal : (1 / 2 : ℝ) * (1 / ((e - 1 : ℕ) : ℝ)) ≤ 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ t := by
    have he_half : (e : ℝ) ≤ 2 * ((e - 1 : ℕ) : ℝ) := by
      have : e ≤ 2 * (e - 1) := by omega
      exact_mod_cast this
    have h1 : (1 / 2 : ℝ) * (1 / ((e - 1 : ℕ) : ℝ)) ≤ 1 / (e : ℝ) := by
      have he1_pos : (0 : ℝ) < ((e - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le he_pos (by linarith)
    have h2 : 1 / (e : ℝ) = 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ t := by
      dsimp [e]
      have hpow : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - k - 1) * (2 * (2 : ℝ) ^ k) := by
        have : t = (t - k - 1) + (k + 1) := by omega
        conv_lhs => rw [this, pow_add, pow_succ]
        ring
      rw [hpow]
      push_cast
      have : (2 : ℝ) ^ (t - k - 1) ≠ 0 := by positivity
      have : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    linarith
  exact hterm_sum.trans (hsum_img ▸ hbound_union.trans hfinal)

/-- **Section 4 (non-adaptive upper bound for arbitrary phase sets)**: for any finite phase set
`F` with `2 ≤ F.card`, `1 / 2^k ≤ minPhaseGap F`, and any `t ≥ k + 2`, flattened `t`-bit
non-adaptive phase estimation uses `2^t - 1` parallel applications of `U_φ` and identifies every
`φ ∈ F` with worst-case error probability at most `2 · 2^k / 2^t`. -/
theorem nonAdaptive_general_phaseSet_upper_bound {F : Finset ℝ} {k t : ℕ}
    (hcard : 2 ≤ F.card) (hgap : 1 / (2 : ℝ) ^ k ≤ minPhaseGap F) (ht : k + 2 ≤ t) :
    ∃ alg : NonAdaptiveAlgorithm F (2 ^ t - 1) Unit,
      alg.HasErrorAtMost (2 * (2 : ℝ) ^ k / (2 : ℝ) ^ t) := by
  classical
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hlen : (2 ^ t - 1) + 1 = 2 ^ t := Nat.sub_add_cancel (Nat.one_le_pow t 2 (by norm_num))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  let β : EuclideanSpace ℂ (Fin ((2 ^ t - 1) + 1)) :=
    WithLp.toLp 2 fun _ ↦ ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹)
  have hβ : ‖β‖ = 1 := by
    have hsq : ‖β‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [β, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hlen, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ hpos.ne'
    nlinarith [norm_nonneg β]
  let u : Fin (2 ^ t) → EuclideanSpace ℂ (Fin ((2 ^ t - 1) + 1)) := fun y ↦
    WithLp.toLp 2 fun j ↦
      ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (y.1 : ℝ) / (2 : ℝ) ^ t)
  have hsq_inv : ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) =
      (((2 : ℝ) ^ t : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    push_cast; rfl
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin ((2 ^ t - 1) + 1),
        inner ℂ ((u a).ofLp j) ((u b).ofLp j) =
          (((2 : ℝ) ^ t : ℂ)⁻¹) *
            phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ t) := by
      intro j
      simp only [u, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
      rw [← Complex.star_def, star_phaseExp]
      calc
        ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (b.1 : ℝ) / (2 : ℝ) ^ t) *
            (((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) *
              phaseExp (-((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ t)))
          = (((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹)) *
              (phaseExp ((j.1 : ℝ) * (b.1 : ℝ) / (2 : ℝ) ^ t) *
                phaseExp (-((j.1 : ℝ) * (a.1 : ℝ) / (2 : ℝ) ^ t))) := by ring
        _ = (((2 : ℝ) ^ t : ℂ)⁻¹) *
              phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ t) := by
            rw [hsq_inv, ← phaseExp_add]
            congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    let e : Fin ((2 ^ t - 1) + 1) ≃ Fin (2 ^ t) := finCongr hlen
    have hsum_re : ∑ j : Fin ((2 ^ t - 1) + 1),
          phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ t) =
        ∑ j : Fin (2 ^ t),
          phaseExp ((j.1 : ℝ) * (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ t) := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [e]
    rw [hsum_re]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, phaseExp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      exact inv_mul_cancel₀ (by positivity)
    · simp only [hab, ↓reduceIte]
      have hndiv : ¬ (((2 ^ t : ℕ) : ℤ) ∣ ((b.1 : ℤ) - (a.1 : ℤ))) := by
        rintro ⟨q, hq⟩
        have h1 : (a.1 : ℤ) < (2 ^ t : ℕ) := by exact_mod_cast a.2
        have h2 : (b.1 : ℤ) < (2 ^ t : ℕ) := by exact_mod_cast b.2
        have hne : (b.1 : ℤ) - (a.1 : ℤ) ≠ 0 := fun h0 ↦ hab (Fin.ext (by omega))
        have hq0 : q = 0 := by nlinarith
        subst hq0; exact hne (by simpa using hq)
      have hz := sum_phaseExp_div_eq_zero (M := 2 ^ t) (by positivity) hndiv
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hz
      rw [hz, mul_zero]
  let f₀ : F := ⟨hFne.choose, hFne.choose_spec⟩
  let decode : Option (Fin (2 ^ t)) → F := fun o ↦
    match o with
    | some y =>
        if h : ∃ φ : F, circDist φ.1 ((y.1 : ℝ) / (2 : ℝ) ^ t) < 1 / (2 : ℝ) ^ (k + 1) then
          h.choose
        else f₀
    | none => f₀
  let M : POVM F (Fin ((2 ^ t - 1) + 1)) := (povmOfOrthonormal u hu).map decode
  let alg : NonAdaptiveAlgorithm F (2 ^ t - 1) Unit :=
    NonAdaptiveAlgorithm.ofReduced β hβ M f₀
  refine ⟨alg, ?_⟩
  rw [NonAdaptiveAlgorithm.hasErrorAtMost_iff]
  intro φ
  rw [NonAdaptiveAlgorithm.errorProb_eq, NonAdaptiveAlgorithm.ofReduced_outcomeProb]
  have hdec_good : ∀ y : Fin (2 ^ t),
      circDist φ.1 ((y.1 : ℝ) / (2 : ℝ) ^ t) < 1 / (2 : ℝ) ^ (k + 1) →
      decode (some y) = φ := by
    intro y hy
    have hex : ∃ ψ : F, circDist ψ.1 ((y.1 : ℝ) / (2 : ℝ) ^ t) < 1 / (2 : ℝ) ^ (k + 1) :=
      ⟨φ, hy⟩
    simp only [decode, hex, ↓reduceDIte]
    by_contra hne
    have hmin := minPhaseGap_le hex.choose.2 φ.2 (fun h ↦ hne (Subtype.ext h))
    have htri := circDist_triangle hex.choose.1 ((y.1 : ℝ) / (2 : ℝ) ^ t) φ.1
    rw [circDist_comm ((y.1 : ℝ) / (2 : ℝ) ^ t) φ.1] at htri
    have h2 : 1 / (2 : ℝ) ^ (k + 1) + 1 / (2 : ℝ) ^ (k + 1) = 1 / (2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    linarith [hex.choose_spec]
  have hoverlap : ∀ y : Fin (2 ^ t),
      inner ℂ (u y) (reducedPhaseState (2 ^ t - 1) β φ.1) =
        (((2 ^ t : ℕ) : ℂ)⁻¹) * ∑ j : Fin (2 ^ t),
          phaseExp ((j.1 : ℝ) * (φ.1 - (y.1 : ℝ) / (2 : ℝ) ^ t)) := by
    intro y
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin ((2 ^ t - 1) + 1),
        inner ℂ ((u y).ofLp j) ((reducedPhaseState (2 ^ t - 1) β φ.1).ofLp j) =
          (((2 ^ t : ℕ) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (φ.1 - (y.1 : ℝ) / (2 : ℝ) ^ t)) := by
      intro j
      simp only [u, β, reducedPhaseState_apply, RCLike.inner_apply, map_mul, map_inv₀,
        Complex.conj_ofReal]
      rw [← Complex.star_def, star_phaseExp]
      calc
        ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * φ.1) *
            (((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) *
              phaseExp (-((j.1 : ℝ) * (y.1 : ℝ) / (2 : ℝ) ^ t)))
          = (((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ t) : ℂ)⁻¹)) *
              (phaseExp ((j.1 : ℝ) * φ.1) *
                phaseExp (-((j.1 : ℝ) * (y.1 : ℝ) / (2 : ℝ) ^ t))) := by ring
        _ = (((2 ^ t : ℕ) : ℂ)⁻¹) *
              phaseExp ((j.1 : ℝ) * (φ.1 - (y.1 : ℝ) / (2 : ℝ) ^ t)) := by
            rw [hsq_inv, ← phaseExp_add]
            push_cast; congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    let e : Fin ((2 ^ t - 1) + 1) ≃ Fin (2 ^ t) := finCongr hlen
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [e]
  have hsum_all : ∑ y : Fin (2 ^ t),
      (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) (some y) = 1 := by
    have hnorm : ‖reducedPhaseState (2 ^ t - 1) β φ.1‖ = 1 := by
      rw [norm_reducedPhaseState, hβ]
    let e : Fin (2 ^ t) ≃ Fin ((2 ^ t - 1) + 1) := finCongr hlen.symm
    let ψ' : EuclideanSpace ℂ (Fin (2 ^ t)) :=
      WithLp.toLp 2 fun j ↦ (reducedPhaseState (2 ^ t - 1) β φ.1).ofLp (e j)
    have hU' : (qftMatrix t)ᴴ ∈ Matrix.unitaryGroup (Fin (2 ^ t)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp (qftMatrix_mem_unitaryGroup t)
    have hnorm_eq : ‖applyMatrix (qftMatrix t)ᴴ ψ'‖ ^ 2 = ‖ψ'‖ ^ 2 := by
      rw [norm_applyMatrix_of_mem_unitaryGroup hU']
    have hψ'_norm : ‖ψ'‖ ^ 2 = ‖reducedPhaseState (2 ^ t - 1) β φ.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun j ↦ ‖(reducedPhaseState (2 ^ t - 1) β φ.1).ofLp j‖ ^ 2)
    have hentry : ∀ y : Fin (2 ^ t),
        (applyMatrix (qftMatrix t)ᴴ ψ').ofLp y =
          inner ℂ (u y) (reducedPhaseState (2 ^ t - 1) β φ.1) := by
      intro y
      rw [applyMatrix_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.conjTranspose_apply, qftMatrix_apply, u, ψ', e, RCLike.inner_apply, mul_comm]
    have hparseval : ∑ y : Fin (2 ^ t),
        ‖inner ℂ (u y) (reducedPhaseState (2 ^ t - 1) β φ.1)‖ ^ 2 =
        ‖reducedPhaseState (2 ^ t - 1) β φ.1‖ ^ 2 := by
      rw [← hψ'_norm, ← hnorm_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun y _ ↦ by rw [← hentry y]
    simp_rw [povmOfOrthonormal_prob_some]
    rw [hparseval, hnorm, one_pow]
  let good := Finset.univ.filter fun y : Fin (2 ^ t) ↦
    circDist φ.1 ((y.1 : ℝ) / (2 : ℝ) ^ t) < 1 / (2 : ℝ) ^ (k + 1)
  let bad := Finset.univ.filter fun y : Fin (2 ^ t) ↦
    1 / (2 : ℝ) ^ (k + 1) ≤ circDist φ.1 ((y.1 : ℝ) / (2 : ℝ) ^ t)
  have hsplit : (∑ y ∈ good,
        (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) (some y)) +
      (∑ y ∈ bad,
        (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) (some y)) = 1 := by
    have hnot : bad = Finset.univ.filter (fun y : Fin (2 ^ t) ↦
        ¬ (circDist φ.1 ((y.1 : ℝ) / (2 : ℝ) ^ t) < 1 / (2 : ℝ) ^ (k + 1))) := by
      ext y; simp [bad, not_lt]
    rw [hnot, Finset.sum_filter_add_sum_filter_not, hsum_all]
  have hgood_le : ∑ y ∈ good,
        (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) (some y) ≤
      M.prob (reducedPhaseState (2 ^ t - 1) β φ.1) φ := by
    have hmap : M.prob (reducedPhaseState (2 ^ t - 1) β φ.1) φ =
        ∑ o ∈ Finset.univ.filter (fun o ↦ decode o = φ),
          (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) o := by
      simp only [M, POVM.prob, POVM.map_effect, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [hmap]
    have hsub : good.image some ⊆ Finset.univ.filter (fun o ↦ decode o = φ) := by
      intro o ho
      rcases Finset.mem_image.mp ho with ⟨y, hy, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdec_good y (Finset.mem_filter.mp hy).2⟩
    have hsum_img : ∑ y ∈ good,
          (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) (some y) =
        ∑ o ∈ good.image some,
          (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) o := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun o _ _ ↦ (povmOfOrthonormal u hu).prob_nonneg _ o)
  have hbad_le : ∑ y ∈ bad,
        (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) (some y) ≤
      2 * (2 : ℝ) ^ k / (2 : ℝ) ^ t := by
    have hEq : ∑ y ∈ bad,
          (povmOfOrthonormal u hu).prob (reducedPhaseState (2 ^ t - 1) β φ.1) (some y) =
        ∑ y ∈ bad,
          ‖(((2 ^ t : ℕ) : ℂ)⁻¹) * ∑ j : Fin (2 ^ t),
            phaseExp ((j.1 : ℝ) * (φ.1 - (y.1 : ℝ) / (2 : ℝ) ^ t))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [povmOfOrthonormal_prob_some, hoverlap]
    rw [hEq]
    exact nonAdaptive_qpe_tail_bound ht φ.1
  linarith

/-- **Section 4 (factor-2 maximum separation for exact `k`-bit phase sets)**: if `F` is a finite
set of `k`-bit phases with `2 ≤ F.card` and `minPhaseGap F = 2^{-k}`, then:
1. A non-adaptive algorithm recovers `φ ∈ F` with error `0` using `2^k - 1` queries; and
2. Every adaptive protocol with error `κ ∈ [0, 1/2]` requires at least
   `(1/2 - (2/π) arcsin √κ) · 2^k` queries.
Hence the adaptive advantage over non-adaptive algorithms cannot exceed factor `2` (as `κ → 0`). -/
theorem max_separation_kBit_phaseSet.{u} {F : Finset ℝ} {k : ℕ}
    (hcard : 2 ≤ F.card) (hFbit : ∀ φ ∈ F, IsKBitPhase k φ)
    (hgap : minPhaseGap F = 1 / (2 : ℝ) ^ k) :
    (∃ alg : NonAdaptiveAlgorithm F (2 ^ k - 1) Unit, alg.HasErrorAtMost 0) ∧
    (∀ {N : ℕ} {W : Type u} [Fintype W] [DecidableEq W]
      (P : AdaptiveProtocol F W N)
      {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} (_ : ‖ψ₀‖ = 1)
      {κ : ℝ} (_ : 0 ≤ κ) (_ : κ ≤ 1 / 2) (_ : P.HasErrorAtMost ψ₀ κ),
      (1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ)) * (2 : ℝ) ^ k ≤ N) := by
  refine ⟨nonAdaptive_exact_kBit_upper_bound (Finset.card_pos.mp (by omega)) hFbit, ?_⟩
  intro N W _ _ P ψ₀ hψ₀ κ hκ0 hκhalf herr
  obtain ⟨φ₁, hφ₁, φ₂, hφ₂, hne, hcd⟩ := exists_circDist_eq_minPhaseGap hcard
  have hlb := adaptive_protocol_lower_bound P hψ₀ hκ0 hκhalf herr
    (φ₁ := ⟨φ₁, hφ₁⟩) (φ₂ := ⟨φ₂, hφ₂⟩) (fun h ↦ hne (congr_arg Subtype.val h))
  rw [hcd, hgap] at hlb
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_right hlb h2pos.le
  have hR : (N : ℝ) * (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = (N : ℝ) := by field_simp
  linarith

/-- **Section 4 (arbitrarily-slowly growing separation bound for general phase sets)**: for any
finite phase set `F` with `2 ≤ F.card` and `minPhaseGap F = 2^{-k}`, and any precision surplus
`b ≥ 2`, non-adaptive phase estimation achieves error at most `2 / 2^b` using `2^{k + b} - 1`
queries, while any adaptive protocol with error `κ ∈ [0, 1/2]` requires at least
`(1/2 - (2/π) arcsin √κ) · 2^k` queries. -/
theorem max_separation_general_phaseSet.{u} {F : Finset ℝ} {k b : ℕ}
    (hcard : 2 ≤ F.card) (hgap : minPhaseGap F = 1 / (2 : ℝ) ^ k) (hb : 2 ≤ b) :
    (∃ alg : NonAdaptiveAlgorithm F (2 ^ (k + b) - 1) Unit,
      alg.HasErrorAtMost (2 / (2 : ℝ) ^ b)) ∧
    (∀ {N : ℕ} {W : Type u} [Fintype W] [DecidableEq W]
      (P : AdaptiveProtocol F W N)
      {ψ₀ : EuclideanSpace ℂ ((Bool × Bool) × W)} (_ : ‖ψ₀‖ = 1)
      {κ : ℝ} (_ : 0 ≤ κ) (_ : κ ≤ 1 / 2) (_ : P.HasErrorAtMost ψ₀ κ),
      (1 / 2 - 2 / Real.pi * Real.arcsin (Real.sqrt κ)) * (2 : ℝ) ^ k ≤ N) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨alg, halg⟩ :=
      nonAdaptive_general_phaseSet_upper_bound hcard hgap.ge (by omega : k + 2 ≤ k + b)
    have hconst : 2 * (2 : ℝ) ^ k / (2 : ℝ) ^ (k + b) = 2 / (2 : ℝ) ^ b := by
      rw [pow_add]
      have : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp
    rw [hconst] at halg
    exact ⟨alg, halg⟩
  · intro N W _ _ P ψ₀ hψ₀ κ hκ0 hκhalf herr
    obtain ⟨φ₁, hφ₁, φ₂, hφ₂, hne, hcd⟩ := exists_circDist_eq_minPhaseGap hcard
    have hlb := adaptive_protocol_lower_bound P hψ₀ hκ0 hκhalf herr
      (φ₁ := ⟨φ₁, hφ₁⟩) (φ₂ := ⟨φ₂, hφ₂⟩) (fun h ↦ hne (congr_arg Subtype.val h))
    rw [hcd, hgap] at hlb
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlb h2pos.le
    have hR : (N : ℝ) * (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = (N : ℝ) := by field_simp
    linarith

end Section4TailBoundAndMaxSeparation

end Papers.arxiv_2511_05372
