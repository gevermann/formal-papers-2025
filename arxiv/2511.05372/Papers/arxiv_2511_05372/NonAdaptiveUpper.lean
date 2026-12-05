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

public import Papers.arxiv_2511_05372.NonAdaptiveReduction
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Adaptive Upper Bounds for `F₁` and `F_ℓ`

This module formalizes the non-adaptive upper bounds in Sections 2.2 and 3.2 of Noah Linden and
Ronald de Wolf, *Adaptive quantum phase estimation can be better than non-adaptive*
(`arXiv:2511.05372`):

- `nearestMultiple` and `abs_nearestMultiple_sub_lt`: rounding `(2^ℓ / (2^ℓ + 1)) 2^k` to the
  nearest multiple of `2^{2ℓ}` incurs strict shift `|Δ| < 2^{2ℓ - 1}`.
- `nonAdaptive_generalPhase_inner_bound`: near-orthogonality of the register-2 states
  (Section 3.2, eqs. (27)–(28)).
- `nonAdaptive_generalPhase_upper_bound`: non-adaptive algorithm for `F_ℓ` using
  `(2^ℓ - 1) + N` queries with error at most `8π² · 2^{6ℓ} / 4^k` (Section 3.2).
- `nonAdaptive_fourPhase_upper_bound`: specialized `N + 1` algorithm for `F₁` with
  `|N - (2/3) 2^k| < 2` and error at most `512 π² / 4^k` (Section 2.2, eqs. (8)–(11)).
- `nonAdaptive_fourPhase_naive_upper_bound`: naive `3 · 2^{k-2} + 1` non-adaptive algorithm
  for `F₁` with error at most `4π² / 4^k` (Section 2.2).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_05372

open scoped Matrix ComplexOrder Kronecker BigOperators
open Cslib.Quantum

section RoundingN

/-- Nearest integer multiple of `2^{2ℓ}` to `(2^ℓ / (2^ℓ + 1)) · 2^k` (Sections 2.2 & 3.2). -/
noncomputable def nearestMultiple (ℓ k : ℕ) : ℕ :=
  (round (((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k) / (2 : ℝ) ^ (2 * ℓ))).toNat *
    2 ^ (2 * ℓ)

/-- `2^{2ℓ}` divides `nearestMultiple ℓ k`. -/
theorem two_pow_two_mul_dvd_nearestMultiple (ℓ k : ℕ) :
    2 ^ (2 * ℓ) ∣ nearestMultiple ℓ k :=
  dvd_mul_left _ _

/-- Sections 2.2 & 3.2: the rounding shift `Δ = N - (2^ℓ / (2^ℓ + 1)) 2^k` strictly satisfies
`|Δ| < 2^{2ℓ - 1}` for every `1 ≤ ℓ` and `k : ℕ` (since `2^ℓ + 1 ≥ 3` is odd and cannot divide
a power of `2`). -/
theorem abs_nearestMultiple_sub_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    |(nearestMultiple ℓ k : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k| <
      (2 : ℝ) ^ (2 * ℓ - 1) := by
  let x : ℝ := ((2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k) / (2 : ℝ) ^ (2 * ℓ)
  have hx_nn : 0 ≤ x := by positivity
  have hround_nn : (0 : ℤ) ≤ round x := by
    have hr := abs_le.mp (abs_sub_round x)
    have hgt : (-1 : ℝ) < (round x : ℝ) := by linarith
    have hgtZ : (-1 : ℤ) < round x := by exact_mod_cast hgt
    omega
  have hcast : ((round x).toNat : ℝ) = (round x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hround_nn
  have hstep_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * ℓ) := by positivity
  have hN_eq : (nearestMultiple ℓ k : ℝ) = (round x : ℝ) * (2 : ℝ) ^ (2 * ℓ) := by
    unfold nearestMultiple
    push_cast
    rw [hcast]
  have hdiff : (nearestMultiple ℓ k : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k =
      ((round x : ℝ) - x) * (2 : ℝ) ^ (2 * ℓ) := by
    rw [hN_eq]
    dsimp only [x]
    field_simp
  have hle : |(nearestMultiple ℓ k : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k| ≤
      (2 : ℝ) ^ (2 * ℓ - 1) := by
    rw [hdiff, abs_mul, abs_of_pos hstep_pos, abs_sub_comm]
    have hr := abs_sub_round x
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ (2 * ℓ - 1) := by
      have h1 : 2 * ℓ = (2 * ℓ - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      ring
    nlinarith
  refine lt_of_le_of_ne hle ?_
  intro heq
  -- Equality implies `(2^ℓ + 1) ∣ 2^{k + ℓ}`, impossible since `2^ℓ + 1 ≥ 3` is odd.
  have hmul : |(nearestMultiple ℓ k : ℝ) * ((2 : ℝ) ^ ℓ + 1) - (2 : ℝ) ^ (k + ℓ)| =
      (2 : ℝ) ^ (2 * ℓ - 1) * ((2 : ℝ) ^ ℓ + 1) := by
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ + 1 := by positivity
    have h2 : ((nearestMultiple ℓ k : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k) *
        ((2 : ℝ) ^ ℓ + 1) =
        (nearestMultiple ℓ k : ℝ) * ((2 : ℝ) ^ ℓ + 1) - (2 : ℝ) ^ (k + ℓ) := by
      have hden_ne : (2 : ℝ) ^ ℓ + 1 ≠ 0 := hden_pos.ne'
      rw [sub_mul, div_mul_eq_mul_div, mul_comm ((2 : ℝ) ^ ℓ), ← pow_add,
        div_mul_cancel₀ _ hden_ne]
    calc
      |(nearestMultiple ℓ k : ℝ) * ((2 : ℝ) ^ ℓ + 1) - (2 : ℝ) ^ (k + ℓ)|
        = |((nearestMultiple ℓ k : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k) *
            ((2 : ℝ) ^ ℓ + 1)| := by rw [h2]
      _ = |(nearestMultiple ℓ k : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k| *
            |(2 : ℝ) ^ ℓ + 1| := abs_mul _ _
      _ = (2 : ℝ) ^ (2 * ℓ - 1) * ((2 : ℝ) ^ ℓ + 1) := by rw [heq, abs_of_pos hden_pos]
  have hZ : |((nearestMultiple ℓ k : ℤ) * ((2 ^ ℓ : ℕ) + 1) - (2 ^ (k + ℓ) : ℕ))| =
      ((2 ^ (2 * ℓ - 1) : ℕ) : ℤ) * ((2 ^ ℓ : ℕ) + 1) := by
    have hR : ((|((nearestMultiple ℓ k : ℤ) * ((2 ^ ℓ : ℕ) + 1) - (2 ^ (k + ℓ) : ℕ))| : ℤ) : ℝ) =
        ((((2 ^ (2 * ℓ - 1) : ℕ) : ℤ) * ((2 ^ ℓ : ℕ) + 1) : ℤ) : ℝ) := by
      push_cast
      exact hmul
    exact_mod_cast hR
  have hdvd : (((2 ^ ℓ : ℕ) + 1 : ℕ) : ℤ) ∣ ((2 ^ (k + ℓ) : ℕ) : ℤ) := by
    have hnn : (0 : ℤ) ≤ ((2 ^ (2 * ℓ - 1) : ℕ) : ℤ) * ((2 ^ ℓ : ℕ) + 1) := by positivity
    rcases (abs_eq hnn).mp hZ with hpos | hneg
    · refine ⟨(nearestMultiple ℓ k : ℤ) - (2 ^ (2 * ℓ - 1) : ℕ), ?_⟩
      push_cast at hpos ⊢; linarith
    · refine ⟨(nearestMultiple ℓ k : ℤ) + (2 ^ (2 * ℓ - 1) : ℕ), ?_⟩
      push_cast at hneg ⊢; linarith
  have hdvdN : (2 ^ ℓ + 1) ∣ 2 ^ (k + ℓ) := Int.ofNat_dvd.mp hdvd
  have hodd : ∃ m : ℕ, 2 ^ ℓ + 1 = 2 * m + 1 := by
    rcases dvd_pow_self 2 (by omega : ℓ ≠ 0) with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have h2ndvd : ¬ (2 ∣ 2 ^ ℓ + 1) := by
    rintro ⟨q, hq⟩
    rcases hodd with ⟨m, hm⟩
    omega
  have hcop : Nat.Coprime (2 ^ ℓ + 1) (2 ^ (k + ℓ)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).symm.pow_right (k + ℓ)
  have h1 : 2 ^ ℓ + 1 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hdvdN)
  have hge3 : 3 ≤ 2 ^ ℓ + 1 := by
    have : 2 ≤ 2 ^ ℓ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
    omega
  have := Nat.le_of_dvd (by norm_num) h1
  omega

end RoundingN

section GeneralNonAdaptiveUpper

/-- First-register uniform superposition over `{0, …, 2^ℓ - 1}` (Section 3.2). -/
private noncomputable def reg1Init (ℓ : ℕ) : EuclideanSpace ℂ (Fin ((2 ^ ℓ - 1) + 1)) :=
  WithLp.toLp 2 fun _ ↦ ((Real.sqrt ((2 : ℝ) ^ ℓ))⁻¹ : ℂ)

private theorem norm_reg1Init (ℓ : ℕ) : ‖reg1Init ℓ‖ = 1 := by
  have hlen : (2 ^ ℓ - 1) + 1 = 2 ^ ℓ := Nat.sub_add_cancel (Nat.one_le_pow ℓ 2 (by norm_num))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hsq : ‖reg1Init ℓ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [reg1Init, WithLp.ofLp_toLp, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (reg1Init ℓ)]

/-- Orthonormal QFT basis states on register 1:
`|q_r⟩ = 2^{-ℓ/2} ∑_{j=0}^{2^ℓ-1} e^{2π i j r / 2^ℓ} |j⟩`. -/
private noncomputable def reg1Basis (ℓ : ℕ) (r : Fin (2 ^ ℓ)) :
    EuclideanSpace ℂ (Fin ((2 ^ ℓ - 1) + 1)) :=
  WithLp.toLp 2 fun j ↦
    ((Real.sqrt ((2 : ℝ) ^ ℓ))⁻¹ : ℂ) * phaseExp ((j.1 : ℝ) * (r.1 : ℝ) / (2 : ℝ) ^ ℓ)

private theorem orthonormal_reg1Basis (ℓ : ℕ) : Orthonormal ℂ (reg1Basis ℓ) := by
  have hlen : (2 ^ ℓ - 1) + 1 = 2 ^ ℓ := Nat.sub_add_cancel (Nat.one_le_pow ℓ 2 (by norm_num))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hsq : ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) =
      (((2 : ℝ) ^ ℓ : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    push_cast; rfl
  rw [orthonormal_iff_ite]
  intro r₁ r₂
  rw [PiLp.inner_apply]
  have hterm : ∀ j : Fin ((2 ^ ℓ - 1) + 1),
      inner ℂ ((reg1Basis ℓ r₁).ofLp j) ((reg1Basis ℓ r₂).ofLp j) =
        (((2 : ℝ) ^ ℓ : ℂ)⁻¹) *
          phaseExp ((j.1 : ℝ) * (((r₂.1 : ℤ) - (r₁.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ ℓ) := by
    intro j
    simp only [reg1Basis, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, map_inv₀,
      Complex.conj_ofReal]
    rw [← Complex.star_def, star_phaseExp]
    calc
      ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * (r₂.1 : ℝ) / (2 : ℝ) ^ ℓ) *
          (((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) *
            phaseExp (-((j.1 : ℝ) * (r₁.1 : ℝ) / (2 : ℝ) ^ ℓ)))
        = (((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹)) *
            (phaseExp ((j.1 : ℝ) * (r₂.1 : ℝ) / (2 : ℝ) ^ ℓ) *
              phaseExp (-((j.1 : ℝ) * (r₁.1 : ℝ) / (2 : ℝ) ^ ℓ))) := by ring
      _ = (((2 : ℝ) ^ ℓ : ℂ)⁻¹) *
            phaseExp ((j.1 : ℝ) * (((r₂.1 : ℤ) - (r₁.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ ℓ) := by
          rw [hsq, ← phaseExp_add]
          congr 2
          push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  let e : Fin ((2 ^ ℓ - 1) + 1) ≃ Fin (2 ^ ℓ) := finCongr hlen
  have hsum_reindex : ∑ j : Fin ((2 ^ ℓ - 1) + 1),
      phaseExp ((j.1 : ℝ) * (((r₂.1 : ℤ) - (r₁.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ ℓ) =
      ∑ j : Fin (2 ^ ℓ),
        phaseExp ((j.1 : ℝ) * (((r₂.1 : ℤ) - (r₁.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ ℓ) := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [e]
  rw [hsum_reindex]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, phaseExp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ (by positivity)
  · simp only [hr, ↓reduceIte]
    have hndiv : ¬ (((2 ^ ℓ : ℕ) : ℤ) ∣ ((r₂.1 : ℤ) - (r₁.1 : ℤ))) := by
      rintro ⟨m, hm⟩
      have h1 : (r₁.1 : ℤ) < (2 ^ ℓ : ℕ) := by exact_mod_cast r₁.2
      have h2 : (r₂.1 : ℤ) < (2 ^ ℓ : ℕ) := by exact_mod_cast r₂.2
      have hne : (r₂.1 : ℤ) - (r₁.1 : ℤ) ≠ 0 := fun h0 ↦ hr (Fin.ext (by omega))
      have hm0 : m = 0 := by nlinarith
      subst hm0
      exact hne (by simpa using hm)
    have hzero := sum_phaseExp_div_eq_zero (M := 2 ^ ℓ) (by positivity) hndiv
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hzero
    rw [hzero, mul_zero]

/-- Second-register initial state `(2^ℓ + 1)^{-1/2} ∑_{m=0}^{2^ℓ} |m · N / 2^ℓ⟩` (eq. (25)),
for `2^ℓ ∣ N` and `N > 0`. -/
noncomputable def nonAdaptivePhaseInit (ℓ N : ℕ) : EuclideanSpace ℂ (Fin (N + 1)) :=
  let step := N / 2 ^ ℓ
  WithLp.toLp 2 fun j ↦
    if ∃ m : Fin (2 ^ ℓ + 1), m.1 * step = j.1 then ((Real.sqrt ((2 : ℝ) ^ ℓ + 1))⁻¹ : ℂ) else 0

/-- Helper embedding `m ↦ m · (N / 2^ℓ)` from `Fin (2^ℓ + 1)` into `Fin (N + 1)`. -/
private def reg2Index (ℓ N : ℕ) (hdiv : 2 ^ ℓ ∣ N) (hpos : 0 < N) :
    Fin (2 ^ ℓ + 1) ↪ Fin (N + 1) where
  toFun m :=
    ⟨m.1 * (N / 2 ^ ℓ), by
      have hmul : 2 ^ ℓ * (N / 2 ^ ℓ) = N := Nat.mul_div_cancel' hdiv
      have hm : m.1 ≤ 2 ^ ℓ := Nat.lt_succ_iff.mp m.2
      have hle : m.1 * (N / 2 ^ ℓ) ≤ 2 ^ ℓ * (N / 2 ^ ℓ) := Nat.mul_le_mul_right _ hm
      omega⟩
  inj' m₁ m₂ h := by
    have hmul : 2 ^ ℓ * (N / 2 ^ ℓ) = N := Nat.mul_div_cancel' hdiv
    have hstep_pos : 0 < N / 2 ^ ℓ := by
      by_contra h0
      have hzero : N / 2 ^ ℓ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero, mul_zero] at hmul
      omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hstep_pos (congr_arg Fin.val h))

/-- The register-2 initial state `nonAdaptivePhaseInit ℓ N` is normalized whenever `2^ℓ ∣ N` and
`0 < N`. -/
theorem norm_nonAdaptivePhaseInit (ℓ N : ℕ) (hdiv : 2 ^ ℓ ∣ N) (hpos : 0 < N) :
    ‖nonAdaptivePhaseInit ℓ N‖ = 1 := by
  let idx := reg2Index ℓ N hdiv hpos
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ + 1 := by positivity
  have hsq : ‖nonAdaptivePhaseInit ℓ N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ idx.injective h)]
      have hterm : ∀ m : Fin (2 ^ ℓ + 1),
          ‖(nonAdaptivePhaseInit ℓ N).ofLp (idx m)‖ ^ 2 = ((2 : ℝ) ^ ℓ + 1)⁻¹ := by
        intro m
        have hex : ∃ m' : Fin (2 ^ ℓ + 1), m'.1 * (N / 2 ^ ℓ) = (idx m).1 := ⟨m, rfl⟩
        simp only [nonAdaptivePhaseInit, WithLp.ofLp_toLp, hex, ↓reduceIte, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hden_pos.le]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ hden_pos.ne'
    · intro j _ hj
      have hnot : ¬ ∃ m : Fin (2 ^ ℓ + 1), m.1 * (N / 2 ^ ℓ) = j.1 := by
        rintro ⟨m, hm⟩
        exact hj (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, Fin.ext hm⟩)
      simp [nonAdaptivePhaseInit, hnot]
  nlinarith [norm_nonneg (nonAdaptivePhaseInit ℓ N)]

/-- Orthonormal Fourier basis states on the `(2^ℓ + 1)`-dimensional subspace of register 2
(eq. (11) & Section 3.2):
`|v_s⟩ = (2^ℓ + 1)^{-1/2} ∑_{m=0}^{2^ℓ} e^{2π i m s / (2^ℓ + 1)} |m N / 2^ℓ⟩`. -/
private noncomputable def reg2Basis (ℓ N : ℕ) (hdiv : 2 ^ ℓ ∣ N) (hpos : 0 < N)
    (s : Fin (2 ^ ℓ + 1)) : EuclideanSpace ℂ (Fin (N + 1)) :=
  let idx := reg2Index ℓ N hdiv hpos
  WithLp.toLp 2 fun j ↦
    if h : ∃ m : Fin (2 ^ ℓ + 1), idx m = j then
      ((Real.sqrt ((2 : ℝ) ^ ℓ + 1))⁻¹ : ℂ) *
        phaseExp ((h.choose.1 : ℝ) * (s.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1))
    else 0

private theorem orthonormal_reg2Basis (ℓ N : ℕ) (hdiv : 2 ^ ℓ ∣ N) (hpos : 0 < N) :
    Orthonormal ℂ (reg2Basis ℓ N hdiv hpos) := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ + 1 := by positivity
  have hsq : ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) =
      (((2 : ℝ) ^ ℓ + 1 : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hden_pos.le]
    push_cast; rfl
  rw [orthonormal_iff_ite]
  intro s₁ s₂
  rw [PiLp.inner_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (reg2Index ℓ N hdiv hpos)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ (reg2Index ℓ N hdiv hpos).injective h)]
    have hterm : ∀ m : Fin (2 ^ ℓ + 1),
        inner ℂ ((reg2Basis ℓ N hdiv hpos s₁).ofLp (reg2Index ℓ N hdiv hpos m))
          ((reg2Basis ℓ N hdiv hpos s₂).ofLp (reg2Index ℓ N hdiv hpos m)) =
        (((2 : ℝ) ^ ℓ + 1 : ℂ)⁻¹) *
          phaseExp ((m.1 : ℝ) * (((s₂.1 : ℤ) - (s₁.1 : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ ℓ + 1)) := by
      intro m
      have hex : ∃ m' : Fin (2 ^ ℓ + 1),
          reg2Index ℓ N hdiv hpos m' = reg2Index ℓ N hdiv hpos m := ⟨m, rfl⟩
      have hc : hex.choose = m := (reg2Index ℓ N hdiv hpos).injective hex.choose_spec
      simp only [reg2Basis, hex, ↓reduceDIte, hc, RCLike.inner_apply, map_mul, map_inv₀,
        Complex.conj_ofReal]
      rw [← Complex.star_def, star_phaseExp]
      calc
        ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) *
            phaseExp ((m.1 : ℝ) * (s₂.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1)) *
            (((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) *
              phaseExp (-((m.1 : ℝ) * (s₁.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1))))
          = (((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹)) *
              (phaseExp ((m.1 : ℝ) * (s₂.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1)) *
                phaseExp (-((m.1 : ℝ) * (s₁.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1)))) := by ring
        _ = (((2 : ℝ) ^ ℓ + 1 : ℂ)⁻¹) *
              phaseExp ((m.1 : ℝ) * (((s₂.1 : ℤ) - (s₁.1 : ℤ) : ℤ) : ℝ) / ((2 : ℝ) ^ ℓ + 1)) := by
            rw [hsq, ← phaseExp_add]
            congr 2
            push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [↓reduceIte, sub_self, Int.cast_zero, mul_zero, zero_div, phaseExp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      exact inv_mul_cancel₀ (by positivity)
    · simp only [hs, ↓reduceIte]
      have hndiv : ¬ (((2 ^ ℓ + 1 : ℕ) : ℤ) ∣ ((s₂.1 : ℤ) - (s₁.1 : ℤ))) := by
        rintro ⟨m, hm⟩
        have h1 : (s₁.1 : ℤ) < (2 ^ ℓ + 1 : ℕ) := by exact_mod_cast s₁.2
        have h2 : (s₂.1 : ℤ) < (2 ^ ℓ + 1 : ℕ) := by exact_mod_cast s₂.2
        have hne : (s₂.1 : ℤ) - (s₁.1 : ℤ) ≠ 0 := fun h0 ↦ hs (Fin.ext (by omega))
        have hm0 : m = 0 := by nlinarith
        subst hm0
        exact hne (by simpa using hm)
      have hzero := sum_phaseExp_div_eq_zero (M := 2 ^ ℓ + 1) (by positivity) hndiv
      simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hzero
      rw [hzero, mul_zero]
  · intro j _ hj
    have hnot : ¬ ∃ m : Fin (2 ^ ℓ + 1), reg2Index ℓ N hdiv hpos m = j := by
      rintro ⟨m, rfl⟩; exact hj (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
    simp [reg2Basis, hnot]

/-- Helper: `nearestMultiple ℓ k > 0` whenever `1 ≤ ℓ` and `2 * ℓ + 1 ≤ k`. -/
theorem nearestMultiple_pos {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 1 ≤ k) :
    0 < nearestMultiple ℓ k := by
  by_contra h0
  have hN0 : nearestMultiple ℓ k = 0 := by omega
  have hlt := abs_nearestMultiple_sub_lt hℓ k
  rw [hN0, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (by positivity)] at hlt
  have hfrac : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    linarith
  have hpow : (2 : ℝ) ^ (2 * ℓ) ≤ (2 : ℝ) ^ k / 2 := by
    have h1 : 2 ^ (2 * ℓ + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have h2 : (2 : ℝ) ^ (2 * ℓ) * 2 ≤ (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ (2 * ℓ + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast h1
      simpa [pow_succ] using this
    linarith
  have hpow3 : (2 : ℝ) ^ (2 * ℓ - 1) * 2 = (2 : ℝ) ^ (2 * ℓ) := by
    have h1 : 2 * ℓ = (2 * ℓ - 1) + 1 := by omega
    conv_rhs => rw [h1, pow_succ]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  nlinarith

/-- Section 3.2 (eqs. (27)–(28)): near-orthogonality of the register-2 states for phases `0` and
`(r + 1) · 2^{-k}`. -/
theorem nonAdaptive_generalPhase_inner_bound {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 1 ≤ k)
    {r : ℕ} (hr : r < 2 ^ ℓ) :
    let N := nearestMultiple ℓ k
    ‖inner ℂ (reducedPhaseState N (nonAdaptivePhaseInit ℓ N) 0)
        (reducedPhaseState N (nonAdaptivePhaseInit ℓ N) (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k))‖ ≤
      2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k := by
  intro N
  have hdiv : 2 ^ ℓ ∣ N := dvd_trans (Nat.pow_dvd_pow 2 (by omega))
    (two_pow_two_mul_dvd_nearestMultiple ℓ k)
  have hpos : 0 < N := nearestMultiple_pos hℓ hk
  let idx := reg2Index ℓ N hdiv hpos
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ + 1 := by positivity
  rw [inner_reducedPhaseState]
  have hsum_eq : ∑ j : Fin (N + 1),
      ((‖(nonAdaptivePhaseInit ℓ N).ofLp j‖ ^ 2 : ℝ) : ℂ) *
        phaseExp ((j.1 : ℝ) * ((((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) - 0)) =
      (((2 : ℝ) ^ ℓ + 1 : ℂ)⁻¹) * ∑ m : Fin (2 ^ ℓ + 1),
        phaseExp ((m.1 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ ℓ) * (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ idx.injective h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hex : ∃ m' : Fin (2 ^ ℓ + 1), m'.1 * (N / 2 ^ ℓ) = (idx m).1 := ⟨m, rfl⟩
      have hnorm : ‖(nonAdaptivePhaseInit ℓ N).ofLp (idx m)‖ ^ 2 = ((2 : ℝ) ^ ℓ + 1)⁻¹ := by
        simp only [nonAdaptivePhaseInit, WithLp.ofLp_toLp, hex, ↓reduceIte, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hden_pos.le]
      rw [hnorm, sub_zero]
      push_cast
      congr 2
      have hmul : ((N / 2 ^ ℓ : ℕ) : ℝ) = (N : ℝ) / (2 : ℝ) ^ ℓ := by
        have h1 : 2 ^ ℓ * (N / 2 ^ ℓ) = N := Nat.mul_div_cancel' hdiv
        have h2 : (2 : ℝ) ^ ℓ * ((N / 2 ^ ℓ : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
        have hne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
        field_simp
        linarith
      have hidx : (idx m).1 = m.1 * (N / 2 ^ ℓ) := rfl
      rw [hidx]
      push_cast
      rw [hmul]
    · intro j _ hj
      have hnot : ¬ ∃ m : Fin (2 ^ ℓ + 1), m.1 * (N / 2 ^ ℓ) = j.1 := by
        rintro ⟨m, hm⟩
        exact hj (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, Fin.ext hm⟩)
      simp [nonAdaptivePhaseInit, hnot]
  rw [hsum_eq]
  let Δ : ℝ := (N : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k
  have hΔ : |Δ| < (2 : ℝ) ^ (2 * ℓ - 1) := abs_nearestMultiple_sub_lt hℓ k
  have hzero_geom : ∑ m : Fin (2 ^ ℓ + 1),
      phaseExp ((m.1 : ℝ) * (((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1))) = 0 := by
    have hndiv : ¬ (((2 ^ ℓ + 1 : ℕ) : ℤ) ∣ ((r + 1 : ℕ) : ℤ)) := by
      rintro ⟨q, hq⟩
      have h1 : 0 < ((r + 1 : ℕ) : ℤ) := by positivity
      have h2 : ((r + 1 : ℕ) : ℤ) < ((2 ^ ℓ + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.lt_succ_of_le hr
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    have hz := sum_phaseExp_div_eq_zero (M := 2 ^ ℓ + 1) (by positivity) hndiv
    convert hz using 2 with m
    congr 1
    push_cast
    ring
  have hsub : ∑ m : Fin (2 ^ ℓ + 1),
      phaseExp ((m.1 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ ℓ) * (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) =
      ∑ m : Fin (2 ^ ℓ + 1),
        phaseExp ((m.1 : ℝ) * (((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1))) *
          (phaseExp ((m.1 : ℝ) * Δ * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k)) - 1) := by
    calc
      ∑ m : Fin (2 ^ ℓ + 1),
          phaseExp ((m.1 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ ℓ) * (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k))
        = (∑ m : Fin (2 ^ ℓ + 1),
            phaseExp ((m.1 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ ℓ) * (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k))) -
          ∑ m : Fin (2 ^ ℓ + 1),
            phaseExp ((m.1 : ℝ) * (((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1))) := by
          rw [hzero_geom, sub_zero]
      _ = ∑ m : Fin (2 ^ ℓ + 1),
            phaseExp ((m.1 : ℝ) * (((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1))) *
              (phaseExp ((m.1 : ℝ) * Δ * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k)) - 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_sub, mul_one, ← phaseExp_add]
          congr 2
          have hN_eq : (N : ℝ) = (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k + Δ := by
            dsimp [Δ]; ring
          rw [hN_eq]
          have h2ℓ : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hden : (2 : ℝ) ^ ℓ + 1 ≠ 0 := by positivity
          field_simp
  rw [hsub, norm_mul, norm_inv]
  have hnorm_den : ‖((2 : ℝ) ^ ℓ + 1 : ℂ)‖ = (2 : ℝ) ^ ℓ + 1 := by
    norm_cast
  rw [hnorm_den]
  have hsum_bound : ‖∑ m : Fin (2 ^ ℓ + 1),
      phaseExp ((m.1 : ℝ) * (((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1))) *
        (phaseExp ((m.1 : ℝ) * Δ * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k)) - 1)‖ ≤
      ((2 : ℝ) ^ ℓ + 1) * (2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k) := by
    calc
      ‖∑ m : Fin (2 ^ ℓ + 1), _‖
        ≤ ∑ m : Fin (2 ^ ℓ + 1),
            ‖phaseExp ((m.1 : ℝ) * (((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ + 1))) *
              (phaseExp ((m.1 : ℝ) * Δ * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k)) - 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin (2 ^ ℓ + 1), (2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, norm_phaseExp, one_mul]
          refine (norm_phaseExp_sub_one_le _).trans ?_
          have hm : (m.1 : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast Nat.lt_succ_iff.mp m.2
          have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hr
          have hΔle : |Δ| ≤ (2 : ℝ) ^ (2 * ℓ) := by
            refine hΔ.le.trans ?_
            exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 2 * ℓ - 1 ≤ 2 * ℓ)
          have hrm : |((r + 1 : ℕ) : ℝ)| = ((r + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          have hmm : |(m.1 : ℝ)| = (m.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          have hden : |((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k)| = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ k :=
            abs_of_pos (by positivity)
          rw [abs_div, abs_mul, abs_mul, hmm, hrm, hden]
          have hnum : (m.1 : ℝ) * |Δ| * ((r + 1 : ℕ) : ℝ) ≤
              (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ ℓ := by gcongr
          have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have hdiv_le : (m.1 : ℝ) * |Δ| * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k) ≤
              (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k := by
            rw [div_le_div_iff₀ (mul_pos h2ℓ_pos h2k_pos) h2k_pos]
            have hpow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ ℓ =
                (2 : ℝ) ^ (3 * ℓ) * (2 : ℝ) ^ ℓ := by
              rw [← pow_add, ← pow_add, ← pow_add]
              congr 1; omega
            nlinarith
          have hpi : 0 < 2 * Real.pi := by positivity
          calc
            2 * Real.pi * ((m.1 : ℝ) * |Δ| * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k))
              ≤ 2 * Real.pi * ((2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hdiv_le hpi.le
            _ = 2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k := by ring
      _ = ((2 : ℝ) ^ ℓ + 1) * (2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hmul := mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hden_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hmul

/-- **Section 3.2 (general non-adaptive upper bound)**: for every `1 ≤ ℓ` and `2ℓ + 1 ≤ k`,
with `N = nearestMultiple ℓ k` (`2^{2ℓ} ∣ N` and `|N - (2^ℓ / (2^ℓ + 1)) 2^k| < 2^{2ℓ - 1}`),
there exists a genuine non-adaptive algorithm for `generalPhaseSet ℓ k` using `(2^ℓ - 1) + N`
parallel applications of `U_φ` with worst-case error probability at most
`8π² · 2^{6ℓ} / 4^k`. -/
theorem nonAdaptive_generalPhase_upper_bound {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 2 * ℓ + 1 ≤ k) :
    let N := nearestMultiple ℓ k
    ∃ alg : NonAdaptiveAlgorithm (generalPhaseSet ℓ k) ((2 ^ ℓ - 1) + N) Unit,
      alg.HasErrorAtMost (8 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k) := by
  intro N
  have hdiv2 : 2 ^ (2 * ℓ) ∣ N := two_pow_two_mul_dvd_nearestMultiple ℓ k
  have hdiv : 2 ^ ℓ ∣ N := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdiv2
  have hpos : 0 < N := nearestMultiple_pos hℓ hk
  have hlen : (2 ^ ℓ - 1) + 1 = 2 ^ ℓ := Nat.sub_add_cancel (Nat.one_le_pow ℓ 2 (by norm_num))
  have h0mem : (0 : ℝ) ∈ generalPhaseSet ℓ k := by
    simpa using mem_generalPhaseSet_left (ℓ := ℓ) (k := k) (r := 0) (by positivity)
  let f₀ : generalPhaseSet ℓ k := ⟨0, h0mem⟩
  let M₁ : POVM (Option (Fin (2 ^ ℓ))) (Fin ((2 ^ ℓ - 1) + 1)) :=
    povmOfOrthonormal (reg1Basis ℓ) (orthonormal_reg1Basis ℓ)
  let M₂ : POVM (Option (Fin (2 ^ ℓ + 1))) (Fin (N + 1)) :=
    povmOfOrthonormal (reg2Basis ℓ N hdiv hpos) (orthonormal_reg2Basis ℓ N hdiv hpos)
  let decode : Option (Fin (2 ^ ℓ)) × Option (Fin (2 ^ ℓ + 1)) → generalPhaseSet ℓ k :=
    fun p ↦ match p with
      | (some r, some s) =>
          if s.1 = 0 then ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ, mem_generalPhaseSet_left r.2⟩
          else if s.1 = r.1 + 1 then
            ⟨(r.1 : ℝ) / (2 : ℝ) ^ ℓ + ((r.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k,
              mem_generalPhaseSet_right r.2⟩
          else f₀
      | _ => f₀
  let Mprod : POVM (generalPhaseSet ℓ k) (Fin ((2 ^ ℓ - 1) + 1) × Fin (N + 1)) :=
    (M₁.kronecker M₂).map decode
  let alg : NonAdaptiveAlgorithm (generalPhaseSet ℓ k) ((2 ^ ℓ - 1) + N) Unit :=
    NonAdaptiveAlgorithm.ofProductReduced (reg1Init ℓ) (norm_reg1Init ℓ)
      (nonAdaptivePhaseInit ℓ N) (norm_nonAdaptivePhaseInit ℓ N hdiv hpos) Mprod f₀
  refine ⟨alg, ?_⟩
  rw [NonAdaptiveAlgorithm.hasErrorAtMost_iff]
  -- Helper: probability of a single decoded pair `(some r, some s)` lower bounds `Mprod.prob`
  have hprob_ge : ∀ (φ : ℝ) (r : Fin (2 ^ ℓ)) (s : Fin (2 ^ ℓ + 1)),
      ‖inner ℂ (reg1Basis ℓ r) (reducedPhaseState (2 ^ ℓ - 1) (reg1Init ℓ) φ)‖ ^ 2 *
        ‖inner ℂ (reg2Basis ℓ N hdiv hpos s)
          (reducedPhaseState N (nonAdaptivePhaseInit ℓ N) φ)‖ ^ 2 ≤
        alg.outcomeProb φ (decode (some r, some s)) := by
    intro φ r s
    rw [NonAdaptiveAlgorithm.ofProductReduced_outcomeProb]
    let ψ₁ := reducedPhaseState (2 ^ ℓ - 1) (reg1Init ℓ) φ
    let ψ₂ := reducedPhaseState N (nonAdaptivePhaseInit ℓ N) φ
    have hmap : Mprod.prob (prodState ψ₁ ψ₂) (decode (some r, some s)) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ decode p = decode (some r, some s)),
          (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) p := by
      simp only [Mprod, POVM.prob, POVM.map_effect, Matrix.sum_mulVec, dotProduct_sum,
        Complex.re_sum]
    rw [hmap]
    have hmem : (some r, some s) ∈
        Finset.univ.filter (fun p ↦ decode p = decode (some r, some s)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hsingle : (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) (some r, some s) ≤
        ∑ p ∈ Finset.univ.filter (fun p ↦ decode p = decode (some r, some s)),
          (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) p :=
      Finset.single_le_sum (fun p _ ↦ (M₁.kronecker M₂).prob_nonneg _ p) hmem
    refine le_trans ?_ hsingle
    rw [kronecker_prob_prodState, povmOfOrthonormal_prob_some, povmOfOrthonormal_prob_some]
  -- Overlap formulas for register 1 and register 2
  have hreg1_overlap : ∀ (r : Fin (2 ^ ℓ)) (δ : ℝ),
      inner ℂ (reg1Basis ℓ r)
          (reducedPhaseState (2 ^ ℓ - 1) (reg1Init ℓ) ((r.1 : ℝ) / (2 : ℝ) ^ ℓ + δ)) =
        (((2 ^ ℓ : ℕ) : ℂ)⁻¹) * ∑ j : Fin (2 ^ ℓ), phaseExp ((j.1 : ℝ) * δ) := by
    intro r δ
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hsq : ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) =
        (((2 ^ ℓ : ℕ) : ℂ)⁻¹) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pos.le]
      push_cast; rfl
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin ((2 ^ ℓ - 1) + 1),
        inner ℂ ((reg1Basis ℓ r).ofLp j)
          ((reducedPhaseState (2 ^ ℓ - 1) (reg1Init ℓ) ((r.1 : ℝ) / (2 : ℝ) ^ ℓ + δ)).ofLp j) =
        (((2 ^ ℓ : ℕ) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * δ) := by
      intro j
      simp only [reg1Basis, reg1Init, reducedPhaseState_apply, WithLp.ofLp_toLp,
        RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
      rw [← Complex.star_def, star_phaseExp]
      calc
        ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) *
            phaseExp ((j.1 : ℝ) * ((r.1 : ℝ) / (2 : ℝ) ^ ℓ + δ)) *
            (((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) *
              phaseExp (-((j.1 : ℝ) * (r.1 : ℝ) / (2 : ℝ) ^ ℓ)))
          = (((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ) : ℂ)⁻¹)) *
              (phaseExp ((j.1 : ℝ) * ((r.1 : ℝ) / (2 : ℝ) ^ ℓ + δ)) *
                phaseExp (-((j.1 : ℝ) * (r.1 : ℝ) / (2 : ℝ) ^ ℓ))) := by ring
        _ = (((2 ^ ℓ : ℕ) : ℂ)⁻¹) * phaseExp ((j.1 : ℝ) * δ) := by
            rw [hsq, ← phaseExp_add]
            congr 2
            ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    let e : Fin ((2 ^ ℓ - 1) + 1) ≃ Fin (2 ^ ℓ) := finCongr hlen
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [e]
  have hstep_div : 2 ^ ℓ ∣ (N / 2 ^ ℓ) := by
    rcases hdiv2 with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : 2 ^ (2 * ℓ) = 2 ^ ℓ * 2 ^ ℓ := by rw [← pow_add, two_mul]
    rw [hq, h1, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  have hreg2_overlap : ∀ (r : Fin (2 ^ ℓ)) (s : Fin (2 ^ ℓ + 1)) (δ : ℝ),
      inner ℂ (reg2Basis ℓ N hdiv hpos s)
          (reducedPhaseState N (nonAdaptivePhaseInit ℓ N) ((r.1 : ℝ) / (2 : ℝ) ^ ℓ + δ)) =
        (((2 ^ ℓ + 1 : ℕ) : ℂ)⁻¹) * ∑ m : Fin (2 ^ ℓ + 1),
          phaseExp ((m.1 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ ℓ * δ - (s.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1))) := by
    intro r s δ
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ + 1 := by positivity
    have hsq : ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) =
        (((2 ^ ℓ + 1 : ℕ) : ℂ)⁻¹) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hden_pos.le]
      push_cast; rfl
    rw [PiLp.inner_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (reg2Index ℓ N hdiv hpos)))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ (reg2Index ℓ N hdiv hpos).injective h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hex1 : ∃ m' : Fin (2 ^ ℓ + 1),
          reg2Index ℓ N hdiv hpos m' = reg2Index ℓ N hdiv hpos m := ⟨m, rfl⟩
      have hc1 : hex1.choose = m := (reg2Index ℓ N hdiv hpos).injective hex1.choose_spec
      have hex2 : ∃ m' : Fin (2 ^ ℓ + 1),
          m'.1 * (N / 2 ^ ℓ) = (reg2Index ℓ N hdiv hpos m).1 := ⟨m, rfl⟩
      simp only [reg2Basis, nonAdaptivePhaseInit, reducedPhaseState_apply, hex1, hex2,
        ↓reduceDIte, ↓reduceIte, hc1, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
      rw [← Complex.star_def, star_phaseExp]
      have hmul : ((N / 2 ^ ℓ : ℕ) : ℝ) = (N : ℝ) / (2 : ℝ) ^ ℓ := by
        have h1 : 2 ^ ℓ * (N / 2 ^ ℓ) = N := Nat.mul_div_cancel' hdiv
        have h2 : (2 : ℝ) ^ ℓ * ((N / 2 ^ ℓ : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
        have hne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
        field_simp; linarith
      have hidx : (reg2Index ℓ N hdiv hpos m).1 = m.1 * (N / 2 ^ ℓ) := rfl
      have hint :
          phaseExp (((reg2Index ℓ N hdiv hpos m).1 : ℝ) * ((r.1 : ℝ) / (2 : ℝ) ^ ℓ)) = 1 := by
        rcases hstep_div with ⟨q, hq⟩
        have hval : ((reg2Index ℓ N hdiv hpos m).1 : ℝ) * ((r.1 : ℝ) / (2 : ℝ) ^ ℓ) =
            ((m.1 * q * r.1 : ℕ) : ℤ) := by
          rw [hidx, hq]
          push_cast
          have hne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
          field_simp
        rw [hval, phaseExp_int]
      have hphase_split :
          phaseExp (((reg2Index ℓ N hdiv hpos m).1 : ℝ) * ((r.1 : ℝ) / (2 : ℝ) ^ ℓ + δ)) =
          phaseExp (((reg2Index ℓ N hdiv hpos m).1 : ℝ) * δ) := by
        rw [mul_add, phaseExp_add, hint, one_mul]
      rw [hphase_split]
      calc
        ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) *
            phaseExp (((reg2Index ℓ N hdiv hpos m).1 : ℝ) * δ) *
            (((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) *
              phaseExp (-((m.1 : ℝ) * (s.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1))))
          = (((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ ℓ + 1) : ℂ)⁻¹)) *
              (phaseExp (((reg2Index ℓ N hdiv hpos m).1 : ℝ) * δ) *
                phaseExp (-((m.1 : ℝ) * (s.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1)))) := by ring
        _ = (((2 ^ ℓ + 1 : ℕ) : ℂ)⁻¹) *
              phaseExp
                ((m.1 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ ℓ * δ - (s.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1))) := by
            rw [hsq, ← phaseExp_add]
            congr 2
            rw [hidx]
            push_cast
            rw [hmul]
            ring
    · intro j _ hj
      have hnot : ¬ ∃ m : Fin (2 ^ ℓ + 1), reg2Index ℓ N hdiv hpos m = j := by
        rintro ⟨m, rfl⟩; exact hj (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
      simp [reg2Basis, hnot]
  -- Now verify the error bound on every `φ ∈ generalPhaseSet ℓ k`
  rintro ⟨φ, hφ⟩
  rw [NonAdaptiveAlgorithm.errorProb_eq]
  rcases (mem_generalPhaseSet_iff ℓ k φ).mp hφ with ⟨r, hr', rfl⟩ | ⟨r, hr', rfl⟩
  · -- Case 1: `φ = r · 2^{-ℓ}`, exact recovery (error probability = 0)
    let rF : Fin (2 ^ ℓ) := ⟨r, hr'⟩
    let s0 : Fin (2 ^ ℓ + 1) := ⟨0, by positivity⟩
    have hdec : decode (some rF, some s0) = ⟨(r : ℝ) / (2 : ℝ) ^ ℓ, hφ⟩ := by
      apply Subtype.ext; simp [decode, rF, s0]
    have h1 : ‖inner ℂ (reg1Basis ℓ rF)
        (reducedPhaseState (2 ^ ℓ - 1) (reg1Init ℓ) ((r : ℝ) / (2 : ℝ) ^ ℓ))‖ ^ 2 = 1 := by
      have ho := hreg1_overlap rF 0
      rw [add_zero] at ho
      rw [ho]
      simp only [mul_zero, phaseExp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have hne : ((2 ^ ℓ : ℕ) : ℂ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, norm_one, one_pow]
    have h2 : ‖inner ℂ (reg2Basis ℓ N hdiv hpos s0)
        (reducedPhaseState N (nonAdaptivePhaseInit ℓ N) ((r : ℝ) / (2 : ℝ) ^ ℓ))‖ ^ 2 = 1 := by
      have ho := hreg2_overlap rF s0 0
      rw [add_zero] at ho
      rw [ho]
      simp only [s0, Nat.cast_zero, zero_div, mul_zero, sub_self, phaseExp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hne : ((2 ^ ℓ + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      rw [inv_mul_cancel₀ hne, norm_one, one_pow]
    have hge := hprob_ge ((r : ℝ) / (2 : ℝ) ^ ℓ) rF s0
    rw [hdec, h1, h2, mul_one] at hge
    have hbound_nn : 0 ≤ 8 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k := by positivity
    linarith
  · -- Case 2: `φ = r · 2^{-ℓ} + (r + 1) · 2^{-k}`, error ≤ `8π² · 2^{6ℓ} / 4^k`
    let rF : Fin (2 ^ ℓ) := ⟨r, hr'⟩
    let sR : Fin (2 ^ ℓ + 1) := ⟨r + 1, Nat.succ_lt_succ hr'⟩
    have hdec : decode (some rF, some sR) =
        ⟨(r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k, hφ⟩ := by
      apply Subtype.ext
      simp [decode, rF, sR]
    let δ : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k
    -- Bound register 1 success probability
    have h1_lb : 1 - 4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k ≤
        ‖inner ℂ (reg1Basis ℓ rF)
          (reducedPhaseState (2 ^ ℓ - 1) (reg1Init ℓ) ((r : ℝ) / (2 : ℝ) ^ ℓ + δ))‖ ^ 2 := by
      rw [hreg1_overlap rF δ]
      have havg := avg_phaseExp_norm_sq_ge (M := 2 ^ ℓ) (by positivity) δ
      refine le_trans ?_ havg
      have hsq_le : (2 * Real.pi * ((2 ^ ℓ : ℕ) : ℝ) * δ) ^ 2 ≤
          4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k := by
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hr'
        have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hnum : 2 * Real.pi * ((2 ^ ℓ : ℕ) : ℝ) * δ ≤
            2 * Real.pi * (2 : ℝ) ^ (2 * ℓ) / (2 : ℝ) ^ k := by
          have hpow : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (2 * ℓ) := by
            rw [← pow_add, two_mul]
          calc
            2 * Real.pi * ((2 ^ ℓ : ℕ) : ℝ) * δ
              = (2 * Real.pi * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ k) * ((r + 1 : ℕ) : ℝ) := by
                  dsimp [δ]; push_cast; ring
            _ ≤ (2 * Real.pi * (2 : ℝ) ^ ℓ / (2 : ℝ) ^ k) * (2 : ℝ) ^ ℓ := by gcongr
            _ = 2 * Real.pi * (2 : ℝ) ^ (2 * ℓ) / (2 : ℝ) ^ k := by rw [← hpow]; ring
        have hnn : 0 ≤ 2 * Real.pi * ((2 ^ ℓ : ℕ) : ℝ) * δ := by positivity
        calc
          (2 * Real.pi * ((2 ^ ℓ : ℕ) : ℝ) * δ) ^ 2
            ≤ (2 * Real.pi * (2 : ℝ) ^ (2 * ℓ) / (2 : ℝ) ^ k) ^ 2 := by gcongr
          _ = 4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k := by
              rw [div_pow, h4k, mul_pow, mul_pow, ← pow_mul]
              ring_nf
      linarith
    -- Bound register 2 success probability
    have h2_lb : 1 - 4 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k ≤
        ‖inner ℂ (reg2Basis ℓ N hdiv hpos sR)
          (reducedPhaseState N (nonAdaptivePhaseInit ℓ N) ((r : ℝ) / (2 : ℝ) ^ ℓ + δ))‖ ^ 2 := by
      rw [hreg2_overlap rF sR δ]
      let Δ : ℝ := (N : ℝ) - (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k
      have hΔ : |Δ| < (2 : ℝ) ^ (2 * ℓ - 1) := abs_nearestMultiple_sub_lt hℓ k
      have hα_eq : (N : ℝ) / (2 : ℝ) ^ ℓ * δ - (sR.1 : ℝ) / ((2 : ℝ) ^ ℓ + 1) =
          Δ * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k) := by
        have hN_eq : (N : ℝ) = (2 : ℝ) ^ ℓ / ((2 : ℝ) ^ ℓ + 1) * (2 : ℝ) ^ k + Δ := by
          dsimp [Δ]; ring
        dsimp [δ, sR]
        rw [hN_eq]
        have h2ℓ : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hden : (2 : ℝ) ^ ℓ + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [hα_eq]
      let α : ℝ := Δ * ((r + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k)
      have havg := avg_phaseExp_norm_sq_ge (M := 2 ^ ℓ + 1) (by positivity) α
      refine le_trans ?_ havg
      have hsq_le : (2 * Real.pi * ((2 ^ ℓ + 1 : ℕ) : ℝ) * α) ^ 2 ≤
          4 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k := by
        have hM_le : ((2 ^ ℓ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
          have : 2 ^ ℓ + 1 ≤ 2 ^ (ℓ + 1) := by
            have : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
            rw [pow_succ]; omega
          exact_mod_cast this
        have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hr'
        have hα_abs : |α| ≤ (2 : ℝ) ^ (2 * ℓ - 1) / (2 : ℝ) ^ k := by
          dsimp [α]
          have hrm : |((r + 1 : ℕ) : ℝ)| = ((r + 1 : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          have hden : |((2 : ℝ) ^ ℓ * (2 : ℝ) ^ k)| = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ k :=
            abs_of_pos (by positivity)
          rw [abs_div, abs_mul, hrm, hden]
          have h2ℓ : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [div_le_div_iff₀ (mul_pos h2ℓ h2k) h2k]
          have hnum : |Δ| * ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ - 1) * (2 : ℝ) ^ ℓ := by
            gcongr
          nlinarith
        have hprod_abs : |2 * Real.pi * ((2 ^ ℓ + 1 : ℕ) : ℝ) * α| ≤
            2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hpow : (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ (2 * ℓ - 1) = (2 : ℝ) ^ (3 * ℓ) := by
            rw [← pow_add]
            congr 1; omega
          have hstep : ((2 ^ ℓ + 1 : ℕ) : ℝ) * |α| ≤ (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k := by
            calc
              ((2 ^ ℓ + 1 : ℕ) : ℝ) * |α|
                ≤ (2 : ℝ) ^ (ℓ + 1) * ((2 : ℝ) ^ (2 * ℓ - 1) / (2 : ℝ) ^ k) := by gcongr
              _ = (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k := by rw [← mul_div_assoc, hpow]
          calc
            2 * Real.pi * ((2 ^ ℓ + 1 : ℕ) : ℝ) * |α|
              = 2 * Real.pi * (((2 ^ ℓ + 1 : ℕ) : ℝ) * |α|) := by ring
            _ ≤ 2 * Real.pi * ((2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k) := by gcongr
            _ = 2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k := by ring
        have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc
          (2 * Real.pi * ((2 ^ ℓ + 1 : ℕ) : ℝ) * α) ^ 2
            = |2 * Real.pi * ((2 ^ ℓ + 1 : ℕ) : ℝ) * α| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * Real.pi * (2 : ℝ) ^ (3 * ℓ) / (2 : ℝ) ^ k) ^ 2 := by
              gcongr
          _ = 4 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k := by
              rw [div_pow, h4k, mul_pow, mul_pow, ← pow_mul]
              ring_nf
      linarith
    -- Combine register 1 and register 2 bounds
    have h46 : (2 : ℝ) ^ (4 * ℓ) ≤ (2 : ℝ) ^ (6 * ℓ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 4 * ℓ ≤ 6 * ℓ)
    have h1_lb' : 1 - 4 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k ≤
        ‖inner ℂ (reg1Basis ℓ rF)
          (reducedPhaseState (2 ^ ℓ - 1) (reg1Init ℓ) ((r : ℝ) / (2 : ℝ) ^ ℓ + δ))‖ ^ 2 := by
      have hdiff : 4 * Real.pi ^ 2 * (2 : ℝ) ^ (4 * ℓ) / (4 : ℝ) ^ k ≤
          4 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k := by gcongr
      linarith
    have hge := hprob_ge ((r : ℝ) / (2 : ℝ) ^ ℓ + δ) rF sR
    rw [hdec] at hge
    set ε := 4 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k
    have hε0 : 0 ≤ ε := by positivity
    have hprod_lb : 1 - 2 * ε ≤ alg.outcomeProb ((r : ℝ) / (2 : ℝ) ^ ℓ + δ)
        ⟨(r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k, hφ⟩ := by
      by_cases hε1 : 1 - ε ≤ 0
      · have h0le : 0 ≤ alg.outcomeProb ((r : ℝ) / (2 : ℝ) ^ ℓ + δ)
            ⟨(r : ℝ) / (2 : ℝ) ^ ℓ + ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k, hφ⟩ := by
          rw [NonAdaptiveAlgorithm.outcomeProb_eq]
          exact alg.measurement.prob_nonneg _ _
        linarith
      · push Not at hε1
        have hmul := mul_le_mul h1_lb' h2_lb (by linarith) (by positivity)
        have hsq : 1 - 2 * ε ≤ (1 - ε) * (1 - ε) := by nlinarith [sq_nonneg ε]
        exact hsq.trans (hmul.trans hge)
    have h2ε : 2 * ε = 8 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * ℓ) / (4 : ℝ) ^ k := by
      dsimp [ε]; ring
    linarith

/-- **Section 2.2 (improved 4-phase non-adaptive upper bound)**: for every `3 ≤ k`, with
`N = nearestMultiple 1 k` (`4 ∣ N` and `|N - (2/3) 2^k| < 2`), there exists a genuine
non-adaptive algorithm for `fourPhaseSet k` using `N + 1` parallel applications of `U_φ` with
worst-case error probability at most `512 π² / 4^k`. -/
theorem nonAdaptive_fourPhase_upper_bound {k : ℕ} (hk : 3 ≤ k) :
    let N := nearestMultiple 1 k
    4 ∣ N ∧ |(N : ℝ) - (2 / 3 : ℝ) * (2 : ℝ) ^ k| < 2 ∧
    ∃ alg : NonAdaptiveAlgorithm (fourPhaseSet k) (N + 1) Unit,
      alg.HasErrorAtMost (512 * Real.pi ^ 2 / (4 : ℝ) ^ k) := by
  intro N
  refine ⟨?_, ?_, ?_⟩
  · simpa using two_pow_two_mul_dvd_nearestMultiple 1 k
  · have hlt := abs_nearestMultiple_sub_lt (ℓ := 1) le_rfl k
    norm_num at hlt
    exact hlt
  · have htr : ∀ {F₁ F₂ : Finset ℝ} {a b : ℕ} {κ : ℝ}, F₁ = F₂ → a = b →
        (∃ A : NonAdaptiveAlgorithm F₁ a Unit, A.HasErrorAtMost κ) →
        ∃ A : NonAdaptiveAlgorithm F₂ b Unit, A.HasErrorAtMost κ := by
      rintro _ _ _ _ _ rfl rfl h; exact h
    have hconst : 8 * Real.pi ^ 2 * (2 : ℝ) ^ (6 * 1) / (4 : ℝ) ^ k =
        512 * Real.pi ^ 2 / (4 : ℝ) ^ k := by norm_num; ring
    have hex := nonAdaptive_generalPhase_upper_bound (ℓ := 1) (k := k) le_rfl hk
    rw [hconst] at hex
    exact htr (generalPhaseSet_one_eq_fourPhaseSet k) (by omega) hex

/-- **Section 2.2 (naive 4-phase non-adaptive upper bound)**: using `3 · 2^{k - 2} + 1` parallel
applications of `U_φ` (preparing `U_φ|+⟩`, `U_φ^{2^{k-1}}|+⟩`, and `U_φ^{2^{k-2}}|+⟩`), a
non-adaptive algorithm identifies `fourPhaseSet k` (`3 ≤ k`) with worst-case error at most
`sin²(π / 2^{k - 1}) ≤ 4π² / 4^k`. -/
theorem nonAdaptive_fourPhase_naive_upper_bound {k : ℕ} (hk : 3 ≤ k) :
    ∃ alg : NonAdaptiveAlgorithm (fourPhaseSet k) (1 + (2 ^ (k - 1) + 2 ^ (k - 2))) Unit,
      alg.HasErrorAtMost (4 * Real.pi ^ 2 / (4 : ℝ) ^ k) := by
  let N₁ : ℕ := 1
  let N₂ : ℕ := 2 ^ (k - 1) + 2 ^ (k - 2)
  let h0mem : (0 : ℝ) ∈ fourPhaseSet k := (mem_fourPhaseSet_iff k _).mpr (Or.inl rfl)
  let h1mem : 1 / (2 : ℝ) ^ k ∈ fourPhaseSet k :=
    (mem_fourPhaseSet_iff k _).mpr (Or.inr (Or.inl rfl))
  let h2mem : (1 / 2 : ℝ) ∈ fourPhaseSet k :=
    (mem_fourPhaseSet_iff k _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  let h3mem : (1 / 2 : ℝ) + 2 / (2 : ℝ) ^ k ∈ fourPhaseSet k :=
    (mem_fourPhaseSet_iff k _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  let f₀ : fourPhaseSet k := ⟨0, h0mem⟩
  -- Register 1: `|+⟩` on `Fin 2` (`|0⟩ + |1⟩ / √2`)
  let β₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun _ ↦ ((Real.sqrt 2 : ℂ)⁻¹)
  have hβ₁ : ‖β₁‖ = 1 := by
    have hsq : ‖β₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [β₁, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg β₁]
  let u₁ : Bool → EuclideanSpace ℂ (Fin 2) := fun b ↦
    WithLp.toLp 2 fun j : Fin 2 ↦
      if b && decide (j.1 = 1) then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹)
  have hu₁ : Orthonormal ℂ u₁ := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    cases a <;> cases b <;>
      simp only [u₁, RCLike.inner_apply, Bool.false_and, Bool.true_and,
        Fin.val_zero, Fin.val_one, Nat.zero_ne_one, decide_false, decide_true, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, map_neg, map_inv₀, Complex.conj_ofReal]
    · linear_combination 2 * h2
    · ring
    · ring
    · linear_combination 2 * h2
  -- Register 2: 4-element uniform superposition over `{0, 2^{k-2}, 2^{k-1}, 2^{k-1}+2^{k-2}}`
  let a₂ : ℕ := 2 ^ (k - 2)
  let b₂ : ℕ := 2 ^ (k - 1)
  have ha₂_pos : 0 < a₂ := by positivity
  have hb₂_eq : b₂ = 2 * a₂ := by
    dsimp [a₂, b₂]
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, pow_succ, mul_comm]
  let idx2 : Bool × Bool ↪ Fin (N₂ + 1) :=
    ⟨fun p ↦ ⟨(if p.1 then b₂ else 0) + (if p.2 then a₂ else 0), by
        dsimp [N₂]; cases p.1 <;> cases p.2 <;> simp <;> omega⟩,
     fun p₁ p₂ h ↦ by
        have hval := congr_arg Fin.val h
        dsimp only at hval
        rcases p₁ with ⟨c₁, d₁⟩; rcases p₂ with ⟨c₂, d₂⟩
        cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;>
          simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add] at hval <;>
          first | rfl | omega⟩
  let β₂ : EuclideanSpace ℂ (Fin (N₂ + 1)) :=
    WithLp.toLp 2 fun j ↦ if ∃ p : Bool × Bool, idx2 p = j then (1 / 2 : ℂ) else 0
  have hβ₂ : ‖β₂‖ = 1 := by
    have hsq : ‖β₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx2))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ idx2.injective h)]
        have hterm : ∀ p : Bool × Bool, ‖β₂.ofLp (idx2 p)‖ ^ 2 = (1 / 4 : ℝ) := by
          intro p
          have hex : ∃ q : Bool × Bool, idx2 q = idx2 p := ⟨p, rfl⟩
          simp only [β₂, hex, ↓reduceIte, one_div, norm_inv, Complex.norm_ofNat, inv_pow]
          norm_num
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
        norm_num
      · intro j _ hj
        have hnot : ¬ ∃ p : Bool × Bool, idx2 p = j := by
          rintro ⟨p, rfl⟩; exact hj (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
        simp [β₂, hnot]
    nlinarith [norm_nonneg β₂]
  let signC : Bool → Bool → ℂ := fun x y ↦ if x && y then (-1 : ℂ) else 1
  let u₂ : Bool × Bool → EuclideanSpace ℂ (Fin (N₂ + 1)) := fun s ↦
    WithLp.toLp 2 fun j ↦
      if h : ∃ p : Bool × Bool, idx2 p = j then
        (1 / 2 : ℂ) * signC s.1 h.choose.1 * signC s.2 h.choose.2
      else 0
  have hu₂ : Orthonormal ℂ u₂ := by
    rw [orthonormal_iff_ite]
    intro s₁ s₂
    rw [PiLp.inner_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx2))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ idx2.injective h)]
      have hterm : ∀ p : Bool × Bool,
          inner ℂ ((u₂ s₁).ofLp (idx2 p)) ((u₂ s₂).ofLp (idx2 p)) =
            (1 / 4 : ℂ) * (signC s₁.1 p.1 * signC s₂.1 p.1) *
              (signC s₁.2 p.2 * signC s₂.2 p.2) := by
        intro p
        have hex : ∃ q : Bool × Bool, idx2 q = idx2 p := ⟨p, rfl⟩
        have hc : hex.choose = p := idx2.injective hex.choose_spec
        simp only [u₂, hex, ↓reduceDIte, hc, RCLike.inner_apply]
        have hstar : ∀ x y : Bool, (starRingEnd ℂ) (signC x y) = signC x y := by
          intro x y; cases x <;> cases y <;> simp [signC]
        simp only [map_mul, map_div₀, map_one, map_ofNat, hstar]
        ring
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      have hfact : ∑ x : Bool, ∑ y : Bool,
          (1 / 4 : ℂ) * (signC s₁.1 x * signC s₂.1 x) * (signC s₁.2 y * signC s₂.2 y) =
          (1 / 4 : ℂ) * (∑ x : Bool, signC s₁.1 x * signC s₂.1 x) *
            (∑ y : Bool, signC s₁.2 y * signC s₂.2 y) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hfact]
      rcases s₁ with ⟨x₁, y₁⟩; rcases s₂ with ⟨x₂, y₂⟩
      cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp [signC] <;> norm_num
    · intro j _ hj
      have hnot : ¬ ∃ p : Bool × Bool, idx2 p = j := by
        rintro ⟨p, rfl⟩; exact hj (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
      simp [u₂, hnot]
  let M₁ := povmOfOrthonormal u₁ hu₁
  let M₂ := povmOfOrthonormal u₂ hu₂
  let decode : Option Bool × Option (Bool × Bool) → fourPhaseSet k := fun o ↦
    match o with
    | (some false, some (false, _)) => ⟨0, h0mem⟩
    | (some false, some (true, _)) => ⟨1 / (2 : ℝ) ^ k, h1mem⟩
    | (some true, some (_, false)) => ⟨1 / 2, h2mem⟩
    | (some true, some (_, true)) => ⟨1 / 2 + 2 / (2 : ℝ) ^ k, h3mem⟩
    | _ => f₀
  let Mprod : POVM (fourPhaseSet k) (Fin 2 × Fin (N₂ + 1)) := (M₁.kronecker M₂).map decode
  let alg : NonAdaptiveAlgorithm (fourPhaseSet k) (N₁ + N₂) Unit :=
    NonAdaptiveAlgorithm.ofProductReduced β₁ hβ₁ β₂ hβ₂ Mprod f₀
  refine ⟨alg, ?_⟩
  rw [NonAdaptiveAlgorithm.hasErrorAtMost_iff]
  have hprob_ge : ∀ (φ : ℝ) (b₁ : Bool) (s₂ : Bool × Bool),
      ‖inner ℂ (u₁ b₁) (reducedPhaseState N₁ β₁ φ)‖ ^ 2 *
        ‖inner ℂ (u₂ s₂) (reducedPhaseState N₂ β₂ φ)‖ ^ 2 ≤
        alg.outcomeProb φ (decode (some b₁, some s₂)) := by
    intro φ b₁ s₂
    rw [NonAdaptiveAlgorithm.ofProductReduced_outcomeProb]
    let ψ₁ := reducedPhaseState N₁ β₁ φ
    let ψ₂ := reducedPhaseState N₂ β₂ φ
    have hmap : Mprod.prob (prodState ψ₁ ψ₂) (decode (some b₁, some s₂)) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ decode p = decode (some b₁, some s₂)),
          (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) p := by
      simp only [Mprod, POVM.prob, POVM.map_effect, Matrix.sum_mulVec, dotProduct_sum,
        Complex.re_sum]
    rw [hmap]
    have hmem : (some b₁, some s₂) ∈
        Finset.univ.filter (fun p ↦ decode p = decode (some b₁, some s₂)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine le_trans ?_ (Finset.single_le_sum (fun p _ ↦ (M₁.kronecker M₂).prob_nonneg _ p) hmem)
    have hkron : (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) (some b₁, some s₂) =
        M₁.prob ψ₁ (some b₁) * M₂.prob ψ₂ (some s₂) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, POVM.ofReal_prob, POVM.ofReal_prob, POVM.ofReal_prob]
      simp only [POVM.kronecker, kronecker_mulVec_prodState, dotProduct, Pi.star_apply,
        prodState_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul']; ring
    rw [hkron, povmOfOrthonormal_prob_some, povmOfOrthonormal_prob_some]
  -- Register-1 overlaps: `cos²(πφ)` and `sin²(πφ)`
  have hu1_false : ∀ φ : ℝ,
      ‖inner ℂ (u₁ false) (reducedPhaseState N₁ β₁ φ)‖ ^ 2 = Real.cos (Real.pi * φ) ^ 2 := by
    intro φ
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, one_div]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hinner : inner ℂ (u₁ false) (reducedPhaseState N₁ β₁ φ) =
        (1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [u₁, β₁, reducedPhaseState_apply, RCLike.inner_apply,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, zero_mul, one_mul, phaseExp_zero, mul_one, map_inv₀, Complex.conj_ofReal]
      calc
        (↑√2)⁻¹ * (↑√2)⁻¹ + (↑√2)⁻¹ * phaseExp φ * (↑√2)⁻¹
          = ((↑√2)⁻¹ * (↑√2)⁻¹) + ((↑√2)⁻¹ * (↑√2)⁻¹) * phaseExp φ := by ring
        _ = (1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ := by rw [h2]
    rw [hinner, Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ).re =
        1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * φ) := by simp [Complex.add_re, Complex.mul_re]
    have him : ((1 / 2 : ℂ) + (1 / 2 : ℂ) * phaseExp φ).im =
        1 / 2 * Real.sin (2 * Real.pi * φ) := by simp [Complex.add_im, Complex.mul_im]
    rw [hre, him]
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
    have hcd : Real.cos (2 * Real.pi * φ) = 2 * Real.cos (Real.pi * φ) ^ 2 - 1 := by
      rw [show 2 * Real.pi * φ = 2 * (Real.pi * φ) by ring, Real.cos_two_mul]
    linear_combination (1 / 4 : ℝ) * hsc + (1 / 2 : ℝ) * hcd
  have hu1_true : ∀ φ : ℝ,
      ‖inner ℂ (u₁ true) (reducedPhaseState N₁ β₁ φ)‖ ^ 2 = Real.sin (Real.pi * φ) ^ 2 := by
    intro φ
    have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, one_div]; congr 1; norm_cast; exact Real.mul_self_sqrt (by norm_num)
    have hinner : inner ℂ (u₁ true) (reducedPhaseState N₁ β₁ φ) =
        (1 / 2 : ℂ) - (1 / 2 : ℂ) * phaseExp φ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [u₁, β₁, reducedPhaseState_apply, RCLike.inner_apply,
        Bool.true_and, Fin.val_zero, Fin.val_one, Nat.zero_ne_one, decide_false, decide_true,
        ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
        phaseExp_zero, mul_one, map_neg, map_inv₀, Complex.conj_ofReal]
      calc
        (↑√2)⁻¹ * (↑√2)⁻¹ + (↑√2)⁻¹ * phaseExp φ * -(↑√2)⁻¹
          = ((↑√2)⁻¹ * (↑√2)⁻¹) - ((↑√2)⁻¹ * (↑√2)⁻¹) * phaseExp φ := by ring
        _ = (1 / 2 : ℂ) - (1 / 2 : ℂ) * phaseExp φ := by rw [h2]
    rw [hinner, Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 / 2 : ℂ) - (1 / 2 : ℂ) * phaseExp φ).re =
        1 / 2 - 1 / 2 * Real.cos (2 * Real.pi * φ) := by simp [Complex.sub_re, Complex.mul_re]
    have him : ((1 / 2 : ℂ) - (1 / 2 : ℂ) * phaseExp φ).im =
        -(1 / 2 * Real.sin (2 * Real.pi * φ)) := by simp [Complex.sub_im, Complex.mul_im]
    rw [hre, him]
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
    have hcd : Real.cos (2 * Real.pi * φ) = 1 - 2 * Real.sin (Real.pi * φ) ^ 2 := by
      have h1 : Real.cos (2 * Real.pi * φ) = 2 * Real.cos (Real.pi * φ) ^ 2 - 1 := by
        rw [show 2 * Real.pi * φ = 2 * (Real.pi * φ) by ring, Real.cos_two_mul]
      have h2 := Real.cos_sq_add_sin_sq (Real.pi * φ)
      linarith
    linear_combination (1 / 4 : ℝ) * hsc - (1 / 2 : ℝ) * hcd
  -- Factorized register-2 overlap
  have hu2_factor : ∀ (φ : ℝ) (c d : Bool),
      inner ℂ (u₂ (c, d)) (reducedPhaseState N₂ β₂ φ) =
        ((1 + signC c true * phaseExp ((b₂ : ℝ) * φ)) / 2) *
          ((1 + signC d true * phaseExp ((a₂ : ℝ) * φ)) / 2) := by
    intro φ c d
    rw [PiLp.inner_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx2))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ idx2.injective h)]
      have hterm : ∀ p : Bool × Bool,
          inner ℂ ((u₂ (c, d)).ofLp (idx2 p)) ((reducedPhaseState N₂ β₂ φ).ofLp (idx2 p)) =
            (1 / 4 : ℂ) *
              (signC c p.1 * (if p.1 then phaseExp ((b₂ : ℝ) * φ) else 1)) *
              (signC d p.2 * (if p.2 then phaseExp ((a₂ : ℝ) * φ) else 1)) := by
        intro p
        have hex : ∃ q : Bool × Bool, idx2 q = idx2 p := ⟨p, rfl⟩
        have hc : hex.choose = p := idx2.injective hex.choose_spec
        simp only [u₂, β₂, reducedPhaseState_apply, hex, ↓reduceDIte,
          ↓reduceIte, hc, RCLike.inner_apply]
        have hstar : ∀ x y : Bool, (starRingEnd ℂ) (signC x y) = signC x y := by
          intro x y; cases x <;> cases y <;> simp [signC]
        simp only [map_mul, map_div₀, map_one, map_ofNat, hstar]
        have hph : phaseExp (((idx2 p).1 : ℝ) * φ) =
            (if p.1 then phaseExp ((b₂ : ℝ) * φ) else 1) *
              (if p.2 then phaseExp ((a₂ : ℝ) * φ) else 1) := by
          change phaseExp ((((if p.1 then b₂ else 0) + (if p.2 then a₂ else 0) : ℕ) : ℝ) * φ) = _
          push_cast
          rw [add_mul, phaseExp_add]
          rcases p with ⟨x, y⟩
          cases x <;> cases y <;> simp
        rw [hph]
        ring
      simp_rw [hterm]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_bool, signC, Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_one]
      ring
    · intro j _ hj
      have hnot : ¬ ∃ p : Bool × Bool, idx2 p = j := by
        rintro ⟨p, rfl⟩; exact hj (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)
      simp [u₂, hnot]
  have hunit_sum : ∀ z : ℂ, ‖z‖ = 1 → ‖(1 + z) / 2‖ ^ 2 + ‖(1 - z) / 2‖ ^ 2 = 1 := by
    intro z hz
    have hnorm1 : ‖(1 + z) / 2‖ ^ 2 = ((1 + z.re) ^ 2 + z.im ^ 2) / 4 := by
      rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
        Complex.norm_ofNat]
      ring
    have hnorm2 : ‖(1 - z) / 2‖ ^ 2 = ((1 - z.re) ^ 2 + z.im ^ 2) / 4 := by
      rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
        Complex.norm_ofNat]
      ring
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.sq_norm z
      rw [hz, one_pow, Complex.normSq_apply] at h
      linarith
    rw [hnorm1, hnorm2]
    linarith
  have hpair_prob_fst : ∀ (φ : ℝ) (b₁ c : Bool),
      decode (some b₁, some (c, false)) = decode (some b₁, some (c, true)) →
      ‖inner ℂ (u₁ b₁) (reducedPhaseState N₁ β₁ φ)‖ ^ 2 *
        (‖inner ℂ (u₂ (c, false)) (reducedPhaseState N₂ β₂ φ)‖ ^ 2 +
          ‖inner ℂ (u₂ (c, true)) (reducedPhaseState N₂ β₂ φ)‖ ^ 2) ≤
        alg.outcomeProb φ (decode (some b₁, some (c, false))) := by
    intro φ b₁ c hsame
    rw [NonAdaptiveAlgorithm.ofProductReduced_outcomeProb]
    let ψ₁ := reducedPhaseState N₁ β₁ φ
    let ψ₂ := reducedPhaseState N₂ β₂ φ
    have hmap : Mprod.prob (prodState ψ₁ ψ₂) (decode (some b₁, some (c, false))) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ decode p = decode (some b₁, some (c, false))),
          (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) p := by
      simp only [Mprod, POVM.prob, POVM.map_effect, Matrix.sum_mulVec, dotProduct_sum,
        Complex.re_sum]
    rw [hmap]
    have hsub : ({(some b₁, some (c, false)), (some b₁, some (c, true))} :
        Finset (Option Bool × Option (Bool × Bool))) ⊆
        Finset.univ.filter (fun p ↦ decode p = decode (some b₁, some (c, false))) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm⟩
    have hne : (some b₁, some (c, false)) ≠ (some b₁, some (c, true)) := by simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ (M₁.kronecker M₂).prob_nonneg (prodState ψ₁ ψ₂) p)
    rw [Finset.sum_pair hne, kronecker_prob_prodState, kronecker_prob_prodState,
      povmOfOrthonormal_prob_some, povmOfOrthonormal_prob_some, povmOfOrthonormal_prob_some] at hle
    linarith
  have hpair_prob_snd : ∀ (φ : ℝ) (b₁ d : Bool),
      decode (some b₁, some (false, d)) = decode (some b₁, some (true, d)) →
      ‖inner ℂ (u₁ b₁) (reducedPhaseState N₁ β₁ φ)‖ ^ 2 *
        (‖inner ℂ (u₂ (false, d)) (reducedPhaseState N₂ β₂ φ)‖ ^ 2 +
          ‖inner ℂ (u₂ (true, d)) (reducedPhaseState N₂ β₂ φ)‖ ^ 2) ≤
        alg.outcomeProb φ (decode (some b₁, some (false, d))) := by
    intro φ b₁ d hsame
    rw [NonAdaptiveAlgorithm.ofProductReduced_outcomeProb]
    let ψ₁ := reducedPhaseState N₁ β₁ φ
    let ψ₂ := reducedPhaseState N₂ β₂ φ
    have hmap : Mprod.prob (prodState ψ₁ ψ₂) (decode (some b₁, some (false, d))) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ decode p = decode (some b₁, some (false, d))),
          (M₁.kronecker M₂).prob (prodState ψ₁ ψ₂) p := by
      simp only [Mprod, POVM.prob, POVM.map_effect, Matrix.sum_mulVec, dotProduct_sum,
        Complex.re_sum]
    rw [hmap]
    have hsub : ({(some b₁, some (false, d)), (some b₁, some (true, d))} :
        Finset (Option Bool × Option (Bool × Bool))) ⊆
        Finset.univ.filter (fun p ↦ decode p = decode (some b₁, some (false, d))) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm⟩
    have hne : (some b₁, some (false, d)) ≠ (some b₁, some (true, d)) := by simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ (M₁.kronecker M₂).prob_nonneg (prodState ψ₁ ψ₂) p)
    rw [Finset.sum_pair hne, kronecker_prob_prodState, kronecker_prob_prodState,
      povmOfOrthonormal_prob_some, povmOfOrthonormal_prob_some, povmOfOrthonormal_prob_some] at hle
    linarith
  have h2pow_k1 : ((b₂ : ℝ) * (1 / (2 : ℝ) ^ k)) = 1 / 2 := by
    dsimp [b₂]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]
    push_cast
    have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    field_simp
  have h2pow_k2 : ((a₂ : ℝ) * (2 / (2 : ℝ) ^ k)) = 1 / 2 := by
    dsimp [a₂]
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2) * 4 := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
      norm_num
    rw [hpow]
    push_cast
    have hne : (2 : ℝ) ^ (k - 2) ≠ 0 := by positivity
    field_simp
    ring
  have h2pow_k2_half : ((a₂ : ℝ) * (1 / 2 : ℝ)) = ((2 ^ (k - 3) : ℕ) : ℤ) := by
    dsimp [a₂]
    have h1 : k - 2 = (k - 3) + 1 := by omega
    rw [h1, pow_succ]
    push_cast
    ring
  have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rintro ⟨φ, hφ⟩
  rw [NonAdaptiveAlgorithm.errorProb_eq]
  rcases (mem_fourPhaseSet_iff k φ).mp hφ with rfl | rfl | rfl | rfl
  · -- `φ = 0`
    have hge := hpair_prob_fst 0 false false rfl
    rw [hu1_false, hu2_factor, hu2_factor] at hge
    simp only [mul_zero, Real.cos_zero, one_pow, phaseExp_zero, signC, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, one_add_one_eq_two,
      div_self (by norm_num : (2 : ℂ) ≠ 0), norm_one, decode] at hge
    change 1 - alg.outcomeProb 0 ⟨0, h0mem⟩ ≤ 4 * Real.pi ^ 2 / (4 : ℝ) ^ k
    linarith [sq_nonneg ‖((1 + (-1 : ℂ)) / 2)‖,
      show (0 : ℝ) ≤ 4 * Real.pi ^ 2 / (4 : ℝ) ^ k by positivity]
  · -- `φ = 1 / 2^k`
    have hge := hpair_prob_fst (1 / (2 : ℝ) ^ k) false true rfl
    rw [hu1_false, hu2_factor, hu2_factor, h2pow_k1, phaseExp_half] at hge
    have hsum1 : ‖((1 + signC true true * (-1 : ℂ)) / 2) *
          ((1 + signC false true * phaseExp ((a₂ : ℝ) * (1 / (2 : ℝ) ^ k))) / 2)‖ ^ 2 +
        ‖((1 + signC true true * (-1 : ℂ)) / 2) *
          ((1 + signC true true * phaseExp ((a₂ : ℝ) * (1 / (2 : ℝ) ^ k))) / 2)‖ ^ 2 = 1 := by
      simp only [signC, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_neg,
        mul_one, neg_neg, one_mul, one_add_one_eq_two, div_self (by norm_num : (2 : ℂ) ≠ 0),
        neg_mul, ← sub_eq_add_neg]
      exact hunit_sum _ (norm_phaseExp _)
    rw [hsum1, mul_one] at hge
    have hsin : Real.sin (Real.pi * (1 / (2 : ℝ) ^ k)) ^ 2 ≤ 4 * Real.pi ^ 2 / (4 : ℝ) ^ k := by
      have h1 : |Real.sin (Real.pi * (1 / (2 : ℝ) ^ k))| ≤ |Real.pi * (1 / (2 : ℝ) ^ k)| :=
        Real.abs_sin_le_abs
      have h2 : Real.sin (Real.pi * (1 / (2 : ℝ) ^ k)) ^ 2 ≤ (Real.pi / (2 : ℝ) ^ k) ^ 2 := by
        calc
          Real.sin (Real.pi * (1 / (2 : ℝ) ^ k)) ^ 2
            = |Real.sin (Real.pi * (1 / (2 : ℝ) ^ k))| ^ 2 := (sq_abs _).symm
          _ ≤ |Real.pi * (1 / (2 : ℝ) ^ k)| ^ 2 := by gcongr
          _ = (Real.pi / (2 : ℝ) ^ k) ^ 2 := by rw [sq_abs]; ring
      rw [div_pow, h4k] at h2
      have h4 : 4 * Real.pi ^ 2 / (4 : ℝ) ^ k = 4 * (Real.pi ^ 2 / (4 : ℝ) ^ k) := by ring
      have hnn : 0 ≤ Real.pi ^ 2 / (4 : ℝ) ^ k := by positivity
      linarith
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (1 / (2 : ℝ) ^ k))
    change 1 - alg.outcomeProb (1 / (2 : ℝ) ^ k) (decode (some false, some (true, false))) ≤ _
    linarith
  · -- `φ = 1 / 2`
    have hge := hpair_prob_snd (1 / 2) true false rfl
    rw [hu1_true, hu2_factor, hu2_factor, h2pow_k2_half, phaseExp_int] at hge
    have hsum1 : ‖((1 + signC false true * phaseExp ((b₂ : ℝ) * (1 / 2))) / 2) *
          ((1 + signC false true * 1) / 2)‖ ^ 2 +
        ‖((1 + signC true true * phaseExp ((b₂ : ℝ) * (1 / 2))) / 2) *
          ((1 + signC false true * 1) / 2)‖ ^ 2 = 1 := by
      simp only [signC, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul,
        mul_one, one_add_one_eq_two, div_self (by norm_num : (2 : ℂ) ≠ 0), neg_mul,
        ← sub_eq_add_neg]
      exact hunit_sum _ (norm_phaseExp _)
    rw [hsum1, mul_one, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      one_pow] at hge
    change 1 - alg.outcomeProb (1 / 2) (decode (some true, some (false, false))) ≤ _
    linarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 / (4 : ℝ) ^ k by positivity]
  · -- `φ = 1 / 2 + 2 / 2^k`
    have hge := hpair_prob_snd (1 / 2 + 2 / (2 : ℝ) ^ k) true true rfl
    have ha_phase : phaseExp ((a₂ : ℝ) * (1 / 2 + 2 / (2 : ℝ) ^ k)) = -1 := by
      rw [mul_add, phaseExp_add, h2pow_k2_half, phaseExp_int, one_mul, h2pow_k2, phaseExp_half]
    rw [hu1_true, hu2_factor, hu2_factor, ha_phase] at hge
    have hsum1 : ‖((1 + signC false true * phaseExp ((b₂ : ℝ) * (1 / 2 + 2 / (2 : ℝ) ^ k))) / 2) *
          ((1 + signC true true * (-1 : ℂ)) / 2)‖ ^ 2 +
        ‖((1 + signC true true * phaseExp ((b₂ : ℝ) * (1 / 2 + 2 / (2 : ℝ) ^ k))) / 2) *
          ((1 + signC true true * (-1 : ℂ)) / 2)‖ ^ 2 = 1 := by
      simp only [signC, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul,
        mul_neg, mul_one, neg_neg, one_add_one_eq_two, div_self (by norm_num : (2 : ℂ) ≠ 0),
        neg_mul, ← sub_eq_add_neg]
      exact hunit_sum _ (norm_phaseExp _)
    rw [hsum1, mul_one] at hge
    have hsin_eq : Real.sin (Real.pi * (1 / 2 + 2 / (2 : ℝ) ^ k)) =
        Real.cos (Real.pi * (2 / (2 : ℝ) ^ k)) := by
      rw [show Real.pi * (1 / 2 + 2 / (2 : ℝ) ^ k) = Real.pi * (2 / (2 : ℝ) ^ k) + Real.pi / 2 by
        ring, Real.sin_add_pi_div_two]
    rw [hsin_eq] at hge
    have hsin : Real.sin (Real.pi * (2 / (2 : ℝ) ^ k)) ^ 2 ≤ 4 * Real.pi ^ 2 / (4 : ℝ) ^ k := by
      have h1 : |Real.sin (Real.pi * (2 / (2 : ℝ) ^ k))| ≤ |Real.pi * (2 / (2 : ℝ) ^ k)| :=
        Real.abs_sin_le_abs
      calc
        Real.sin (Real.pi * (2 / (2 : ℝ) ^ k)) ^ 2
          = |Real.sin (Real.pi * (2 / (2 : ℝ) ^ k))| ^ 2 := (sq_abs _).symm
        _ ≤ |Real.pi * (2 / (2 : ℝ) ^ k)| ^ 2 := by gcongr
        _ = 4 * Real.pi ^ 2 / (4 : ℝ) ^ k := by
            rw [sq_abs, ← h4k]; ring
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (2 / (2 : ℝ) ^ k))
    change 1 - alg.outcomeProb (1 / 2 + 2 / (2 : ℝ) ^ k)
      (decode (some true, some (false, true))) ≤ _
    linarith

end GeneralNonAdaptiveUpper

end Papers.arxiv_2511_05372
