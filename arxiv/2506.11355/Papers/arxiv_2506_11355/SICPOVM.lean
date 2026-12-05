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
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.IID
public import Cslib.Probability.PMF
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SIC-POVM Uncertainty, Random Code States, Lemma 3, and Lemma 4 (`arXiv:2506.11355`)

Formalizes Sections 3–3.2 of `arXiv:2506.11355`: the regular-tetrahedron single-qubit SIC-POVM
states `|χ₀⟩, |χ₁⟩, |χ₂⟩, |χ₃⟩`, the single-qubit uncertainty principle (**Claim 1**,
`claim:uncertainty one particle`) plus its path-`P₄` companion bound, the random code superposition
states `v_C, |ψ_C⟩` and mixed states `ρ_C`, the normalization concentration bound (**Lemma 3**,
`lem:almost state`), and the cross-term TV distance bound (**Lemma 4**,
`lem:distinguishing probability operator diff meghal`).

## Main definitions

* `sicBloch`, `sicState`: cube-vertex regular tetrahedron Bloch vectors and unit qubit states
  with mutual overlap `|⟨χ_a | χ_b⟩|² = 1 / 3` for `a ≠ b`.
* `singleQubitCrossTerm`: `|⟨φ|χ_a⟩⟨χ_b|φ⟩| + |⟨φ⊥|χ_a⟩⟨χ_b|φ⊥⟩|` for a single-qubit basis `B`.
* `codeSize`, `codewordState`, `codeVector`, `codePureState`, `codeMixedState`: the hard-to-certify
  code family of Section 3.1 with `N = ⌊2^{10⁻¹⁰ n}⌋`.
* `GoodPairwiseDist`: pairwise Hamming distance `≥ n / 2` across all distinct codewords in `C`.

## Main results

* `sicPOVM_uncertainty_one_particle` (`claim:uncertainty one particle`): for every 1-qubit basis
  `B`, some `b ∈ {1, 2, 3}` satisfies `singleQubitCrossTerm B 0 b ≤ 99 / 100`.
* `sicPOVM_uncertainty_path4`: for every 1-qubit basis `B`, some edge `(a, b)` of the path
  `0 - 1 - 2 - 3` satisfies `singleQubitCrossTerm B a b ≤ 99 / 100`.
* `almost_state_goodDist_prob_ge`, `almost_state_prob_ge` (`lem:almost state`): for every `n ≥ 1`,
  a uniform random code `C` satisfies `1 - 2^{-0.1 n} ≤ ‖v_C‖² ≤ 1 + 2^{-0.1 n}` (and pairwise
  Hamming distance `≥ n / 2`) with probability at least `0.9`.
* `distinguishing_tv_le_cross_terms` (`lem:distinguishing probability operator diff meghal`):
  for every orthonormal basis `L` and code `C` satisfying Lemma 3, the TV distance between
  measuring `|ψ_C⟩⟨ψ_C|` and `ρ_C` in `L` is bounded by the cross-term sum plus `2^{-0.0001 n}`.
-/

public section

namespace Papers.arxiv_2506_11355

open Cslib.Quantum Matrix Finset
open scoped BigOperators ComplexOrder Cslib.Probability.PMF

/-! ### Cube-vertex regular tetrahedron SIC-POVM states and Claim 1 -/

/-- Regular-tetrahedron Bloch vectors on `S²` at alternating vertices of `[±1/√3]³`. -/
noncomputable def sicBloch : Fin 4 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]
  | ⟨1, _⟩ => ![(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹]
  | ⟨2, _⟩ => ![-(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹]
  | ⟨3, _⟩ => ![-(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]

private theorem sq_inv_sqrt_three : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = (3 : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Each SIC-POVM Bloch vector lies on the unit Bloch sphere `S²`. -/
theorem sicBloch_dot_self (a : Fin 4) : sicBloch a ⬝ᵥ sicBloch a = 1 := by
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← sq, sq_inv_sqrt_three]
  fin_cases a <;>
    simp [sicBloch, dotProduct, Fin.sum_univ_three, h3] <;>
    norm_num

/-- Any two distinct SIC-POVM Bloch vectors have dot product `-1 / 3`. -/
theorem sicBloch_dot_ne {a b : Fin 4} (h : a ≠ b) : sicBloch a ⬝ᵥ sicBloch b = -(3 : ℝ)⁻¹ := by
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← sq, sq_inv_sqrt_three]
  fin_cases a <;> fin_cases b <;>
    first
    | exact (h rfl).elim
    | simp [sicBloch, dotProduct, Fin.sum_univ_three, h3]

/-- Single-qubit SIC-POVM pure states `|χ₀⟩, |χ₁⟩, |χ₂⟩, |χ₃⟩` (Section 3). -/
noncomputable def sicState (a : Fin 4) : Qubit :=
  ketOfBloch (sicBloch a)

/-- Each `|χ_a⟩` is a normalized qubit state. -/
theorem norm_sicState (a : Fin 4) : ‖sicState a‖ = 1 :=
  norm_ketOfBloch (sicBloch_dot_self a)

/-- Bloch vector of `|χ_a⟩⟨χ_a|` is `sicBloch a`. -/
theorem blochVec_sicState (a : Fin 4) : blochVec (pureState (sicState a)) = sicBloch a :=
  blochVec_ketOfBloch (sicBloch_dot_self a)

/-- Distinct SIC-POVM states satisfy `|⟨χ_a | χ_b⟩|² = 1 / 3`. -/
theorem norm_inner_sicState_sq {a b : Fin 4} (h : a ≠ b) :
    ‖inner ℂ (sicState a) (sicState b)‖ ^ 2 = (3 : ℝ)⁻¹ := by
  rw [← pureStateFidelity_pureState]
  have hd := isDensityMatrix_pureState (norm_sicState b)
  rw [pureStateFidelity_eq_bloch (norm_sicState a) hd.posSemidef.isHermitian hd.trace_eq_one,
    blochVec_sicState, blochVec_sicState, sicBloch_dot_ne h]
  norm_num

/-- Distinct SIC-POVM states satisfy `|⟨χ_a | χ_b⟩| = 1 / √3`. -/
theorem norm_inner_sicState_ne {a b : Fin 4} (h : a ≠ b) :
    ‖inner ℂ (sicState a) (sicState b)‖ = (Real.sqrt 3)⁻¹ := by
  have hsq : ‖inner ℂ (sicState a) (sicState b)‖ ^ 2 = ((Real.sqrt 3)⁻¹) ^ 2 := by
    rw [norm_inner_sicState_sq h, sq_inv_sqrt_three]
  nlinarith [norm_nonneg (inner ℂ (sicState a) (sicState b)),
    inv_nonneg.mpr (Real.sqrt_nonneg (3 : ℝ))]

/-- Single-qubit cross-term quantity `|⟨φ|χ_a⟩⟨χ_b|φ⟩| + |⟨φ⊥|χ_a⟩⟨χ_b|φ⊥⟩|` for basis `B`. -/
noncomputable def singleQubitCrossTerm (B : SingleQubitBasis) (a b : Fin 4) : ℝ :=
  ‖inner ℂ (B.vec false) (sicState a) * inner ℂ (sicState b) (B.vec false)‖ +
    ‖inner ℂ (B.vec true) (sicState a) * inner ℂ (sicState b) (B.vec true)‖

/-- Sum formula for `singleQubitCrossTerm`. -/
theorem singleQubitCrossTerm_eq (B : SingleQubitBasis) (a b : Fin 4) :
    singleQubitCrossTerm B a b =
      ‖inner ℂ (B.vec false) (sicState a) * inner ℂ (sicState b) (B.vec false)‖ +
        ‖inner ℂ (B.vec true) (sicState a) * inner ℂ (sicState b) (B.vec true)‖ := by
  rfl

/-- `singleQubitCrossTerm B a b` is symmetric in `a` and `b`. -/
theorem singleQubitCrossTerm_symm (B : SingleQubitBasis) (a b : Fin 4) :
    singleQubitCrossTerm B a b = singleQubitCrossTerm B b a := by
  unfold singleQubitCrossTerm
  have h : ∀ c : Bool,
      ‖inner ℂ (B.vec c) (sicState a) * inner ℂ (sicState b) (B.vec c)‖ =
      ‖inner ℂ (B.vec c) (sicState b) * inner ℂ (sicState a) (B.vec c)‖ := by
    intro c
    rw [norm_mul, norm_mul, mul_comm, ← norm_inner_symm (𝕜 := ℂ) (B.vec c) (sicState a),
      ← norm_inner_symm (𝕜 := ℂ) (sicState b) (B.vec c)]
  rw [h false, h true]

/-- `singleQubitCrossTerm B a b` is nonnegative. -/
theorem singleQubitCrossTerm_nonneg (B : SingleQubitBasis) (a b : Fin 4) :
    0 ≤ singleQubitCrossTerm B a b := by
  unfold singleQubitCrossTerm; positivity

/-- Core Bloch-sphere inequality: `(singleQubitCrossTerm B a b)² ≤ 1 - (u·v_a - u·v_b)² / 6`
where `u` is the Bloch vector of `B.vec false`. -/
theorem singleQubitCrossTerm_sq_le (B : SingleQubitBasis) (a b : Fin 4) :
    (singleQubitCrossTerm B a b) ^ 2 ≤
      1 - (blochVec (pureState (B.vec false)) ⬝ᵥ sicBloch a -
        blochVec (pureState (B.vec false)) ⬝ᵥ sicBloch b) ^ 2 / 6 := by
  set u := blochVec (pureState (B.vec false))
  set x := u ⬝ᵥ sicBloch a
  set y := u ⬝ᵥ sicBloch b
  have hprob : ∀ (c : Fin 4),
      ‖inner ℂ (B.vec false) (sicState c)‖ ^ 2 = (1 + u ⬝ᵥ sicBloch c) / 2 ∧
      ‖inner ℂ (B.vec true) (sicState c)‖ ^ 2 = (1 - u ⬝ᵥ sicBloch c) / 2 := by
    intro c
    have h0 : ‖inner ℂ (B.vec false) (sicState c)‖ ^ 2 = (1 + u ⬝ᵥ sicBloch c) / 2 := by
      rw [← pureStateFidelity_pureState]
      have hd := isDensityMatrix_pureState (norm_sicState c)
      rw [pureStateFidelity_eq_bloch (B.norm_vec false) hd.posSemidef.isHermitian hd.trace_eq_one,
        blochVec_sicState]
    have hparse := B.toOrthonormalBasis.sum_sq_norm_inner_right (sicState c)
    rw [Fintype.sum_bool, add_comm, norm_sicState, one_pow] at hparse
    have h0' : ‖inner ℂ (B.vec false) (sicState c)‖ ^ 2 +
        ‖inner ℂ (B.vec true) (sicState c)‖ ^ 2 = 1 := by
      simpa using hparse
    exact ⟨h0, by linarith⟩
  have h1px : 0 ≤ 1 + x := by linarith [(hprob a).1, sq_nonneg ‖inner ℂ (B.vec false) (sicState a)‖]
  have h1mx : 0 ≤ 1 - x := by linarith [(hprob a).2, sq_nonneg ‖inner ℂ (B.vec true) (sicState a)‖]
  have h1py : 0 ≤ 1 + y := by linarith [(hprob b).1, sq_nonneg ‖inner ℂ (B.vec false) (sicState b)‖]
  have h1my : 0 ≤ 1 - y := by linarith [(hprob b).2, sq_nonneg ‖inner ℂ (B.vec true) (sicState b)‖]
  have hL : singleQubitCrossTerm B a b =
      (Real.sqrt ((1 + x) * (1 + y)) + Real.sqrt ((1 - x) * (1 - y))) / 2 := by
    unfold singleQubitCrossTerm
    have hf0 : ‖inner ℂ (B.vec false) (sicState a) * inner ℂ (sicState b) (B.vec false)‖ =
        Real.sqrt ((1 + x) * (1 + y)) / 2 := by
      rw [norm_mul, norm_inner_symm (𝕜 := ℂ) (sicState b) (B.vec false)]
      have hsq : (‖inner ℂ (B.vec false) (sicState a)‖ * ‖inner ℂ (B.vec false) (sicState b)‖) ^ 2 =
          (Real.sqrt ((1 + x) * (1 + y)) / 2) ^ 2 := by
        rw [mul_pow, (hprob a).1, (hprob b).1, div_pow, Real.sq_sqrt (by positivity)]
        ring
      nlinarith [mul_nonneg (norm_nonneg (inner ℂ (B.vec false) (sicState a)))
          (norm_nonneg (inner ℂ (B.vec false) (sicState b))),
        Real.sqrt_nonneg ((1 + x) * (1 + y))]
    have hf1 : ‖inner ℂ (B.vec true) (sicState a) * inner ℂ (sicState b) (B.vec true)‖ =
        Real.sqrt ((1 - x) * (1 - y)) / 2 := by
      rw [norm_mul, norm_inner_symm (𝕜 := ℂ) (sicState b) (B.vec true)]
      have hsq : (‖inner ℂ (B.vec true) (sicState a)‖ * ‖inner ℂ (B.vec true) (sicState b)‖) ^ 2 =
          (Real.sqrt ((1 - x) * (1 - y)) / 2) ^ 2 := by
        rw [mul_pow, (hprob a).2, (hprob b).2, div_pow, Real.sq_sqrt (by positivity)]
        ring
      nlinarith [mul_nonneg (norm_nonneg (inner ℂ (B.vec true) (sicState a)))
          (norm_nonneg (inner ℂ (B.vec true) (sicState b))),
        Real.sqrt_nonneg ((1 - x) * (1 - y))]
    rw [hf0, hf1, add_div]
  set s := Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2))
  have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1my2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hs_sq : s ^ 2 = (1 - x ^ 2) * (1 - y ^ 2) := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le1 : s ≤ 1 := by nlinarith
  have hLsq : (singleQubitCrossTerm B a b) ^ 2 = (1 + x * y + s) / 2 := by
    rw [hL, div_pow, add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hmul : Real.sqrt ((1 + x) * (1 + y)) * Real.sqrt ((1 - x) * (1 - y)) = s := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [mul_assoc, hmul]
    ring
  have h1mxy : 0 ≤ 1 - x * y := by nlinarith
  have hdiff_nn : 0 ≤ 1 - x * y - s := by
    have hsq_le : s ^ 2 ≤ (1 - x * y) ^ 2 := by rw [hs_sq]; nlinarith [sq_nonneg (x - y)]
    nlinarith
  have hsum_le3 : 1 - x * y + s ≤ 3 := by nlinarith
  have hprod : (1 - x * y - s) * (1 - x * y + s) = (x - y) ^ 2 := by nlinarith [hs_sq]
  have hbound : (x - y) ^ 2 ≤ 3 * (1 - x * y - s) := by nlinarith
  rw [hLsq]
  linarith

/-- `singleQubitCrossTerm B a b ≤ 1` for every basis `B` and `a, b : Fin 4`. -/
theorem singleQubitCrossTerm_le_one (B : SingleQubitBasis) (a b : Fin 4) :
    singleQubitCrossTerm B a b ≤ 1 := by
  have hsq := singleQubitCrossTerm_sq_le B a b
  have hnn := singleQubitCrossTerm_nonneg B a b
  nlinarith [sq_nonneg (blochVec (pureState (B.vec false)) ⬝ᵥ sicBloch a -
    blochVec (pureState (B.vec false)) ⬝ᵥ sicBloch b)]

/-- **Claim 1 (`claim:uncertainty one particle`, Section 3)**: For every 1-qubit orthonormal basis
`B = {|φ⟩, |φ⊥⟩}`, there exists `b ∈ {1, 2, 3}` such that
`|⟨φ|χ₀⟩⟨χ_b|φ⟩| + |⟨φ⊥|χ₀⟩⟨χ_b|φ⊥⟩| ≤ 0.99`. -/
theorem sicPOVM_uncertainty_one_particle (B : SingleQubitBasis) :
    ∃ b : Fin 4, b ≠ 0 ∧ singleQubitCrossTerm B 0 b ≤ 99 / 100 := by
  set u := blochVec (pureState (B.vec false))
  have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := blochVec_pureState_dot_self (B.norm_vec false)
    simpa [u, dotProduct, Fin.sum_univ_three, sq] using h
  have h3 : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = (3 : ℝ)⁻¹ := sq_inv_sqrt_three
  have hd1 : (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1) ^ 2 = (4 / 3 : ℝ) * (u 1 + u 2) ^ 2 := by
    have h : u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1 = 2 * (Real.sqrt 3)⁻¹ * (u 1 + u 2) := by
      simp [sicBloch, dotProduct, Fin.sum_univ_three]; ring
    rw [h]; nlinarith [h3]
  have hd2 : (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 2) ^ 2 = (4 / 3 : ℝ) * (u 0 + u 2) ^ 2 := by
    have h : u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 2 = 2 * (Real.sqrt 3)⁻¹ * (u 0 + u 2) := by
      simp [sicBloch, dotProduct, Fin.sum_univ_three]; ring
    rw [h]; nlinarith [h3]
  have hd3 : (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 3) ^ 2 = (4 / 3 : ℝ) * (u 0 + u 1) ^ 2 := by
    have h : u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 3 = 2 * (Real.sqrt 3)⁻¹ * (u 0 + u 1) := by
      simp [sicBloch, dotProduct, Fin.sum_univ_three]; ring
    rw [h]; nlinarith [h3]
  have hsum : (4 / 3 : ℝ) ≤
      (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1) ^ 2 +
      (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 2) ^ 2 +
      (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 3) ^ 2 := by
    rw [hd1, hd2, hd3]
    nlinarith [hu, sq_nonneg (u 0 + u 1 + u 2)]
  have hfinish : ∀ b : Fin 4, (4 / 9 : ℝ) ≤ (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch b) ^ 2 →
      singleQubitCrossTerm B 0 b ≤ 99 / 100 := by
    intro b hb
    have hsq := singleQubitCrossTerm_sq_le B 0 b
    have hnn := singleQubitCrossTerm_nonneg B 0 b
    nlinarith
  by_cases h1 : (4 / 9 : ℝ) ≤ (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1) ^ 2
  · exact ⟨1, by decide, hfinish 1 h1⟩
  · by_cases h2 : (4 / 9 : ℝ) ≤ (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 2) ^ 2
    · exact ⟨2, by decide, hfinish 2 h2⟩
    · exact ⟨3, by decide, hfinish 3 (by linarith)⟩

/-- Path-`P₄` companion to Claim 1: for every 1-qubit basis `B`, at least one edge `(a, b)` of the
path `0 - 1 - 2 - 3` satisfies `singleQubitCrossTerm B a b ≤ 0.99`. -/
theorem sicPOVM_uncertainty_path4 (B : SingleQubitBasis) :
    singleQubitCrossTerm B 0 1 ≤ 99 / 100 ∨
    singleQubitCrossTerm B 1 2 ≤ 99 / 100 ∨
    singleQubitCrossTerm B 2 3 ≤ 99 / 100 := by
  set u := blochVec (pureState (B.vec false))
  have hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := blochVec_pureState_dot_self (B.norm_vec false)
    simpa [u, dotProduct, Fin.sum_univ_three, sq] using h
  have h3 : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = (3 : ℝ)⁻¹ := sq_inv_sqrt_three
  have hd01 : (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1) ^ 2 = (4 / 3 : ℝ) * (u 1 + u 2) ^ 2 := by
    have h : u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1 = 2 * (Real.sqrt 3)⁻¹ * (u 1 + u 2) := by
      simp [sicBloch, dotProduct, Fin.sum_univ_three]; ring
    rw [h]; nlinarith [h3]
  have hd12 : (u ⬝ᵥ sicBloch 1 - u ⬝ᵥ sicBloch 2) ^ 2 = (4 / 3 : ℝ) * (u 0 - u 1) ^ 2 := by
    have h : u ⬝ᵥ sicBloch 1 - u ⬝ᵥ sicBloch 2 = 2 * (Real.sqrt 3)⁻¹ * (u 0 - u 1) := by
      simp [sicBloch, dotProduct, Fin.sum_univ_three]; ring
    rw [h]; nlinarith [h3]
  have hd23 : (u ⬝ᵥ sicBloch 2 - u ⬝ᵥ sicBloch 3) ^ 2 = (4 / 3 : ℝ) * (u 1 - u 2) ^ 2 := by
    have h : u ⬝ᵥ sicBloch 2 - u ⬝ᵥ sicBloch 3 = 2 * (Real.sqrt 3)⁻¹ * (u 1 - u 2) := by
      simp [sicBloch, dotProduct, Fin.sum_univ_three]; ring
    rw [h]; nlinarith [h3]
  have hsum : (8 / 15 : ℝ) ≤
      (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1) ^ 2 +
      (u ⬝ᵥ sicBloch 1 - u ⬝ᵥ sicBloch 2) ^ 2 +
      (u ⬝ᵥ sicBloch 2 - u ⬝ᵥ sicBloch 3) ^ 2 := by
    rw [hd01, hd12, hd23]
    have hquad : (2 / 5 : ℝ) ≤ 2 * u 1 ^ 2 + 2 * u 2 ^ 2 + (u 0 - u 1) ^ 2 := by
      nlinarith [hu, sq_nonneg (3 * u 0 - 5 * u 1), sq_nonneg (u 1), sq_nonneg (u 2)]
    nlinarith
  have hfinish : ∀ a b : Fin 4, (8 / 45 : ℝ) ≤ (u ⬝ᵥ sicBloch a - u ⬝ᵥ sicBloch b) ^ 2 →
      singleQubitCrossTerm B a b ≤ 99 / 100 := by
    intro a b hab
    have hsq := singleQubitCrossTerm_sq_le B a b
    have hnn := singleQubitCrossTerm_nonneg B a b
    nlinarith
  by_cases h1 : (8 / 45 : ℝ) ≤ (u ⬝ᵥ sicBloch 0 - u ⬝ᵥ sicBloch 1) ^ 2
  · exact Or.inl (hfinish 0 1 h1)
  · by_cases h2 : (8 / 45 : ℝ) ≤ (u ⬝ᵥ sicBloch 1 - u ⬝ᵥ sicBloch 2) ^ 2
    · exact Or.inr (Or.inl (hfinish 1 2 h2))
    · exact Or.inr (Or.inr (hfinish 2 3 (by linarith)))

/-! ### Code states `v_C`, `|ψ_C⟩`, `ρ_C` (Section 3.1) -/

/-- Codebook size `N = ⌊2^{10⁻¹⁰ n}⌋` (Section 3.1). -/
noncomputable def codeSize (n : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10))

/-- `codeSize n` is always at least `1`. -/
theorem one_le_codeSize (n : ℕ) : 1 ≤ codeSize n := by
  unfold codeSize
  exact Nat.le_floor (by exact_mod_cast Real.one_le_rpow (by norm_num) (by positivity))

/-- `codeSize n` is strictly positive. -/
theorem codeSize_pos (n : ℕ) : 0 < codeSize n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_codeSize n)

/-- Upper bound `(codeSize n : ℝ) ≤ 2^{n / 10¹⁰}`. -/
theorem codeSize_le_rpow (n : ℕ) :
    (codeSize n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10) :=
  Nat.floor_le (by positivity)

/-- Lower bound `2^{n / 10¹⁰} / 2 ≤ codeSize n`. -/
theorem half_rpow_le_codeSize (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10) / 2 ≤ (codeSize n : ℝ) := by
  have h1 : (1 : ℝ) ≤ (codeSize n : ℝ) := by exact_mod_cast one_le_codeSize n
  have h2 : (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10) < (codeSize n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

/-- Product codeword state `|ψ_c⟩ = |χ_{c_1}⟩ ⊗ ⋯ ⊗ |χ_{c_n}⟩` (Section 3.1). -/
noncomputable def codewordState {n : ℕ} (c : Fin n → Fin 4) : Qubits n :=
  WithLp.toLp 2 (fun x : Fin n → Bool ↦ ∏ i : Fin n, (sicState (c i)).ofLp (x i))

@[simp]
theorem codewordState_ofLp {n : ℕ} (c : Fin n → Fin 4) (x : Fin n → Bool) :
    (codewordState c).ofLp x = ∏ i : Fin n, (sicState (c i)).ofLp (x i) := by
  rfl

/-- Inner product of two codeword product states factors over coordinates. -/
theorem inner_codewordState {n : ℕ} (c d : Fin n → Fin 4) :
    inner ℂ (codewordState c) (codewordState d) =
      ∏ i : Fin n, inner ℂ (sicState (c i)) (sicState (d i)) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, codewordState_ofLp, map_prod]
  simp_rw [← Finset.prod_mul_distrib]
  symm
  have h := Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦
    (sicState (d i)).ofLp b * (starRingEnd ℂ) ((sicState (c i)).ofLp b))
  convert h using 2 with i
  rw [PiLp.inner_apply]
  rfl

/-- Every codeword state `|ψ_c⟩` has unit norm. -/
theorem norm_codewordState {n : ℕ} (c : Fin n → Fin 4) : ‖codewordState c‖ = 1 := by
  have hsq : ‖codewordState c‖ ^ 2 = 1 := by
    have h := inner_codewordState c c
    have h1 : ∀ i : Fin n, inner ℂ (sicState (c i)) (sicState (c i)) = 1 := by
      intro i
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_sicState]
      norm_num
    simp_rw [h1, Finset.prod_const_one] at h
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow] at h
    have hre := congr_arg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (codewordState c)]

/-- Hamming distance between two codewords `c, d : Fin n → Fin 4`. -/
def codeHammingDist {n : ℕ} (c d : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ c i ≠ d i).card

/-- Exact overlap magnitude `|⟨ψ_c | ψ_d⟩| = (1 / √3)^{d_H(c, d)}`. -/
theorem norm_inner_codewordState {n : ℕ} (c d : Fin n → Fin 4) :
    ‖inner ℂ (codewordState c) (codewordState d)‖ =
      ((Real.sqrt 3)⁻¹ : ℝ) ^ (codeHammingDist c d) := by
  rw [inner_codewordState, norm_prod]
  have hterm : ∀ i : Fin n,
      ‖inner ℂ (sicState (c i)) (sicState (d i))‖ =
        if c i ≠ d i then (Real.sqrt 3)⁻¹ else 1 := by
    intro i
    split_ifs with h
    · exact norm_inner_sicState_ne h
    · push Not at h
      rw [h, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_sicState]
      simp
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-- Unnormalized superposition vector `v_C = N^{-1/2} ∑_s |ψ_{c^s}⟩` (Section 3.1). -/
noncomputable def codeVector {n N : ℕ} (C : Fin N → Fin n → Fin 4) : Qubits n :=
  (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) • ∑ s : Fin N, codewordState (C s)

/-- Normalized pure target state `|ψ_C⟩` in the direction of `v_C` (Section 3.1). -/
noncomputable def codePureState {n N : ℕ} (C : Fin N → Fin n → Fin 4) : Qubits n :=
  normalizeOrKetZero (codeVector C)

/-- `|ψ_C⟩` always has unit norm. -/
theorem norm_codePureState {n N : ℕ} (C : Fin N → Fin n → Fin 4) :
    ‖codePureState C‖ = 1 :=
  norm_normalizeOrKetZero _

/-- Uniform codeword mixed state `ρ_C = N⁻¹ ∑_s |ψ_{c^s}⟩⟨ψ_{c^s}|` (Section 3.1). -/
noncomputable def codeMixedState {n N : ℕ} (C : Fin N → Fin n → Fin 4) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Complex.ofReal ((N : ℝ)⁻¹) • ∑ s : Fin N, pureState (codewordState (C s))

/-- `ρ_C` is a valid density matrix whenever `N ≥ 1`. -/
theorem isDensityMatrix_codeMixedState {n N : ℕ} (hN : 0 < N) (C : Fin N → Fin n → Fin 4) :
    IsDensityMatrix (codeMixedState C) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  constructor
  · unfold codeMixedState
    have hsum : (∑ s : Fin N, pureState (codewordState (C s))).PosSemidef := by
      refine Finset.sum_induction _ (fun (M : Matrix _ _ ℂ) ↦ M.PosSemidef)
        (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero fun s _ ↦ ?_
      exact (isDensityMatrix_pureState (norm_codewordState (C s))).posSemidef
    have hsc : (0 : ℂ) ≤ Complex.ofReal ((N : ℝ)⁻¹) := by
      exact_mod_cast (inv_nonneg.mpr hNpos.le)
    exact hsum.smul hsc
  · unfold codeMixedState
    rw [trace_smul, Matrix.trace_sum]
    have htr : ∀ s : Fin N, (pureState (codewordState (C s))).trace = 1 :=
      fun s ↦ (isDensityMatrix_pureState (norm_codewordState (C s))).trace_eq_one
    simp_rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hNpos.ne',
      Complex.ofReal_one]

/-- Exact expansion of `‖v_C‖²` into diagonal `1` plus off-diagonal cross terms. -/
theorem norm_sq_codeVector_eq {n N : ℕ} (hN : 0 < N) (C : Fin N → Fin n → Fin 4) :
    ‖codeVector C‖ ^ 2 =
      1 + (N : ℝ)⁻¹ * (∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
        inner ℂ (codewordState (C s)) (codewordState (C t))).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hre : ‖codeVector C‖ ^ 2 = (inner ℂ (codeVector C) (codeVector C)).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, codeVector, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hNpos.le,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    sum_inner]
  simp_rw [inner_sum]
  have hsplit : ∑ s : Fin N, ∑ t : Fin N, inner ℂ (codewordState (C s)) (codewordState (C t)) =
      (N : ℂ) + ∑ s : Fin N, ∑ t ∈ Finset.univ.erase s,
        inner ℂ (codewordState (C s)) (codewordState (C t)) := by
    have hterm : ∀ s : Fin N,
        ∑ t : Fin N, inner ℂ (codewordState (C s)) (codewordState (C t)) =
          1 + ∑ t ∈ Finset.univ.erase s, inner ℂ (codewordState (C s)) (codewordState (C t)) := by
      intro s
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      congr 1
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_codewordState]
      norm_num
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hsplit, Complex.add_re, Complex.natCast_re, mul_add, inv_mul_cancel₀ hNpos.ne']

/-- Pairwise Hamming distance at least `n / 2` across all distinct codewords in `C`. -/
def GoodPairwiseDist {n N : ℕ} (C : Fin N → Fin n → Fin 4) : Prop :=
  ∀ s t : Fin N, s ≠ t → (n : ℝ) / 2 ≤ (codeHammingDist (C s) (C t) : ℝ)

/-- Expansion of `GoodPairwiseDist`. -/
theorem goodPairwiseDist_iff {n N : ℕ} {C : Fin N → Fin n → Fin 4} :
    GoodPairwiseDist C ↔
      ∀ s t : Fin N, s ≠ t → (n : ℝ) / 2 ≤ (codeHammingDist (C s) (C t) : ℝ) := by
  rfl

/-- Elementary exponential comparison `3^{-n/4} ≤ 2^{-n/3}` (from `2⁴ = 16 ≤ 27 = 3³`). -/
theorem rpow_three_neg_quarter_le_two_neg_third (n : ℕ) :
    (3 : ℝ) ^ (-(n : ℝ) / 4) ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) := by
  have hbase : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) := by
    have h12 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (12 : ℕ) ≤ ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (12 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) h12
  have hpos : (2 : ℝ) ^ ((n : ℝ) / 3) ≤ (3 : ℝ) ^ ((n : ℝ) / 4) := by
    have h1 : (2 : ℝ) ^ ((n : ℝ) / 3) = ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (n : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have h2 : (3 : ℝ) ^ ((n : ℝ) / 4) = ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (n : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; congr 1; ring
    rw [h1, h2]
    exact Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg n)
  rw [show -(n : ℝ) / 4 = -((n : ℝ) / 4) by ring, show -(n : ℝ) / 3 = -((n : ℝ) / 3) by ring,
    Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (by positivity) hpos

/-- For `GoodPairwiseDist C`, every distinct pair satisfies `|⟨ψ_{c^s} | ψ_{c^t}⟩| ≤ 3^{-n/4}`. -/
theorem norm_inner_codewordState_le_of_goodDist {n N : ℕ} {C : Fin N → Fin n → Fin 4}
    (hG : GoodPairwiseDist C) {s t : Fin N} (hst : s ≠ t) :
    ‖inner ℂ (codewordState (C s)) (codewordState (C t))‖ ≤ (3 : ℝ) ^ (-(n : ℝ) / 4) := by
  rw [norm_inner_codewordState]
  have hsqrt : ((Real.sqrt 3)⁻¹ : ℝ) = (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_
  have hd := hG s t hst
  linarith

/-- Deterministic norm bound from `GoodPairwiseDist C` at `N = codeSize n`:
`|‖v_C‖² - 1| ≤ 2^{-0.1 n}`. -/
theorem abs_norm_sq_codeVector_sub_one_le {n : ℕ} {C : Fin (codeSize n) → Fin n → Fin 4}
    (hG : GoodPairwiseDist C) :
    |‖codeVector C‖ ^ 2 - 1| ≤ (2 : ℝ) ^ (-(n : ℝ) / 10) := by
  have hNpos := codeSize_pos n
  rw [norm_sq_codeVector_eq hNpos C, add_sub_cancel_left]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hre_le : |(∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
      inner ℂ (codewordState (C s)) (codewordState (C t))).re| ≤
      ((codeSize n : ℝ) * ((codeSize n : ℝ) - 1)) * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
    calc |(∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
            inner ℂ (codewordState (C s)) (codewordState (C t))).re|
        ≤ ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
            inner ℂ (codewordState (C s)) (codewordState (C t))‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ s : Fin (codeSize n), ‖∑ t ∈ Finset.univ.erase s,
            inner ℂ (codewordState (C s)) (codewordState (C t))‖ := norm_sum_le _ _
      _ ≤ ∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
            ‖inner ℂ (codewordState (C s)) (codewordState (C t))‖ :=
          Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _
      _ ≤ ∑ s : Fin (codeSize n), ∑ _t ∈ Finset.univ.erase s, (3 : ℝ) ^ (-(n : ℝ) / 4) := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
          exact norm_inner_codewordState_le_of_goodDist hG (Finset.ne_of_mem_erase ht).symm
      _ = ((codeSize n : ℝ) * ((codeSize n : ℝ) - 1)) * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
          have hcard : ∀ s : Fin (codeSize n),
              ((Finset.univ.erase s).card : ℝ) = (codeSize n : ℝ) - 1 := by
            intro s
            rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (one_le_codeSize n), Nat.cast_one]
          simp only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]
          ring
  have hNreal : (0 : ℝ) < (codeSize n : ℝ) := Nat.cast_pos.mpr hNpos
  calc (codeSize n : ℝ)⁻¹ *
        |(∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
          inner ℂ (codewordState (C s)) (codewordState (C t))).re|
      ≤ (codeSize n : ℝ)⁻¹ *
          (((codeSize n : ℝ) * ((codeSize n : ℝ) - 1)) * (3 : ℝ) ^ (-(n : ℝ) / 4)) := by
        gcongr
    _ = ((codeSize n : ℝ) - 1) * (3 : ℝ) ^ (-(n : ℝ) / 4) := by field_simp [hNreal.ne']
    _ ≤ (codeSize n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (-(n : ℝ) / 4) := by positivity
        nlinarith
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10) * (2 : ℝ) ^ (-(n : ℝ) / 3) :=
        mul_le_mul (codeSize_le_rpow n) (rpow_three_neg_quarter_le_two_neg_third n)
          (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10 + -(n : ℝ) / 3) :=
        (Real.rpow_add two_pos _ _).symm
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 10) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith

/-- Fidelity upper bound `⟨ψ_C | ρ_C | ψ_C⟩ ≤ 8 / N` for any `GoodPairwiseDist C` with `n ≥ 10`. -/
theorem pureStateFidelity_codePureState_codeMixedState_le {n : ℕ} (hn : 10 ≤ n)
    {C : Fin (codeSize n) → Fin n → Fin 4} (hG : GoodPairwiseDist C) :
    pureStateFidelity (codePureState C) (codeMixedState C) ≤ 8 / (codeSize n : ℝ) := by
  have hNpos := codeSize_pos n
  have hNreal : (0 : ℝ) < (codeSize n : ℝ) := Nat.cast_pos.mpr hNpos
  have habs := abs_norm_sq_codeVector_sub_one_le hG
  have h2le : (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ 2⁻¹ := by
    calc (2 : ℝ) ^ (-(n : ℝ) / 10)
        ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
      _ = 2⁻¹ := by rw [Real.rpow_neg_one]
  have hv_ge : (2⁻¹ : ℝ) ≤ ‖codeVector C‖ ^ 2 := by linarith [(abs_le.mp habs).1]
  have hv_ne : ‖codeVector C‖ ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at hv_ge; linarith
  have hpsi : codePureState C = ((‖codeVector C‖⁻¹ : ℝ) : ℂ) • codeVector C := by
    rw [codePureState, normalizeOrKetZero_eq_smul_of_ne_zero hv_ne]
  have hfid : pureStateFidelity (codePureState C) (codeMixedState C) =
      (codeSize n : ℝ)⁻¹ *
        ∑ s : Fin (codeSize n), ‖inner ℂ (codePureState C) (codewordState (C s))‖ ^ 2 := by
    unfold codeMixedState
    rw [pureStateFidelity_eq_trace_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← pureStateFidelity_eq_trace_mul, pureStateFidelity_pureState]
  rw [hfid]
  have hterm : ∀ s : Fin (codeSize n),
      ‖inner ℂ (codePureState C) (codewordState (C s))‖ ^ 2 ≤ 8 / (codeSize n : ℝ) := by
    intro s
    rw [hpsi, codeVector, inner_smul_left, inner_smul_left, norm_mul, norm_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt hNreal.le]
    have hsum_le : ‖inner ℂ (∑ t : Fin (codeSize n), codewordState (C t)) (codewordState (C s))‖ ≤
        2 := by
      rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have hdiag : inner ℂ (codewordState (C s)) (codewordState (C s)) = 1 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_codewordState]; norm_num
      rw [hdiag]
      calc ‖(1 : ℂ) + ∑ t ∈ Finset.univ.erase s,
              inner ℂ (codewordState (C t)) (codewordState (C s))‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ t ∈ Finset.univ.erase s,
              inner ℂ (codewordState (C t)) (codewordState (C s))‖ := norm_add_le _ _
        _ ≤ 1 + ∑ t ∈ Finset.univ.erase s,
              ‖inner ℂ (codewordState (C t)) (codewordState (C s))‖ := by
            rw [norm_one]; gcongr; exact norm_sum_le _ _
        _ ≤ 1 + (codeSize n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
            have h1 : ∑ t ∈ Finset.univ.erase s,
                ‖inner ℂ (codewordState (C t)) (codewordState (C s))‖ ≤
                ∑ _t ∈ Finset.univ.erase s, (3 : ℝ) ^ (-(n : ℝ) / 4) :=
              Finset.sum_le_sum fun t ht ↦
                norm_inner_codewordState_le_of_goodDist hG (Finset.ne_of_mem_erase ht)
            have hcard : ((Finset.univ.erase s).card : ℝ) ≤ (codeSize n : ℝ) := by
              exact_mod_cast (Finset.card_erase_le.trans (by simp))
            have h2 : ∑ _t ∈ Finset.univ.erase s, (3 : ℝ) ^ (-(n : ℝ) / 4) ≤
                (codeSize n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]; gcongr
            linarith
        _ ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10) := by
            have hbound : (codeSize n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 4) ≤
                (2 : ℝ) ^ (-(n : ℝ) / 10) := by
              calc (codeSize n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 4)
                  ≤ (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10) * (2 : ℝ) ^ (-(n : ℝ) / 3) :=
                    mul_le_mul (codeSize_le_rpow n) (rpow_three_neg_quarter_le_two_neg_third n)
                      (by positivity) (by positivity)
                _ = (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10 + -(n : ℝ) / 3) :=
                    (Real.rpow_add two_pos _ _).symm
                _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 10) := by
                    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
                    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                    linarith
            linarith
        _ ≤ 2 := by linarith
    have hinv_le : (‖codeVector C‖ ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by positivity) two_pos]; exact hv_ge
    have hsq_le :
        ‖inner ℂ (∑ t : Fin (codeSize n), codewordState (C t)) (codewordState (C s))‖ ^ 2 ≤ 4 := by
      have hnn :=
        norm_nonneg (inner ℂ (∑ t : Fin (codeSize n), codewordState (C t)) (codewordState (C s)))
      nlinarith
    calc (‖codeVector C‖ ^ 2)⁻¹ * ((codeSize n : ℝ)⁻¹ *
            ‖inner ℂ (∑ t : Fin (codeSize n), codewordState (C t)) (codewordState (C s))‖ ^ 2)
        ≤ 2 * ((codeSize n : ℝ)⁻¹ * 4) := by gcongr
      _ = 8 / (codeSize n : ℝ) := by ring
  calc (codeSize n : ℝ)⁻¹ * ∑ s : Fin (codeSize n),
        ‖inner ℂ (codePureState C) (codewordState (C s))‖ ^ 2
      ≤ (codeSize n : ℝ)⁻¹ * ∑ _s : Fin (codeSize n), (8 / (codeSize n : ℝ)) := by
        gcongr with s; exact hterm s
    _ = 8 / (codeSize n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hNreal.ne', one_mul]

/-! ### Lemma 3 (`lem:almost state`): Concentration of random codes -/

/-- General marginalization lemma: restricting a uniform random code `Fin N → Fin n → Fin 4`
to a finite subset of codewords `V : Finset (Fin N)` and transposing coordinates gives the i.i.d.
product distribution over `i : Fin n` of uniform assignments `V → Fin 4`. -/
theorem uniform_code_marginal {n N : ℕ} (V : Finset (Fin N)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).map
        (fun C (i : Fin n) (u : V) ↦ C u.1 i) =
      Cslib.Probability.PMF.pi
        (fun _ : Fin n ↦ Cslib.Probability.PMF.uniformOfFintype (V → Fin 4)) := by
  have h1 := Cslib.Probability.PMF.uniformOfFintype_pi_map_restrict
    (π := fun _ : Fin N ↦ Fin n → Fin 4) V
  let e : ((u : V) → Fin n → Fin 4) ≃ (Fin n → V → Fin 4) := Equiv.piComm _
  have h2 := Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  have h3 : (Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).map
      (fun C (i : Fin n) (u : V) ↦ C u.1 i) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).map V.restrict).map e := by
    rw [PMF.map_comp]
    rfl
  rw [h3, h1, h2, ← Cslib.Probability.PMF.pi_uniformOfFintype]

/-- Single-pair Hamming distance tail bound via Hoeffding (`pi_sum_le_mean_sub_card_mul`):
for distinct `s ≠ t`, `Pr[d_H(c^s, c^t) ≤ n / 2] ≤ exp (-n / 8)`. -/
theorem uniform_pair_hamming_tail_le {n N : ℕ} {s t : Fin N} (hst : s ≠ t) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).toOuterMeasure
      {C | (codeHammingDist (C s) (C t) : ℝ) ≤ (n : ℝ) / 2}).toReal ≤
      Real.exp (-(n : ℝ) / 8) := by
  let V : Finset (Fin N) := {s, t}
  let hsV : s ∈ V := by simp [V]
  let htV : t ∈ V := by simp [V]
  let score : Fin n → (V → Fin 4) → ℝ := fun _ f ↦ if f ⟨s, hsV⟩ ≠ f ⟨t, htV⟩ then 1 else 0
  have hmean_coord : ∀ i : Fin n,
      ∑ f : V → Fin 4, (Cslib.Probability.PMF.uniformOfFintype (V → Fin 4) f).toReal * score i f =
        3 / 4 := by
    intro i
    let eV : (V → Fin 4) ≃ Fin 4 × Fin 4 :=
      { toFun := fun f ↦ (f ⟨s, hsV⟩, f ⟨t, htV⟩)
        invFun := fun p u ↦ if u.1 = s then p.1 else p.2
        left_inv := fun f ↦ by
          funext ⟨u, hu⟩
          simp only [V, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · simp
          · simp [hst.symm]
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by simp) (by simp [hst.symm]) }
    have hcardV : Fintype.card (V → Fin 4) = 16 := by
      rw [Fintype.card_congr eV]; decide
    simp_rw [Cslib.Probability.PMF.uniformOfFintype_apply, hcardV, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [← Finset.mul_sum, ← Equiv.sum_comp eV.symm]
    have hcnt : ∑ p : Fin 4 × Fin 4, score i (eV.symm p) = 12 := by
      have hterm : ∀ p : Fin 4 × Fin 4,
          score i (eV.symm p) = ((if p.1 ≠ p.2 then 1 else 0 : ℕ) : ℝ) := by
        intro ⟨a, b⟩
        dsimp only [score, eV]
        split_ifs <;> simp_all [hst.symm]
      simp_rw [hterm, ← Nat.cast_sum]
      have hnat : (∑ p : Fin 4 × Fin 4, if p.1 ≠ p.2 then (1 : ℕ) else 0) = 12 := by decide
      rw [hnat]; norm_num
    rw [hcnt]
    norm_num
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (fun _ : Fin n ↦ Cslib.Probability.PMF.uniformOfFintype (V → Fin 4)) score
    (fun _ f _ ↦ by dsimp [score]; split_ifs <;> norm_num) (by norm_num : (0 : ℝ) ≤ 4⁻¹)
  simp_rw [hmean_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hhoeff
  have hrhs : (n : ℝ) * (3 / 4 : ℝ) - (n : ℝ) * (4⁻¹ : ℝ) = (n : ℝ) / 2 := by ring
  have hexp : -2 * (n : ℝ) * (4⁻¹ : ℝ) ^ 2 = -(n : ℝ) / 8 := by ring
  rw [hrhs, hexp] at hhoeff
  have heq : ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).toOuterMeasure
        {C | (codeHammingDist (C s) (C t) : ℝ) ≤ (n : ℝ) / 2}).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin n ↦
          Cslib.Probability.PMF.uniformOfFintype (V → Fin 4)).toOuterMeasure
        {ω | ∑ i : Fin n, score i (ω i) ≤ (n : ℝ) / 2}).toReal := by
    rw [← uniform_code_marginal V,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hscore_eq : ∀ C : Fin N → Fin n → Fin 4,
        (∑ i : Fin n, score i (fun u : V ↦ C u.1 i)) = (codeHammingDist (C s) (C t) : ℝ) := by
      intro C
      rw [codeHammingDist, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [score]; split_ifs <;> simp
    have hrhs_term : ∀ ω : Fin n → V → Fin 4,
        (if ω ∈ {ω | ∑ i : Fin n, score i (ω i) ≤ (n : ℝ) / 2} then
          (((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)).map
            fun C i (u : V) ↦ C u.1 i) ω).toReal else 0) =
        ∑ C : Fin N → Fin n → Fin 4,
          if ω ∈ {ω | ∑ i : Fin n, score i (ω i) ≤ (n : ℝ) / 2} ∧ ω = (fun i u ↦ C u.1 i) then
            ((Cslib.Probability.PMF.uniformOfFintype (Fin N → Fin n → Fin 4)) C).toReal else 0 := by
      intro ω
      split_ifs with hω
      · rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        split_ifs with h1 h2 h3
        · rfl
        · exact (h2 ⟨hω, h1⟩).elim
        · exact (h1 h3.2).elim
        · simp
      · symm
        refine Finset.sum_eq_zero fun C _ ↦ ?_
        split_ifs with h1
        · exact (hω h1.1).elim
        · rfl
    simp_rw [hrhs_term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [Finset.sum_eq_single (fun i (u : V) ↦ C u.1 i)]
    · split_ifs with h1 h2 h3
      · rfl
      · exact (h2 ⟨by simpa [hscore_eq C] using h1, rfl⟩).elim
      · exact (h1 (by simpa [hscore_eq C] using h3.1)).elim
      · rfl
    · intro ω _ hne
      split_ifs with h1
      · exact (hne h1.2).elim
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [heq]
  exact hhoeff

/-- **Lemma 3 (`lem:almost state`, strengthened with `GoodPairwiseDist`)**: For every `n ≥ 1` and
`N = ⌊2^{10⁻¹⁰ n}⌋`, a uniformly random code `C ∈ ({0, 1, 2, 3}^n)^N` satisfies both pairwise
Hamming distance `≥ n / 2` and `1 - 2^{-0.1 n} ≤ ‖v_C‖² ≤ 1 + 2^{-0.1 n}` with probability at
least `0.9`. -/
theorem almost_state_goodDist_prob_ge (n : ℕ) (hn : 1 ≤ n) :
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (codeSize n) → Fin n → Fin 4)).toOuterMeasure
        {C | GoodPairwiseDist C ∧
          1 - (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ ‖codeVector C‖ ^ 2 ∧
          ‖codeVector C‖ ^ 2 ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10)}).toReal := by
  classical
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin (codeSize n) → Fin n → Fin 4)
  have hsub : ∀ C : Fin (codeSize n) → Fin n → Fin 4,
      GoodPairwiseDist C →
        1 - (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ ‖codeVector C‖ ^ 2 ∧
        ‖codeVector C‖ ^ 2 ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10) := by
    intro C hG
    have habs := abs_le.mp (abs_norm_sq_codeVector_sub_one_le hG)
    exact ⟨by linarith, by linarith⟩
  have hmono : (μ.toOuterMeasure {C | GoodPairwiseDist C}).toReal ≤
      (μ.toOuterMeasure {C | GoodPairwiseDist C ∧
        1 - (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ ‖codeVector C‖ ^ 2 ∧
        ‖codeVector C‖ ^ 2 ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10)}).toReal := by
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    exact MeasureTheory.measure_mono fun C hG ↦ ⟨hG, hsub C hG⟩
  refine le_trans ?_ hmono
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ {C | GoodPairwiseDist C}
  suffices hfail : (μ.toOuterMeasure {C | GoodPairwiseDist C}ᶜ).toReal ≤ 1 / 10 by linarith
  by_cases hN1 : codeSize n = 1
  · have htriv : {C : Fin (codeSize n) → Fin n → Fin 4 | GoodPairwiseDist C}ᶜ = ∅ := by
      ext C
      simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      intro s t hst
      have : s = t := by ext; omega
      exact (hst this).elim
    rw [htriv, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    norm_num
  · have hN_ge2 : 2 ≤ codeSize n := by have := one_le_codeSize n; omega
    have hn_large : (10 : ℝ) ^ 10 ≤ (n : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hpow : (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10) < 2 := by
        calc (2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10)
            < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
              (by rw [div_lt_one (by positivity)]; exact hlt)
          _ = 2 := Real.rpow_one 2
      have hfl : codeSize n < 2 := (Nat.floor_lt (by positivity)).mpr hpow
      omega
    -- Union bound over all ordered pairs `s ≠ t`
    let badPair (s t : Fin (codeSize n)) : Set (Fin (codeSize n) → Fin n → Fin 4) :=
      {C | (codeHammingDist (C s) (C t) : ℝ) ≤ (n : ℝ) / 2}
    have hunion : (μ.toOuterMeasure {C | GoodPairwiseDist C}ᶜ).toReal ≤
        ∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
          (μ.toOuterMeasure (badPair s t)).toReal := by
      simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hswap : ∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
            ∑ C : Fin (codeSize n) → Fin n → Fin 4,
              (if C ∈ badPair s t then (μ C).toReal else 0) =
          ∑ C : Fin (codeSize n) → Fin n → Fin 4,
            ∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
              if C ∈ badPair s t then (μ C).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun C _ ↦ ?_
      split_ifs with hC
      · have hnot : ¬ GoodPairwiseDist C := hC
        unfold GoodPairwiseDist at hnot
        push Not at hnot
        obtain ⟨s₀, t₀, hne, hlt⟩ := hnot
        have hmem_t : t₀ ∈ Finset.univ.erase s₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have h1 : (μ C).toReal ≤
            ∑ t ∈ Finset.univ.erase s₀,
              if C ∈ badPair s₀ t then (μ C).toReal else 0 := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun t ↦ if C ∈ badPair s₀ t then (μ C).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) hmem_t)
          split_ifs with hmem
          · exact le_rfl
          · exact (hmem hlt.le).elim
        exact le_trans h1 (Finset.single_le_sum (f := fun s ↦ ∑ t ∈ Finset.univ.erase s,
            if C ∈ badPair s t then (μ C).toReal else 0)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ s₀))
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    have hbound : ∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
        (μ.toOuterMeasure {C | (codeHammingDist (C s) (C t) : ℝ) ≤ (n : ℝ) / 2}).toReal ≤
        (codeSize n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 8) := by
      calc ∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
            (μ.toOuterMeasure {C | (codeHammingDist (C s) (C t) : ℝ) ≤ (n : ℝ) / 2}).toReal
          ≤ ∑ s : Fin (codeSize n), ∑ _t ∈ Finset.univ.erase s, Real.exp (-(n : ℝ) / 8) := by
            refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t ht ↦ ?_
            exact uniform_pair_hamming_tail_le (Finset.ne_of_mem_erase ht).symm
        _ ≤ ∑ _s : Fin (codeSize n), ∑ _t : Fin (codeSize n), Real.exp (-(n : ℝ) / 8) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.exp_nonneg _
        _ = (codeSize n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 8) := by
            simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    have hexp_le : Real.exp (-(n : ℝ) / 8) ≤ (2 : ℝ) ^ (-(n : ℝ) / 8) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h1 : (2 : ℝ) ^ ((n : ℝ) / 8) ≤ Real.exp ((n : ℝ) / 8) := by
        calc (2 : ℝ) ^ ((n : ℝ) / 8)
            ≤ (Real.exp 1) ^ ((n : ℝ) / 8) := Real.rpow_le_rpow (by norm_num) h2e (by positivity)
          _ = Real.exp ((n : ℝ) / 8) := by rw [← Real.exp_mul, one_mul]
      rw [show -(n : ℝ) / 8 = -((n : ℝ) / 8) by ring, Real.exp_neg, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity) h1
    have hN2 : (codeSize n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * ((n : ℝ) / (10 : ℝ) ^ 10)) := by
      calc (codeSize n : ℝ) ^ 2
          ≤ ((2 : ℝ) ^ ((n : ℝ) / (10 : ℝ) ^ 10)) ^ 2 := by gcongr; exact codeSize_le_rpow n
        _ = (2 : ℝ) ^ (2 * ((n : ℝ) / (10 : ℝ) ^ 10)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hfinal : (codeSize n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 8) ≤ 1 / 10 := by
      calc (codeSize n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / 8)
          ≤ (2 : ℝ) ^ (2 * ((n : ℝ) / (10 : ℝ) ^ 10)) * (2 : ℝ) ^ (-(n : ℝ) / 8) :=
            mul_le_mul hN2 hexp_le (Real.exp_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (2 * ((n : ℝ) / (10 : ℝ) ^ 10) + -(n : ℝ) / 8) :=
            (Real.rpow_add two_pos _ _).symm
        _ ≤ (2 : ℝ) ^ (-(4 : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
            linarith
        _ ≤ 1 / 10 := by norm_num
    exact hunion.trans (hbound.trans hfinal)

/-- **Lemma 3 (`lem:almost state`, Section 3.1)**: With probability at least `0.9` over a uniform
random code `C ∈ ({0, 1, 2, 3}^n)^N` (`N = ⌊2^{10⁻¹⁰ n}⌋`),
`1 - 2^{-0.1 n} ≤ ‖v_C‖² ≤ 1 + 2^{-0.1 n}`. -/
theorem almost_state_prob_ge (n : ℕ) (hn : 1 ≤ n) :
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (codeSize n) → Fin n → Fin 4)).toOuterMeasure
        {C | 1 - (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ ‖codeVector C‖ ^ 2 ∧
          ‖codeVector C‖ ^ 2 ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10)}).toReal := by
  refine (almost_state_goodDist_prob_ge n hn).trans ?_
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  exact MeasureTheory.measure_mono fun _ h ↦ h.2

/-! ### Lemma 4 (`lem:distinguishing probability operator diff meghal`) -/

/-- **Lemma 4 (`lem:distinguishing probability operator diff meghal`, Section 3.2)**:
For any `n ≥ 1`, any orthonormal basis `L` of `(ℂ²)^{⊗ n}`, and any code `C` of size
`N = ⌊2^{10⁻¹⁰ n}⌋` satisfying the normalization condition of Lemma 3, the total variation distance
between measuring `|ψ_C⟩⟨ψ_C|` and `ρ_C` in basis `L` satisfies
`d_TV(D₁, D₂) ≤ (1 / N) ∑_x |∑_{s ≠ t} ⟨φ_x | ψ_{c^s}⟩ ⟨ψ_{c^t} | φ_x⟩| + 2^{-0.0001 n}`. -/
theorem distinguishing_tv_le_cross_terms {n : ℕ} (hn : 1 ≤ n)
    (L : OrthonormalBasis (Fin n → Bool) ℂ (Qubits n))
    (C : Fin (codeSize n) → Fin n → Fin 4)
    (hnorm_lo : 1 - (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ ‖codeVector C‖ ^ 2)
    (hnorm_hi : ‖codeVector C‖ ^ 2 ≤ 1 + (2 : ℝ) ^ (-(n : ℝ) / 10)) :
    dist
      ((povmOfOrthonormalBasis L).measureDensity (pureState (codePureState C))
        (isDensityMatrix_pureState (norm_codePureState C)))
      ((povmOfOrthonormalBasis L).measureDensity (codeMixedState C)
        (isDensityMatrix_codeMixedState (codeSize_pos n) C)) ≤
      (codeSize n : ℝ)⁻¹ *
        ∑ x : Fin n → Bool,
          ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
            inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)‖ +
        (2 : ℝ) ^ (-(n : ℝ) / 10000) := by
  have hNpos := codeSize_pos n
  have hNreal : (0 : ℝ) < (codeSize n : ℝ) := Nat.cast_pos.mpr hNpos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2lt1 : (2 : ℝ) ^ (-(n : ℝ) / 10) < 1 := by
    calc (2 : ℝ) ^ (-(n : ℝ) / 10)
        < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 := Real.rpow_zero 2
  set c : ℝ := ‖codeVector C‖ ^ 2
  have hc_pos : 0 < c := by linarith
  have hv_ne : ‖codeVector C‖ ≠ 0 := by
    intro h
    have : c = 0 := by simp [c, h]
    linarith
  have hpsi : codePureState C = ((‖codeVector C‖⁻¹ : ℝ) : ℂ) • codeVector C := by
    rw [codePureState, normalizeOrKetZero_eq_smul_of_ne_zero hv_ne]
  rw [Cslib.Probability.PMF.dist_eq]
  have hp1 : ∀ x : Fin n → Bool,
      (((povmOfOrthonormalBasis L).measureDensity (pureState (codePureState C))
        (isDensityMatrix_pureState (norm_codePureState C))) x).toReal =
        c⁻¹ * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 := by
    intro x
    rw [POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (POVM.densityProb_nonneg _
        (isDensityMatrix_pureState (norm_codePureState C)).posSemidef _),
      POVM.densityProb_pureState, POVM.prob, povmOfOrthonormalBasis_effect]
    have hfid : (star (codePureState C).ofLp ⬝ᵥ (pureState (L x) *ᵥ (codePureState C).ofLp)).re =
        ‖inner ℂ (L x) (codePureState C)‖ ^ 2 := by
      have h1 := pureStateFidelity_pureState (L x) (codePureState C)
      have h2 : pureStateFidelity (L x) (pureState (codePureState C)) =
          (star (codePureState C).ofLp ⬝ᵥ (pureState (L x) *ᵥ (codePureState C).ofLp)).re := by
        rw [pureStateFidelity_eq_trace_mul, trace]
        congr 1
        simp only [diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
          Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        ring
      rw [← h2, h1]
    rw [hfid, hpsi, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow]
  have hp2 : ∀ x : Fin n → Bool,
      (((povmOfOrthonormalBasis L).measureDensity (codeMixedState C)
        (isDensityMatrix_codeMixedState hNpos C)) x).toReal =
        (codeSize n : ℝ)⁻¹ * ∑ s : Fin (codeSize n), ‖inner ℂ (L x) (codewordState (C s))‖ ^ 2 := by
    intro x
    rw [POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (POVM.densityProb_nonneg _
        (isDensityMatrix_codeMixedState hNpos C).posSemidef _),
      codeMixedState, Complex.coe_smul, POVM.densityProb_smul]
    congr 1
    rw [POVM.densityProb, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (povmOfOrthonormalBasis L).densityProb (pureState (codewordState (C s))) x = _
    rw [POVM.densityProb_pureState, POVM.prob, povmOfOrthonormalBasis_effect]
    have h1 := pureStateFidelity_pureState (L x) (codewordState (C s))
    have h2 : pureStateFidelity (L x) (pureState (codewordState (C s))) =
        (star (codewordState (C s)).ofLp ⬝ᵥ
          (pureState (L x) *ᵥ (codewordState (C s)).ofLp)).re := by
      rw [pureStateFidelity_eq_trace_mul, trace]
      congr 1
      simp only [diag_apply, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      ring
    rw [← h2, h1]
  have hv_expand : ∀ x : Fin n → Bool,
      ‖inner ℂ (L x) (codeVector C)‖ ^ 2 =
        (codeSize n : ℝ)⁻¹ * ∑ s : Fin (codeSize n), ‖inner ℂ (L x) (codewordState (C s))‖ ^ 2 +
        (codeSize n : ℝ)⁻¹ * (∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
          inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)).re := by
    intro x
    have hsqC : Complex.ofReal (‖inner ℂ (L x) (codeVector C)‖ ^ 2) =
        inner ℂ (L x) (codeVector C) * inner ℂ (codeVector C) (L x) := by
      rw [← inner_conj_symm (codeVector C) (L x), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hre : ‖inner ℂ (L x) (codeVector C)‖ ^ 2 =
        (inner ℂ (L x) (codeVector C) * inner ℂ (codeVector C) (L x)).re := by
      rw [← hsqC, Complex.ofReal_re]
    rw [hre, codeVector, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
    have hmul : (((Real.sqrt (codeSize n : ℝ))⁻¹ : ℝ) : ℂ) *
          inner ℂ (L x) (∑ s : Fin (codeSize n), codewordState (C s)) *
          ((((Real.sqrt (codeSize n : ℝ))⁻¹ : ℝ) : ℂ) *
            inner ℂ (∑ s : Fin (codeSize n), codewordState (C s)) (L x)) =
        (((codeSize n : ℝ)⁻¹ : ℝ) : ℂ) *
          (∑ s : Fin (codeSize n), ∑ t : Fin (codeSize n),
            inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)) := by
      rw [inner_sum, sum_inner]
      have hsc : (((Real.sqrt (codeSize n : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (codeSize n : ℝ))⁻¹ : ℝ) : ℂ) = (((codeSize n : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hNreal.le]
      calc _ = ((((Real.sqrt (codeSize n : ℝ))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (codeSize n : ℝ))⁻¹ : ℝ) : ℂ)) *
              ((∑ s : Fin (codeSize n), inner ℂ (L x) (codewordState (C s))) *
                (∑ t : Fin (codeSize n), inner ℂ (codewordState (C t)) (L x))) := by ring
        _ = _ := by rw [hsc, Finset.sum_mul_sum]
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsplit : ∑ s : Fin (codeSize n), ∑ t : Fin (codeSize n),
          inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x) =
        (∑ s : Fin (codeSize n), ((‖inner ℂ (L x) (codewordState (C s))‖ ^ 2 : ℝ) : ℂ)) +
        ∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
          inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x) := by
      have hterm : ∀ s : Fin (codeSize n),
          ∑ t : Fin (codeSize n),
            inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x) =
          ((‖inner ℂ (L x) (codewordState (C s))‖ ^ 2 : ℝ) : ℂ) +
          ∑ t ∈ Finset.univ.erase s,
            inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x) := by
        intro s
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        congr 1
        rw [← inner_conj_symm (codewordState (C s)) (L x), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hsplit, Complex.add_re, Complex.re_sum]
    simp only [Complex.ofReal_re, mul_add]
  have hsum_le : ∑ x : Fin n → Bool,
      |(((povmOfOrthonormalBasis L).measureDensity (pureState (codePureState C))
          (isDensityMatrix_pureState (norm_codePureState C))) x).toReal -
       (((povmOfOrthonormalBasis L).measureDensity (codeMixedState C)
          (isDensityMatrix_codeMixedState hNpos C)) x).toReal| ≤
      |1 - c| + (codeSize n : ℝ)⁻¹ * ∑ x : Fin n → Bool,
        ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
          inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)‖ := by
    have hpt : ∀ x : Fin n → Bool,
        |c⁻¹ * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 -
          (codeSize n : ℝ)⁻¹ * ∑ s : Fin (codeSize n), ‖inner ℂ (L x) (codewordState (C s))‖ ^ 2| ≤
        |c⁻¹ - 1| * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 +
        (codeSize n : ℝ)⁻¹ * ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
          inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)‖ := by
      intro x
      have hdiff : c⁻¹ * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 -
          (codeSize n : ℝ)⁻¹ * ∑ s : Fin (codeSize n), ‖inner ℂ (L x) (codewordState (C s))‖ ^ 2 =
          (c⁻¹ - 1) * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 +
          (codeSize n : ℝ)⁻¹ * (∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
            inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)).re := by
        linarith [hv_expand x]
      rw [hdiff]
      calc |(c⁻¹ - 1) * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 +
              (codeSize n : ℝ)⁻¹ * (∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
                inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)).re|
          ≤ |(c⁻¹ - 1) * ‖inner ℂ (L x) (codeVector C)‖ ^ 2| +
            |(codeSize n : ℝ)⁻¹ * (∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
                inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)).re| :=
            abs_add_le _ _
        _ = |c⁻¹ - 1| * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 +
            (codeSize n : ℝ)⁻¹ * |(∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
                inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)).re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℂ (L x) (codeVector C)‖),
              abs_of_nonneg (inv_nonneg.mpr hNreal.le)]
        _ ≤ _ := by gcongr; exact Complex.abs_re_le_norm _
    calc _ = ∑ x : Fin n → Bool,
            |c⁻¹ * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 -
              (codeSize n : ℝ)⁻¹ * ∑ s : Fin (codeSize n),
                ‖inner ℂ (L x) (codewordState (C s))‖ ^ 2| :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hp1 x, hp2 x]
      _ ≤ ∑ x : Fin n → Bool,
            (|c⁻¹ - 1| * ‖inner ℂ (L x) (codeVector C)‖ ^ 2 +
             (codeSize n : ℝ)⁻¹ * ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
               inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)‖) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = |c⁻¹ - 1| * (∑ x : Fin n → Bool, ‖inner ℂ (L x) (codeVector C)‖ ^ 2) +
          (codeSize n : ℝ)⁻¹ * ∑ x : Fin n → Bool,
            ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
              inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)‖ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = |1 - c| + (codeSize n : ℝ)⁻¹ * ∑ x : Fin n → Bool,
            ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
              inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)‖ := by
          rw [L.sum_sq_norm_inner_right (codeVector C)]
          congr 1
          have hmul : |c⁻¹ - 1| * c = |(c⁻¹ - 1) * c| := by
            rw [abs_mul, abs_of_pos hc_pos]
          rw [hmul]
          congr 1
          field_simp [hc_pos.ne']
  have habs_c : |1 - c| ≤ (2 : ℝ) ^ (-(n : ℝ) / 10) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow_le : (2 : ℝ) ^ (-(n : ℝ) / 10) ≤ (2 : ℝ) ^ (-(n : ℝ) / 10000) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    linarith
  have hS_nn : 0 ≤ (codeSize n : ℝ)⁻¹ * ∑ x : Fin n → Bool,
      ‖∑ s : Fin (codeSize n), ∑ t ∈ Finset.univ.erase s,
        inner ℂ (L x) (codewordState (C s)) * inner ℂ (codewordState (C t)) (L x)‖ := by
    positivity
  linarith

end Papers.arxiv_2506_11355
