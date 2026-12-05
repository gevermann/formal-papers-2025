module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
public import Papers.arxiv_2510_17717.Defs
public import Papers.arxiv_2510_17717.MinEntropy
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Uniform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications: Multiphase Inner Product and Sherstov Pattern-Matrix Lifting
(`arxiv-2510.17717`, Sections 4.2 & 4.3)

Formalizes Lindsey's Lemma (`fact:hadamard`, `main.tex:1264-1269`), the hardness of the Multiphase
Inner Product problem (`lem:ip_hard`, `main.tex:1257-1284`), Sherstov's Pattern Matrix exact
spectral norm theorem (`lem:pattern_matrix`, `main.tex:1306-1308`), and the resulting one-way
discrepancy bound (`main.tex:1310-1312`).

## Main definitions

* `Papers.arxiv_2510_17717.hadamardMatrix`: Sylvester–Hadamard matrix on `Fin d → Bool`.
* `Papers.arxiv_2510_17717.ipBool`, `Papers.arxiv_2510_17717.ipGMP`: inner product mod 2
  on a single epoch and across all `ℓ` epochs of the Generalized Multiphase Problem.
* `Papers.arxiv_2510_17717.patternGadget`, `Papers.arxiv_2510_17717.patternMatrix`,
  `Papers.arxiv_2510_17717.patternMaxSpectral`: Sherstov's `(n, k)`-pattern matrix and its
  normalized spectral maximum.

## Main results

* `Papers.arxiv_2510_17717.fact_hadamard`: Lindsey's Lemma (`fact:hadamard`).
* `Papers.arxiv_2510_17717.lem_ip_hard`: Multiphase IP satisfies `IsHardAtEpoch` (`lem:ip_hard`).
* `Papers.arxiv_2510_17717.lem_pattern_matrix`: exact spectral norm of `patternMatrix`
  (`lem:pattern_matrix`).
* `Papers.arxiv_2510_17717.odisc_pattern_matrix_le`: one-way discrepancy bound for
  `patternMatrix` (`main.tex:1310-1312`).
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

/-! ### Lindsey's Lemma (`fact:hadamard`, `main.tex:1264-1269`) -/

/-- General bilinear bound for any matrix with orthogonal columns of squared norm `N`. -/
theorem abs_sum_mul_le_of_orthogonal_cols {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (H : Matrix X Y ℝ) {N : ℝ}
    (horth : ∀ y₁ y₂ : Y, ∑ x : X, H x y₁ * H x y₂ = if y₁ = y₂ then N else 0)
    (P : X → ℝ) (Q : Y → ℝ) :
    |∑ x, ∑ y, P x * H x y * Q y| ≤
      Real.sqrt (∑ x, P x ^ 2) * Real.sqrt (∑ y, Q y ^ 2) * Real.sqrt N := by
  have hmv : ∑ x, (H.mulVec Q) x ^ 2 = (∑ y, Q y ^ 2) * N := by
    calc ∑ x, (H.mulVec Q) x ^ 2
        = ∑ x, (∑ y₁, H x y₁ * Q y₁) * (∑ y₂, H x y₂ * Q y₂) := by
          refine Finset.sum_congr rfl fun x _ => by simp only [Matrix.mulVec, dotProduct, sq]
      _ = ∑ x, ∑ y₁, ∑ y₂, (H x y₁ * H x y₂) * (Q y₁ * Q y₂) := by
          refine Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₂ _ => by ring
      _ = ∑ y₁, ∑ y₂, (∑ x, H x y₁ * H x y₂) * (Q y₁ * Q y₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ y₁, ∑ y₂, (if y₁ = y₂ then N else 0) * (Q y₁ * Q y₂) := by
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by rw [horth]
      _ = ∑ y₁, N * (Q y₁ * Q y₁) := by
          refine Finset.sum_congr rfl fun y₁ _ => by simp
      _ = (∑ y, Q y ^ 2) * N := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by ring
  calc |∑ x, ∑ y, P x * H x y * Q y|
      ≤ Real.sqrt (∑ x, P x ^ 2) * Real.sqrt (∑ x, (H.mulVec Q) x ^ 2) :=
        Matrix.abs_sum_mul_le_sqrt_mul_sqrt H P Q
    _ = Real.sqrt (∑ x, P x ^ 2) * (Real.sqrt (∑ y, Q y ^ 2) * Real.sqrt N) := by
        rw [hmv, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    _ = Real.sqrt (∑ x, P x ^ 2) * Real.sqrt (∑ y, Q y ^ 2) * Real.sqrt N := by ring

/-- Sylvester–Hadamard matrix on `Fin d → Bool`: `H(x, y) = (-1)^⟨x, y⟩`. -/
@[expose] def hadamardMatrix (d : ℕ) : Matrix (Fin d → Bool) (Fin d → Bool) ℝ :=
  fun x y => chi ℝ (Finset.univ.filter fun j => x j = true) y

theorem hadamardMatrix_orth (d : ℕ) (y₁ y₂ : Fin d → Bool) :
    ∑ x : Fin d → Bool, hadamardMatrix d x y₁ * hadamardMatrix d x y₂ =
      if y₁ = y₂ then (2 : ℝ) ^ d else 0 := by
  let e : (Fin d → Bool) ≃ Finset (Fin d) :=
    { toFun := fun x => Finset.univ.filter fun j => x j = true
      invFun := fun S j => decide (j ∈ S)
      left_inv := fun x => by funext j; simp
      right_inv := fun S => by ext j; simp }
  have hsum : ∑ x : Fin d → Bool, hadamardMatrix d x y₁ * hadamardMatrix d x y₂ =
      ∑ S : Finset (Fin d), chi ℝ S y₁ * chi ℝ S y₂ :=
    Equiv.sum_comp e fun S => chi ℝ S y₁ * chi ℝ S y₂
  rw [hsum, sum_chi_mul_chi, Fintype.card_fin]

/-- **Fact (`fact:hadamard`, Lindsey's Lemma, `main.tex:1264-1269`)**: for the Sylvester–Hadamard
matrix `H` of dimension `2^d` and any real vectors (in particular distributions) `P, Q`,
`|Pᵀ H Q| ≤ ‖P‖₂ ‖Q‖₂ · 2^{d/2}`. -/
theorem fact_hadamard (d : ℕ) (P Q : (Fin d → Bool) → ℝ) :
    |∑ x, ∑ y, P x * hadamardMatrix d x y * Q y| ≤
      Real.sqrt (∑ x, P x ^ 2) * Real.sqrt (∑ y, Q y ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) := by
  have h := abs_sum_mul_le_of_orthogonal_cols (hadamardMatrix d) (hadamardMatrix_orth d) P Q
  have hsqrt : Real.sqrt ((2 : ℝ) ^ d) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) d,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
  rwa [hsqrt] at h

/-! ### Hardness of Multiphase Inner Product (`lem:ip_hard`, `main.tex:1257-1284`) -/

/-- Binary inner product mod 2 on `Fin d → Bool`. -/
@[expose] def ipBool {d : ℕ} (x y : Fin d → Bool) : Bool :=
  Cslib.parityOn (Finset.univ.filter fun j => x j = true) y

theorem boolSign_ipBool {d : ℕ} (x y : Fin d → Bool) :
    boolSign (ipBool x y) = -hadamardMatrix d x y := by
  dsimp only [ipBool, hadamardMatrix]
  rw [chi_eq_neg_one_pow_parityOn]
  cases Cslib.parityOn (Finset.univ.filter fun j => x j = true) y <;> simp

/-- Multi-epoch Generalized Multiphase Inner Product mod 2 (`main.tex:520, 1257`): XOR over all
epochs `i : Fin ℓ` of the binary inner product `⟨S_i, T_i⟩ mod 2`. -/
@[expose] def ipGMP {ℓ : ℕ} {epochSize : Fin ℓ → ℕ}
    (S T : EpochInput epochSize 1) : Bool :=
  decide ((∑ i : Fin ℓ, (ipBool (fun j => S i j 0) (fun j => T i j 0)).toNat) % 2 = 1)

private theorem sum_toReal_sq_le_rpow_neg_minEntropy {α : Type*} [Fintype α] (ν : PMF α) :
    ∑ y : α, (ν y).toReal ^ 2 ≤ (2 : ℝ) ^ (-minEntropy ν) := by
  calc ∑ y : α, (ν y).toReal ^ 2
      = ∑ y : α, (ν y).toReal * (ν y).toReal := Finset.sum_congr rfl fun _ _ => sq _
    _ ≤ ∑ y : α, (2 : ℝ) ^ (-minEntropy ν) * (ν y).toReal :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (toReal_apply_le_rpow_neg_minEntropy ν y) ENNReal.toReal_nonneg
    _ = (2 : ℝ) ^ (-minEntropy ν) * ∑ y : α, (ν y).toReal := (Finset.mul_sum _ _ _).symm
    _ = (2 : ℝ) ^ (-minEntropy ν) := by rw [sum_toReal, mul_one]

/-- Exact one-way discrepancy bound for a single-epoch XOR-shifted inner product slice under a
fixed posterior `ν`: `odisc_ν(Ψ_i) ≤ 2^{-H_∞(ν) / 2}` (`main.tex:1271`). -/
theorem oneWayDiscDist_ip_slice_le {d : ℕ} (cOther : Bool) (ν : PMF (Fin d → (Fin 1 → Bool))) :
    let fi : (Fin d → (Fin 1 → Bool)) → (Fin d → (Fin 1 → Bool)) → Bool :=
      fun si ti => xor (ipBool (fun j => si j 0) (fun j => ti j 0)) cOther
    oneWayDiscDist (normalizedRow fi (PMF.uniformOfFintype _)) (PMF.uniformOfFintype _) ν ≤
      (2 : ℝ) ^ (-minEntropy ν / 2) := by
  intro fi
  let e : (Fin d → (Fin 1 → Bool)) ≃ (Fin d → Bool) :=
    { toFun := fun x j => x j 0
      invFun := fun y j _ => y j
      left_inv := fun x => by funext j k; fin_cases k; rfl
      right_inv := fun y => rfl }
  have hcard : (Fintype.card (Fin d → (Fin 1 → Bool)) : ℝ) = (2 : ℝ) ^ d := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hsign (si ti : Fin d → (Fin 1 → Bool)) :
      boolSign (fi si ti) = boolSign cOther * hadamardMatrix d (e si) (e ti) := by
    have hxor (a b : Bool) : boolSign (xor a b) = -boolSign a * boolSign b := by
      cases a <;> cases b <;> simp
    dsimp only [fi]
    change boolSign (xor (ipBool (e si) (e ti)) cOther) = _
    rw [hxor, boolSign_ipBool]; ring
  have hrow_nonzero {si : Fin d → (Fin 1 → Bool)} (hsi : e si ≠ fun _ => false) :
      meanSign fi (PMF.uniformOfFintype _) si = 0 ∧
      ∀ ti, normalizedRow fi (PMF.uniformOfFintype _) si ti =
        boolSign cOther * hadamardMatrix d (e si) (e ti) := by
    have hS_ne : (Finset.univ.filter fun j : Fin d => e si j = true) ≠ ∅ := by
      intro hemp
      apply hsi
      funext j
      by_cases hj : e si j = true
      · have hmem : j ∈ Finset.univ.filter (fun j : Fin d => e si j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        rw [hemp] at hmem
        exact absurd hmem (Finset.notMem_empty j)
      · exact Bool.eq_false_iff.mpr hj
    have hmean : meanSign fi (PMF.uniformOfFintype _) si = 0 := by
      rw [meanSign_eq_sum]
      have hterm (ti : Fin d → (Fin 1 → Bool)) :
          ((PMF.uniformOfFintype (Fin d → (Fin 1 → Bool)) ti).toReal) * boolSign (fi si ti) =
            ((2 : ℝ) ^ d)⁻¹ * boolSign cOther * hadamardMatrix d (e si) (e ti) := by
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, hsign]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum0 : ∑ ti : Fin d → (Fin 1 → Bool), hadamardMatrix d (e si) (e ti) = 0 := by
        rw [Equiv.sum_comp e (fun y => hadamardMatrix d (e si) y)]
        dsimp only [hadamardMatrix]
        rw [sum_chi, ite_eq_right hS_ne]
      rw [hsum0, mul_zero]
    have hp_half : posProb fi (PMF.uniformOfFintype _) si = 1 / 2 := by
      have h1 := meanSign_eq_two_mul_posProb_sub_one fi (PMF.uniformOfFintype _) si
      linarith
    refine ⟨hmean, fun ti => ?_⟩
    rw [normalizedRow_eq_ite]
    dsimp only
    rw [hp_half]
    split_ifs with h01 hhalf hft
    · norm_num at h01
    · rw [← hsign, hft, boolSign_true]; norm_num
    · rw [← hsign, Bool.eq_false_iff.mpr hft, boolSign_false]
    · norm_num at hhalf
    · norm_num at hhalf
  have hrow_zero {si : Fin d → (Fin 1 → Bool)} (hsi : e si = fun _ => false)
      (ti : Fin d → (Fin 1 → Bool)) :
      normalizedRow fi (PMF.uniformOfFintype _) si ti = 0 := by
    have hconst : ∀ t', fi si t' = cOther := fun t' => by
      dsimp only [fi]
      have hS0 : (Finset.univ.filter fun j : Fin d => si j 0 = true) = ∅ := by
        ext j
        have := congrFun hsi j
        simp [e] at this
        simp [this]
      simp [ipBool, hS0]
    have hp01 : posProb fi (PMF.uniformOfFintype _) si = 0 ∨
        posProb fi (PMF.uniformOfFintype _) si = 1 := by
      rw [posProb_eq_sum]
      cases hc : cOther
      · left
        exact Finset.sum_eq_zero fun t' _ => by rw [hconst t', hc]; simp
      · right
        have h1 : ∀ t', ((PMF.uniformOfFintype (Fin d → (Fin 1 → Bool)) t').toReal) *
            (if fi si t' then (1 : ℝ) else 0) =
            (PMF.uniformOfFintype (Fin d → (Fin 1 → Bool)) t').toReal := fun t' => by
          rw [hconst t', hc]; simp
        simp_rw [h1, sum_toReal]
    rw [normalizedRow_eq_ite]
    dsimp only
    rw [ite_eq_left hp01]
  let sgn : (Fin d → Bool) → ℝ := fun x =>
    if 0 ≤ ∑ ti, (ν ti).toReal * normalizedRow fi (PMF.uniformOfFintype _) (e.symm x) ti
    then 1 else -1
  let P : (Fin d → Bool) → ℝ := fun x =>
    if x = fun _ => false then 0 else ((2 : ℝ) ^ d)⁻¹ * sgn x * boolSign cOther
  let Q : (Fin d → Bool) → ℝ := fun y => (ν (e.symm y)).toReal
  have heq : oneWayDiscDist (normalizedRow fi (PMF.uniformOfFintype _))
        (PMF.uniformOfFintype _) ν =
      ∑ x, ∑ y, P x * hadamardMatrix d x y * Q y := by
    rw [oneWayDiscDist_eq_sum]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = fun _ => false
    · have hzero : ∀ ti, normalizedRow fi (PMF.uniformOfFintype _) (e.symm x) ti = 0 :=
        fun ti => hrow_zero (by simpa using hx) ti
      simp_rw [hzero]
      simp [P, hx]
    · have hr := (hrow_nonzero (si := e.symm x) (by simpa using hx)).2
      have hu : (PMF.uniformOfFintype (Fin d → (Fin 1 → Bool)) (e.symm x)).toReal =
          ((2 : ℝ) ^ d)⁻¹ := by
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
      rw [hu]
      have habs :
          |∑ ti, (ν ti).toReal * normalizedRow fi (PMF.uniformOfFintype _) (e.symm x) ti| =
          sgn x * ∑ ti, (ν ti).toReal *
            normalizedRow fi (PMF.uniformOfFintype _) (e.symm x) ti := by
        dsimp only [sgn]
        split_ifs with hnn
        · rw [one_mul, abs_of_nonneg hnn]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
      rw [habs, ← mul_assoc, ← Equiv.sum_comp e.symm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hr (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
      dsimp only [P, Q]
      rw [ite_eq_right hx]
      ring
  have hP2 : Real.sqrt (∑ x, P x ^ 2) ≤ (2 : ℝ) ^ (-(d : ℝ) / 2) := by
    have hsumP : ∑ x : Fin d → Bool, P x ^ 2 ≤ ((2 : ℝ) ^ d)⁻¹ := by
      have hterm (x : Fin d → Bool) : P x ^ 2 ≤ (((2 : ℝ) ^ d)⁻¹) ^ 2 := by
        dsimp only [P]
        split_ifs
        · simp only [sq, zero_mul]; positivity
        · have hs2 : sgn x ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          have hb2 : boolSign cOther ^ 2 = 1 := by cases cOther <;> simp
          exact le_of_eq <| calc (((2 : ℝ) ^ d)⁻¹ * sgn x * boolSign cOther) ^ 2
              = (((2 : ℝ) ^ d)⁻¹) ^ 2 * sgn x ^ 2 * boolSign cOther ^ 2 := by ring
            _ = (((2 : ℝ) ^ d)⁻¹) ^ 2 := by rw [hs2, hb2, mul_one, mul_one]
      calc ∑ x : Fin d → Bool, P x ^ 2
          ≤ ∑ _x : Fin d → Bool, (((2 : ℝ) ^ d)⁻¹) ^ 2 := Finset.sum_le_sum fun x _ => hterm x
        _ = (2 : ℝ) ^ d * (((2 : ℝ) ^ d)⁻¹) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp [Fintype.card_pi, Fintype.card_bool]
        _ = ((2 : ℝ) ^ d)⁻¹ := by field_simp
    calc Real.sqrt (∑ x, P x ^ 2)
        ≤ Real.sqrt (((2 : ℝ) ^ d)⁻¹) := Real.sqrt_le_sqrt hsumP
      _ = (2 : ℝ) ^ (-(d : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_neg (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_one_div]
  have hQ2 : Real.sqrt (∑ y, Q y ^ 2) ≤ (2 : ℝ) ^ (-minEntropy ν / 2) := by
    have hsumQ : ∑ y, Q y ^ 2 ≤ (2 : ℝ) ^ (-minEntropy ν) := by
      dsimp only [Q]
      rw [Equiv.sum_comp e.symm fun ti => (ν ti).toReal ^ 2]
      exact sum_toReal_sq_le_rpow_neg_minEntropy ν
    calc Real.sqrt (∑ y, Q y ^ 2)
        ≤ Real.sqrt ((2 : ℝ) ^ (-minEntropy ν)) := Real.sqrt_le_sqrt hsumQ
      _ = (2 : ℝ) ^ (-minEntropy ν / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
  have hdisc_nn : 0 ≤ oneWayDiscDist (normalizedRow fi (PMF.uniformOfFintype _))
      (PMF.uniformOfFintype _) ν :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  calc oneWayDiscDist (normalizedRow fi (PMF.uniformOfFintype _)) (PMF.uniformOfFintype _) ν
      = |∑ x, ∑ y, P x * hadamardMatrix d x y * Q y| := by rw [← heq, abs_of_nonneg hdisc_nn]
    _ ≤ Real.sqrt (∑ x, P x ^ 2) * Real.sqrt (∑ y, Q y ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) :=
        fact_hadamard d P Q
    _ ≤ (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (-minEntropy ν / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hP2 hQ2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (-minEntropy ν / 2) := by
        have hcancel : (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        calc (2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ (-minEntropy ν / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)
            = ((2 : ℝ) ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) *
                (2 : ℝ) ^ (-minEntropy ν / 2) := by ring
          _ = (2 : ℝ) ^ (-minEntropy ν / 2) := by rw [hcancel, one_mul]

/-- **Lemma (`lem:ip_hard`, `main.tex:1257-1284`)**: for every epoch `i` and ANY distributions
`μSOther, μTOther` on the other epochs, every slice of `ipGMP` is balanced (except on the single
all-zero query `si = 0`, probability `2^{-epochSize i}`) and has `C`-bit one-way discrepancy at
most `2^{-(epochSize i - C) / 2}`. Hence `ipGMP` satisfies `IsHardAtEpoch` with `g_i = 1` whenever
both bounds are `≤ δ_err`. -/
theorem lem_ip_hard {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} (i : Fin ℓ)
    (μSOther μTOther : PMF (OtherEpochs epochSize 1 i))
    {β δ_err : ℝ} {C : ℕ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hbal_bd : (2 : ℝ) ^ (-(epochSize i : ℝ)) ≤ δ_err)
    (hdisc_bd : (2 : ℝ) ^ (-(((epochSize i : ℝ) - (C : ℝ)) / 2)) ≤ δ_err) :
    IsHardAtEpoch (ipGMP (epochSize := epochSize)) i
      (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) μSOther μTOther 1 β δ_err C := by
  classical
  have hall_good : ∀ sO tO : OtherEpochs epochSize 1 i,
      IsGoodSlice (ipGMP (epochSize := epochSize)) i
        (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) β δ_err C sO tO := by
    intro sO tO
    set d := epochSize i
    let cOther' : Bool := decide
      ((∑ j : Fin ℓ, if h : j = i then 0 else
        (ipBool (fun k => sO ⟨j, h⟩ k 0) (fun k => tO ⟨j, h⟩ k 0)).toNat) % 2 = 1)
    have hslice_eq : epochSlice (ipGMP (epochSize := epochSize)) i sO tO =
        fun si ti => xor (ipBool (fun j => si j 0) (fun j => ti j 0)) cOther' := by
      funext si ti
      rw [epochSlice_apply]
      dsimp only [ipGMP, cOther']
      have hsplit : ∑ j : Fin ℓ,
            (ipBool (fun k => mergeEpoch i si sO j k 0)
              (fun k => mergeEpoch i ti tO j k 0)).toNat =
          (ipBool (fun k => si k 0) (fun k => ti k 0)).toNat +
          ∑ j : Fin ℓ, if h : j = i then 0 else
            (ipBool (fun k => sO ⟨j, h⟩ k 0) (fun k => tO ⟨j, h⟩ k 0)).toNat := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [mergeEpoch_self, ↓reduceDIte, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [mergeEpoch_ne hne, hne]
      rw [hsplit]
      set m := ∑ j : Fin ℓ, if h : j = i then 0 else
        (ipBool (fun k => sO ⟨j, h⟩ k 0) (fun k => tO ⟨j, h⟩ k 0)).toNat
      cases ipBool (fun k => si k 0) (fun k => ti k 0) <;>
        by_cases hp : m % 2 = 1 <;> simp [hp] <;> omega
    rw [isGoodSlice_iff, hslice_eq]
    set fi : (Fin d → (Fin 1 → Bool)) → (Fin d → (Fin 1 → Bool)) → Bool :=
      fun si ti => xor (ipBool (fun j => si j 0) (fun j => ti j 0)) cOther'
    constructor
    · -- Balancedness: only `si = fun _ _ => false` can fail `|meanSign| ≤ (1 - β) / (1 + β)`.
      let zeroSi : Fin d → (Fin 1 → Bool) := fun _ _ => false
      have hsub : {si : Fin d → (Fin 1 → Bool) |
          (1 - β) / (1 + β) < |meanSign fi (PMF.uniformOfFintype _) si|} ⊆ {zeroSi} := by
        intro si hsi
        by_contra hne
        have hne' : (fun j => si j 0) ≠ fun _ => false := by
          intro hfun
          apply hne
          funext j k; fin_cases k; exact congrFun hfun j
        have hS_ne : (Finset.univ.filter fun j : Fin d => si j 0 = true) ≠ ∅ := by
          intro hemp
          apply hne'
          funext j
          by_cases hj : si j 0 = true
          · have hmem : j ∈ Finset.univ.filter (fun j : Fin d => si j 0 = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            rw [hemp] at hmem; exact absurd hmem (Finset.notMem_empty j)
          · exact Bool.eq_false_iff.mpr hj
        have hmean0 : meanSign fi (PMF.uniformOfFintype _) si = 0 := by
          rw [meanSign_eq_sum]
          let e : (Fin d → (Fin 1 → Bool)) ≃ (Fin d → Bool) :=
            { toFun := fun x j => x j 0
              invFun := fun y j _ => y j
              left_inv := fun x => by funext j k; fin_cases k; rfl
              right_inv := fun y => rfl }
          have hcard : (Fintype.card (Fin d → (Fin 1 → Bool)) : ℝ) = (2 : ℝ) ^ d := by
            simp [Fintype.card_pi, Fintype.card_bool]
          have hxor (a b : Bool) : boolSign (xor a b) = -boolSign a * boolSign b := by
            cases a <;> cases b <;> simp
          have hterm (ti : Fin d → (Fin 1 → Bool)) :
              (PMF.uniformOfFintype (Fin d → (Fin 1 → Bool)) ti).toReal * boolSign (fi si ti) =
                ((2 : ℝ) ^ d)⁻¹ * boolSign cOther' * hadamardMatrix d (e si) (e ti) := by
            rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
            dsimp only [fi]
            change ((2 : ℝ) ^ d)⁻¹ * boolSign (xor (ipBool (e si) (e ti)) cOther') = _
            rw [hxor, boolSign_ipBool]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hsum0 : ∑ ti : Fin d → (Fin 1 → Bool), hadamardMatrix d (e si) (e ti) = 0 := by
            rw [Equiv.sum_comp e (fun y => hadamardMatrix d (e si) y)]
            dsimp only [hadamardMatrix]
            rw [sum_chi]
            exact ite_eq_right hS_ne
          rw [hsum0, mul_zero]
        change (1 - β) / (1 + β) < |meanSign fi (PMF.uniformOfFintype _) si| at hsi
        rw [hmean0, abs_zero] at hsi
        have hnn : 0 ≤ (1 - β) / (1 + β) := div_nonneg (by linarith) (by linarith)
        linarith
      have hmeas_le : ((PMF.uniformOfFintype (Fin d → (Fin 1 → Bool))).toOuterMeasure
            {si | (1 - β) / (1 + β) < |meanSign fi (PMF.uniformOfFintype _) si|}).toReal ≤
          (2 : ℝ) ^ (-(d : ℝ)) := by
        have hle := (PMF.uniformOfFintype (Fin d → (Fin 1 → Bool))).toOuterMeasure.mono hsub
        have hsing_ne : (PMF.uniformOfFintype (Fin d → (Fin 1 → Bool))).toOuterMeasure {zeroSi} ≠
            ⊤ := by
          rw [PMF.toOuterMeasure_apply_singleton]; exact PMF.apply_ne_top _ _
        have hto : ((PMF.uniformOfFintype (Fin d → (Fin 1 → Bool))).toOuterMeasure
            {si | (1 - β) / (1 + β) < |meanSign fi (PMF.uniformOfFintype _) si|}).toReal ≤
            ((PMF.uniformOfFintype (Fin d → (Fin 1 → Bool))).toOuterMeasure {zeroSi}).toReal :=
          ENNReal.toReal_mono hsing_ne hle
        refine hto.trans_eq ?_
        rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        have hcard : (Fintype.card (Fin d → (Fin 1 → Bool)) : ℝ) = (2 : ℝ) ^ d := by
          simp [Fintype.card_pi, Fintype.card_bool]
        rw [hcard, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      exact hmeas_le.trans hbal_bd
    · -- Low one-way discrepancy via Lindsey's Lemma + Jensen + DORS (`main.tex:1279-1283`).
      rw [oneWayDiscBound_eq_iSup]
      refine ciSup_le fun M => ?_
      have hM_le : oneWayProtocolAdv (normalizedRow fi (PMF.uniformOfFintype _))
            (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) M ≤
          (2 : ℝ) ^ (-(((d : ℝ) - (C : ℝ)) / 2)) := by
        rw [oneWayProtocolAdv_eq_sum_disc]
        set μT := PMF.uniformOfFintype (Fin d → (Fin 1 → Bool))
        set μM := μT.map M
        have hstep1 : ∑ m : Fin (2 ^ C),
              (μM m).toReal * oneWayDiscDist (normalizedRow fi μT)
                (PMF.uniformOfFintype _) (conditionalSnd (μT.map fun t => (M t, t)) m) ≤
            ∑ m : Fin (2 ^ C),
              (μM m).toReal * ((2 : ℝ) ^ (-minEntropy
                (conditionalSnd (μT.map fun t => (M t, t)) m))) ^ ((1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 := oneWayDiscDist_ip_slice_le cOther'
            (conditionalSnd (μT.map fun t => (M t, t)) m)
          rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
        have hjensen := sum_mul_rpow_le_rpow_sum μM
          (fun m => (2 : ℝ) ^ (-minEntropy (conditionalSnd (μT.map fun t => (M t, t)) m)))
          (fun _ => by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        have havg_eq : ∑ m : Fin (2 ^ C),
              (μM m).toReal *
                (2 : ℝ) ^ (-minEntropy (conditionalSnd (μT.map fun t => (M t, t)) m)) =
            (2 : ℝ) ^ (-avgMinEntropy (μT.map fun t => (M t, t))) := by
          have hfst : (μT.map fun t => (M t, t)).map Prod.fst = μM := by
            rw [PMF.map_comp]; rfl
          rw [avgMinEntropy_eq_neg_logb, neg_neg,
            Real.rpow_logb (by norm_num) (by norm_num) (avgGuessProb_pos _),
            avgGuessProb_eq_sum, hfst]
        have hdors : (d : ℝ) - (C : ℝ) ≤ avgMinEntropy (μT.map fun t => (M t, t)) := by
          have hd1 := lem_dors (μT.map fun t => (M t, t)) (lam := (C : ℝ)) (by
            rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast])
          have hsnd : (μT.map fun t => (M t, t)).map Prod.snd = μT := by
            rw [PMF.map_comp]; exact PMF.map_id μT
          rw [hsnd] at hd1
          have hminT : minEntropy μT = (d : ℝ) := by
            rw [minEntropy_uniformOfFintype]
            have hcard : (Fintype.card (Fin d → (Fin 1 → Bool)) : ℝ) = (2 : ℝ) ^ d := by
              simp [Fintype.card_pi, Fintype.card_bool]
            rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          linarith
        calc ∑ m : Fin (2 ^ C), (μM m).toReal * oneWayDiscDist (normalizedRow fi μT)
                (PMF.uniformOfFintype _) (conditionalSnd (μT.map fun t => (M t, t)) m)
            ≤ ∑ m : Fin (2 ^ C), (μM m).toReal *
                ((2 : ℝ) ^ (-minEntropy
                  (conditionalSnd (μT.map fun t => (M t, t)) m))) ^ ((1 / 2 : ℝ)) := hstep1
          _ ≤ (∑ m : Fin (2 ^ C), (μM m).toReal *
                (2 : ℝ) ^ (-minEntropy
                  (conditionalSnd (μT.map fun t => (M t, t)) m))) ^ ((1 / 2 : ℝ)) := hjensen
          _ = ((2 : ℝ) ^ (-avgMinEntropy (μT.map fun t => (M t, t)))) ^ ((1 / 2 : ℝ)) := by
              rw [havg_eq]
          _ = (2 : ℝ) ^ (-avgMinEntropy (μT.map fun t => (M t, t)) / 2) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
          _ ≤ (2 : ℝ) ^ (-(((d : ℝ) - (C : ℝ)) / 2)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact hM_le.trans hdisc_bd
  rw [isHardAtEpoch_iff]
  have huniv : {p : OtherEpochs epochSize 1 i × OtherEpochs epochSize 1 i |
      IsGoodSlice (ipGMP (epochSize := epochSize)) i
        (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) β δ_err C p.1 p.2} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p => hall_good p.1 p.2
  rw [huniv, PMF.toOuterMeasure_apply]
  simp only [Set.indicator_univ]
  rw [PMF.tsum_coe, ENNReal.toReal_one]

/-! ### Sherstov's Pattern Matrix Lifting (`lem:pattern_matrix`, `main.tex:1299-1312`) -/

/-- Inner index-XOR gadget `g((j, b), x) = b ⊕ x_j` (`main.tex:1300`). -/
@[expose] def patternGadget {k : ℕ} (σ : Fin k × Bool) (x : Fin k → Bool) : Bool :=
  xor σ.2 (x σ.1)

/-- Sherstov's `(n, k)`-pattern matrix for `ψ : (Fin n → Bool) → ℝ` (`main.tex:1302-1307`). -/
@[expose] def patternMatrix {n k : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Fin k × Bool) (Fin n → Fin k → Bool) ℝ :=
  fun ς X => ψ (fun i => patternGadget (ς i) (X i))

/-- Normalized Fourier spectral maximum `max_{S ⊆ [n]} |ψ̂(S)| · k^{-|S| / 2}`. -/
@[expose] noncomputable def patternMaxSpectral {n k : ℕ} (ψ : (Fin n → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun S : Finset (Fin n) =>
    |fourierCoeff ψ S| * (k : ℝ) ^ (-(S.card : ℝ) / 2)

private theorem patternMaxSpectral_nonneg {n k : ℕ} (ψ : (Fin n → Bool) → ℝ) :
    0 ≤ patternMaxSpectral (k := k) ψ := by
  have h0 : |fourierCoeff ψ ∅| * (k : ℝ) ^ (-((∅ : Finset (Fin n)).card : ℝ) / 2) ≤
      patternMaxSpectral (k := k) ψ :=
    Finset.le_sup' (f := fun S : Finset (Fin n) =>
      |fourierCoeff ψ S| * (k : ℝ) ^ (-(S.card : ℝ) / 2)) (Finset.mem_univ ∅)
  exact le_trans (mul_nonneg (abs_nonneg _) (by positivity)) h0

/-- Finite-dimensional Bessel inequality for an orthogonal family of nonzero real vectors. -/
private theorem bessel_orthogonal {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq ι]
    (v : ι → X → ℝ) (nrm : ι → ℝ) (hnrm : ∀ a, 0 < nrm a)
    (horth : ∀ a b, ∑ x, v a x * v b x = if a = b then nrm a else 0) (p : X → ℝ) :
    ∑ a : ι, (∑ x, p x * v a x) ^ 2 / nrm a ≤ ∑ x, p x ^ 2 := by
  let coeff : ι → ℝ := fun a => (∑ y, p y * v a y) / nrm a
  have hnn : 0 ≤ ∑ x : X, (p x - ∑ a : ι, coeff a * v a x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ x : X, (p x - ∑ a : ι, coeff a * v a x) ^ 2 =
      (∑ x, p x ^ 2) - ∑ a, (∑ y, p y * v a y) ^ 2 / nrm a := by
    have hsq : ∀ x : X, (p x - ∑ a : ι, coeff a * v a x) ^ 2 =
        p x ^ 2 - 2 * ∑ a, coeff a * (p x * v a x) +
          ∑ a, ∑ b, coeff a * coeff b * (v a x * v b x) := fun x => by
      rw [sub_sq, Finset.mul_sum, Finset.mul_sum, sq (∑ a, coeff a * v a x), Finset.sum_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ => by ring
      · refine Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : ∑ x : X, ∑ a : ι, coeff a * (p x * v a x) =
        ∑ a : ι, (∑ y, p y * v a y) ^ 2 / nrm a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum]
        dsimp only [coeff]; ring
    have hquad : ∑ x : X, ∑ a : ι, ∑ b : ι, coeff a * coeff b * (v a x * v b x) =
        ∑ a : ι, (∑ y, p y * v a y) ^ 2 / nrm a := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∑ b : ι, ∑ x : X, coeff a * coeff b * (v a x * v b x) =
          ∑ b : ι, coeff a * coeff b * (if a = b then nrm a else 0) :=
        Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, horth a b]
      rw [hinner]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      dsimp only [coeff]
      have hne : nrm a ≠ 0 := (hnrm a).ne'
      field_simp
    rw [hcross, hquad]; ring
  linarith

private abbrev PatternIdx (n k : ℕ) : Type := Σ S : Finset (Fin n), (S → Fin k)

private def patternLeftVec {n k : ℕ} (idx : PatternIdx n k) (ς : Fin n → Fin k × Bool) : ℝ :=
  if ∀ i : idx.1, (ς i.1).1 = idx.2 i then
    ∏ i : idx.1, (-1 : ℝ) ^ ((ς i.1).2).toNat
  else 0

private def patternRightVec {n k : ℕ} (idx : PatternIdx n k) (X : Fin n → Fin k → Bool) : ℝ :=
  ∏ i : idx.1, (-1 : ℝ) ^ (X i.1 (idx.2 i)).toNat

private theorem patternMatrix_eq_svd {n k : ℕ} (ψ : (Fin n → Bool) → ℝ)
    (ς : Fin n → Fin k × Bool) (X : Fin n → Fin k → Bool) :
    patternMatrix ψ ς X =
      ∑ idx : PatternIdx n k,
        fourierCoeff ψ idx.1 * patternLeftVec idx ς * patternRightVec idx X := by
  dsimp only [patternMatrix]
  rw [← sum_fourierCoeff_mul_chi ψ (fun i => patternGadget (ς i) (X i)), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  let w0 : S → Fin k := fun i => (ς i.1).1
  rw [Finset.sum_eq_single w0]
  · rw [mul_assoc]
    congr 1
    dsimp only [patternLeftVec, patternRightVec, w0]
    rw [ite_eq_left (fun _ => rfl), ← Finset.prod_mul_distrib, chi_eq_prod_univ]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
    have hnot : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ S),
        (if i ∈ S then (-1 : ℝ) ^ (patternGadget (ς i) (X i)).toNat else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by
        rw [ite_eq_right (Finset.mem_filter.mp hi).2]
    rw [hnot, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ite_eq_left i.2]
    dsimp only [patternGadget]
    cases (ς i.1).2 <;> cases X i.1 (ς i.1).1 <;> simp
  · intro w _ hne
    have hnot : ¬ ∀ i : S, (ς i.1).1 = w i := fun h => hne (funext fun i => (h i).symm)
    dsimp only [patternLeftVec]
    rw [ite_eq_right hnot, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ w0) h

private theorem sum_patternLeftVec_mul {n k : ℕ} (hk : 1 ≤ k)
    (idx₁ idx₂ : PatternIdx n k) :
    ∑ ς : Fin n → Fin k × Bool, patternLeftVec idx₁ ς * patternLeftVec idx₂ ς =
      if idx₁ = idx₂ then (2 * (k : ℝ)) ^ n / (k : ℝ) ^ idx₁.1.card else 0 := by
  by_cases hS : idx₁.1 = idx₂.1
  · rcases idx₁ with ⟨S, w₁⟩
    rcases idx₂ with ⟨S', w₂⟩
    dsimp only at hS
    subst hS
    by_cases hw : w₁ = w₂
    · subst hw
      rw [ite_eq_left rfl]
      have hsq (ς : Fin n → Fin k × Bool) :
          patternLeftVec ⟨S, w₁⟩ ς * patternLeftVec ⟨S, w₁⟩ ς =
            if ∀ i : S, (ς i.1).1 = w₁ i then 1 else 0 := by
        dsimp only [patternLeftVec]
        split_ifs
        · rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun i _ => by cases (ς i.1).2 <;> simp
        · simp
      simp_rw [hsq]
      let eFib : {ς : Fin n → Fin k × Bool // ∀ i : S, (ς i.1).1 = w₁ i} ≃
          (S → Bool) × ({i : Fin n // i ∉ S} → Fin k × Bool) :=
        { toFun := fun ς => (fun i => (ς.1 i.1).2, fun i => ς.1 i.1)
          invFun := fun p =>
            ⟨fun i => if hi : i ∈ S then (w₁ ⟨i, hi⟩, p.1 ⟨i, hi⟩) else p.2 ⟨i, hi⟩,
             fun i => by simp [i.2]⟩
          left_inv := fun ς => by
            apply Subtype.ext; funext i
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte]
              exact Prod.ext (ς.2 ⟨i, hi⟩).symm rfl
            · simp [hi]
          right_inv := fun ⟨a, b⟩ => by
            ext i
            · simp [i.2]
            · simp [i.2]
            · simp [i.2] }
      have hsum_card : (∑ ς : Fin n → Fin k × Bool,
            if ∀ i : S, (ς i.1).1 = w₁ i then (1 : ℝ) else 0) =
          (Fintype.card {ς : Fin n → Fin k × Bool // ∀ i : S, (ς i.1).1 = w₁ i} : ℝ) := by
        rw [Finset.sum_boole, Fintype.card_subtype]
      rw [hsum_card, Fintype.card_congr eFib, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
      simp only [Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe]
      have hcomp_card : Fintype.card {i : Fin n // i ∉ S} = Sᶜ.card := by
        rw [Fintype.card_subtype]
        congr 1; ext i; simp
      rw [hcomp_card]
      have hk_pos : (0 : ℝ) < (k : ℝ) ^ S.card := by positivity
      rw [eq_div_iff hk_pos.ne']
      have hsum_c : S.card + Sᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      push_cast
      calc (2 : ℝ) ^ S.card * ((k : ℝ) * 2) ^ Sᶜ.card * (k : ℝ) ^ S.card
          = (2 * (k : ℝ)) ^ S.card * (2 * (k : ℝ)) ^ Sᶜ.card := by
            rw [mul_pow, mul_pow, mul_pow]; ring
        _ = (2 * (k : ℝ)) ^ (S.card + Sᶜ.card) := (pow_add _ _ _).symm
        _ = (2 * (k : ℝ)) ^ n := by rw [hsum_c]
    · have hne : (⟨S, w₁⟩ : PatternIdx n k) ≠ ⟨S, w₂⟩ := fun h => hw (eq_of_heq (Sigma.mk.inj h).2)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun ς _ => ?_
      have hex : ∃ i : S, w₁ i ≠ w₂ i := by
        by_contra hall
        push Not at hall
        exact hw (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      dsimp only [patternLeftVec]
      split_ifs with h1 h2
      · exfalso; exact hi₀ ((h1 i₀).symm.trans (h2 i₀))
      · simp
      · simp
      · simp
  · have hne : idx₁ ≠ idx₂ := fun h => hS (congrArg Sigma.fst h)
    rw [ite_eq_right hne]
    have hex : ∃ i₀ : Fin n, (i₀ ∈ idx₁.1 ∧ i₀ ∉ idx₂.1) ∨ (i₀ ∉ idx₁.1 ∧ i₀ ∈ idx₂.1) := by
      by_contra hall
      push Not at hall
      apply hS
      ext i
      constructor
      · intro h1; exact (hall i).1 h1
      · intro h2; by_contra h1; exact (hall i).2 h1 h2
    obtain ⟨i₀, hi₀⟩ := hex
    let flip : (Fin n → Fin k × Bool) ≃ (Fin n → Fin k × Bool) :=
      { toFun := fun ς => Function.update ς i₀ ((ς i₀).1, !(ς i₀).2)
        invFun := fun ς => Function.update ς i₀ ((ς i₀).1, !(ς i₀).2)
        left_inv := fun ς => by
          funext i
          by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        right_inv := fun ς => by
          funext i
          by_cases h : i = i₀
          · subst h; simp
          · simp [h] }
    have hflip_one (idx : PatternIdx n k) (ς : Fin n → Fin k × Bool) :
        patternLeftVec idx (flip ς) =
          if i₀ ∈ idx.1 then -patternLeftVec idx ς else patternLeftVec idx ς := by
      simp only [patternLeftVec, flip, Equiv.coe_fn_mk]
      have hcond : (∀ i : idx.1, (Function.update ς i₀ ((ς i₀).1, !(ς i₀).2) i.1).1 = idx.2 i) ↔
          (∀ i : idx.1, (ς i.1).1 = idx.2 i) := by
        refine forall_congr' fun i => ?_
        by_cases h : i.1 = i₀ <;> simp [h]
      by_cases hc : ∀ i : idx.1, (ς i.1).1 = idx.2 i
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
        by_cases hm : i₀ ∈ idx.1
        · rw [ite_eq_left hm]
          let j₀ : idx.1 := ⟨i₀, hm⟩
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
          have hrest : ∏ i ∈ Finset.univ.erase j₀,
                (-1 : ℝ) ^ ((Function.update ς i₀ ((ς i₀).1, !(ς i₀).2) i.1).2).toNat =
              ∏ i ∈ Finset.univ.erase j₀, (-1 : ℝ) ^ ((ς i.1).2).toNat := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne' : i.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)
            simp [hne']
          rw [hrest]
          have hhead : (-1 : ℝ) ^ ((Function.update ς i₀ ((ς i₀).1, !(ς i₀).2) j₀.1).2).toNat =
              -((-1 : ℝ) ^ ((ς j₀.1).2).toNat) := by
            dsimp only [j₀]; simp only [Function.update_self]; cases (ς i₀).2 <;> simp
          rw [hhead, neg_mul]
        · rw [ite_eq_right hm]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne' : i.1 ≠ i₀ := fun h => hm (h ▸ i.2)
          simp [hne']
      · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]
        split_ifs <;> simp
    have hneg : ∀ ς, patternLeftVec idx₁ (flip ς) * patternLeftVec idx₂ (flip ς) =
        -(patternLeftVec idx₁ ς * patternLeftVec idx₂ ς) := fun ς => by
      rw [hflip_one idx₁ ς, hflip_one idx₂ ς]
      rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hsum_eq : ∑ ς, patternLeftVec idx₁ ς * patternLeftVec idx₂ ς =
        ∑ ς, patternLeftVec idx₁ (flip ς) * patternLeftVec idx₂ (flip ς) :=
      (Equiv.sum_comp flip fun ς => patternLeftVec idx₁ ς * patternLeftVec idx₂ ς).symm
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    linarith

private theorem sum_patternRightVec_mul {n k : ℕ} (idx₁ idx₂ : PatternIdx n k) :
    ∑ X : Fin n → Fin k → Bool, patternRightVec idx₁ X * patternRightVec idx₂ X =
      if idx₁ = idx₂ then (2 : ℝ) ^ (k * n) else 0 := by
  let supp : PatternIdx n k → Finset (Fin n × Fin k) := fun idx =>
    Finset.univ.image fun i : idx.1 => (i.1, idx.2 i)
  have hsupp_inj : Function.Injective supp := by
    intro ⟨S₁, w₁⟩ ⟨S₂, w₂⟩ heq
    have hS : S₁ = S₂ := by
      ext i
      constructor
      · intro hi
        have hmem : (i, w₁ ⟨i, hi⟩) ∈ supp ⟨S₁, w₁⟩ :=
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
        rw [heq] at hmem
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
        have : j.1 = i := congrArg Prod.fst hj
        exact this ▸ j.2
      · intro hi
        have hmem : (i, w₂ ⟨i, hi⟩) ∈ supp ⟨S₂, w₂⟩ :=
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
        rw [← heq] at hmem
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
        have : j.1 = i := congrArg Prod.fst hj
        exact this ▸ j.2
    subst hS
    congr 1
    funext i
    have hmem : (i.1, w₁ i) ∈ supp ⟨S₁, w₁⟩ := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [heq] at hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    have hji : j = i := Subtype.ext (congrArg Prod.fst hj)
    subst hji
    exact (congrArg Prod.snd hj).symm
  have hchi (idx : PatternIdx n k) (X : Fin n → Fin k → Bool) :
      patternRightVec idx X = chi ℝ (supp idx) (Function.uncurry X) := by
    dsimp only [patternRightVec]
    rw [chi_eq_prod_univ, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ supp idx)]
    have hnot : ∏ p ∈ Finset.univ.filter (· ∉ supp idx),
        (if p ∈ supp idx then (-1 : ℝ) ^ (Function.uncurry X p).toNat else 1) = 1 :=
      Finset.prod_eq_one fun p hp => by rw [ite_eq_right (Finset.mem_filter.mp hp).2]
    rw [hnot, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    symm
    refine Finset.prod_bij (fun p hp => ⟨p.1, by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact j.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hp₂
      have hj : j₁ = j₂ := Subtype.ext (congrArg Subtype.val heq)
      subst hj; rfl
    · intro j _
      exact ⟨(j.1, idx.2 j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, Subtype.ext rfl⟩
    · intro p hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
      rw [ite_eq_left hp]; rfl
  let eCur : (Fin n × Fin k → Bool) ≃ (Fin n → Fin k → Bool) := Equiv.curry (Fin n) (Fin k) Bool
  have hsum : ∑ X : Fin n → Fin k → Bool, patternRightVec idx₁ X * patternRightVec idx₂ X =
      ∑ Y : Fin n × Fin k → Bool, chi ℝ (supp idx₁) Y * chi ℝ (supp idx₂) Y := by
    rw [← Equiv.sum_comp eCur]
    refine Finset.sum_congr rfl fun Y _ => by
      rw [hchi idx₁ (eCur Y), hchi idx₂ (eCur Y)]
      have hunc : Function.uncurry (eCur Y) = Y := Function.uncurry_curry Y
      rw [hunc]
  rw [hsum]
  simp_rw [chi_mul_chi]
  rw [sum_chi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm n k]
  by_cases h : idx₁ = idx₂
  · subst h; simp
  · have hne : supp idx₁ ≠ supp idx₂ := fun hs => h (hsupp_inj hs)
    have hsd : symmDiff (supp idx₁) (supp idx₂) ≠ ∅ := fun hs =>
      hne (symmDiff_eq_bot.mp hs)
    simp [h, hsd]

/-- Bilinear form bound for Sherstov's pattern matrix via exact SVD + Bessel's inequality. -/
private theorem abs_sum_mul_patternMatrix_le {n k : ℕ} (hk : 1 ≤ k)
    (ψ : (Fin n → Bool) → ℝ) (p : (Fin n → Fin k × Bool) → ℝ)
    (q : (Fin n → Fin k → Bool) → ℝ) :
    |∑ ς, ∑ X, p ς * patternMatrix (k := k) ψ ς X * q X| ≤
      Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) * patternMaxSpectral (k := k) ψ *
        Real.sqrt (∑ ς, p ς ^ 2) * Real.sqrt (∑ X, q X ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let nrmL : PatternIdx n k → ℝ := fun idx => (2 * (k : ℝ)) ^ n / (k : ℝ) ^ idx.1.card
  let nrmR : PatternIdx n k → ℝ := fun _ => (2 : ℝ) ^ (k * n)
  let σmax : ℝ :=
    Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) * patternMaxSpectral (k := k) ψ
  have hσ_nn : 0 ≤ σmax := mul_nonneg (Real.sqrt_nonneg _) (patternMaxSpectral_nonneg ψ)
  have hdecomp : ∑ ς, ∑ X, p ς * patternMatrix (k := k) ψ ς X * q X =
      ∑ idx : PatternIdx n k,
        fourierCoeff ψ idx.1 * (∑ ς, p ς * patternLeftVec idx ς) *
          (∑ X, q X * patternRightVec idx X) := by
    have h1 : ∀ ς X, p ς * patternMatrix (k := k) ψ ς X * q X =
        ∑ idx : PatternIdx n k,
          fourierCoeff ψ idx.1 * (p ς * patternLeftVec idx ς) *
            (q X * patternRightVec idx X) := fun ς X => by
      rw [patternMatrix_eq_svd, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : ∀ X, ∑ ς, ∑ idx : PatternIdx n k,
          fourierCoeff ψ idx.1 * (p ς * patternLeftVec idx ς) * (q X * patternRightVec idx X) =
        ∑ idx : PatternIdx n k,
          fourierCoeff ψ idx.1 * (∑ ς, p ς * patternLeftVec idx ς) *
            (q X * patternRightVec idx X) := fun X => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx _ => by
        rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => (Finset.mul_sum _ _ _).symm
  have hterm_le (idx : PatternIdx n k) :
      |fourierCoeff ψ idx.1 * (∑ ς, p ς * patternLeftVec idx ς) *
          (∑ X, q X * patternRightVec idx X)| ≤
      σmax * (|∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx) *
        (|∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx))) := by
    have hLpos : 0 < Real.sqrt (nrmL idx) := Real.sqrt_pos.mpr (by dsimp only [nrmL]; positivity)
    have hRpos : 0 < Real.sqrt (nrmR idx) := Real.sqrt_pos.mpr (by dsimp only [nrmR]; positivity)
    have hfac : |fourierCoeff ψ idx.1| * Real.sqrt (nrmL idx) * Real.sqrt (nrmR idx) ≤ σmax := by
      have hspec : |fourierCoeff ψ idx.1| * (k : ℝ) ^ (-(idx.1.card : ℝ) / 2) ≤
          patternMaxSpectral (k := k) ψ :=
        Finset.le_sup' (f := fun S : Finset (Fin n) =>
          |fourierCoeff ψ S| * (k : ℝ) ^ (-(S.card : ℝ) / 2)) (Finset.mem_univ idx.1)
      have hsq_eq : Real.sqrt (nrmL idx) * Real.sqrt (nrmR idx) =
          Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) *
            (k : ℝ) ^ (-(idx.1.card : ℝ) / 2) := by
        dsimp only [nrmL, nrmR]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
        have hkpow : Real.sqrt ((k : ℝ) ^ idx.1.card) = ((k : ℝ) ^ (-(idx.1.card : ℝ) / 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (k : ℝ) idx.1.card,
            ← Real.rpow_mul hk_pos.le, ← Real.rpow_neg hk_pos.le]
          congr 1; ring
        rw [hkpow, div_inv_eq_mul]; ring
      calc |fourierCoeff ψ idx.1| * Real.sqrt (nrmL idx) * Real.sqrt (nrmR idx)
          = Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) *
              (|fourierCoeff ψ idx.1| * (k : ℝ) ^ (-(idx.1.card : ℝ) / 2)) := by
            rw [mul_assoc, hsq_eq]; ring
        _ ≤ σmax := mul_le_mul_of_nonneg_left hspec (Real.sqrt_nonneg _)
    rw [abs_mul, abs_mul]
    have hid : |fourierCoeff ψ idx.1| * |∑ ς, p ς * patternLeftVec idx ς| *
          |∑ X, q X * patternRightVec idx X| =
        (|fourierCoeff ψ idx.1| * Real.sqrt (nrmL idx) * Real.sqrt (nrmR idx)) *
          (|∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx) *
            (|∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx))) := by
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right hfac (by positivity)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (PatternIdx n k))
    (fun idx => |∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx))
    (fun idx => |∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx))
  have hbL : ∑ idx : PatternIdx n k,
        (|∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx)) ^ 2 ≤
      ∑ ς, p ς ^ 2 := by
    have heq : ∀ idx : PatternIdx n k,
        (|∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx)) ^ 2 =
          (∑ ς, p ς * patternLeftVec idx ς) ^ 2 / nrmL idx := fun idx => by
      rw [div_pow, sq_abs, Real.sq_sqrt (by dsimp only [nrmL]; positivity)]
    simp_rw [heq]
    exact bessel_orthogonal patternLeftVec nrmL (fun _ => by dsimp only [nrmL]; positivity)
      (sum_patternLeftVec_mul hk) p
  have hbR : ∑ idx : PatternIdx n k,
        (|∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx)) ^ 2 ≤
      ∑ X, q X ^ 2 := by
    have heq : ∀ idx : PatternIdx n k,
        (|∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx)) ^ 2 =
          (∑ X, q X * patternRightVec idx X) ^ 2 / nrmR idx := fun idx => by
      rw [div_pow, sq_abs, Real.sq_sqrt (by dsimp only [nrmR]; positivity)]
    simp_rw [heq]
    exact bessel_orthogonal patternRightVec nrmR (fun _ => by dsimp only [nrmR]; positivity)
      sum_patternRightVec_mul q
  calc |∑ ς, ∑ X, p ς * patternMatrix (k := k) ψ ς X * q X|
      ≤ ∑ idx : PatternIdx n k,
          |fourierCoeff ψ idx.1 * (∑ ς, p ς * patternLeftVec idx ς) *
            (∑ X, q X * patternRightVec idx X)| := by
        rw [hdecomp]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : PatternIdx n k, σmax *
          (|∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx) *
            (|∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx))) :=
        Finset.sum_le_sum fun idx _ => hterm_le idx
    _ = σmax * ∑ idx : PatternIdx n k,
          (|∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx)) *
            (|∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ σmax * (Real.sqrt (∑ idx : PatternIdx n k,
            (|∑ ς, p ς * patternLeftVec idx ς| / Real.sqrt (nrmL idx)) ^ 2) *
          Real.sqrt (∑ idx : PatternIdx n k,
            (|∑ X, q X * patternRightVec idx X| / Real.sqrt (nrmR idx)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hσ_nn
    _ ≤ σmax * (Real.sqrt (∑ ς, p ς ^ 2) * Real.sqrt (∑ X, q X ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hbL) (Real.sqrt_le_sqrt hbR)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hσ_nn
    _ = σmax * Real.sqrt (∑ ς, p ς ^ 2) * Real.sqrt (∑ X, q X ^ 2) := by ring

/-- **Lemma (`lem:pattern_matrix`, Sherstov 2011, `main.tex:1306-1308`)**: the Euclidean spectral
norm of the `(n, k)`-pattern matrix of `ψ` is
`‖patternMatrix ψ‖ = √(2^{k n} · (2 k)^n) · max_{S ⊆ [n]} (|ψ̂(S)| · k^{-|S| / 2})`. -/
theorem lem_pattern_matrix {n k : ℕ} (hk : 1 ≤ k) (ψ : (Fin n → Bool) → ℝ) :
    ‖patternMatrix (k := k) ψ‖ =
      Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) * patternMaxSpectral (k := k) ψ := by
  set M := patternMatrix (k := k) ψ
  set σmax := Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) * patternMaxSpectral (k := k) ψ
  have hσ_nn : 0 ≤ σmax := mul_nonneg (Real.sqrt_nonneg _) (patternMaxSpectral_nonneg ψ)
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hσ_nn fun v => ?_
    set q : (Fin n → Fin k → Bool) → ℝ := v.ofLp
    set u : (Fin n → Fin k × Bool) → ℝ := M.mulVec q
    have hv_norm : ‖v‖ = Real.sqrt (∑ X, q X ^ 2) := by
      simp [EuclideanSpace.norm_eq, q]
    have hu_norm : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M) v‖ =
        Real.sqrt (∑ ς, u ς ^ 2) := by
      simp [EuclideanSpace.norm_eq, u]; rfl
    rw [hu_norm, hv_norm]
    have hbil : ∑ ς, u ς ^ 2 = ∑ ς, ∑ X, u ς * M ς X * q X := by
      refine Finset.sum_congr rfl fun ς _ => by
        dsimp only [u, Matrix.mulVec, dotProduct]
        rw [sq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => by ring
    have hbd := abs_sum_mul_patternMatrix_le hk ψ u q
    rw [← hbil, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hbd
    by_cases hu0 : Real.sqrt (∑ ς, u ς ^ 2) = 0
    · rw [hu0]; exact mul_nonneg hσ_nn (Real.sqrt_nonneg _)
    · have hupos : 0 < Real.sqrt (∑ ς, u ς ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hu0)
      have hsq : Real.sqrt (∑ ς, u ς ^ 2) * Real.sqrt (∑ ς, u ς ^ 2) = ∑ ς, u ς ^ 2 :=
        Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith
  · obtain ⟨Sstar, -, hSstar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun S : Finset (Fin n) => |fourierCoeff ψ S| * (k : ℝ) ^ (-(S.card : ℝ) / 2))
    let wstar : Sstar → Fin k := fun _ => ⟨0, hk⟩
    let idx0 : PatternIdx n k := ⟨Sstar, wstar⟩
    let p : (Fin n → Fin k × Bool) → ℝ := patternLeftVec idx0
    let q : (Fin n → Fin k → Bool) → ℝ := patternRightVec idx0
    have hL : ∑ ς, p ς ^ 2 = (2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card := by
      have h := sum_patternLeftVec_mul hk idx0 idx0
      simpa [p, idx0, sq] using h
    have hR : ∑ X, q X ^ 2 = (2 : ℝ) ^ (k * n) := by
      have h := sum_patternRightVec_mul idx0 idx0
      simpa [q, idx0, sq] using h
    have hform : ∑ ς, ∑ X, p ς * M ς X * q X =
        fourierCoeff ψ Sstar * ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) * (2 : ℝ) ^ (k * n) := by
      have h1 : ∀ ς X, p ς * M ς X * q X =
          ∑ idx : PatternIdx n k,
            fourierCoeff ψ idx.1 * (p ς * patternLeftVec idx ς) *
              (q X * patternRightVec idx X) := fun ς X => by
        dsimp only [M]
        rw [patternMatrix_eq_svd, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hswap : ∀ X, ∑ ς, ∑ idx : PatternIdx n k,
            fourierCoeff ψ idx.1 * (p ς * patternLeftVec idx ς) * (q X * patternRightVec idx X) =
          ∑ idx : PatternIdx n k,
            fourierCoeff ψ idx.1 * (∑ ς, p ς * patternLeftVec idx ς) *
              (q X * patternRightVec idx X) := fun X => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => by rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      have hpull : ∀ idx : PatternIdx n k,
          ∑ X, fourierCoeff ψ idx.1 * (∑ ς, p ς * patternLeftVec idx ς) *
              (q X * patternRightVec idx X) =
          fourierCoeff ψ idx.1 * (∑ ς, p ς * patternLeftVec idx ς) *
            (∑ X, q X * patternRightVec idx X) := fun idx => (Finset.mul_sum _ _ _).symm
      simp_rw [hpull]
      rw [Finset.sum_eq_single idx0]
      · rw [sum_patternLeftVec_mul hk idx0 idx0, sum_patternRightVec_mul idx0 idx0]
        simp [idx0]
      · intro idx _ hne
        rw [sum_patternLeftVec_mul hk idx0 idx, ite_eq_right hne.symm]; simp
      · intro h; exact absurd (Finset.mem_univ idx0) h
    have hop := Matrix.abs_sum_mul_le_l2_opNorm M p q
    rw [hform, hL, hR] at hop
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hLpos : 0 < Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) :=
      Real.sqrt_pos.mpr (by positivity)
    have hRpos : 0 < Real.sqrt ((2 : ℝ) ^ (k * n)) := Real.sqrt_pos.mpr (by positivity)
    have hsq_eq : Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
          Real.sqrt ((2 : ℝ) ^ (k * n)) =
        Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) *
          (k : ℝ) ^ (-(Sstar.card : ℝ) / 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have hkpow : Real.sqrt ((k : ℝ) ^ Sstar.card) = ((k : ℝ) ^ (-(Sstar.card : ℝ) / 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (k : ℝ) Sstar.card,
          ← Real.rpow_mul hk_pos.le, ← Real.rpow_neg hk_pos.le]
        congr 1; ring
      rw [hkpow, div_inv_eq_mul]; ring
    have hlhs : |fourierCoeff ψ Sstar * ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
          (2 : ℝ) ^ (k * n)| =
        σmax * (Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
          Real.sqrt ((2 : ℝ) ^ (k * n))) := by
      rw [abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < (2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k * n))]
      have h1 : (2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card =
          Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
          Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) :=
        (Real.mul_self_sqrt (by positivity)).symm
      have h2 : (2 : ℝ) ^ (k * n) =
          Real.sqrt ((2 : ℝ) ^ (k * n)) * Real.sqrt ((2 : ℝ) ^ (k * n)) :=
        (Real.mul_self_sqrt (by positivity)).symm
      conv_lhs => rw [h1, h2]
      calc |fourierCoeff ψ Sstar| *
              (Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
                Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card)) *
              (Real.sqrt ((2 : ℝ) ^ (k * n)) * Real.sqrt ((2 : ℝ) ^ (k * n)))
          = (|fourierCoeff ψ Sstar| *
              (Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
                Real.sqrt ((2 : ℝ) ^ (k * n)))) *
            (Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
              Real.sqrt ((2 : ℝ) ^ (k * n))) := by ring
        _ = σmax * (Real.sqrt ((2 * (k : ℝ)) ^ n / (k : ℝ) ^ Sstar.card) *
              Real.sqrt ((2 : ℝ) ^ (k * n))) := by
            rw [hsq_eq]; dsimp only [σmax, patternMaxSpectral]; rw [hSstar]; ring
    rw [hlhs] at hop
    nlinarith [mul_pos hLpos hRpos]

/-- **One-way discrepancy bound for Sherstov's pattern matrix (`main.tex:1310-1312`)**:
under the uniform product distribution on `(ς, X)`,
`odisc_C(patternMatrix ψ) ≤ 2^{C/2} · max_{S ⊆ [n]} (|ψ̂(S)| · k^{-|S|/2})`. -/
theorem odisc_pattern_matrix_le {n k : ℕ} [NeZero k] (ψ : (Fin n → Bool) → ℝ) (C : ℕ) :
    oneWayDiscBound (patternMatrix (k := k) ψ)
      (PMF.uniformOfFintype _) (PMF.uniformOfFintype _) C ≤
      (2 : ℝ) ^ ((C : ℝ) / 2) * patternMaxSpectral (k := k) ψ := by
  have hk : 1 ≤ k := NeZero.one_le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set μS := PMF.uniformOfFintype (Fin n → Fin k × Bool)
  set μT := PMF.uniformOfFintype (Fin n → Fin k → Bool)
  have hcardS : (Fintype.card (Fin n → Fin k × Bool) : ℝ) = (2 * (k : ℝ)) ^ n := by
    simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hcardT : (Fintype.card (Fin n → Fin k → Bool) : ℝ) = (2 : ℝ) ^ (k * n) := by
    simp [Fintype.card_pi, Fintype.card_bool, ← pow_mul]
  have hdist (ν : PMF (Fin n → Fin k → Bool)) :
      oneWayDiscDist (patternMatrix (k := k) ψ) μS ν ≤
        (2 : ℝ) ^ (((k * n : ℕ) : ℝ) / 2) * patternMaxSpectral (k := k) ψ *
          ((2 : ℝ) ^ (-minEntropy ν)) ^ ((1 / 2 : ℝ)) := by
    let sgn : (Fin n → Fin k × Bool) → ℝ := fun ς =>
      if 0 ≤ ∑ X, (ν X).toReal * patternMatrix (k := k) ψ ς X then 1 else -1
    let P : (Fin n → Fin k × Bool) → ℝ := fun ς => ((2 * (k : ℝ)) ^ n)⁻¹ * sgn ς
    let Q : (Fin n → Fin k → Bool) → ℝ := fun X => (ν X).toReal
    have heq : oneWayDiscDist (patternMatrix (k := k) ψ) μS ν =
        ∑ ς, ∑ X, P ς * patternMatrix (k := k) ψ ς X * Q X := by
      rw [oneWayDiscDist_eq_sum (patternMatrix (k := k) ψ)]
      refine Finset.sum_congr rfl fun ς _ => ?_
      have hu : (μS ς).toReal = ((2 * (k : ℝ)) ^ n)⁻¹ := by
        dsimp only [μS]
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardS]
      have habs : |∑ X, (ν X).toReal * patternMatrix (k := k) ψ ς X| =
          sgn ς * ∑ X, (ν X).toReal * patternMatrix (k := k) ψ ς X := by
        dsimp only [sgn]; split_ifs with hnn
        · rw [one_mul, abs_of_nonneg hnn]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
      rw [hu, habs, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X _ => by dsimp only [P, Q]; ring
    have hP2 : Real.sqrt (∑ ς, P ς ^ 2) = (Real.sqrt ((2 * (k : ℝ)) ^ n))⁻¹ := by
      have hsum : ∑ ς : Fin n → Fin k × Bool, P ς ^ 2 = ((2 * (k : ℝ)) ^ n)⁻¹ := by
        have h1 : ∀ ς, P ς ^ 2 = (((2 * (k : ℝ)) ^ n)⁻¹) ^ 2 := fun ς => by
          dsimp only [P, sgn]; split_ifs <;> ring
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardS]
        field_simp
      rw [hsum, Real.sqrt_inv]
    have hQ2 : Real.sqrt (∑ X, Q X ^ 2) ≤ ((2 : ℝ) ^ (-minEntropy ν)) ^ ((1 / 2 : ℝ)) := by
      calc Real.sqrt (∑ X, Q X ^ 2)
          ≤ Real.sqrt ((2 : ℝ) ^ (-minEntropy ν)) :=
            Real.sqrt_le_sqrt (sum_toReal_sq_le_rpow_neg_minEntropy ν)
        _ = ((2 : ℝ) ^ (-minEntropy ν)) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow _
    have hnn : 0 ≤ oneWayDiscDist (patternMatrix (k := k) ψ) μS ν :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
    have hop := Matrix.abs_sum_mul_le_l2_opNorm (patternMatrix (k := k) ψ) P Q
    rw [← heq, abs_of_nonneg hnn, lem_pattern_matrix hk ψ, hP2] at hop
    have hcancel : Real.sqrt ((2 : ℝ) ^ (k * n) * (2 * (k : ℝ)) ^ n) *
          patternMaxSpectral (k := k) ψ * (Real.sqrt ((2 * (k : ℝ)) ^ n))⁻¹ =
        (2 : ℝ) ^ (((k * n : ℕ) : ℝ) / 2) * patternMaxSpectral (k := k) ψ := by
      rw [Real.sqrt_mul (by positivity)]
      have hne : Real.sqrt ((2 * (k : ℝ)) ^ n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq2 : Real.sqrt ((2 : ℝ) ^ (k * n)) = (2 : ℝ) ^ (((k * n : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (k * n),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]
      rw [hsq2]; field_simp
    rw [hcancel] at hop
    exact hop.trans (mul_le_mul_of_nonneg_left hQ2
      (mul_nonneg (by positivity) (patternMaxSpectral_nonneg ψ)))
  rw [oneWayDiscBound_eq_iSup (patternMatrix (k := k) ψ)]
  refine ciSup_le fun M => ?_
  rw [oneWayProtocolAdv_eq_sum_disc (patternMatrix (k := k) ψ)]
  set μM := μT.map M
  have hstep1 : ∑ m : Fin (2 ^ C),
        (μM m).toReal * oneWayDiscDist (patternMatrix (k := k) ψ) μS
          (conditionalSnd (μT.map fun t => (M t, t)) m) ≤
      (2 : ℝ) ^ (((k * n : ℕ) : ℝ) / 2) * patternMaxSpectral (k := k) ψ *
        ∑ m : Fin (2 ^ C), (μM m).toReal *
          ((2 : ℝ) ^ (-minEntropy
            (conditionalSnd (μT.map fun t => (M t, t)) m))) ^ ((1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    calc (μM m).toReal * oneWayDiscDist (patternMatrix (k := k) ψ) μS
            (conditionalSnd (μT.map fun t => (M t, t)) m)
        ≤ (μM m).toReal * ((2 : ℝ) ^ (((k * n : ℕ) : ℝ) / 2) * patternMaxSpectral (k := k) ψ *
            ((2 : ℝ) ^ (-minEntropy
              (conditionalSnd (μT.map fun t => (M t, t)) m))) ^ ((1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdist _) ENNReal.toReal_nonneg
      _ = _ := by ring
  have hjensen := sum_mul_rpow_le_rpow_sum μM
    (fun m => (2 : ℝ) ^ (-minEntropy (conditionalSnd (μT.map fun t => (M t, t)) m)))
    (fun _ => by positivity) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have havg_eq : ∑ m : Fin (2 ^ C), (μM m).toReal *
        (2 : ℝ) ^ (-minEntropy (conditionalSnd (μT.map fun t => (M t, t)) m)) =
      (2 : ℝ) ^ (-avgMinEntropy (μT.map fun t => (M t, t))) := by
    have hfst : (μT.map fun t => (M t, t)).map Prod.fst = μM := by rw [PMF.map_comp]; rfl
    rw [avgMinEntropy_eq_neg_logb, neg_neg,
      Real.rpow_logb (by norm_num) (by norm_num) (avgGuessProb_pos _),
      avgGuessProb_eq_sum, hfst]
  have hdors : ((k * n : ℕ) : ℝ) - (C : ℝ) ≤ avgMinEntropy (μT.map fun t => (M t, t)) := by
    have hd1 := lem_dors (μT.map fun t => (M t, t)) (lam := (C : ℝ)) (by
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast])
    have hsnd : (μT.map fun t => (M t, t)).map Prod.snd = μT := by
      rw [PMF.map_comp]; exact PMF.map_id μT
    rw [hsnd] at hd1
    have hminT : minEntropy μT = ((k * n : ℕ) : ℝ) := by
      rw [minEntropy_uniformOfFintype, hcardT, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    linarith
  calc ∑ m : Fin (2 ^ C), (μM m).toReal * oneWayDiscDist (patternMatrix (k := k) ψ) μS
          (conditionalSnd (μT.map fun t => (M t, t)) m)
      ≤ (2 : ℝ) ^ (((k * n : ℕ) : ℝ) / 2) * patternMaxSpectral (k := k) ψ *
          ((2 : ℝ) ^ (-avgMinEntropy (μT.map fun t => (M t, t)))) ^ ((1 / 2 : ℝ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (hjensen.trans_eq (by rw [havg_eq]))
          (mul_nonneg (by positivity) (patternMaxSpectral_nonneg ψ)))
    _ = ((2 : ℝ) ^ (((k * n : ℕ) : ℝ) / 2) *
          (2 : ℝ) ^ (-avgMinEntropy (μT.map fun t => (M t, t)) / 2)) *
          patternMaxSpectral (k := k) ψ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]; ring
    _ = (2 : ℝ) ^ ((((k * n : ℕ) : ℝ) - avgMinEntropy (μT.map fun t => (M t, t))) / 2) *
          patternMaxSpectral (k := k) ψ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
    _ ≤ (2 : ℝ) ^ ((C : ℝ) / 2) * patternMaxSpectral (k := k) ψ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          (patternMaxSpectral_nonneg ψ)

end Papers.arxiv_2510_17717
