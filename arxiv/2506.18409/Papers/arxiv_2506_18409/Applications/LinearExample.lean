module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "On the Maximization of Real
   Sequences", arXiv:2506.18409 (v2), https://arxiv.org/abs/2506.18409v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18409.Applications.LinearSystems

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Discrete-Time Dynamical Systems: Jordan-Type Example and Lyapunov Family

This module formalizes the parametric matrix family of Subsection 4.5.2 (and the accompanying
non-constant witness for Subsection 4.5.3) of Assalé Adjé, *On the Maximization of Real
Sequences* (`arXiv:2506.18409v2`), analyzing the `d × d` Jordan-corner linear system
`A_λ = λ I + U` and diagonal Lyapunov matrices `P_q`.

## Main declarations

* `Papers.arxiv_2506_18409.jordanCornerMat`, `linearExampleMat`, `pqMat` — the `d × d` Jordan-type
  example `A_λ = λ I + U` and diagonal Lyapunov candidates `P_q`.
* `Papers.arxiv_2506_18409.jordanCornerMat_sq_eq_zero`, `linearExampleMat_pow`,
  `l2_opNorm_sq_linearExampleMat_pow` — exact closed forms for `A_λ ^ k` and
  `‖(A_λ ^ k).toEuclideanCLM‖ ^ 2`.
* `Papers.arxiv_2506_18409.pqMat_posDef`, `pqMat_posDef_and_eigenvalues`,
  `isDiscreteLyapunovSol_pqMat`, `det_pqMat_sub_linearExampleMat`,
  `isDiscreteLyapunovSol_pqMat_iff`, `posDefOpNorm_sq_pqMat` —
  Lyapunov cone membership (`iff`), determinant identity, extremal eigenvalues, and exact weighted
  operator norm formula for `P_q`.
* `Papers.arxiv_2506_18409.linearExample_lyapunov_fuFun`,
  `abs_le_posDefOpNorm_linearExampleMat`, `lyapunov_gammaZeroDec_nonconstant_witness` —
  closed-form `fuFunReal` evaluation, spectral lower bound on `posDefOpNorm`, and non-constant
  strictly decreasing Lyapunov sequence witness for `lyapunov_gammaZeroDec`.

## Source correspondence

* Subsection 4.5.2 (Numerical example) — `jordanCornerMat`, `linearExampleMat`,
  `jordanCornerMat_sq_eq_zero`, `linearExampleMat_pow`, `l2_opNorm_sq_linearExampleMat_pow`,
  `pqMat`, `pqMat_posDef`, `pqMat_posDef_and_eigenvalues`, `isDiscreteLyapunovSol_pqMat`,
  `det_pqMat_sub_linearExampleMat`, `isDiscreteLyapunovSol_pqMat_iff`, `posDefOpNorm_sq_pqMat`,
  `linearExample_lyapunov_fuFun`.
* Subsection 4.5.3 (Going beyond) — `abs_le_posDefOpNorm_linearExampleMat`,
  `lyapunov_gammaZeroDec_nonconstant_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2506_18409

noncomputable section

open scoped Matrix RealInnerProductSpace

/-! ### 4.5.2 Numerical example `A_λ` and diagonal Lyapunov family `P_q` -/

/-- Upper-right corner matrix `U` of size `d × d` with `U_{0, d-1} = 1` and `0` elsewhere. -/
def jordanCornerMat (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = d - 1 then 1 else 0

/-- Definition lemma for `jordanCornerMat`. -/
theorem jordanCornerMat_def (d : ℕ) :
    jordanCornerMat d = Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = d - 1 then 1 else 0 :=
  rfl

/-- Entry formula for `jordanCornerMat`. -/
@[simp, grind =]
theorem jordanCornerMat_apply (d : ℕ) (i j : Fin d) :
    jordanCornerMat d i j = if i.1 = 0 ∧ j.1 = d - 1 then 1 else 0 :=
  rfl

/-- Example matrix `A_λ = λ I + U` of size `d × d`. -/
def linearExampleMat (d : ℕ) (l : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  l • 1 + jordanCornerMat d

/-- Definition lemma for `linearExampleMat`. -/
theorem linearExampleMat_def (d : ℕ) (l : ℝ) :
    linearExampleMat d l = l • 1 + jordanCornerMat d :=
  rfl

/-- Entry formula for `linearExampleMat`. -/
@[simp, grind =]
theorem linearExampleMat_apply (d : ℕ) (l : ℝ) (i j : Fin d) :
    linearExampleMat d l i j =
      (if i = j then l else 0) + (if i.1 = 0 ∧ j.1 = d - 1 then 1 else 0) := by
  simp [linearExampleMat_def, Matrix.one_apply]

/-- For `d ≥ 2`, `(jordanCornerMat d) ^ 2 = 0`. -/
theorem jordanCornerMat_sq_eq_zero {d : ℕ} (hd : 2 ≤ d) : jordanCornerMat d ^ 2 = 0 := by
  rw [sq]
  ext i j
  simp only [Matrix.mul_apply, jordanCornerMat_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

/-- Explicit power formula for `linearExampleMat d l` when `d ≥ 2`:
`A_λ ^ k = λ ^ k • 1 + (k * λ ^ (k - 1)) • U` for `1 ≤ k`. -/
theorem linearExampleMat_pow {d : ℕ} (hd : 2 ≤ d) (l : ℝ) :
    ∀ {k : ℕ}, 1 ≤ k →
      linearExampleMat d l ^ k =
        l ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) + ((k : ℝ) * l ^ (k - 1)) • jordanCornerMat d := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp [linearExampleMat_def]
  | succ m ih =>
    have hm : 1 ≤ m + 1 := by omega
    rw [pow_succ, ih hm, linearExampleMat_def]
    have hsq : jordanCornerMat d * jordanCornerMat d = 0 := by
      simpa only [sq] using jordanCornerMat_sq_eq_zero hd
    have h1 : (m + 1 + 1 : ℕ) - 1 = m + 1 := by omega
    have hp1 : l ^ (m + 1) * l = l ^ (m + 1 + 1) := (pow_succ l (m + 1)).symm
    have hp2 : l * (((m + 1 : ℕ) : ℝ) * l ^ ((m + 1) - 1)) + l ^ (m + 1) =
        (((m + 1 + 1 : ℕ) : ℝ) * l ^ (m + 1)) := by
      have hm_eq : ((m + 1) - 1) + 1 = m + 1 := by omega
      push_cast
      calc l * (((m : ℝ) + 1) * l ^ ((m + 1) - 1)) + l ^ (m + 1)
          = ((m : ℝ) + 1) * (l ^ ((m + 1) - 1) * l) + l ^ (m + 1) := by ring
        _ = ((m : ℝ) + 1) * l ^ (m + 1) + l ^ (m + 1) := by rw [← pow_succ, hm_eq]
        _ = ((m : ℝ) + 1 + 1) * l ^ (m + 1) := by ring
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hsq, smul_zero, add_zero]
    rw [smul_add, smul_smul, smul_smul, mul_comm l (l ^ (m + 1)), hp1, h1, add_assoc, ← add_smul,
      hp2]

/-- Core `2 × 2` symmetric spectral-norm lemma for `(a u + b v)^2 + a^2 v^2`:
the maximum over `u^2 + v^2 = 1` equals `a^2 + b^2/2 + |b| √(4a^2 + b^2) / 2`. -/
private theorem two_by_two_jordan_quad_bound (a b : ℝ) :
    let S : ℝ := a ^ 2 + b ^ 2 / 2 + |b| * Real.sqrt (4 * a ^ 2 + b ^ 2) / 2
    a ^ 2 ≤ S ∧
      (∀ u v : ℝ, (a * u + b * v) ^ 2 + a ^ 2 * v ^ 2 ≤ S * (u ^ 2 + v ^ 2)) ∧
      ∃ u v : ℝ, 0 < u ^ 2 + v ^ 2 ∧
        (a * u + b * v) ^ 2 + a ^ 2 * v ^ 2 = S * (u ^ 2 + v ^ 2) := by
  intro S
  have ha_le_S : a ^ 2 ≤ S := by
    dsimp [S]
    have h1 : 0 ≤ b ^ 2 / 2 := by positivity
    have h2 : 0 ≤ |b| * Real.sqrt (4 * a ^ 2 + b ^ 2) / 2 := by positivity
    linarith
  let r : ℝ := Real.sqrt (4 * a ^ 2 + b ^ 2)
  have hr_sq : r ^ 2 = 4 * a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  let α : ℝ := (b ^ 2 + |b| * r) / 2
  let β : ℝ := (-b ^ 2 + |b| * r) / 2
  have hα_nonneg : 0 ≤ α := by dsimp [α]; positivity
  have hαβ : α * β = a ^ 2 * b ^ 2 := by
    dsimp [α, β]
    calc ((b ^ 2 + |b| * r) / 2) * ((-b ^ 2 + |b| * r) / 2)
        = ((|b| ^ 2) * r ^ 2 - b ^ 4) / 4 := by ring
      _ = (b ^ 2 * (4 * a ^ 2 + b ^ 2) - b ^ 4) / 4 := by rw [sq_abs, hr_sq]
      _ = a ^ 2 * b ^ 2 := by ring
  have hid : ∀ u v : ℝ,
      S * (u ^ 2 + v ^ 2) - ((a * u + b * v) ^ 2 + a ^ 2 * v ^ 2) =
        α * u ^ 2 - 2 * a * b * u * v + β * v ^ 2 := by
    intro u v
    dsimp [S, α, β, r]
    ring
  have hbound : ∀ u v : ℝ, (a * u + b * v) ^ 2 + a ^ 2 * v ^ 2 ≤ S * (u ^ 2 + v ^ 2) := by
    intro u v
    suffices h : 0 ≤ α * u ^ 2 - 2 * a * b * u * v + β * v ^ 2 by
      linarith [hid u v]
    rcases eq_or_lt_of_le hα_nonneg with hα0 | hα_pos
    · have hb0 : b = 0 := by
        have hsum : b ^ 2 + |b| * r = 0 := by dsimp [α] at hα0; linarith
        have hb2 : b ^ 2 ≤ 0 := by
          have hbr : 0 ≤ |b| * r := by positivity
          linarith
        exact sq_eq_zero_iff.mp (le_antisymm hb2 (sq_nonneg b))
      have hβ0 : β = 0 := by simp [β, hb0]
      simp [← hα0, hb0, hβ0]
    · have hmul_nonneg : 0 ≤ α * (α * u ^ 2 - 2 * a * b * u * v + β * v ^ 2) := by
        have hsq : α * (α * u ^ 2 - 2 * a * b * u * v + β * v ^ 2) =
            (α * u - a * b * v) ^ 2 + (α * β - a ^ 2 * b ^ 2) * v ^ 2 := by ring
        rw [hsq, hαβ, sub_self, zero_mul, add_zero]
        exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hmul_nonneg hα_pos
  refine ⟨ha_le_S, hbound, ?_⟩
  by_cases hb0 : b = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    simp [S, hb0]
  · have hα_pos : 0 < α := by
      dsimp [α]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
      have hbr : 0 ≤ |b| * r := by positivity
      linarith
    refine ⟨a * b, α, by positivity, ?_⟩
    have hdiff := hid (a * b) α
    have hvanish : α * (α * (a * b) ^ 2 - 2 * a * b * (a * b) * α + β * α ^ 2) = 0 := by
      calc α * (α * (a * b) ^ 2 - 2 * a * b * (a * b) * α + β * α ^ 2)
          = (α * (a * b) - a * b * α) ^ 2 + (α * β - a ^ 2 * b ^ 2) * α ^ 2 := by ring
        _ = 0 := by rw [hαβ]; ring
    have hzero := (mul_eq_zero.mp hvanish).resolve_left hα_pos.ne'
    linarith

private theorem corner_fin_ne_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    (⟨0, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := fun h ↦ by
  have hv := congrArg Fin.val h
  change 0 = d - 1 at hv
  omega

/-- Helper: exact `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a • 1 + b • jordanCornerMat d)‖ ^ 2`
for `2 ≤ d`. -/
private theorem l2_opNorm_sq_add_jordanCorner {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (a • (1 : Matrix (Fin d) (Fin d) ℝ) + b • jordanCornerMat d)‖ ^ 2 =
      a ^ 2 + b ^ 2 / 2 + |b| * Real.sqrt (4 * a ^ 2 + b ^ 2) / 2 := by
  let M : Matrix (Fin d) (Fin d) ℝ := a • 1 + b • jordanCornerMat d
  let S : ℝ := a ^ 2 + b ^ 2 / 2 + |b| * Real.sqrt (4 * a ^ 2 + b ^ 2) / 2
  obtain ⟨ha_le_S, hbound, u, v, huv_pos, huv_eq⟩ := two_by_two_jordan_quad_bound a b
  have hS_nonneg : 0 ≤ S := (sq_nonneg a).trans ha_le_S
  let i0 : Fin d := ⟨0, by omega⟩
  let iN : Fin d := ⟨d - 1, by omega⟩
  have h0N : i0 ≠ iN := corner_fin_ne_of_two_le hd
  have hmulVec_apply : ∀ (x : Fin d → ℝ) (i : Fin d),
      (M *ᵥ x) i = if i = i0 then a * x i0 + b * x iN else a * x i := by
    intro x i
    rw [Matrix.mulVec, dotProduct]
    have hentry : ∀ j : Fin d, M i j =
        (if i = j then a else 0) + (if i = i0 ∧ j = iN then b else 0) := by
      intro j
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        jordanCornerMat_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hi_iff : i.1 = 0 ↔ i = i0 := (Fin.ext_iff (a := i) (b := i0)).symm
      have hj_iff : j.1 = d - 1 ↔ j = iN := (Fin.ext_iff (a := j) (b := iN)).symm
      simp only [hi_iff, hj_iff]
    simp_rw [hentry, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin d, (if i = j then a else 0) * x j) = a * x i := by simp [ite_mul]
    have h2 : (∑ j : Fin d, (if i = i0 ∧ j = iN then b else 0) * x j) =
        if i = i0 then b * x iN else 0 := by
      by_cases hi : i = i0
      · simp [hi, ite_mul]
      · simp [hi]
    rw [h1, h2]
    split_ifs with hi
    · rw [hi]
    · simp
  have hnorm_sq_expand : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x‖ ^ 2 =
        (a * x i0 + b * x iN) ^ 2 + a ^ 2 * x iN ^ 2 +
          ∑ i ∈ (Finset.univ.erase i0).erase iN, a ^ 2 * x i ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin d, ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x) i‖ ^ 2 =
        if i = i0 then (a * x i0 + b * x iN) ^ 2 else a ^ 2 * x i ^ 2 := by
      intro i
      have hi : (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x) i = (M *ᵥ WithLp.ofLp x) i := rfl
      rw [hi, hmulVec_apply]
      split_ifs <;> simp [Real.norm_eq_abs, mul_pow]
    simp_rw [hcoord]
    have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i0
    have hiN_mem : iN ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h0N.symm, Finset.mem_univ iN⟩
    rw [← Finset.add_sum_erase _ _ hi0_mem]
    simp only [↓reduceIte]
    have herase : ∀ i ∈ Finset.univ.erase i0,
        (if i = i0 then (a * x i0 + b * x iN) ^ 2 else a ^ 2 * x i ^ 2) = a ^ 2 * x i ^ 2 := by
      intro i hi
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_erase.mp hi).1)]
    rw [Finset.sum_congr rfl herase, ← Finset.add_sum_erase _ _ hiN_mem]
    ring
  have hx_sq_expand : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖x‖ ^ 2 = x i0 ^ 2 + x iN ^ 2 + ∑ i ∈ (Finset.univ.erase i0).erase iN, x i ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i0
    have hiN_mem : iN ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h0N.symm, Finset.mem_univ iN⟩
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← Finset.add_sum_erase _ _ hi0_mem, ← Finset.add_sum_erase _ _ hiN_mem]
    ring
  have hub : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ^ 2 ≤ S := by
    have hop : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ≤ Real.sqrt S := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x ↦ ?_
      have hsq : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x‖ ^ 2 ≤
          (Real.sqrt S * ‖x‖) ^ 2 := by
        rw [hnorm_sq_expand x, mul_pow, Real.sq_sqrt hS_nonneg, hx_sq_expand x, mul_add,
          Finset.mul_sum]
        refine add_le_add (hbound (x i0) (x iN)) (Finset.sum_le_sum fun i _ ↦ ?_)
        exact mul_le_mul_of_nonneg_right ha_le_S (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
    have hsq' := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hop
    rwa [Real.sq_sqrt hS_nonneg] at hsq'
  have hlb : S ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ^ 2 := by
    let x0 : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ if i = i0 then u else if i = iN then v else 0)
    have hx0_i0 : x0 i0 = u := by simp [x0]
    have hx0_iN : x0 iN = v := by simp [x0, h0N.symm]
    have hx0_rest : ∀ i ∈ (Finset.univ.erase i0).erase iN, x0 i = 0 := by
      intro i hi
      have hiN : i ≠ iN := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [x0, hi0, hiN]
    have hx0_norm_sq : ‖x0‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [hx_sq_expand x0, hx0_i0, hx0_iN]
      have hsum0 : ∑ i ∈ (Finset.univ.erase i0).erase iN, x0 i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hx0_rest i hi]
      linarith
    have hMx0_norm_sq :
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M x0‖ ^ 2 = S * ‖x0‖ ^ 2 := by
      rw [hnorm_sq_expand x0, hx0_i0, hx0_iN, hx0_norm_sq]
      have hsum0 : ∑ i ∈ (Finset.univ.erase i0).erase iN, a ^ 2 * x0 i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hx0_rest i hi]
      rw [hsum0, add_zero]
      exact huv_eq
    have hop := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm x0
    have hopsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hop
    rw [mul_pow, hMx0_norm_sq] at hopsq
    exact le_of_mul_le_mul_right hopsq (hx0_norm_sq ▸ huv_pos)
  exact le_antisymm hub hlb

/-- Exact closed form for `‖Matrix.toEuclideanCLM (𝕜 := ℝ) (linearExampleMat d l ^ k)‖ ^ 2`
when `2 ≤ d` and `1 ≤ k`. -/
theorem l2_opNorm_sq_linearExampleMat_pow {d : ℕ} (hd : 2 ≤ d) (l : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (linearExampleMat d l ^ k)‖ ^ 2 =
      l ^ (2 * k - 2) *
        (l ^ 2 + (k : ℝ) ^ 2 / 2 + (k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) / 2) := by
  rw [linearExampleMat_pow hd l hk, l2_opNorm_sq_add_jordanCorner hd]
  have hl_pow : l ^ k = l * l ^ (k - 1) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    conv_lhs => rw [← hk_eq, pow_succ']
  have hs_sq : (l ^ (k - 1)) ^ 2 = l ^ (2 * k - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have ha2 : (l ^ k) ^ 2 = l ^ (2 * k - 2) * l ^ 2 := by rw [hl_pow, mul_pow, hs_sq]; ring
  have hb2 : ((k : ℝ) * l ^ (k - 1)) ^ 2 = l ^ (2 * k - 2) * (k : ℝ) ^ 2 := by
    rw [mul_pow, hs_sq]; ring
  have hsqrt :
      |((k : ℝ) * l ^ (k - 1))| * Real.sqrt (4 * (l ^ k) ^ 2 + ((k : ℝ) * l ^ (k - 1)) ^ 2) =
        l ^ (2 * k - 2) * ((k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2)) := by
    have hinside : 4 * (l ^ k) ^ 2 + ((k : ℝ) * l ^ (k - 1)) ^ 2 =
        (l ^ (k - 1)) ^ 2 * (4 * l ^ 2 + (k : ℝ) ^ 2) := by rw [hl_pow]; ring
    rw [hinside, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg k)]
    calc (k : ℝ) * |l ^ (k - 1)| * (|l ^ (k - 1)| * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2))
        = |l ^ (k - 1)| ^ 2 * ((k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2)) := by ring
      _ = l ^ (2 * k - 2) * ((k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2)) := by
          rw [sq_abs, hs_sq]
  rw [hsqrt, ha2, hb2]
  ring

/-- Diagonal candidate Lyapunov matrix `P_q = diag(1, ..., 1, q)` for `linearExampleMat d l`. -/
def pqMat (d : ℕ) (q : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ if i.1 = d - 1 then q else 1

/-- Definition lemma for `pqMat`. -/
theorem pqMat_def (d : ℕ) (q : ℝ) :
    pqMat d q = Matrix.diagonal fun i ↦ if i.1 = d - 1 then q else 1 :=
  rfl

/-- Diagonal entry formula for `pqMat`. -/
@[simp, grind =]
theorem pqMat_apply_self (d : ℕ) (q : ℝ) (i : Fin d) :
    pqMat d q i i = if i.1 = d - 1 then q else 1 := by
  simp [pqMat_def]

/-- Positive definiteness of `pqMat d q` whenever `0 < q`. -/
theorem pqMat_posDef {d : ℕ} {q : ℝ} (hq : 0 < q) : (pqMat d q).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by split_ifs <;> linarith

/-- Positive definiteness and extremal eigenvalues of `pqMat d q` for `2 ≤ d` and `1 ≤ q`. -/
theorem pqMat_posDef_and_eigenvalues {d : ℕ} (hd : 2 ≤ d) {q : ℝ} (hq : 1 ≤ q) :
    let hP : (pqMat d q).PosDef := pqMat_posDef (by linarith)
    have : NeZero d := ⟨by omega⟩
    (pqMat d q).PosDef ∧ lamMinPosDef hP = 1 ∧ lamMaxPosDef hP = q := by
  have hP : (pqMat d q).PosDef := pqMat_posDef (by linarith)
  have : NeZero d := ⟨by omega⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let iN : Fin d := ⟨d - 1, by omega⟩
  have h0N : i0 ≠ iN := corner_fin_ne_of_two_le hd
  have hmin_ge : 1 ≤ lamMinPosDef hP := by
    rw [lamMinPosDef_def]
    exact Matrix.le_eigenvalues₀_last_diagonal fun i ↦ by split_ifs <;> linarith
  have hmax_le : lamMaxPosDef hP ≤ q := by
    rw [lamMaxPosDef_def]
    exact Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ by split_ifs <;> linarith
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hmin_le : lamMinPosDef hP ≤ 1 := by
    have hlo := (rayleigh_sandwich_posDef hP e0).1
    have hquad : (WithLp.ofLp e0) ⬝ᵥ ((pqMat d q) *ᵥ WithLp.ofLp e0) = 1 := by
      have hi0_not : i0.1 ≠ d - 1 := fun h ↦ h0N (Fin.ext h)
      simp [e0, EuclideanSpace.single, pqMat_def, hi0_not]
    rw [he0_norm, one_pow, mul_one, hquad] at hlo
    exact hlo
  let eN : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single iN 1
  have heN_norm : ‖eN‖ = 1 := by simp [eN]
  have hmax_ge : q ≤ lamMaxPosDef hP := by
    have hup := (rayleigh_sandwich_posDef hP eN).2
    have hquad : (WithLp.ofLp eN) ⬝ᵥ ((pqMat d q) *ᵥ WithLp.ofLp eN) = q := by
      have hiN_eq : iN.1 = d - 1 := rfl
      simp [eN, EuclideanSpace.single, pqMat_def, hiN_eq]
    rw [heN_norm, one_pow, mul_one, hquad] at hup
    exact hup
  exact ⟨hP, le_antisymm hmin_le hmin_ge, le_antisymm hmax_le hmax_ge⟩

/-- Helper: `pqMat d q * jordanCornerMat d = jordanCornerMat d` for `2 ≤ d`. -/
private theorem pqMat_mul_jordanCornerMat {d : ℕ} (hd : 2 ≤ d) (q : ℝ) :
    pqMat d q * jordanCornerMat d = jordanCornerMat d := by
  ext i j
  rw [pqMat_def, Matrix.diagonal_mul]
  by_cases hi0 : i.1 = 0
  · have hiN : i.1 ≠ d - 1 := by omega
    simp only [hiN, ↓reduceIte, one_mul]
  · simp [jordanCornerMat_apply, hi0]

/-- Helper: `(jordanCornerMat d)ᵀ * jordanCornerMat d` is the `(d-1, d-1)` basis matrix. -/
private theorem jordanCornerMat_transpose_mul_self {d : ℕ} (hd : 2 ≤ d) :
    (jordanCornerMat d)ᵀ * jordanCornerMat d =
      Matrix.of fun i j : Fin d ↦ if i.1 = d - 1 ∧ j.1 = d - 1 then 1 else 0 := by
  let i0 : Fin d := ⟨0, by omega⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  have hsingle : (∑ m : Fin d, (jordanCornerMat d)ᵀ i m * jordanCornerMat d m j) =
      (jordanCornerMat d)ᵀ i i0 * jordanCornerMat d i0 j := by
    refine Finset.sum_eq_single i0 (fun m _ hm ↦ ?_) (fun h ↦ False.elim (h (Finset.mem_univ _)))
    have hm0 : m.1 ≠ 0 := fun h ↦ hm (Fin.ext h)
    simp [jordanCornerMat_apply, hm0]
  rw [hsingle, Matrix.transpose_apply, jordanCornerMat_apply, jordanCornerMat_apply]
  have hi0 : i0.1 = 0 := rfl
  simp only [hi0, true_and]
  by_cases hi : i.1 = d - 1 <;> by_cases hj : j.1 = d - 1 <;> simp [hi, hj]

/-- Matrix identity `P_q - A_λᵀ * P_q * A_λ` for `2 ≤ d`. -/
private theorem pqMat_sub_lyap_eq {d : ℕ} (hd : 2 ≤ d) (l q : ℝ) :
    pqMat d q - (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l =
      (1 - l ^ 2) • pqMat d q - l • (jordanCornerMat d)ᵀ - l • jordanCornerMat d -
        (jordanCornerMat d)ᵀ * jordanCornerMat d := by
  have hPU := pqMat_mul_jordanCornerMat hd q
  have hP_sym : (pqMat d q)ᵀ = pqMat d q := Matrix.diagonal_transpose _
  have hUP : (jordanCornerMat d)ᵀ * pqMat d q = (jordanCornerMat d)ᵀ := by
    calc (jordanCornerMat d)ᵀ * pqMat d q
        = (jordanCornerMat d)ᵀ * (pqMat d q)ᵀ := by rw [hP_sym]
      _ = (pqMat d q * jordanCornerMat d)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (jordanCornerMat d)ᵀ := by rw [hPU]
  have hprod : (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l =
      l ^ 2 • pqMat d q + l • (jordanCornerMat d)ᵀ + l • jordanCornerMat d +
        (jordanCornerMat d)ᵀ * jordanCornerMat d := by
    calc (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l
        = (l • (1 : Matrix (Fin d) (Fin d) ℝ) + (jordanCornerMat d)ᵀ) * pqMat d q *
            (l • 1 + jordanCornerMat d) := by
          rw [linearExampleMat_def, Matrix.transpose_add, Matrix.transpose_smul,
            Matrix.transpose_one]
      _ = (l • pqMat d q + (jordanCornerMat d)ᵀ * pqMat d q) * (l • 1 + jordanCornerMat d) := by
          rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (l • pqMat d q + (jordanCornerMat d)ᵀ) * (l • 1 + jordanCornerMat d) := by
          rw [hUP]
      _ = l • pqMat d q * (l • 1) + l • pqMat d q * jordanCornerMat d +
            ((jordanCornerMat d)ᵀ * (l • 1) + (jordanCornerMat d)ᵀ * jordanCornerMat d) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      _ = l ^ 2 • pqMat d q + l • jordanCornerMat d +
            (l • (jordanCornerMat d)ᵀ + (jordanCornerMat d)ᵀ * jordanCornerMat d) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq,
            Matrix.smul_mul, hPU, Matrix.mul_smul, Matrix.mul_one]
      _ = l ^ 2 • pqMat d q + l • (jordanCornerMat d)ᵀ + l • jordanCornerMat d +
            (jordanCornerMat d)ᵀ * jordanCornerMat d := by abel
  rw [hprod, sub_smul, one_smul]
  abel

/-- Explicit entry formula for
`pqMat d q - (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l` when `2 ≤ d`. -/
private theorem pqMat_sub_lyap_apply {d : ℕ} (hd : 2 ≤ d) (l q : ℝ) (i j : Fin d) :
    (pqMat d q - (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l) i j =
      if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then 1 - l ^ 2
      else if i = ⟨d - 1, by omega⟩ ∧ j = ⟨d - 1, by omega⟩ then (1 - l ^ 2) * q - 1
      else if (i = ⟨0, by omega⟩ ∧ j = ⟨d - 1, by omega⟩) ∨
          (i = ⟨d - 1, by omega⟩ ∧ j = ⟨0, by omega⟩) then -l
      else if i = j then 1 - l ^ 2
      else 0 := by
  rw [pqMat_sub_lyap_eq hd l q, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    jordanCornerMat_transpose_mul_self hd, Matrix.of_apply, Matrix.transpose_apply,
    jordanCornerMat_apply, jordanCornerMat_apply]
  let i0 : Fin d := ⟨0, by omega⟩
  let iN : Fin d := ⟨d - 1, by omega⟩
  have h0N : i0 ≠ iN := corner_fin_ne_of_two_le hd
  have hi0_iff : i.1 = 0 ↔ i = i0 := (Fin.ext_iff (a := i) (b := i0)).symm
  have hj0_iff : j.1 = 0 ↔ j = i0 := (Fin.ext_iff (a := j) (b := i0)).symm
  have hiN_iff : i.1 = d - 1 ↔ i = iN := (Fin.ext_iff (a := i) (b := iN)).symm
  have hjN_iff : j.1 = d - 1 ↔ j = iN := (Fin.ext_iff (a := j) (b := iN)).symm
  have hpq : pqMat d q i j = if i = j then (if i = iN then q else 1) else 0 := by
    by_cases hij : i = j
    · subst hij
      simp [hiN_iff]
    · simp [pqMat_def, hij]
  rw [hpq]
  simp only [hi0_iff, hj0_iff, hiN_iff, hjN_iff]
  by_cases hi0 : i = i0 <;> by_cases hj0 : j = i0 <;>
    by_cases hiN : i = iN <;> by_cases hjN : j = iN <;> by_cases hij : i = j
  all_goals
    try (exfalso; first | exact h0N (hi0.symm.trans hiN) | exact h0N (hj0.symm.trans hjN))
  all_goals
    simp_all [i0, iN]

/-- `pqMat d q` belongs to the discrete Lyapunov cone `L_{A_λ}` whenever `2 ≤ d`, `|l| < 1`,
and `(1 - l ^ 2) ^ (-2 : ℤ) < q`. -/
theorem isDiscreteLyapunovSol_pqMat {d : ℕ} (hd : 2 ≤ d) {l q : ℝ} (hl : |l| < 1)
    (hq : (1 - l ^ 2) ^ (-2 : ℤ) < q) :
    IsDiscreteLyapunovSol (linearExampleMat d l) (pqMat d q) := by
  have hl2_lt1 : l ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
  have ha_pos : 0 < 1 - l ^ 2 := sub_pos.mpr hl2_lt1
  have hq_gt_one : 1 < q := by
    have ha_le1 : 1 - l ^ 2 ≤ 1 := by linarith [sq_nonneg l]
    have ha2_le1 : (1 - l ^ 2) ^ 2 ≤ 1 := by nlinarith
    have hinv_ge1 : 1 ≤ ((1 - l ^ 2) ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos ha_pos)).mpr ha2_le1
    have hpow_eq : (1 - l ^ 2) ^ (-2 : ℤ) = ((1 - l ^ 2) ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    linarith
  have hP : (pqMat d q).PosDef := pqMat_posDef (by linarith)
  let M : Matrix (Fin d) (Fin d) ℝ :=
    pqMat d q - (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l
  have hM_herm : M.IsHermitian :=
    hP.isHermitian.sub (Matrix.isHermitian_conjTranspose_mul_mul _ hP.isHermitian)
  refine ⟨hP, Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ ?_⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let iN : Fin d := ⟨d - 1, by omega⟩
  have h0N : i0 ≠ iN := corner_fin_ne_of_two_le hd
  have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i0
  have hiN_mem : iN ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h0N.symm, Finset.mem_univ iN⟩
  have hP_quad : x ⬝ᵥ (pqMat d q *ᵥ x) =
      x i0 ^ 2 + q * x iN ^ 2 + ∑ i ∈ (Finset.univ.erase i0).erase iN, x i ^ 2 := by
    rw [dotProduct]
    have hterm : ∀ i : Fin d, x i * (pqMat d q *ᵥ x) i = (if i = iN then q else 1) * x i ^ 2 := by
      intro i
      have hiN_iff : i.1 = d - 1 ↔ i = iN := (Fin.ext_iff (a := i) (b := iN)).symm
      rw [pqMat_def, Matrix.mulVec_diagonal]
      simp only [hiN_iff]
      ring
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ hi0_mem, ← Finset.add_sum_erase _ _ hiN_mem]
    simp only [h0N, ↓reduceIte, one_mul]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase iN, (if i = iN then q else 1) * x i ^ 2 =
        ∑ i ∈ (Finset.univ.erase i0).erase iN, x i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]
    ring
  have hU_quad : x ⬝ᵥ (jordanCornerMat d *ᵥ x) = x i0 * x iN := by
    rw [dotProduct]
    have hmul : ∀ i : Fin d, (jordanCornerMat d *ᵥ x) i = if i = i0 then x iN else 0 := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      have hsum : (∑ j : Fin d, jordanCornerMat d i j * x j) =
          jordanCornerMat d i iN * x iN := by
        refine Finset.sum_eq_single iN (fun j _ hj ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        have hjN : j.1 ≠ d - 1 := fun h ↦ hj (Fin.ext h)
        simp [jordanCornerMat_apply, hjN]
      rw [hsum, jordanCornerMat_apply]
      have hi0_iff : i.1 = 0 ↔ i = i0 := (Fin.ext_iff (a := i) (b := i0)).symm
      have hiN_eq : iN.1 = d - 1 := rfl
      simp [hi0_iff, hiN_eq]
    simp_rw [hmul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hUT_quad : x ⬝ᵥ ((jordanCornerMat d)ᵀ *ᵥ x) = x i0 * x iN := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, hU_quad]
  have hUTU_quad : x ⬝ᵥ (((jordanCornerMat d)ᵀ * jordanCornerMat d) *ᵥ x) = x iN ^ 2 := by
    rw [jordanCornerMat_transpose_mul_self hd, dotProduct]
    have hmul : ∀ i : Fin d,
        ((Matrix.of fun a b : Fin d ↦ if a.1 = d - 1 ∧ b.1 = d - 1 then (1 : ℝ) else 0) *ᵥ x) i =
          if i = iN then x iN else 0 := by
      intro i
      rw [Matrix.mulVec, dotProduct]
      simp_rw [Matrix.of_apply]
      have hsum : (∑ j : Fin d,
          (if i.1 = d - 1 ∧ j.1 = d - 1 then (1 : ℝ) else 0) * x j) =
          (if i.1 = d - 1 ∧ iN.1 = d - 1 then (1 : ℝ) else 0) * x iN := by
        refine Finset.sum_eq_single iN (fun j _ hj ↦ ?_)
          (fun h ↦ False.elim (h (Finset.mem_univ _)))
        have hjN : j.1 ≠ d - 1 := fun h ↦ hj (Fin.ext h)
        simp [hjN]
      rw [hsum]
      have hiN_iff : i.1 = d - 1 ↔ i = iN := (Fin.ext_iff (a := i) (b := iN)).symm
      have hiN_eq : iN.1 = d - 1 := rfl
      simp [hiN_iff, hiN_eq]
    simp_rw [hmul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq]
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      (1 - l ^ 2) * x i0 ^ 2 - 2 * l * x i0 * x iN + ((1 - l ^ 2) * q - 1) * x iN ^ 2 +
        ∑ i ∈ (Finset.univ.erase i0).erase iN, (1 - l ^ 2) * x i ^ 2 := by
    dsimp [M]
    rw [star_trivial, pqMat_sub_lyap_eq hd l q, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hP_quad, hUT_quad, hU_quad, hUTU_quad, mul_add, mul_add, Finset.mul_sum]
    ring
  change 0 < star x ⬝ᵥ (M *ᵥ x)
  rw [hquad]
  have h22_id : (1 - l ^ 2) *
      ((1 - l ^ 2) * x i0 ^ 2 - 2 * l * x i0 * x iN + ((1 - l ^ 2) * q - 1) * x iN ^ 2) =
      ((1 - l ^ 2) * x i0 - l * x iN) ^ 2 + (q * (1 - l ^ 2) ^ 2 - 1) * x iN ^ 2 := by ring
  have hq_sub : 0 < q * (1 - l ^ 2) ^ 2 - 1 := by
    have hpow_eq : (1 - l ^ 2) ^ (-2 : ℤ) = ((1 - l ^ 2) ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [hpow_eq] at hq
    linarith [(inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos ha_pos)).mp hq]
  have h22_nonneg : 0 ≤ (1 - l ^ 2) * x i0 ^ 2 - 2 * l * x i0 * x iN +
      ((1 - l ^ 2) * q - 1) * x iN ^ 2 :=
    nonneg_of_mul_nonneg_right (by rw [h22_id]; positivity) ha_pos
  have hrest_nonneg : 0 ≤ ∑ i ∈ (Finset.univ.erase i0).erase iN, (1 - l ^ 2) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg ha_pos.le (sq_nonneg _)
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hx (funext h0)
  obtain ⟨k, hk⟩ := hex
  by_cases hk0 : k = i0
  · have hmul_pos : 0 < ((1 - l ^ 2) * x i0 - l * x iN) ^ 2 +
        (q * (1 - l ^ 2) ^ 2 - 1) * x iN ^ 2 := by
      by_cases hxN : x iN = 0
      · rw [hxN, mul_zero, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero ha_pos.ne' (hk0 ▸ hk))
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hq_sub (sq_pos_of_ne_zero hxN))
    have hpos22 := pos_of_mul_pos_right (h22_id ▸ hmul_pos) ha_pos.le
    linarith
  · by_cases hkN : k = iN
    · have hmul_pos : 0 < ((1 - l ^ 2) * x i0 - l * x iN) ^ 2 +
          (q * (1 - l ^ 2) ^ 2 - 1) * x iN ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hq_sub (sq_pos_of_ne_zero (hkN ▸ hk)))
      have hpos22 := pos_of_mul_pos_right (h22_id ▸ hmul_pos) ha_pos.le
      linarith
    · have hk_mem : k ∈ (Finset.univ.erase i0).erase iN :=
        Finset.mem_erase.mpr ⟨hkN, Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩⟩
      have hk_pos : 0 < (1 - l ^ 2) * x k ^ 2 := mul_pos ha_pos (sq_pos_of_ne_zero hk)
      have hsum_pos : 0 < ∑ i ∈ (Finset.univ.erase i0).erase iN, (1 - l ^ 2) * x i ^ 2 :=
        lt_of_lt_of_le hk_pos (Finset.single_le_sum
          (fun i _ ↦ mul_nonneg ha_pos.le (sq_nonneg _)) hk_mem)
      linarith

/-- Determinant formula for `pqMat d q - (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l`
when `2 ≤ d`:
`det = (1 - l ^ 2) ^ (d - 2) * (q * (1 - l ^ 2) ^ 2 - 1)`. -/
theorem det_pqMat_sub_linearExampleMat {d : ℕ} (hd : 2 ≤ d) (l q : ℝ) :
    (pqMat d q - (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l).det =
      (1 - l ^ 2) ^ (d - 2) * (q * (1 - l ^ 2) ^ 2 - 1) := by
  let M : Matrix (Fin d) (Fin d) ℝ :=
    pqMat d q - (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l
  let i0 : Fin d := ⟨0, by omega⟩
  let iN : Fin d := ⟨d - 1, by omega⟩
  have h0N : i0 ≠ iN := corner_fin_ne_of_two_le hd
  let toFin : Fin 2 ⊕ Fin (d - 2) → Fin d
    | Sum.inl 0 => i0
    | Sum.inl 1 => iN
    | Sum.inr k => ⟨k.1 + 1, by omega⟩
  let ofFin : Fin d → Fin 2 ⊕ Fin (d - 2) := fun i ↦
    if h1 : i.1 = 0 then Sum.inl 0
    else if h2 : i.1 = d - 1 then Sum.inl 1
    else Sum.inr ⟨i.1 - 1, by
      have hi_lt : i.1 < d := i.2
      omega⟩
  let e : Fin 2 ⊕ Fin (d - 2) ≃ Fin d :=
    { toFun := toFin
      invFun := ofFin
      left_inv := fun x ↦ by
        rcases x with a | k
        · fin_cases a
          · simp [toFin, ofFin, i0]
          · simp [toFin, ofFin, iN]; omega
        · have hkN : k.1 + 1 ≠ d - 1 := by have := k.2; omega
          simp [toFin, ofFin, hkN]
      right_inv := fun i ↦ by
        have hi_lt := i.2
        dsimp only [ofFin]
        split_ifs with h1 h2
        · simp only [toFin, i0]; exact Fin.ext h1.symm
        · simp only [toFin, iN]; exact Fin.ext h2.symm
        · simp only [toFin]; exact Fin.ext (by dsimp; omega) }
  let B2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦
    if a = 0 ∧ b = 0 then 1 - l ^ 2
    else if a = 1 ∧ b = 1 then (1 - l ^ 2) * q - 1
    else -l
  let D : Matrix (Fin (d - 2)) (Fin (d - 2)) ℝ := (1 - l ^ 2) • 1
  have hr_ne0 : ∀ k : Fin (d - 2), e (Sum.inr k) ≠ i0 := fun k h ↦ by
    have hv := congrArg Fin.val h
    change k.1 + 1 = 0 at hv
    omega
  have hr_neN : ∀ k : Fin (d - 2), e (Sum.inr k) ≠ iN := fun k h ↦ by
    have hv := congrArg Fin.val h
    change k.1 + 1 = d - 1 at hv
    omega
  have hsub : M.submatrix e e = Matrix.fromBlocks B2 0 0 D := by
    ext x y
    rcases x with a | j <;> rcases y with b | k
    · fin_cases a <;> fin_cases b
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, B2, Matrix.of_apply]
        dsimp only [M, e, toFin]
        rw [pqMat_sub_lyap_apply hd l q]
        simp [i0]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, B2, Matrix.of_apply]
        dsimp only [M, e, toFin]
        rw [pqMat_sub_lyap_apply hd l q]
        have hi0_eq : (⟨0, by omega⟩ : Fin d) = i0 := rfl
        have hiN_eq : (⟨d - 1, by omega⟩ : Fin d) = iN := rfl
        simp [hi0_eq, hiN_eq, h0N, h0N.symm]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, B2, Matrix.of_apply]
        dsimp only [M, e, toFin]
        rw [pqMat_sub_lyap_apply hd l q]
        have hi0_eq : (⟨0, by omega⟩ : Fin d) = i0 := rfl
        have hiN_eq : (⟨d - 1, by omega⟩ : Fin d) = iN := rfl
        simp [hi0_eq, hiN_eq, h0N, h0N.symm]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, B2, Matrix.of_apply]
        dsimp only [M, e, toFin]
        rw [pqMat_sub_lyap_apply hd l q]
        have hi0_eq : (⟨0, by omega⟩ : Fin d) = i0 := rfl
        have hiN_eq : (⟨d - 1, by omega⟩ : Fin d) = iN := rfl
        simp [hi0_eq, hiN_eq, h0N.symm]
    · fin_cases a
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        dsimp only [M]
        rw [pqMat_sub_lyap_apply hd l q]
        have he0 : e (Sum.inl 0) = i0 := rfl
        have hk0 : e (Sum.inr k) ≠ ⟨0, by omega⟩ := hr_ne0 k
        have hkN : e (Sum.inr k) ≠ ⟨d - 1, by omega⟩ := hr_neN k
        have he0N : e (Sum.inl 0) ≠ ⟨d - 1, by omega⟩ := by rw [he0]; exact h0N
        have hne : e (Sum.inl 0) ≠ e (Sum.inr k) := fun h ↦ hr_ne0 k h.symm
        simp [hk0, hkN, he0N, hne]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        dsimp only [M]
        rw [pqMat_sub_lyap_apply hd l q]
        have he1 : e (Sum.inl 1) = iN := rfl
        have hk0 : e (Sum.inr k) ≠ ⟨0, by omega⟩ := hr_ne0 k
        have hkN : e (Sum.inr k) ≠ ⟨d - 1, by omega⟩ := hr_neN k
        have he10 : e (Sum.inl 1) ≠ ⟨0, by omega⟩ := by rw [he1]; exact h0N.symm
        have hne : e (Sum.inl 1) ≠ e (Sum.inr k) := fun h ↦ hr_neN k h.symm
        simp [hk0, hkN, he10, hne]
    · fin_cases b
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        dsimp only [M]
        rw [pqMat_sub_lyap_apply hd l q]
        have he0 : e (Sum.inl 0) = i0 := rfl
        have hj0 : e (Sum.inr j) ≠ ⟨0, by omega⟩ := hr_ne0 j
        have hjN : e (Sum.inr j) ≠ ⟨d - 1, by omega⟩ := hr_neN j
        have he0N : e (Sum.inl 0) ≠ ⟨d - 1, by omega⟩ := by rw [he0]; exact h0N
        have hne : e (Sum.inr j) ≠ e (Sum.inl 0) := fun h ↦ hr_ne0 j h
        simp [hj0, hjN, he0N, hne]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        dsimp only [M]
        rw [pqMat_sub_lyap_apply hd l q]
        have he1 : e (Sum.inl 1) = iN := rfl
        have hj0 : e (Sum.inr j) ≠ ⟨0, by omega⟩ := hr_ne0 j
        have hjN : e (Sum.inr j) ≠ ⟨d - 1, by omega⟩ := hr_neN j
        have he10 : e (Sum.inl 1) ≠ ⟨0, by omega⟩ := by rw [he1]; exact h0N.symm
        have hne : e (Sum.inr j) ≠ e (Sum.inl 1) := fun h ↦ hr_neN j h
        simp [hj0, hjN, he10, hne]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
      dsimp only [M]
      rw [pqMat_sub_lyap_apply hd l q]
      have hj0 : e (Sum.inr j) ≠ ⟨0, by omega⟩ := hr_ne0 j
      have hjN : e (Sum.inr j) ≠ ⟨d - 1, by omega⟩ := hr_neN j
      simp only [hj0, hjN, false_and, ↓reduceIte, false_or]
      by_cases hjk : j = k
      · subst hjk
        simp [D]
      · have hne : e (Sum.inr j) ≠ e (Sum.inr k) := fun h ↦ hjk (by simpa using e.injective h)
        simp [D, hne, hjk]
  have hdet_M : M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
  rw [hdet_M, hsub, Matrix.det_fromBlocks_zero₂₁]
  have hD_det : D.det = (1 - l ^ 2) ^ (d - 2) := by
    simp [D, Fintype.card_fin]
  have hB2_det : B2.det = q * (1 - l ^ 2) ^ 2 - 1 := by
    rw [Matrix.det_fin_two]
    simp only [B2, Matrix.of_apply, and_self, ↓reduceIte, Fin.isValue, zero_ne_one, false_and,
      one_ne_zero, and_false]
    ring
  rw [hD_det, hB2_det, mul_comm]

/-- Characterization of Lyapunov cone membership `pqMat d q ∈ L_{A_λ}` for `2 ≤ d` and `|l| < 1`:
`pqMat d q` solves the discrete Lyapunov inequality for `linearExampleMat d l` if and only if
`(1 - l ^ 2) ^ (-2 : ℤ) < q`. -/
theorem isDiscreteLyapunovSol_pqMat_iff {d : ℕ} (hd : 2 ≤ d) {l q : ℝ} (hl : |l| < 1) :
    IsDiscreteLyapunovSol (linearExampleMat d l) (pqMat d q) ↔ (1 - l ^ 2) ^ (-2 : ℤ) < q := by
  refine ⟨fun hL ↦ ?_, fun hq ↦ isDiscreteLyapunovSol_pqMat hd hl hq⟩
  have hl2_lt1 : l ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
  have ha_pos : 0 < 1 - l ^ 2 := sub_pos.mpr hl2_lt1
  have hdet_pos : 0 < (pqMat d q -
      (linearExampleMat d l)ᵀ * pqMat d q * linearExampleMat d l).det := hL.2.det_pos
  rw [det_pqMat_sub_linearExampleMat hd l q] at hdet_pos
  have hfac_pos : 0 < (1 - l ^ 2) ^ (d - 2) := pow_pos ha_pos (d - 2)
  have hsub_pos : 0 < q * (1 - l ^ 2) ^ 2 - 1 := pos_of_mul_pos_right hdet_pos hfac_pos.le
  rw [zpow_neg, zpow_ofNat]
  exact (inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos ha_pos)).mpr (by linarith)

/-- Exact closed form for `posDefOpNorm (pqMat d q) hP (linearExampleMat d l) ^ 2` when
`2 ≤ d` and `0 < q`:
`‖A_λ‖_{P_q} ^ 2 = (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q)`. -/
theorem posDefOpNorm_sq_pqMat {d : ℕ} (hd : 2 ≤ d) (l : ℝ) {q : ℝ} (hq : 0 < q)
    (hP : (pqMat d q).PosDef := pqMat_posDef hq) :
    posDefOpNorm (pqMat d q) hP (linearExampleMat d l) ^ 2 =
      (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by
  let a : ℝ := l
  let b : ℝ := 1 / Real.sqrt q
  let S : ℝ := a ^ 2 + b ^ 2 / 2 + |b| * Real.sqrt (4 * a ^ 2 + b ^ 2) / 2
  have hsqrt_q_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hS_eq : S = (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by
    have hb_sq : b ^ 2 = 1 / q := by dsimp [b]; rw [div_pow, one_pow, Real.sq_sqrt hq.le]
    have hb_abs : |b| = 1 / Real.sqrt q := abs_of_pos (div_pos one_pos hsqrt_q_pos)
    have hsqrt_prod :
        Real.sqrt q * Real.sqrt (4 * l ^ 2 + 1 / q) = Real.sqrt (1 + 4 * l ^ 2 * q) := by
      rw [← Real.sqrt_mul hq.le]
      congr 1
      field_simp [hq.ne']
      ring
    calc S
        = l ^ 2 + (1 / q) / 2 + (1 / Real.sqrt q) * Real.sqrt (4 * l ^ 2 + 1 / q) / 2 := by
            dsimp [S, a]; rw [hb_sq, hb_abs]
      _ = (2 * q * l ^ 2 + 1 + q / Real.sqrt q * Real.sqrt (4 * l ^ 2 + 1 / q)) / (2 * q) := by
            field_simp [hq.ne', hsqrt_q_pos.ne']
      _ = (1 + 2 * q * l ^ 2 + Real.sqrt q * Real.sqrt (4 * l ^ 2 + 1 / q)) / (2 * q) := by
            have hq_div : q / Real.sqrt q = Real.sqrt q := by
              rw [div_eq_iff hsqrt_q_pos.ne', Real.mul_self_sqrt hq.le]
            rw [hq_div]; ring
      _ = (1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q) := by rw [hsqrt_prod]
  rw [← hS_eq]
  obtain ⟨ha_le_S, hbound, u, v, huv_pos, huv_eq⟩ := two_by_two_jordan_quad_bound a b
  have hS_nonneg : 0 ≤ S := (sq_nonneg a).trans ha_le_S
  let i0 : Fin d := ⟨0, by omega⟩
  let iN : Fin d := ⟨d - 1, by omega⟩
  have h0N : i0 ≠ iN := corner_fin_ne_of_two_le hd
  have hi0_mem : i0 ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i0
  have hiN_mem : iN ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨h0N.symm, Finset.mem_univ iN⟩
  have hnorm_x_expand : ∀ x : Fin d → ℝ,
      posDefVecNorm hP x ^ 2 =
        x i0 ^ 2 + (Real.sqrt q * x iN) ^ 2 +
          ∑ i ∈ (Finset.univ.erase i0).erase iN, x i ^ 2 := by
    intro x
    rw [posDefVecNorm_sq, dotProduct]
    have hmul : ∀ i : Fin d, x i * (pqMat d q *ᵥ x) i = (if i = iN then q else 1) * x i ^ 2 := by
      intro i
      have hi_iff : i.1 = d - 1 ↔ i = iN := (Fin.ext_iff (a := i) (b := iN)).symm
      rw [pqMat_def, Matrix.mulVec_diagonal]
      simp only [hi_iff]
      ring
    simp_rw [hmul]
    rw [← Finset.add_sum_erase _ _ hi0_mem, ← Finset.add_sum_erase _ _ hiN_mem]
    simp only [h0N, ↓reduceIte, one_mul]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase iN, (if i = iN then q else 1) * x i ^ 2 =
        ∑ i ∈ (Finset.univ.erase i0).erase iN, x i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest, mul_pow, Real.sq_sqrt hq.le]
    ring
  have hAx_apply : ∀ (x : Fin d → ℝ) (i : Fin d),
      (linearExampleMat d l *ᵥ x) i = if i = i0 then l * x i0 + x iN else l * x i := by
    intro x i
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ j : Fin d, linearExampleMat d l i j * x j) =
        (∑ j : Fin d, (if i = j then l else 0) * x j) +
          ∑ j : Fin d, (if i = i0 ∧ j = iN then (1 : ℝ) else 0) * x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi0 : i.1 = 0 ↔ i = i0 := (Fin.ext_iff (a := i) (b := i0)).symm
      have hjN : j.1 = d - 1 ↔ j = iN := (Fin.ext_iff (a := j) (b := iN)).symm
      simp [linearExampleMat_apply, hi0, hjN, add_mul]
    rw [hsum]
    have h1 : (∑ j : Fin d, (if i = j then l else 0) * x j) = l * x i := by simp [ite_mul]
    have h2 : (∑ j : Fin d, (if i = i0 ∧ j = iN then (1 : ℝ) else 0) * x j) =
        if i = i0 then x iN else 0 := by
      by_cases hi : i = i0
      · simp [hi, ite_mul]
      · simp [hi]
    rw [h1, h2]
    split_ifs with hi
    · rw [hi]
    · simp
  have hnorm_Ax_expand : ∀ x : Fin d → ℝ,
      posDefVecNorm hP (linearExampleMat d l *ᵥ x) ^ 2 =
        (a * x i0 + b * (Real.sqrt q * x iN)) ^ 2 + a ^ 2 * (Real.sqrt q * x iN) ^ 2 +
          ∑ i ∈ (Finset.univ.erase i0).erase iN, a ^ 2 * x i ^ 2 := by
    intro x
    rw [hnorm_x_expand (linearExampleMat d l *ᵥ x), hAx_apply x i0, hAx_apply x iN]
    simp only [↓reduceIte, h0N.symm]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase iN, (linearExampleMat d l *ᵥ x) i ^ 2 =
        ∑ i ∈ (Finset.univ.erase i0).erase iN, a ^ 2 * x i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [hAx_apply x i, ite_eq_right_of_eq_false _ _ (eq_false hi0)]
      dsimp [a]
      ring
    rw [hrest]
    have h1 : b * (Real.sqrt q * x iN) = x iN := by
      dsimp [b]; rw [one_div, inv_mul_cancel_left₀ hsqrt_q_pos.ne']
    have h2 : a ^ 2 * (Real.sqrt q * x iN) ^ 2 = (Real.sqrt q * (l * x iN)) ^ 2 := by
      dsimp [a]; ring
    rw [h1, h2]
  have hub : posDefOpNorm (pqMat d q) hP (linearExampleMat d l) ^ 2 ≤ S := by
    have hop : posDefOpNorm (pqMat d q) hP (linearExampleMat d l) ≤ Real.sqrt S := by
      refine (posDefOpNorm_le_iff hP (Real.sqrt_nonneg S)).mpr fun x ↦ ?_
      have hsq : posDefVecNorm hP (linearExampleMat d l *ᵥ x) ^ 2 ≤
          (Real.sqrt S * posDefVecNorm hP x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS_nonneg, hnorm_Ax_expand x, hnorm_x_expand x, mul_add,
          Finset.mul_sum]
        refine add_le_add (hbound (x i0) (Real.sqrt q * x iN)) (Finset.sum_le_sum fun i _ ↦ ?_)
        exact mul_le_mul_of_nonneg_right ha_le_S (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg _) (posDefVecNorm_nonneg hP x)) hsq
    have hsq' := (sq_le_sq₀ (posDefOpNorm_nonneg _ _ _) (Real.sqrt_nonneg _)).mpr hop
    rwa [Real.sq_sqrt hS_nonneg] at hsq'
  have hlb : S ≤ posDefOpNorm (pqMat d q) hP (linearExampleMat d l) ^ 2 := by
    let x0 : Fin d → ℝ := fun i ↦ if i = i0 then u else if i = iN then v / Real.sqrt q else 0
    have hx0_i0 : x0 i0 = u := by simp [x0]
    have hx0_iN : Real.sqrt q * x0 iN = v := by
      simp [x0, h0N.symm, mul_div_cancel₀ _ hsqrt_q_pos.ne']
    have hx0_rest : ∀ i ∈ (Finset.univ.erase i0).erase iN, x0 i = 0 := by
      intro i hi
      have hiN : i ≠ iN := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [x0, hi0, hiN]
    have hx0_norm_sq : posDefVecNorm hP x0 ^ 2 = u ^ 2 + v ^ 2 := by
      rw [hnorm_x_expand x0, hx0_i0, hx0_iN]
      have hsum0 : ∑ i ∈ (Finset.univ.erase i0).erase iN, x0 i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hx0_rest i hi]
      linarith
    have hAx0_norm_sq :
        posDefVecNorm hP (linearExampleMat d l *ᵥ x0) ^ 2 = S * posDefVecNorm hP x0 ^ 2 := by
      rw [hnorm_Ax_expand x0, hx0_i0, hx0_iN, hx0_norm_sq]
      have hsum0 : ∑ i ∈ (Finset.univ.erase i0).erase iN, a ^ 2 * x0 i ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hx0_rest i hi]
      rw [hsum0, add_zero]
      exact huv_eq
    have hop := posDefVecNorm_mulVec_le (pqMat d q) hP (linearExampleMat d l) x0
    have hopsq := (sq_le_sq₀ (posDefVecNorm_nonneg hP _)
      (mul_nonneg (posDefOpNorm_nonneg _ _ _) (posDefVecNorm_nonneg hP _))).mpr hop
    rw [mul_pow, hAx0_norm_sq] at hopsq
    exact le_of_mul_le_mul_right hopsq (hx0_norm_sq ▸ huv_pos)
  exact le_antisymm hub hlb

/-- Spectral-radius lower bound `|l| ≤ posDefOpNorm P hP (linearExampleMat d l)` for every
positive definite `P` when `2 ≤ d`. -/
theorem abs_le_posDefOpNorm_linearExampleMat {d : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) (l : ℝ) :
    |l| ≤ posDefOpNorm P hP (linearExampleMat d l) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let iN : Fin d := ⟨d - 1, by omega⟩
  have h0N : i0 ≠ iN := corner_fin_ne_of_two_le hd
  let e0 : Fin d → ℝ := Pi.single i0 1
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have h0 := congrFun h i0
    simp [e0] at h0
  have hAe0 : linearExampleMat d l *ᵥ e0 = l • e0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ j : Fin d, linearExampleMat d l i j * e0 j) = linearExampleMat d l i i0 := by
      simp [e0, Pi.single_apply]
    rw [hsum, linearExampleMat_apply]
    have hi0_ne : i0.1 ≠ d - 1 := fun hc ↦ h0N (Fin.ext (by change 0 = d - 1; omega))
    by_cases hi0 : i = i0
    · simp [hi0, e0, hi0_ne]
    · simp [hi0, e0, hi0_ne]
  have hle := posDefVecNorm_mulVec_le P hP (linearExampleMat d l) e0
  rw [hAe0, posDefVecNorm_smul] at hle
  exact le_of_mul_le_mul_right hle (posDefVecNorm_pos_of_ne_zero hP he0_ne)

/-- Specialization of `lyapunov_gammaZeroCst` to `(linearExampleMat d l, pqMat d q)` for
`2 ≤ d`, `|l| < 1`, `l ≠ 0`, and `(1 - l ^ 2) ^ (-2 : ℤ) < q`. -/
theorem linearExample_lyapunov_fuFun {d : ℕ} (hd : 2 ≤ d) {l q : ℝ} (hl : |l| < 1)
    (hl_ne : l ≠ 0) (hq : (1 - l ^ 2) ^ (-2 : ℤ) < q) :
    let _hne : NeZero d := ⟨by omega⟩
    let A := linearExampleMat d l
    let P := pqMat d q
    let hL : IsDiscreteLyapunovSol A P := isDiscreteLyapunovSol_pqMat hd hl hq
    let z : ℕ → ℝ := fun k ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A ^ k)‖ ^ 2
    let hc : 0 < lamMaxPosDef hL.1 / lamMinPosDef hL.1 :=
      div_pos (lamMaxPosDef_pos hL.1) (lamMinPosDef_pos hL.1)
    let hP : OmegaUnit := OmegaUnit.affine hc 0
    let hβ : posDefOpNorm P hL.1 A ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sq_pos_of_pos (posDefOpNorm_pos_of_ne_zero P hL.1 (by
          intro hA0
          have h0N : (0 : ℕ) ≠ d - 1 := by omega
          have hval : A ⟨0, by omega⟩ ⟨d - 1, by omega⟩ = 0 := by rw [hA0]; rfl
          simp [A, linearExampleMat_apply, Fin.ext_iff, h0N] at hval)),
        by nlinarith [posDefOpNorm_nonneg P hL.1 A,
          posDefOpNorm_lt_one_of_isDiscreteLyapunovSol hL]⟩
    let βP : UnitOpen := ⟨posDefOpNorm P hL.1 A ^ 2, hβ⟩
    z ∈ LambdaSet ∧
      (rStrictSet z).Nonempty ∧
      (fun _ ↦ hP, fun _ ↦ βP) ∈ gammaZeroCst z ∧
      IsUseful z (fun _ ↦ hP) (fun _ ↦ βP) ∧
      ∀ k : ℕ, 1 ≤ k →
        fuFunReal z k (fun _ ↦ hP) (fun _ ↦ βP) =
          Real.log (l ^ (2 * k - 2) *
            (l ^ 2 + (k : ℝ) ^ 2 / 2 + (k : ℝ) * Real.sqrt (4 * l ^ 2 + (k : ℝ) ^ 2) / 2) / q) /
            Real.log ((1 + 2 * q * l ^ 2 + Real.sqrt (1 + 4 * l ^ 2 * q)) / (2 * q)) := by
  intro _hne A P hL z hc hP hβ βP
  have hA_ne : A ≠ 0 := by
    intro hA0
    have h0N : (0 : ℕ) ≠ d - 1 := by omega
    have hval : A ⟨0, by omega⟩ ⟨d - 1, by omega⟩ = 0 := by rw [hA0]; rfl
    simp [A, linearExampleMat_apply, Fin.ext_iff, h0N] at hval
  obtain ⟨hzcst, _, _, huse, hz_lam, hz_r, _, hfu_eq, _, _⟩ :=
    lyapunov_gammaZeroCst hA_ne hL
  have hq_gt_one : 1 < q := by
    have ha_pos : 0 < 1 - l ^ 2 := by rw [← sq_abs] at *; nlinarith [abs_nonneg l]
    have ha2_le1 : (1 - l ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg l]
    have hinv_ge1 : 1 ≤ ((1 - l ^ 2) ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos ha_pos)).mpr ha2_le1
    have hpow_eq : (1 - l ^ 2) ^ (-2 : ℤ) = ((1 - l ^ 2) ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    linarith
  have heig := pqMat_posDef_and_eigenvalues hd hq_gt_one.le
  refine ⟨hz_lam, hz_r, hzcst, huse, fun k hk ↦ ?_⟩
  have hAk_ne : A ^ k ≠ 0 := by
    intro hk0
    have hdiag : (A ^ k) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by rw [hk0]; rfl
    rw [linearExampleMat_pow hd l hk] at hdiag
    have h0N : ¬ (0 = d - 1) := by omega
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      mul_one, jordanCornerMat_apply, true_and, h0N, ↓reduceIte, mul_zero, add_zero] at hdiag
    exact pow_ne_zero k hl_ne hdiag
  rw [hfu_eq k hAk_ne, heig.2.1, heig.2.2]
  have hzk := l2_opNorm_sq_linearExampleMat_pow hd l hk
  have hβ_val := posDefOpNorm_sq_pqMat hd l (by linarith) hL.1
  have hnum : (1 / q) * z k = z k / q := by ring
  have hden : 2 * Real.log (posDefOpNorm P hL.1 A) = Real.log (posDefOpNorm P hL.1 A ^ 2) := by
    rw [Real.log_pow (posDefOpNorm P hL.1 A) 2, Nat.cast_ofNat]
  rw [hnum, hden]
  dsimp [z, A] at hzk ⊢
  rw [hzk, hβ_val]

/-! ### 4.5.3 Non-constant decreasing Lyapunov sequence witness -/

/-- Non-vacuity witness for `lyapunov_gammaZeroDec`: on `Fin 2`, `A = (1 / 2 : ℝ) • 1 ≠ 0` with the
strictly decreasing sequence `P_k = diag(1, 1 + 1 / (k + 1))` satisfies all hypotheses of
`lyapunov_gammaZeroDec`, with `lamMax / lamMin` strictly decreasing. -/
theorem lyapunov_gammaZeroDec_nonconstant_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let P : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ pqMat 2 (1 + 1 / ((k : ℝ) + 1))
    ∃ hL : ∀ k, IsDiscreteLyapunovSol A (P k),
      A ≠ 0 ∧
      (∀ k, lamMaxPosDef (hL (k + 1)).1 / lamMinPosDef (hL (k + 1)).1 <
        lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1) ∧
      (∀ k, posDefOpNorm (P (k + 1)) (hL (k + 1)).1 A ≤
        posDefOpNorm (P k) (hL k).1 A) := by
  intro A P
  have hL : ∀ k : ℕ, IsDiscreteLyapunovSol A (P k) := by
    intro k
    have hqk : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by positivity
    have hPk : (P k).PosDef := pqMat_posDef hqk
    have hdiff : P k - Aᵀ * P k * A = (3 / 4 : ℝ) • P k := by
      ext i j
      simp only [A, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    refine ⟨hPk, ?_⟩
    rw [hdiff]
    exact hPk.smul (by norm_num)
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 : A 0 0 = 0 := by rw [h0]; rfl
    simp [A] at h00
  have hCond : ∀ k : ℕ, lamMaxPosDef (hL (k + 1)).1 / lamMinPosDef (hL (k + 1)).1 <
      lamMaxPosDef (hL k).1 / lamMinPosDef (hL k).1 := by
    intro k
    have hk1 : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hk2 : (1 : ℝ) ≤ 1 + 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      have : (0 : ℝ) ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith
    have he1 := pqMat_posDef_and_eigenvalues (d := 2) (by decide) hk1
    have he2 := pqMat_posDef_and_eigenvalues (d := 2) (by decide) hk2
    rw [he1.2.1, he1.2.2, he2.2.1, he2.2.2, div_one, div_one]
    have hlt : 1 / (((k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      norm_cast
      omega
    linarith
  have hNorm_eq : ∀ k : ℕ, posDefOpNorm (P k) (hL k).1 A = 1 / 2 := by
    intro k
    apply le_antisymm
    · refine (posDefOpNorm_le_iff (hL k).1 (by norm_num)).mpr fun x ↦ ?_
      have hAx : A *ᵥ x = (1 / 2 : ℝ) • x := by
        ext i; simp [A, Matrix.smul_mulVec]
      rw [hAx, posDefVecNorm_smul, abs_of_nonneg (by norm_num)]
    · let e0 : Fin 2 → ℝ := Pi.single 0 1
      have he0_ne : e0 ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0; simp [e0] at h0
      have hAx : A *ᵥ e0 = (1 / 2 : ℝ) • e0 := by
        ext i; simp [A, Matrix.smul_mulVec]
      have hle := posDefVecNorm_mulVec_le (P k) (hL k).1 A e0
      rw [hAx, posDefVecNorm_smul, abs_of_nonneg (by norm_num)] at hle
      exact le_of_mul_le_mul_right hle (posDefVecNorm_pos_of_ne_zero (hL k).1 he0_ne)
  exact ⟨hL, hA_ne, hCond, fun k ↦ by rw [hNorm_eq (k + 1), hNorm_eq k]⟩

end

end Papers.arxiv_2506_18409
