module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Humberto Gimenes Macedo and Luís Felipe Bueno, "An Inexact General Descent Method with
Applications in Differential Equation-Constrained Optimization", arXiv:2510.17581 (v1),
https://arxiv.org/abs/2510.17581. Original paper copyright (c) 2025 Humberto Gimenes Macedo
and Luís Felipe Bueno, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_17581.DECOAdjoint
public import Papers.arxiv_2510_17581.DiminishingSteps

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.PSeries

/-!
# IGDM Non-Vacuity, Sharpness Witnesses, and DECO/AISARA Termination

Concrete non-vacuity and sharpness witnesses for Sections 4–5 (`sections/conv_theory.tex`,
`sections/adjoint.tex`) of Macedo and Bueno (*An Inexact General Descent Method with Applications
in Differential Equation-Constrained Optimization*, `arXiv:2510.17581v1`).

## Main declarations

* `igdm_bounded_real_witness`: joint intended-domain satisfaction of all bounded-step-size IGDM
  hypotheses (`HasLipschitzGrad`, `BddBelow`, `IsGeneralDescentDir`, relative error bound
  `β < c₁ / (c₂ * √(L + 1))`, shrunk interval membership) and convergence `z k → 0` on `ℝ`.
* `igdm_not_monotone_of_step_gt_upper`: sharpness of the upper admissible step-size endpoint `t₂`.
* `igdm_not_monotone_of_large_beta`: sharpness of the relative-error threshold `β < c₁ / (c₂ √L')`
  with strictly positive step sizes `t k = 1 / 2`.
* `igdm_diminishing_not_tendsto_of_summable_steps`: necessity of `∑ t k = ∞` in Theorem 4.4.
* `igdm_isl_step_omission_witness`: concrete `c₂' = 2` counterexample showing that the factor `c₂'`
  cannot be dropped from `‖z_{k+1} - z_k‖ ≤ c₂' t_k ‖ḡ(z_k)‖` in Eq. (34)
  (`sections/conv_theory.tex:348-351`) of Lemma 4.4.
* `deco_igdm_bounded_witness_fin_two`: concrete `Fin 2` non-scalar affine DECO problem with
  strictly nonzero state and adjoint residuals satisfying all hypotheses of
  `igdm_bounded_step_convergence` jointly.
* `igdm_diminishing_witness_fin_two`: concrete `Fin 2` non-scalar quadratic witness with
  strictly nonzero summable gradient errors and diminishing steps `t k = 1 / (k + 2)` satisfying
  all hypotheses of `igdm_diminishing_step_convergence` and
  `igdm_diminishing_step_summable_weighted_sq` jointly.
* `sk_dir_primal_witness_fin_two`: concrete `Fin 2` primal SPD preconditioned descent direction
  witness (`H k = diag(2, 3)`) verifying `isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc` and
  `exists_isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc`.
* `aisara_termination_witness_fin_two`: concrete `Fin 2` non-scalar affine DECO witness with
  strictly nonzero state and adjoint residuals verifying all hypotheses and finite-step
  termination of both `aisara_inner_loop_terminates` and `aisara_outer_loop_terminates`.

## Source correspondence

Corresponds to `sections/conv_theory.tex` and
`sections/adjoint.tex` (`arXiv:2510.17581v1`):

* Lemma 4.3 (`lines 175-198`), Theorem 4.3 (`lines 231-246`): `igdm_bounded_real_witness`,
  `igdm_not_monotone_of_step_gt_upper`, `igdm_not_monotone_of_large_beta`,
  `deco_igdm_bounded_witness_fin_two`.
* Lemma 4.4 (`lines 293-307`), Theorem 4.4 (`lines 379-389`): `igdm_diminishing_witness_fin_two`,
  `igdm_diminishing_not_tendsto_of_summable_steps`, `igdm_isl_step_omission_witness`.
* Theorem 4.5 (`lines 450-463`): `sk_dir_primal_witness_fin_two`.
* Algorithm 2 (`sections/adjoint.tex:56-103`): `aisara_termination_witness_fin_two`.

## Formalization Notes

In `sections/conv_theory.tex` (lines 329-358), the proof of Lemma 4.4 omits the
direction-bound factor `c₂'` in Eq. (34) (`lines 348-351`) and divides by `L` in
Eq. (32) (`lines 330-333`). `igdm_isl_step_omission_witness` explicitly disproves the
omitted-`c₂'` step inequality `L * ‖z_{k+1} - z_k‖ ≤ L * (t_k * ‖ḡ(z_k)‖)` on `f x = x ^ 2 / 2`
with `c₂' = 2`, while the statement of Lemma 4.4 itself holds under all `0 ≤ L` and `0 < c₂'`.
-/

public section

noncomputable section

open Filter Set TauCeti Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2510_17581

private lemma hasLipschitzGrad_half_sq :
    HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) id := by
  have h := TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  have hfun : (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = fun x : ℝ ↦ x ^ 2 / 2 := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  rw [hfun] at h
  exact h

private lemma isGeneralDescentDir_neg_real (g : ℕ → ℝ) :
    IsGeneralDescentDir g (fun k ↦ -g k) 1 1 := by
  intro k
  refine ⟨?_, ?_⟩
  · simp [sq]
  · simp [norm_neg]

private lemma isGeneralDescentDir_neg_two_real (g : ℕ → ℝ) :
    IsGeneralDescentDir g (fun k ↦ -2 * g k) 2 2 := by
  intro k
  refine ⟨?_, ?_⟩
  · simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (g k)]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_two]

/-- **Bounded-step non-vacuity witness**: on `ℝ` with `f x = x ^ 2 / 2` (`L = 1`),
`β = 1 / 2 < 1 / √2`, constant step size `t k = 1 / 2`, `γ = 1 / 8`, and `g k = (3 / 2) * z k`,
every hypothesis of `igdm_bounded_step_convergence` holds jointly and `z k → 0`. -/
theorem igdm_bounded_real_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    ∃ (z g s : ℕ → ℝ) (t δ : ℕ → ℝ) (β γ : ℝ),
      HasLipschitzGrad 1 f id ∧
      BddBelow (Set.range f) ∧
      0 ≤ β ∧ β < 1 / (1 * Real.sqrt (1 + 1)) ∧
      γ ∈ Set.Ioc 0 ((igdmStepUpper 1 1 1 β - igdmStepLower 1 1 1 β) / 2) ∧
      (∀ k, z (k + 1) = z k + t k • s k) ∧
      IsGeneralDescentDir g s 1 1 ∧
      (∀ k, 0 ≤ δ k) ∧
      (∀ k, ‖g k - id (z k)‖ ≤ δ k) ∧
      (∀ k, δ k ≤ β * ‖g k‖) ∧
      (∀ k, t k ∈ Set.Icc (igdmStepLower 1 1 1 β + γ) (igdmStepUpper 1 1 1 β - γ)) ∧
      (∀ k, f (z (k + 1)) ≤ f (z k)) ∧
      Tendsto g atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 0) := by
  intro f
  let z : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ k
  let g : ℕ → ℝ := fun k ↦ (3 / 2 : ℝ) * z k
  let s : ℕ → ℝ := fun k ↦ -g k
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * |g k|
  let β : ℝ := 1 / 2
  let γ : ℝ := 1 / 8
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; dsimp [f]; positivity⟩
  have hβ_lt : β < 1 / (1 * Real.sqrt (1 + 1)) := by
    rw [one_mul, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have hsq : Real.sqrt (1 + 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc β * Real.sqrt (1 + 1) = (1 / 2 : ℝ) * Real.sqrt (1 + 1) := rfl
      _ < (1 / 2 : ℝ) * 2 := mul_lt_mul_of_pos_left hsq (by norm_num)
      _ = 1 := by norm_num
  have hΔ : igdmDiscr 1 1 1 β = 1 / 2 := by
    rw [igdmDiscr_def]; dsimp [β]; norm_num
  have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 / 2 : ℝ) := by
    rw [Real.le_sqrt' (by norm_num)]
    norm_num
  have ht1 : igdmStepLower 1 1 1 β + γ ≤ 1 / 2 := by
    rw [igdmStepLower_def, hΔ]
    dsimp [γ]
    linarith
  have ht2 : (1 / 2 : ℝ) ≤ igdmStepUpper 1 1 1 β - γ := by
    rw [igdmStepUpper_def, hΔ]
    dsimp [γ]
    linarith
  have hγ_mem : γ ∈ Set.Ioc 0 ((igdmStepUpper 1 1 1 β - igdmStepLower 1 1 1 β) / 2) := by
    refine ⟨by norm_num [γ], ?_⟩
    rw [igdmStepUpper_def, igdmStepLower_def, hΔ]
    dsimp [γ]
    linarith
  have hstep : ∀ k, z (k + 1) = z k + t k • s k := fun k ↦ by
    dsimp [z, g, s, t]; rw [pow_succ']; ring
  have herr : ∀ k, ‖g k - id (z k)‖ ≤ δ k := fun k ↦ by
    dsimp [g, δ, z]
    have hpow : 0 < (1 / 4 : ℝ) ^ k := by positivity
    rw [abs_of_pos (by linarith : 0 < 3 / 2 * (1 / 4 : ℝ) ^ k - (1 / 4 : ℝ) ^ k)]
    rw [abs_of_pos (by linarith : 0 < 3 / 2 * (1 / 4 : ℝ) ^ k)]
    linarith
  have hconv := igdm_bounded_step_convergence hasLipschitzGrad_half_sq hbdd one_pos one_pos
    (by norm_num) hβ_lt hγ_mem hstep (isGeneralDescentDir_neg_real g) (fun k ↦ by positivity)
    herr (fun k ↦ by dsimp [δ, β]; simp) (fun k ↦ ⟨ht1, ht2⟩)
  exact ⟨z, g, s, t, δ, β, γ, hasLipschitzGrad_half_sq, hbdd, by norm_num, hβ_lt, hγ_mem,
    hstep, isGeneralDescentDir_neg_real g, fun k ↦ by positivity, herr,
    fun k ↦ by dsimp [δ, β]; simp, fun k ↦ ⟨ht1, ht2⟩, hconv.1, hconv.2.1,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩

/-- **Step-size interval sharpness**: on `f x = x ^ 2 / 2` with exact gradient `g k = z k`
(`β = 0`, `t₂ = 1`), taking step size `t₀ = 5 / 2 > t₂` violates monotonic descent. -/
theorem igdm_not_monotone_of_step_gt_upper :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    ∃ (z g s : ℕ → ℝ) (t : ℕ → ℝ),
      (∀ k, z (k + 1) = z k + t k • s k) ∧
      IsGeneralDescentDir g s 1 1 ∧
      (∀ k, g k = id (z k)) ∧
      igdmStepUpper 1 1 1 0 < t 0 ∧
      f (z 0) < f (z 1) := by
  let z : ℕ → ℝ := fun k ↦ (-3 / 2 : ℝ) ^ k
  let g : ℕ → ℝ := z
  let s : ℕ → ℝ := fun k ↦ -z k
  let t : ℕ → ℝ := fun _ ↦ 5 / 2
  refine ⟨z, g, s, t, ?_, isGeneralDescentDir_neg_real g, fun _ ↦ rfl, ?_, ?_⟩
  · intro k; dsimp [z, s, t]; rw [pow_succ']; ring
  · rw [igdmStepUpper_zero_beta 1 zero_le_one 1]; norm_num [t]
  · dsimp [z]; norm_num

/-- **Relative-error threshold sharpness**: on `f x = x ^ 2 / 2` (`L = 1`), when `β = 1` exceeds
`1 / √2`, monotonic descent can fail even with positive step sizes `t k = 1 / 2` (`t₀ = 1 / 2`).
-/
theorem igdm_not_monotone_of_large_beta :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    ∃ (z g s : ℕ → ℝ) (t δ : ℕ → ℝ),
      1 / (1 * Real.sqrt (1 + 1)) < (1 : ℝ) ∧
      (∀ k, 0 < t k) ∧
      (∀ k, z (k + 1) = z k + t k • s k) ∧
      IsGeneralDescentDir g s 1 1 ∧
      (∀ k, 0 ≤ δ k) ∧
      (∀ k, ‖g k - id (z k)‖ ≤ δ k) ∧
      (∀ k, δ k ≤ 1 * ‖g k‖) ∧
      t 0 = 1 / 2 ∧
      f (z 0) < f (z 1) := by
  let z : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (-3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k - 1)
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 5 else z k
  let s : ℕ → ℝ := fun k ↦ -g k
  let t : ℕ → ℝ := fun _ ↦ 1 / 2
  let δ : ℕ → ℝ := fun k ↦ if k = 0 then 4 else 0
  refine ⟨z, g, s, t, δ, ?_, fun _ ↦ by norm_num, ?_, isGeneralDescentDir_neg_real g, ?_, ?_, ?_,
    rfl, ?_⟩
  · rw [one_mul, div_lt_one (Real.sqrt_pos.2 (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · intro k
    cases k with
    | zero => norm_num [z, s, t, g]
    | succ k =>
      simp only [z, g, s, t, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, smul_eq_mul]
      rw [pow_succ']
      ring
  · intro k
    cases k <;> norm_num [δ]
  · intro k
    cases k with
    | zero => norm_num [g, z, δ]
    | succ k => simp [g, δ]
  · intro k
    cases k with
    | zero => norm_num [δ, g]
    | succ k => simp [δ]
  · norm_num [z]

/-- **Diminishing-step non-summability sharpness**: with square-summable but summable steps
`t k = (1 / 2) ^ (k + 2)` (`∑ t k < ∞`) on `f x = x ^ 2 / 2`, exact gradient descent starting at
`z 0 = 1` remains bounded below by `1 / 2` and fails to converge to `0`. -/
theorem igdm_diminishing_not_tendsto_of_summable_steps :
    ∃ (z g s : ℕ → ℝ) (t : ℕ → ℝ),
      (∀ k, 0 < t k) ∧
      Summable (fun k ↦ t k ^ 2) ∧
      Summable t ∧
      (∀ k, z (k + 1) = z k + t k • s k) ∧
      IsGeneralDescentDir g s 1 1 ∧
      (∀ k, g k = id (z k)) ∧
      ¬ Tendsto g atTop (𝓝 0) := by
  let t : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  let z : ℕ → ℝ := Nat.rec 1 (fun k zk ↦ zk * (1 - t k))
  let g : ℕ → ℝ := z
  let s : ℕ → ℝ := fun k ↦ -g k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_sum : Summable t := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hrew : t = fun k ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; dsimp [t]; rw [pow_add]; ring
    rw [hrew]
    exact hgeom.mul_left (1 / 4)
  have ht_sq_sum : Summable (fun k ↦ t k ^ 2) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hrew : (fun k : ℕ ↦ t k ^ 2) = fun k ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
      ext k; dsimp [t]; rw [pow_add, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
    rw [hrew]
    exact hgeom.mul_left (1 / 16)
  have hz_lower : ∀ k, 1 - ∑ j ∈ Finset.range k, t j ≤ z k := by
    intro k
    induction k with
    | zero => norm_num [z]
    | succ k ih =>
      have ht_lt1 : t k ≤ 1 := by
        dsimp [t]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hrec : z (k + 1) = z k * (1 - t k) := rfl
      rw [hrec, Finset.sum_range_succ]
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, t j :=
        Finset.sum_nonneg fun j _ ↦ (ht_pos j).le
      have hmul : (1 - ∑ j ∈ Finset.range k, t j) * (1 - t k) ≤ z k * (1 - t k) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.2 ht_lt1)
      have ht_nonneg : 0 ≤ t k := (ht_pos k).le
      nlinarith
  have hsum_le : ∀ k, ∑ j ∈ Finset.range k, t j ≤ 1 / 2 := by
    intro k
    have hgeom : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ']
        ring
    change ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 2) ≤ 1 / 2
    rw [hgeom]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith
  have hz_half : ∀ k, 1 / 2 ≤ z k := fun k ↦ by linarith [hz_lower k, hsum_le k]
  refine ⟨z, g, s, t, ht_pos, ht_sq_sum, ht_sum, ?_, isGeneralDescentDir_neg_real g,
    fun _ ↦ rfl, ?_⟩
  · intro k
    change z k * (1 - t k) = z k + t k • (-z k)
    simp only [smul_eq_mul]; ring
  · intro htend
    have hlim : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hz_half)
    norm_num at hlim

/-- **Disproof of the omitted-`c₂'` step inequality in Lemma 4.4 (Eq. (34),
`sections/conv_theory.tex:348-351`)**: on `f x = x ^ 2 / 2` (`L = 1`) with `c₁' = 2`, `c₂' = 2`,
`s k = -2 * g k`, `δ k = 0`, and `t k = 1 / 4`, every hypothesis of Lemma 4.4 holds, yet
`L * ‖z 1 - z 0‖ = 1 / 2 > 1 / 4 = L * (t 0 * ‖g 0‖)`, whereas the repaired inequality with `c₂'`
(`L * ‖z 1 - z 0‖ ≤ L * c₂' * (t 0 * ‖g 0‖)`) holds. -/
theorem igdm_isl_step_omission_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let t : ℕ → ℝ := fun _ ↦ 1 / 4
    let z : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let g : ℕ → ℝ := z
    let s : ℕ → ℝ := fun k ↦ -2 * g k
    let δ : ℕ → ℝ := fun _ ↦ 0
    HasLipschitzGrad (1 : ℝ) f id ∧
      BddBelow (Set.range f) ∧
      (∀ k, 0 < t k) ∧
      Summable δ ∧
      (∀ k, z (k + 1) = z k + t k • s k) ∧
      IsGeneralDescentDir g s 2 2 ∧
      (∀ k, ‖g k - id (z k)‖ ≤ δ k) ∧
      Summable (fun k ↦ t k * ‖g k‖ ^ 2) ∧
      Filter.liminf (fun k ↦ (‖g k‖ : EReal)) atTop = 0 ∧
      (1 : ℝ) * (t 0 * ‖g 0‖) < (1 : ℝ) * ‖z 1 - z 0‖ ∧
      (1 : ℝ) * ‖z 1 - z 0‖ ≤ (1 : ℝ) * 2 * (t 0 * ‖g 0‖) := by
  intro f t z g s δ
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; dsimp [f]; positivity⟩
  have hstep : ∀ k, z (k + 1) = z k + t k • s k := fun k ↦ by
    dsimp [z, t, s, g]; rw [pow_succ']; ring
  have hw_sum : Summable (fun k ↦ t k * ‖g k‖ ^ 2) := by
    have hrew : (fun k ↦ t k * ‖g k‖ ^ 2) = fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
      ext k
      dsimp [t, g, z]
      rw [abs_of_nonneg (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [hrew]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hliminf : Filter.liminf (fun k ↦ (‖g k‖ : EReal)) atTop = 0 := by
    have ht0 : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 0) := by
      have hrew : (fun k ↦ ‖g k‖) = fun k ↦ (1 / 2 : ℝ) ^ k := by
        ext k; dsimp [g, z]; rw [abs_of_nonneg (by positivity)]
      rw [hrew]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (EReal.tendsto_coe.mpr ht0).liminf_eq
  refine ⟨hasLipschitzGrad_half_sq, hbdd, fun _ ↦ by norm_num, summable_zero, hstep,
    isGeneralDescentDir_neg_two_real g, fun _ ↦ by simp [g, δ], hw_sum, hliminf, ?_, ?_⟩
  · dsimp [t, g, z]; norm_num
  · dsimp [t, g, z]; norm_num

/-- **DECO-coupled intended-domain bounded IGDM witness**: on `EuclideanSpace ℝ (Fin 2)` with
non-scalar diagonal operator `A z = diag(2, 3)`, `b z = z`, `F z y = (1 / 2) * ‖y‖ ^ 2`, exact
reduced objective `F̃ z = (1 / 2) * ((z 0) ^ 2 / 4 + (z 1) ^ 2 / 9)` (`L = 1 / 4`), strictly
inexact states `uBar k ≠ u (z k)` and adjoints `ψBar k ≠ ψ_exact` (`‖R‖ > 0` and `‖R_ψ‖ > 0`),
constant step `t k = 1`, `β = 1 / 4`, and `γ = 1 / 4`, every hypothesis of
`igdm_bounded_step_convergence` holds jointly and `z k → 0`. -/
theorem deco_igdm_bounded_witness_fin_two :
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal ![2, 3]
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let R := decoAffineResidual A b
    let u := decoExactState A b
    let Ftil := decoReducedObj F u
    let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 ![(7 / 10 : ℝ) ^ k, (7 / 8 : ℝ) ^ k]
    let uBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 ![(11 / 20 : ℝ) * z k 0, (11 / 30 : ℝ) * z k 1]
    let ψBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 ![(3 / 10 : ℝ) * z k 0, (1 / 8 : ℝ) * z k 1]
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ decoInexactGrad R F (z k) (uBar k) (ψBar k)
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -g k
    let t : ℕ → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) * ‖g k‖
    let β : ℝ := 1 / 4
    let γ : ℝ := 1 / 4
    HasLipschitzGrad (1 / 4 : ℝ) Ftil (decoGrad Ftil) ∧
      BddBelow (Set.range Ftil) ∧
      0 ≤ β ∧ β < 1 / (1 * Real.sqrt (1 / 4 + 1)) ∧
      γ ∈ Set.Ioc 0 ((igdmStepUpper (1 / 4) 1 1 β - igdmStepLower (1 / 4) 1 1 β) / 2) ∧
      (∀ k, R (z k) (uBar k) ≠ 0) ∧
      (∀ k, decoAdjResidual R F (ψBar k) (z k) (uBar k) ≠ 0) ∧
      (∀ k, z (k + 1) = z k + t k • s k) ∧
      IsGeneralDescentDir g s 1 1 ∧
      (∀ k, 0 ≤ δ k) ∧
      (∀ k, ‖g k - decoGrad Ftil (z k)‖ ≤ δ k) ∧
      (∀ k, δ k ≤ β * ‖g k‖) ∧
      (∀ k, t k ∈ Set.Icc (igdmStepLower (1 / 4) 1 1 β + γ)
        (igdmStepUpper (1 / 4) 1 1 β - γ)) ∧
      (∀ k, Ftil (z (k + 1)) ≤ Ftil (z k)) ∧
      Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ decoGrad Ftil (z k)) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 0) := by
  intro A b F R u Ftil z uBar ψBar g s t δ β γ
  have hA_inv : (Matrix.diagonal (![2, 3] : Fin 2 → ℝ))⁻¹ =
      Matrix.diagonal ![(1 / 2 : ℝ), (1 / 3 : ℝ)] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hu_comp : ∀ w : EuclideanSpace ℝ (Fin 2),
      u w = WithLp.toLp 2 ![w 0 / 2, w 1 / 3] := by
    intro w
    apply WithLp.ofLp_injective 2
    ext i
    dsimp [u]
    change ((A w)⁻¹ *ᵥ (b w).ofLp) i = (![w 0 / 2, w 1 / 3] : Fin 2 → ℝ) i
    rw [show A w = Matrix.diagonal ![2, 3] from rfl, hA_inv, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [b, div_eq_mul_inv, mul_comm]
  have hFtil_eq : Ftil = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 8 : ℝ) * (w 0) ^ 2 + (1 / 18 : ℝ) * (w 1) ^ 2 := by
    ext w
    dsimp [Ftil, F]
    rw [hu_comp w, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [div_eq_mul_inv]
    ring
  have hFtil_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt Ftil
        (((w 0 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
          ((w 1 / 9 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) w := by
    intro w
    rw [hFtil_eq]
    have h0 : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 8 : ℝ) * (w' 0) ^ 2)
        ((w 0 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) w := by
      have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := w)).pow 2
      refine (hsq.const_mul (1 / 8 : ℝ)).congr_fderiv ?_
      ext v; simp; ring
    have h1 : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 18 : ℝ) * (w' 1) ^ 2)
        ((w 1 / 9 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) w := by
      have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := w)).pow 2
      refine (hsq.const_mul (1 / 18 : ℝ)).congr_fderiv ?_
      ext v; simp; ring
    exact h0.add h1
  have hdiff : Differentiable ℝ Ftil := fun w ↦ (hFtil_fderiv w).differentiableAt
  have hgrad_comp : ∀ w : EuclideanSpace ℝ (Fin 2),
      decoGrad Ftil w = WithLp.toLp 2 ![w 0 / 4, w 1 / 9] := by
    intro w
    apply WithLp.ofLp_injective 2
    ext i
    rw [decoGrad_apply, (hFtil_fderiv w).fderiv]
    fin_cases i <;> simp
  have hL : HasLipschitzGrad (1 / 4 : ℝ) Ftil (decoGrad Ftil) := by
    refine hasLipschitzGrad_decoGrad (by norm_num) hdiff fun w₁ w₂ ↦ ?_
    rw [hgrad_comp w₁, hgrad_comp w₂, ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * ‖w₁ - w₂‖)]
    rw [PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    have hn : ‖w₁ - w₂‖ ^ 2 = (w₁ 0 - w₂ 0) ^ 2 + (w₁ 1 - w₂ 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, hn]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w₁ 1 - w₂ 1)]
  have hbdd : BddBelow (Set.range Ftil) := ⟨0, by
    rintro _ ⟨w, rfl⟩
    rw [hFtil_eq]
    positivity⟩
  have hg_eq : ∀ k, g k = ψBar k := by
    intro k
    have hgradZ : decoPartialGradZ F (z k) (uBar k) = 0 := by
      ext j; simp [decoPartialGradZ_apply, F]
    have hjacZ : decoPartialJacZ R (z k) (uBar k) = -1 := by
      have hA_diff : DifferentiableAt ℝ A (z k) :=
        differentiableAt_const (Matrix.diagonal (![2, 3] : Fin 2 → ℝ))
      rw [decoPartialJacZ_decoAffineResidual hA_diff differentiableAt_id (uBar k)]
      ext i j
      have hA0 : fderiv ℝ A (z k) = 0 := fderiv_const_apply _
      have hb_diff : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 2) ↦ (b z') i) (z k) =
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i := by
        have hproj : (fun z' : EuclideanSpace ℝ (Fin 2) ↦ (b z') i) =
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i := rfl
        rw [hproj, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.fderiv]
      rw [Matrix.sub_apply, Matrix.of_apply, decoJacobian_apply, hA0, hb_diff]
      simp [PiLp.single_apply, Matrix.one_apply]
    apply WithLp.ofLp_injective 2
    ext i
    rw [show g k = decoInexactGrad R F (z k) (uBar k) (ψBar k) from rfl,
      decoInexactGrad_apply, hgradZ, hjacZ, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mulVec, Matrix.one_mulVec]
    simp
  have hz_pos0 : ∀ k, 0 < z k 0 := fun k ↦ by dsimp [z]; positivity
  have hz_pos1 : ∀ k, 0 < z k 1 := fun k ↦ by dsimp [z]; positivity
  have hR_ne : ∀ k, R (z k) (uBar k) ≠ 0 := by
    intro k h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hz0 := (hz_pos0 k).ne'
    simp only [R, decoAffineResidual_apply, A, b, uBar, Matrix.mulVec_diagonal, PiLp.zero_apply,
      Matrix.cons_val_zero, id_eq] at hval
    have : z k 0 = 0 := by linarith
    exact hz0 this
  have hAdj_ne : ∀ k, decoAdjResidual R F (ψBar k) (z k) (uBar k) ≠ 0 := by
    intro k h0
    have hgradY : decoPartialGradY F (z k) (uBar k) = uBar k := by
      have hnorm : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2)
          (innerSL ℝ (uBar k)) (uBar k) := by
        have h := (TauCeti.hasLipschitzGrad_half_norm_sq
          (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt (uBar k)
        simpa [div_eq_inv_mul, mul_comm] using h
      ext i
      rw [decoPartialGradY_apply]
      change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2) (uBar k)
        (EuclideanSpace.single i 1) = uBar k i
      rw [hnorm.fderiv]
      simp [EuclideanSpace.inner_single_right]
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [decoAdjResidual_apply, decoPartialJacY_decoAffineResidual, hgradY] at hval
    simp only [A, Matrix.diagonal_transpose, Matrix.mulVec_diagonal, PiLp.zero_apply,
      ψBar, uBar, Matrix.cons_val_zero] at hval
    have : z k 0 = 0 := by linarith
    exact (hz_pos0 k).ne' this
  have hstep : ∀ k, z (k + 1) = z k + t k • s k := by
    intro k
    apply WithLp.ofLp_injective 2
    ext i
    simp only [s, hg_eq, t, one_smul, PiLp.add_apply, PiLp.neg_apply, z, ψBar]
    fin_cases i
    · dsimp; rw [pow_succ']; ring
    · dsimp; rw [pow_succ']; ring
  have herr : ∀ k, ‖g k - decoGrad Ftil (z k)‖ ≤ δ k := by
    intro k
    rw [hg_eq, hgrad_comp]
    dsimp [δ]
    rw [hg_eq, ← Real.sqrt_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * ‖ψBar k‖)]
    rw [PiLp.norm_eq_of_L2]
    apply Real.sqrt_le_sqrt
    have hnorm_ψ : ‖ψBar k‖ ^ 2 = (ψBar k 0) ^ 2 + (ψBar k 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, hnorm_ψ]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, ψBar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z k 0), sq_nonneg (z k 1)]
  have hdir : IsGeneralDescentDir g s 1 1 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · simp only [s, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, one_mul, le_refl]
    · simp only [s, norm_neg, one_mul, le_refl]
  have hβ_lt : β < 1 / (1 * Real.sqrt (1 / 4 + 1)) := by
    rw [one_mul, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    have hsq : Real.sqrt (1 / 4 + 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp [β]; linarith
  have hsqrt_discr : 7 / 8 < Real.sqrt (igdmDiscr (1 / 4) 1 1 β) :=
    Real.lt_sqrt_of_sq_lt (by norm_num [igdmDiscr_def, β])
  have ht1 : igdmStepLower (1 / 4) 1 1 β + γ ≤ 1 := by
    rw [igdmStepLower_def]
    dsimp [γ]
    norm_num
    linarith
  have ht2 : (1 : ℝ) ≤ igdmStepUpper (1 / 4) 1 1 β - γ := by
    rw [igdmStepUpper_def]
    dsimp [γ]
    norm_num
    linarith
  have hγ_mem :
      γ ∈ Set.Ioc 0 ((igdmStepUpper (1 / 4) 1 1 β - igdmStepLower (1 / 4) 1 1 β) / 2) := by
    refine ⟨by norm_num [γ], ?_⟩
    rw [igdmStepUpper_def, igdmStepLower_def]
    dsimp [γ]
    norm_num
    linarith
  have hconv := igdm_bounded_step_convergence hL hbdd one_pos one_pos (by norm_num) hβ_lt hγ_mem
    hstep hdir (fun k ↦ by positivity) herr (fun k ↦ le_rfl) (fun k ↦ ⟨ht1, ht2⟩)
  have hz_tend : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound_norm : ∀ k, ‖z k‖ ≤ (7 / 8 : ℝ) ^ k * 2 := by
      intro k
      have hpow0 : (7 / 10 : ℝ) ^ k ≤ (7 / 8 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by norm_num) k
      have hnonneg0 : 0 ≤ (7 / 10 : ℝ) ^ k := by positivity
      have hnonneg1 : 0 ≤ (7 / 8 : ℝ) ^ k := by positivity
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (7 / 8 : ℝ) ^ k * 2)]
      rw [PiLp.norm_eq_of_L2]
      apply Real.sqrt_le_sqrt
      simp only [Fin.sum_univ_two, z, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hsq0 : ((7 / 10 : ℝ) ^ k) ^ 2 ≤ ((7 / 8 : ℝ) ^ k) ^ 2 :=
        pow_le_pow_left₀ hnonneg0 hpow0 2
      nlinarith [sq_nonneg ((7 / 8 : ℝ) ^ k)]
    exact squeeze_zero (fun k ↦ norm_nonneg _) hbound_norm
      (by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ))
          (by norm_num) (by norm_num)).mul_const 2)
  exact ⟨hL, hbdd, by norm_num, hβ_lt, hγ_mem, hR_ne, hAdj_ne, hstep, hdir,
    fun k ↦ by positivity, herr, fun k ↦ le_rfl, fun k ↦ ⟨ht1, ht2⟩,
    hconv.1, hconv.2.1, hconv.2.2.1, hz_tend⟩

/-- **Diminishing-step non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with non-scalar
quadratic objective `f w = (1 / 2) * (w 0) ^ 2 + (w 1) ^ 2` (`L = 2`), diminishing steps
`t k = 1 / (k + 2)`, strictly nonzero summable gradient errors `δ k = (1 / 2) ^ k`, and steepest
inexact descent `s k = -g k`, every hypothesis of `igdm_diminishing_step_convergence` and
`igdm_diminishing_step_summable_weighted_sq` holds jointly. -/
theorem igdm_diminishing_witness_fin_two :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + (w 1) ^ 2
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun w ↦ WithLp.toLp 2 ![w 0, 2 * w 1]
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let z : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec !₂[1, 1]
        (fun k zk ↦ zk + t k • (-(grad zk + WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, 0])))
    let g : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ grad (z k) + WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, 0]
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ -g k
    HasLipschitzGrad (2 : ℝ) f grad ∧
      BddBelow (Set.range f) ∧
      z 0 = !₂[1, 1] ∧
      (∀ k, z (k + 1) = z k + t k • s k) ∧
      (∀ k, 0 < t k) ∧
      Summable (fun k ↦ t k ^ 2) ∧
      ¬ Summable t ∧
      IsGeneralDescentDir g s 1 1 ∧
      (∀ k, 0 ≤ δ k) ∧
      Summable δ ∧
      (∀ k, g k ≠ grad (z k)) ∧
      (∀ k, ‖g k - grad (z k)‖ ≤ δ k) ∧
      Summable (fun k ↦ t k * ‖g k‖ ^ 2) ∧
      Tendsto g atTop (𝓝 0) ∧
      Tendsto (fun k ↦ grad (z k)) atTop (𝓝 0) ∧
      ∀ zStar, MapClusterPt zStar atTop z → grad zStar = 0 := by
  intro f grad t δ z g s
  have hL : HasLipschitzGrad (2 : ℝ) f grad := by
    refine ⟨by norm_num, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
    · have h0 : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w' 0) ^ 2)
          (w 0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) w := by
        have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := w)).pow 2
        refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        ext v; simp; ring
      have h1 : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin 2) ↦ (w' 1) ^ 2)
          ((2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) w := by
        have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := w)).pow 2
        refine hsq.congr_fderiv ?_
        ext v; simp
      refine (h0.add h1).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two, grad,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    · rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) * ‖w₁ - w₂‖), PiLp.norm_eq_of_L2]
      apply Real.sqrt_le_sqrt
      have hn : ‖w₁ - w₂‖ ^ 2 = (w₁ 0 - w₂ 0) ^ 2 + (w₁ 1 - w₂ 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, hn]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, grad, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (w₁ 0 - w₂ 0)]
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨w, rfl⟩; dsimp [f]; positivity⟩
  have hz0 : z 0 = !₂[1, 1] := rfl
  have hstep : ∀ k, z (k + 1) = z k + t k • s k := fun _ ↦ rfl
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_sq_sum : Summable (fun k ↦ t k ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    have hshift : Summable (fun k : ℕ ↦ (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (k + 2)) :=
      (summable_nat_add_iff 2).2 hbase
    refine hshift.congr fun k ↦ ?_
    dsimp [t]
    push_cast
    rw [one_div_pow]
  have ht_not_sum : ¬ Summable t := by
    intro hsum
    have hshift : Summable (fun k : ℕ ↦ (fun n : ℕ ↦ 1 / (n : ℝ)) (k + 2)) := by
      refine hsum.congr fun k ↦ ?_
      dsimp [t]
      push_cast
      ring
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hshift)
  have hdir : IsGeneralDescentDir g s 1 1 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · simp only [s, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, one_mul, le_refl]
    · simp only [s, norm_neg, one_mul, le_refl]
  have hδ_nonneg : ∀ k, 0 ≤ δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_sum : Summable δ := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg_ne : ∀ k, g k ≠ grad (z k) := by
    intro k hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simp only [g, PiLp.add_apply, Matrix.cons_val_zero] at h0
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have herr : ∀ k, ‖g k - grad (z k)‖ ≤ δ k := by
    intro k
    have hdiff : g k - grad (z k) = WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, 0] := by
      dsimp [g]; abel
    rw [hdiff, PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, δ]
  have hw_sum := igdm_diminishing_step_summable_weighted_sq hL hbdd one_pos one_pos
    hstep ht_pos ht_sq_sum hdir hδ_nonneg hδ_sum herr
  have hconv := igdm_diminishing_step_convergence hL hbdd one_pos one_pos
    hstep ht_pos ht_sq_sum ht_not_sum hdir hδ_nonneg hδ_sum herr
  exact ⟨hL, hbdd, hz0, hstep, ht_pos, ht_sq_sum, ht_not_sum, hdir, hδ_nonneg, hδ_sum,
    hg_ne, herr, hw_sum, hconv.1, hconv.2.1, hconv.2.2⟩

private lemma eigenvalues_mem_Icc_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {μ η : ℝ} (hd : ∀ j, μ ≤ d j ∧ d j ≤ η) (i : ι) :
    μ ≤ (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)).eigenvalues i ≤ η := by
  let B : Matrix ι ι ℝ := Matrix.diagonal d
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)
  let v : ι → ℝ := (hH.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hnorm := hH.eigenvectorBasis.norm_eq_one i
    have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [v, dotProduct, Real.norm_eq_abs, sq]
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hquad_eq : v ⬝ᵥ (B *ᵥ v) = hH.eigenvalues i := by
    have hv_eig : B *ᵥ v = hH.eigenvalues i • v := hH.mulVec_eigenvectorBasis i
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  have hsum : v ⬝ᵥ (B *ᵥ v) = ∑ j : ι, d j * v j ^ 2 := by
    simp only [B, Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlow : μ ≤ ∑ j : ι, d j * v j ^ 2 := by
    calc μ = μ * (v ⬝ᵥ v) := by rw [hv_norm, mul_one]
      _ = ∑ j : ι, μ * v j ^ 2 := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ ≤ ∑ j : ι, d j * v j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hd j).1 (sq_nonneg _)
  have hhigh : ∑ j : ι, d j * v j ^ 2 ≤ η := by
    calc ∑ j : ι, d j * v j ^ 2 ≤ ∑ j : ι, η * v j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hd j).2 (sq_nonneg _)
      _ = η * (v ⬝ᵥ v) := by
          simp only [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = η := by rw [hv_norm, mul_one]
  rw [← hquad_eq, hsum]
  exact ⟨hlow, hhigh⟩

/-- **Primal SPD preconditioned direction witness**: on `EuclideanSpace ℝ (Fin 2)` with constant
diagonal SPD matrix `H k = diag(2, 3)` (eigenvalues in `[2, 3]`), nonzero `g k`, and
`H k *ᵥ s k = -g k`, both `isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc` and
`exists_isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc` hold with constants `(1 / 3, 1 / 2)`. -/
theorem sk_dir_primal_witness_fin_two :
    let H : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![2, 3]
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, (1 / 3 : ℝ) ^ k]
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 ![-(1 / 2 : ℝ) * g k 0, -(1 / 3 : ℝ) * g k 1]
    (∀ k, g k ≠ 0) ∧
      (∀ k, (H k).IsSymm) ∧
      (∀ (_ : ℕ) (i : Fin 2), (2 : ℝ) ≤ (Matrix.isHermitian_iff_isSymm.mpr
          (Matrix.isSymm_diagonal (![2, 3] : Fin 2 → ℝ))).eigenvalues i ∧
        (Matrix.isHermitian_iff_isSymm.mpr
          (Matrix.isSymm_diagonal (![2, 3] : Fin 2 → ℝ))).eigenvalues i ≤ 3) ∧
      (∀ k, (H k).toEuclideanLin (s k) = -g k) ∧
      IsGeneralDescentDir g s (1 / 3) (1 / 2) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, IsGeneralDescentDir g s c₁ c₂) := by
  intro H g s
  have hg_ne : ∀ k, g k ≠ 0 := by
    intro k h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [g, PiLp.zero_apply, Matrix.cons_val_zero] at hval
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have hH : ∀ k, (H k).IsSymm := fun _ ↦ Matrix.isSymm_diagonal ![2, 3]
  have heig : ∀ k i, (2 : ℝ) ≤ (Matrix.isHermitian_iff_isSymm.mpr (hH k)).eigenvalues i ∧
      (Matrix.isHermitian_iff_isSymm.mpr (hH k)).eigenvalues i ≤ 3 :=
    fun _ i ↦ eigenvalues_mem_Icc_of_diagonal (ι := Fin 2) (d := ![(2 : ℝ), 3])
      (μ := 2) (η := 3) (fun j ↦ by fin_cases j <;> norm_num) i
  have hsol : ∀ k, (H k).toEuclideanLin (s k) = -g k := by
    intro k
    apply WithLp.ofLp_injective 2
    ext i
    change (H k *ᵥ (s k).ofLp) i = (-g k).ofLp i
    dsimp [H]
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [s, g]
  have hdir := isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc hH (by norm_num) heig hsol
  have hex := exists_isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc
    hH (by norm_num) (by norm_num) heig hsol
  exact ⟨hg_ne, hH, heig, hsol, hdir, hex⟩

/-- **AISARA finite inner- and outer-loop termination witness**: on `EuclideanSpace ℝ (Fin 2)`
with non-scalar diagonal operator `A z = diag(2, 3)`, `b z = z`, `F z y = (1 / 2) * ‖y‖ ^ 2`,
and `z = !₂[1, 1]` (`‖∇ F̃(z)‖ > 1 / 4`), concrete constants `C' = 1`, `C'' = 1`, `γ₁ = 1 / 4`,
`γ₂ = 1 / 4`, outer tolerances `τR i = (1 / 8) * (1 / 10) ^ i`, and inner tolerances
`τψ j = (1 / 8) * (1 / 40) ^ j` satisfy `C' * τR 0 < ‖∇ F̃(z)‖`, strictly nonzero state and
adjoint residuals, and every hypothesis and finite termination conclusion of
`aisara_inner_loop_terminates` and `aisara_outer_loop_terminates`. -/
theorem aisara_termination_witness_fin_two :
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ Matrix.diagonal ![2, 3]
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let R := decoAffineResidual A b
    let u := decoExactState A b
    let Ftil := decoReducedObj F u
    let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let C' : ℝ := 1
    let C'' : ℝ := 1
    let γ₁ : ℝ := 1 / 4
    let γ₂ : ℝ := 1 / 4
    let τR : ℕ → ℝ := fun i ↦ (1 / 8 : ℝ) * (1 / 10 : ℝ) ^ i
    let τψ : ℕ → ℝ := fun j ↦ (1 / 8 : ℝ) * (1 / 40 : ℝ) ^ j
    let uBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦ u z + !₂[(1 / 2 : ℝ) * τR i, 0]
    let ψBar_inner : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ decoExactAdjoint R F z (uBar 0) + !₂[(1 / 2 : ℝ) * τψ j, 0]
    let ψBar_outer : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ decoExactAdjoint R F z (uBar i)
    C' * τR 0 < ‖decoGrad Ftil z‖ ∧
      (∀ i, R z (uBar i) ≠ 0) ∧
      (∀ j, decoAdjResidual R F (ψBar_inner j) z (uBar 0) ≠ 0) ∧
      (∀ j, ‖decoAdjResidual R F (ψBar_inner j) z (uBar 0)‖ ≤ τψ j) ∧
      (∀ j, ‖decoInexactGrad R F z (uBar 0) (ψBar_inner j) - decoGrad Ftil z‖ ≤
        C' * τR 0 + C'' * τψ j) ∧
      (∀ j, γ₂ * ‖decoInexactGrad R F z (uBar 0) (ψBar_inner j)‖ <
          ‖decoAdjResidual R F (ψBar_inner j) z (uBar 0)‖ →
        τψ (j + 1) ≤ (1 / 10 : ℝ) * γ₂ * ‖decoInexactGrad R F z (uBar 0) (ψBar_inner j)‖) ∧
      (∀ i, ‖R z (uBar i)‖ ≤ τR i) ∧
      (∀ i, C' * τR i < ‖decoGrad Ftil z‖ →
        ‖decoAdjResidual R F (ψBar_outer i) z (uBar i)‖ ≤
          γ₂ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖) ∧
      (∀ i, ‖decoInexactGrad R F z (uBar i) (ψBar_outer i) - decoGrad Ftil z‖ ≤
        C' * ‖R z (uBar i)‖ + C'' * ‖decoAdjResidual R F (ψBar_outer i) z (uBar i)‖) ∧
      (∀ i, γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖ < ‖R z (uBar i)‖ →
        τR (i + 1) ≤ (1 / 2 : ℝ) * γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖) ∧
      (∃ j : ℕ, ‖decoAdjResidual R F (ψBar_inner j) z (uBar 0)‖ ≤
        γ₂ * ‖decoInexactGrad R F z (uBar 0) (ψBar_inner j)‖) ∧
      (∃ i : ℕ, ‖R z (uBar i)‖ ≤ γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖ ∧
        ‖decoAdjResidual R F (ψBar_outer i) z (uBar i)‖ ≤
          γ₂ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖) := by
  intro A b F R u Ftil z C' C'' γ₁ γ₂ τR τψ uBar ψBar_inner ψBar_outer
  have hA_inv : (Matrix.diagonal (![2, 3] : Fin 2 → ℝ))⁻¹ =
      Matrix.diagonal ![(1 / 2 : ℝ), (1 / 3 : ℝ)] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hu_comp : ∀ w : EuclideanSpace ℝ (Fin 2),
      u w = WithLp.toLp 2 ![w 0 / 2, w 1 / 3] := by
    intro w
    apply WithLp.ofLp_injective 2
    ext i
    dsimp [u]
    change ((A w)⁻¹ *ᵥ (b w).ofLp) i = (![w 0 / 2, w 1 / 3] : Fin 2 → ℝ) i
    rw [show A w = Matrix.diagonal ![2, 3] from rfl, hA_inv, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [b, div_eq_mul_inv, mul_comm]
  have huz : u z = !₂[1 / 2, 1 / 3] := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [hu_comp z]
    fin_cases i <;> simp [z]
  have hFtil_eq : Ftil = fun w : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 8 : ℝ) * (w 0) ^ 2 + (1 / 18 : ℝ) * (w 1) ^ 2 := by
    ext w
    dsimp [Ftil, F]
    rw [hu_comp w, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [div_eq_mul_inv]
    ring
  have hFtil_fderiv : ∀ w : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt Ftil
        (((w 0 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) +
          ((w 1 / 9 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) w := by
    intro w
    rw [hFtil_eq]
    have h0 : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 8 : ℝ) * (w' 0) ^ 2)
        ((w 0 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) w := by
      have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := w)).pow 2
      refine (hsq.const_mul (1 / 8 : ℝ)).congr_fderiv ?_
      ext v; simp; ring
    have h1 : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 18 : ℝ) * (w' 1) ^ 2)
        ((w 1 / 9 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) w := by
      have hsq := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := w)).pow 2
      refine (hsq.const_mul (1 / 18 : ℝ)).congr_fderiv ?_
      ext v; simp; ring
    exact h0.add h1
  have hgrad_comp : ∀ w : EuclideanSpace ℝ (Fin 2),
      decoGrad Ftil w = WithLp.toLp 2 ![w 0 / 4, w 1 / 9] := by
    intro w
    apply WithLp.ofLp_injective 2
    ext i
    rw [decoGrad_apply, (hFtil_fderiv w).fderiv]
    fin_cases i <;> simp
  have hgExact_comp : decoGrad Ftil z = !₂[1 / 4, 1 / 9] := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [hgrad_comp z]
    fin_cases i <;> simp [z]
  have hGap : C' * τR 0 < ‖decoGrad Ftil z‖ := by
    have hcomp0 : decoGrad Ftil z 0 = 1 / 4 := by rw [hgExact_comp]; simp
    have hnorm0 : ‖decoGrad Ftil z 0‖ ≤ ‖decoGrad Ftil z‖ :=
      PiLp.norm_apply_le (decoGrad Ftil z) 0
    rw [hcomp0, Real.norm_of_nonneg (by norm_num)] at hnorm0
    have htau0 : C' * τR 0 = 1 / 8 := by norm_num [C', τR]
    rw [htau0]
    linarith
  have hτR_pos : ∀ i, 0 < τR i := fun i ↦ by dsimp [τR]; positivity
  have hτψ_pos : ∀ j, 0 < τψ j := fun j ↦ by dsimp [τψ]; positivity
  have hR_eq : ∀ i, R z (uBar i) = !₂[τR i, 0] := by
    intro i
    apply WithLp.ofLp_injective 2
    ext idx
    change decoAffineResidual A b z (uBar i) idx = (![τR i, 0] : Fin 2 → ℝ) idx
    rw [decoAffineResidual_apply]
    dsimp [A, b, uBar]
    rw [huz, Matrix.mulVec_diagonal]
    fin_cases idx <;> simp [z]
    ring
  have hR_ne : ∀ i, R z (uBar i) ≠ 0 := by
    intro i h0
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hR_eq i] at hv
    simp only [PiLp.zero_apply, Matrix.cons_val_zero] at hv
    exact (hτR_pos i).ne' hv
  have hR_norm : ∀ i, ‖R z (uBar i)‖ = τR i := by
    intro i
    rw [hR_eq i, PiLp.norm_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (hτR_pos i).le
  have hState : ∀ i, ‖R z (uBar i)‖ ≤ τR i := fun i ↦ (hR_norm i).le
  have hgradY : ∀ y : EuclideanSpace ℝ (Fin 2), decoPartialGradY F z y = y := by
    intro y
    have hnorm : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2)
        (innerSL ℝ y) y := by
      have h := (TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt y
      simpa [div_eq_inv_mul, mul_comm] using h
    ext idx
    rw [decoPartialGradY_apply]
    change fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y'‖ ^ 2) y
      (EuclideanSpace.single idx 1) = y idx
    rw [hnorm.fderiv]
    simp [EuclideanSpace.inner_single_right]
  have hadj_comp : ∀ y : EuclideanSpace ℝ (Fin 2),
      decoExactAdjoint R F z y = WithLp.toLp 2 ![y 0 / 2, y 1 / 3] := by
    intro y
    apply WithLp.ofLp_injective 2
    ext idx
    rw [decoExactAdjoint_def, PiLp.toLp_apply, decoPartialJacY_decoAffineResidual, hgradY y]
    dsimp [A]
    rw [Matrix.diagonal_transpose, hA_inv, Matrix.mulVec_diagonal]
    fin_cases idx <;> simp [div_eq_mul_inv, mul_comm]
  have hAdjRes_comp : ∀ ψ y : EuclideanSpace ℝ (Fin 2),
      decoAdjResidual R F ψ z y = WithLp.toLp 2 ![2 * ψ 0 - y 0, 3 * ψ 1 - y 1] := by
    intro ψ y
    apply WithLp.ofLp_injective 2
    ext idx
    change decoAdjResidual R F ψ z y idx = (![2 * ψ 0 - y 0, 3 * ψ 1 - y 1] : Fin 2 → ℝ) idx
    rw [decoAdjResidual_apply, decoPartialJacY_decoAffineResidual, hgradY y]
    dsimp [A]
    rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
    fin_cases idx <;> simp
  have hinexact_eq : ∀ y ψ : EuclideanSpace ℝ (Fin 2), decoInexactGrad R F z y ψ = ψ := by
    intro y ψ
    have hgradZ : decoPartialGradZ F z y = 0 := by
      ext idx; simp [decoPartialGradZ_apply, F]
    have hjacZ : decoPartialJacZ R z y = -1 := by
      have hA_diff : DifferentiableAt ℝ A z :=
        differentiableAt_const (Matrix.diagonal (![2, 3] : Fin 2 → ℝ))
      rw [decoPartialJacZ_decoAffineResidual hA_diff differentiableAt_id y]
      ext idx jdx
      have hA0 : fderiv ℝ A z = 0 := fderiv_const_apply _
      have hb_diff : fderiv ℝ (fun z' : EuclideanSpace ℝ (Fin 2) ↦ (b z') idx) z =
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) idx := by
        have hproj : (fun z' : EuclideanSpace ℝ (Fin 2) ↦ (b z') idx) =
            EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) idx := rfl
        rw [hproj, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) idx).hasFDerivAt.fderiv]
      rw [Matrix.sub_apply, Matrix.of_apply, decoJacobian_apply, hA0, hb_diff]
      simp [PiLp.single_apply, Matrix.one_apply]
    apply WithLp.ofLp_injective 2
    ext idx
    rw [decoInexactGrad_apply, hgradZ, hjacZ, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mulVec, Matrix.one_mulVec]
    simp
  have huBar_comp : ∀ i, uBar i = !₂[1 / 2 + (1 / 2) * τR i, 1 / 3] := by
    intro i
    apply WithLp.ofLp_injective 2
    ext idx
    dsimp [uBar]
    rw [huz]
    fin_cases idx <;> simp
  have hψOuter_comp : ∀ i, ψBar_outer i = !₂[1 / 4 + (1 / 4) * τR i, 1 / 9] := by
    intro i
    dsimp [ψBar_outer]
    rw [hadj_comp, huBar_comp i]
    apply WithLp.ofLp_injective 2
    ext idx
    fin_cases idx <;> simp <;> ring
  have hψInner_comp : ∀ j,
      ψBar_inner j = !₂[1 / 4 + (1 / 4) * τR 0 + (1 / 2) * τψ j, 1 / 9] := by
    intro j
    dsimp [ψBar_inner]
    rw [hadj_comp, huBar_comp 0]
    apply WithLp.ofLp_injective 2
    ext idx
    fin_cases idx <;> simp <;> ring
  have hAdjInner_eq : ∀ j, decoAdjResidual R F (ψBar_inner j) z (uBar 0) = !₂[τψ j, 0] := by
    intro j
    apply WithLp.ofLp_injective 2
    ext idx
    rw [hAdjRes_comp, hψInner_comp j, huBar_comp 0]
    fin_cases idx <;> simp <;> ring
  have hAdjInner_ne : ∀ j, decoAdjResidual R F (ψBar_inner j) z (uBar 0) ≠ 0 := by
    intro j h0
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hAdjInner_eq j] at hv
    simp only [PiLp.zero_apply, Matrix.cons_val_zero] at hv
    exact (hτψ_pos j).ne' hv
  have hInnerRes : ∀ j, ‖decoAdjResidual R F (ψBar_inner j) z (uBar 0)‖ ≤ τψ j := by
    intro j
    rw [hAdjInner_eq j, PiLp.norm_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact (Real.sqrt_sq (hτψ_pos j).le).le
  have hAdjOuter_zero : ∀ i, decoAdjResidual R F (ψBar_outer i) z (uBar i) = 0 := by
    intro i
    apply WithLp.ofLp_injective 2
    ext idx
    rw [hAdjRes_comp, hψOuter_comp i, huBar_comp i]
    fin_cases idx <;> simp <;> ring
  have hOuterInner : ∀ i, C' * τR i < ‖decoGrad Ftil z‖ →
      ‖decoAdjResidual R F (ψBar_outer i) z (uBar i)‖ ≤
        γ₂ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖ := fun i _ ↦ by
    rw [hAdjOuter_zero i, norm_zero]
    positivity
  have hInnerErr : ∀ j,
      ‖decoInexactGrad R F z (uBar 0) (ψBar_inner j) - decoGrad Ftil z‖ ≤
        C' * τR 0 + C'' * τψ j := by
    intro j
    rw [hinexact_eq]
    have hdiff : ψBar_inner j - decoGrad Ftil z =
        !₂[(1 / 4 : ℝ) * τR 0 + (1 / 2 : ℝ) * τψ j, 0] := by
      apply WithLp.ofLp_injective 2
      ext idx
      rw [hψInner_comp j, hgExact_comp]
      fin_cases idx <;> simp
      ring
    have hpos_d : 0 < (1 / 4 : ℝ) * τR 0 + (1 / 2 : ℝ) * τψ j := by
      have := hτR_pos 0
      have := hτψ_pos j
      positivity
    rw [hdiff, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      abs_of_pos hpos_d, Real.sqrt_sq hpos_d.le]
    dsimp [C', C'']
    linarith [hτR_pos 0, hτψ_pos j]
  have hInnerUpd : ∀ j,
      γ₂ * ‖decoInexactGrad R F z (uBar 0) (ψBar_inner j)‖ <
          ‖decoAdjResidual R F (ψBar_inner j) z (uBar 0)‖ →
        τψ (j + 1) ≤ (1 / 10 : ℝ) * γ₂ * ‖decoInexactGrad R F z (uBar 0) (ψBar_inner j)‖ := by
    intro j _
    rw [hinexact_eq]
    have hτψ_le : τψ j ≤ 1 / 8 := by
      have hp : (1 / 40 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp [τψ]
      linarith
    have hcomp0 : ψBar_inner j 0 = 1 / 4 + (1 / 4) * τR 0 + (1 / 2) * τψ j := by
      rw [hψInner_comp j]; simp
    have hle_norm : τψ j ≤ ‖ψBar_inner j‖ := by
      have hnorm0 : ‖ψBar_inner j 0‖ ≤ ‖ψBar_inner j‖ := PiLp.norm_apply_le (ψBar_inner j) 0
      have hpos0 : 0 < ψBar_inner j 0 := by
        rw [hcomp0]; have := hτR_pos 0; have := hτψ_pos j; positivity
      rw [Real.norm_of_nonneg hpos0.le, hcomp0] at hnorm0
      linarith [hτR_pos 0, hτψ_pos j]
    have hsucc : τψ (j + 1) = (1 / 40 : ℝ) * τψ j := by dsimp [τψ]; rw [pow_succ']; ring
    rw [hsucc]
    dsimp [γ₂]
    linarith
  have hOuterErr : ∀ i,
      ‖decoInexactGrad R F z (uBar i) (ψBar_outer i) - decoGrad Ftil z‖ ≤
        C' * ‖R z (uBar i)‖ + C'' * ‖decoAdjResidual R F (ψBar_outer i) z (uBar i)‖ := by
    intro i
    rw [hinexact_eq, hR_norm i, hAdjOuter_zero i, norm_zero]
    have hdiff : ψBar_outer i - decoGrad Ftil z = !₂[(1 / 4 : ℝ) * τR i, 0] := by
      apply WithLp.ofLp_injective 2
      ext idx
      rw [hψOuter_comp i, hgExact_comp]
      fin_cases idx <;> simp
    have hpos_d : 0 < (1 / 4 : ℝ) * τR i := by have := hτR_pos i; positivity
    rw [hdiff, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      abs_of_pos hpos_d, Real.sqrt_sq hpos_d.le]
    dsimp [C', C'']
    linarith [hτR_pos i]
  have hOuterUpd : ∀ i,
      γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖ < ‖R z (uBar i)‖ →
        τR (i + 1) ≤ (1 / 2 : ℝ) * γ₁ * ‖decoInexactGrad R F z (uBar i) (ψBar_outer i)‖ := by
    intro i _
    rw [hinexact_eq]
    have hτR_le : τR i ≤ 1 / 8 := by
      have hp : (1 / 10 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp [τR]
      linarith
    have hcomp0 : ψBar_outer i 0 = 1 / 4 + (1 / 4) * τR i := by
      rw [hψOuter_comp i]; simp
    have hle_norm : τR i ≤ ‖ψBar_outer i‖ := by
      have hnorm0 : ‖ψBar_outer i 0‖ ≤ ‖ψBar_outer i‖ := PiLp.norm_apply_le (ψBar_outer i) 0
      have hpos0 : 0 < ψBar_outer i 0 := by rw [hcomp0]; have := hτR_pos i; positivity
      rw [Real.norm_of_nonneg hpos0.le, hcomp0] at hnorm0
      linarith [hτR_pos i]
    have hsucc : τR (i + 1) = (1 / 10 : ℝ) * τR i := by dsimp [τR]; rw [pow_succ']; ring
    rw [hsucc]
    dsimp [γ₁]
    linarith [hτR_pos i]
  have hInnerTerm := aisara_inner_loop_terminates (by norm_num : (0 : ℝ) < C'')
    (by norm_num : (0 : ℝ) < γ₂) hGap hInnerRes hInnerErr hInnerUpd
  have hOuterTerm := aisara_outer_loop_terminates (by norm_num : (0 : ℝ) < C')
    (by norm_num : (0 : ℝ) ≤ C'') (by norm_num : (0 : ℝ) < γ₁) (by norm_num : (0 : ℝ) ≤ γ₂)
    hGap hState hOuterInner hOuterErr hOuterUpd
  exact ⟨hGap, hR_ne, hAdjInner_ne, hInnerRes, hInnerErr, hInnerUpd, hState, hOuterInner,
    hOuterErr, hOuterUpd, hInnerTerm, hOuterTerm⟩

end Papers.arxiv_2510_17581

end
