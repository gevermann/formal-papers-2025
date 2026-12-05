module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Shira Tanny, "On the
   (Dis)connection between growth and primitive periodic points", arXiv:2503.20034,
   https://arxiv.org/abs/2503.20034, DOI: https://doi.org/10.1112/blms.70287. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20034.Basic

import Papers.arxiv_2503_20034.CombinedMap
import Papers.arxiv_2503_20034.Dispatcher

/-!
# Main Theorem: Arbitrarily Many Primitive Periodic Points of Order Zero

This module lifts the planar construction from `Papers/arxiv_2503_20034/CombinedMap.lean` to
arbitrary dimension `ℂ^d` (`2 ≤ d`) and combines it with the singleton dispatcher family from
`Papers/arxiv_2503_20034/Dispatcher.lean` to prove the main theorem of Adi Glücksam and Shira
Tanny, *On the (Dis)connection Between Growth and Primitive Periodic Points* (`arXiv:2503.20034`,
`P-periodic-points.tex`) under standard Lean axioms.

## Main declarations

- **Higher-dimensional lift (`ℂ² → ℂ^d`, `2 ≤ d`)**:
  - `Papers.arxiv_2503_20034.projFin2`, `Papers.arxiv_2503_20034.projFin2_def`,
    `Papers.arxiv_2503_20034.norm_projFin2_le`, `Papers.arxiv_2503_20034.inclFin2`,
    `Papers.arxiv_2503_20034.inclFin2_def`, `Papers.arxiv_2503_20034.norm_inclFin2`,
    `Papers.arxiv_2503_20034.projFin2_inclFin2`, `Papers.arxiv_2503_20034.injective_inclFin2`.
  - `Papers.arxiv_2503_20034.liftToDim`, `Papers.arxiv_2503_20034.liftToDim_def`,
    `Papers.arxiv_2503_20034.liftToDim_apply`,
    `Papers.arxiv_2503_20034.differentiable_liftToDim`,
    `Papers.arxiv_2503_20034.isOrderZero_liftToDim`,
    `Papers.arxiv_2503_20034.maxModulus_liftToDim_eq`,
    `Papers.arxiv_2503_20034.maxModulus_liftToDim_le`,
    `Papers.arxiv_2503_20034.not_isBigO_pow_liftToDim`,
    `Papers.arxiv_2503_20034.isolatedPrimitivePeriodicCount_le_liftToDim`.
- **Main theorems (`ℂ²` and `ℂ^d`, `2 ≤ d`)**:
  - `Papers.arxiv_2503_20034.exists_holomorphic_ppp_c2`: main existence theorem in `ℂ²`.
  - `Papers.arxiv_2503_20034.exists_holomorphic_ppp`: main existence theorem in `ℂ^d` for all `2 ≤
    d`, answering the
    question of Buhovsky--Polterovich--Polterovich--Shelukhin--Stojisavljević.

## Source correspondence

In `P-periodic-points.tex` (`arXiv:2503.20034`):

- Abstract, Section 1 (`\label{que:Buh_etal}`, lines 17--19,
  47--57): `Papers.arxiv_2503_20034.exists_holomorphic_ppp_c2`,
  `Papers.arxiv_2503_20034.exists_holomorphic_ppp`,
  `Papers.arxiv_2503_20034.liftToDim`, `Papers.arxiv_2503_20034.not_isBigO_pow_liftToDim`.
- Section 3.2 (lines 277--283, 399--503): assembly of
  `Papers.arxiv_2503_20034.exists_holomorphic_ppp_c2`
  from `CombinedMap` and `Dispatcher`.

## Formalization Notes

None in the main theorem statements; see `README.md#formalization-notes` for discrepancies in
intermediate claims and proof steps.
-/

@[expose] public section

open Asymptotics Bornology Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2503_20034

/-! ### Higher-dimensional lift to `ℂ^d` for `2 ≤ d` -/

section HigherDimLift

/-- Coordinate projection `EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin 2)` onto the
first two coordinates (`2 ≤ d`). -/
noncomputable def projFin2 (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1
    (fun x ↦ by
      change ‖WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        let s : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        rw [← show ∑ i ∈ s, ‖x i‖ ^ 2 = ‖x ⟨0, by omega⟩‖ ^ 2 + ‖x ⟨1, by omega⟩‖ ^ 2 by
          simp [s, Finset.sum_pair hne]]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ ↦ sq_nonneg _
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]), norm_nonneg x])

/-- Unfolding identity for `Papers.arxiv_2503_20034.projFin2`. -/
theorem projFin2_def (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℂ (Fin d)) :
    projFin2 d hd x = WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩] :=
  rfl

/-- `projFin2 d hd` is norm non-increasing: `‖projFin2 d hd x‖ ≤ ‖x‖`. -/
theorem norm_projFin2_le (d : ℕ) (hd : 2 ≤ d) (x : EuclideanSpace ℂ (Fin d)) :
    ‖projFin2 d hd x‖ ≤ ‖x‖ := by
  have h := (projFin2 d hd).le_opNorm x
  have hn : ‖projFin2 d hd‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact h.trans (mul_le_of_le_one_left (norm_nonneg x) hn)

/-- Isometric inclusion `EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin d)` into the first
two coordinates (`2 ≤ d`). -/
noncomputable def inclFin2 (d : ℕ) (hd : 2 ≤ d) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin d ↦ if h : (i : ℕ) < 2 then y ⟨i, h⟩ else 0
      map_add' := fun y₁ y₂ ↦ by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c y ↦ by ext i; dsimp; split_ifs <;> simp }
    1
    (fun y ↦ by
      change ‖WithLp.toLp 2 (fun i : Fin d ↦ if h : (i : ℕ) < 2 then y ⟨i, h⟩ else 0)‖ ≤ 1 * ‖y‖
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i : Fin d ↦ if h : (i : ℕ) < 2 then y ⟨i, h⟩ else 0)‖ ^ 2 =
          ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        let s : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        have hzero : ∀ i ∈ Finset.univ, i ∉ s →
            ‖if h : (i : ℕ) < 2 then y ⟨i, h⟩ else 0‖ ^ 2 = 0 := fun i _ his ↦ by
          have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ his (by simp [s, Fin.ext_iff, h0])
          have hi1 : (i : ℕ) ≠ 1 := fun h1 ↦ his (by simp [s, Fin.ext_iff, h1])
          simp [show ¬ (i : ℕ) < 2 by omega]
        rw [← Finset.sum_subset (Finset.subset_univ s) hzero, Finset.sum_pair hne]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i : Fin d ↦
        if h : (i : ℕ) < 2 then y ⟨i, h⟩ else 0), norm_nonneg y])

/-- Unfolding identity for `Papers.arxiv_2503_20034.inclFin2`. -/
theorem inclFin2_def (d : ℕ) (hd : 2 ≤ d) (y : EuclideanSpace ℂ (Fin 2)) (i : Fin d) :
    inclFin2 d hd y i = if h : (i : ℕ) < 2 then y ⟨i, h⟩ else 0 :=
  rfl

/-- `inclFin2 d hd` is norm-preserving: `‖inclFin2 d hd y‖ = ‖y‖`. -/
theorem norm_inclFin2 (d : ℕ) (hd : 2 ≤ d) (y : EuclideanSpace ℂ (Fin 2)) :
    ‖inclFin2 d hd y‖ = ‖y‖ := by
  have hsq : ‖inclFin2 d hd y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    let s : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hzero : ∀ i ∈ Finset.univ, i ∉ s → ‖inclFin2 d hd y i‖ ^ 2 = 0 := fun i _ his ↦ by
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ his (by simp [s, Fin.ext_iff, h0])
      have hi1 : (i : ℕ) ≠ 1 := fun h1 ↦ his (by simp [s, Fin.ext_iff, h1])
      simp [inclFin2_def, show ¬ (i : ℕ) < 2 by omega]
    rw [← Finset.sum_subset (Finset.subset_univ s) hzero, Finset.sum_pair hne]
    simp [inclFin2_def]
  nlinarith [norm_nonneg (inclFin2 d hd y), norm_nonneg y]

/-- `projFin2 d hd` is a left inverse to `inclFin2 d hd`. -/
@[simp, grind =]
theorem projFin2_inclFin2 (d : ℕ) (hd : 2 ≤ d) (y : EuclideanSpace ℂ (Fin 2)) :
    projFin2 d hd (inclFin2 d hd y) = y := by
  ext i; fin_cases i <;> simp [projFin2_def, inclFin2_def]

/-- `inclFin2 d hd` is injective. -/
theorem injective_inclFin2 (d : ℕ) (hd : 2 ≤ d) : Function.Injective (inclFin2 d hd) :=
  Function.HasLeftInverse.injective ⟨projFin2 d hd, projFin2_inclFin2 d hd⟩

/-- Lift a bivariate map `F : ℂ² → ℂ²` to `ℂ^d → ℂ^d` (`2 ≤ d`) by acting via `F` on the first
two coordinates and vanishing on coordinates `≥ 2`. -/
noncomputable def liftToDim (d : ℕ) (hd : 2 ≤ d)
    (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  inclFin2 d hd (F (projFin2 d hd x))

/-- Unfolding identity for `Papers.arxiv_2503_20034.liftToDim`. -/
theorem liftToDim_def (d : ℕ) (hd : 2 ≤ d)
    (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℂ (Fin d)) :
    liftToDim d hd F x = inclFin2 d hd (F (projFin2 d hd x)) :=
  rfl

/-- Coordinate evaluation lemma for `Papers.arxiv_2503_20034.liftToDim`. -/
@[simp, grind =]
theorem liftToDim_apply (d : ℕ) (hd : 2 ≤ d)
    (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    liftToDim d hd F x i =
      if h : (i : ℕ) < 2 then F (WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]) ⟨i, h⟩
      else 0 :=
  rfl

/-- Lifting preserves entire holomorphicity (`Differentiable ℂ`). -/
theorem differentiable_liftToDim (d : ℕ) (hd : 2 ≤ d)
    {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hF : Differentiable ℂ F) :
    Differentiable ℂ (liftToDim d hd F) := by
  rw [show liftToDim d hd F = fun x ↦ inclFin2 d hd (F (projFin2 d hd x)) from
    funext (liftToDim_def d hd F)]
  exact (inclFin2 d hd).differentiable.comp (hF.comp (projFin2 d hd).differentiable)

/-- Lifting preserves order zero (`IsOrderZero`) whenever `F` is continuous. -/
theorem isOrderZero_liftToDim (d : ℕ) (hd : 2 ≤ d)
    {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hF_cont : Continuous F) (hF_ord : IsOrderZero F) :
    IsOrderZero (liftToDim d hd F) := by
  intro ε hε
  have hbig := hF_ord ε hε
  rw [isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [(Filter.hasBasis_cobounded_norm (E := EuclideanSpace ℂ (Fin 2))).eventually_iff] at hC
  obtain ⟨R, -, hR⟩ := hC
  have hR' : ∀ y, R ≤ ‖y‖ → ‖F y‖ ≤ C * ‖Real.exp (‖y‖ ^ ε)‖ := fun y hy ↦ hR hy
  let M : ℝ := max (maxModulus F (max R 0)) (max C 0)
  refine IsBigO.of_bound M (Eventually.of_forall fun x ↦ ?_)
  have hM_nn : 0 ≤ M := le_trans (le_max_right C 0) (le_max_right _ _)
  have hexp_mono : Real.exp (‖projFin2 d hd x‖ ^ ε) ≤ Real.exp (‖x‖ ^ ε) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow (norm_nonneg _) (norm_projFin2_le d hd x) hε.le)
  have hFy : ‖F (projFin2 d hd x)‖ ≤ M * Real.exp (‖projFin2 d hd x‖ ^ ε) := by
    rcases le_or_gt (max R 0) ‖projFin2 d hd x‖ with hge | hlt
    · have h1 := hR' (projFin2 d hd x) (le_trans (le_max_left R 0) hge)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C 0).trans (le_max_right _ _)) (Real.exp_nonneg _))
    · calc ‖F (projFin2 d hd x)‖ ≤ maxModulus F (max R 0) :=
            norm_le_maxModulus hF_cont (mem_closedBall_zero_iff.2 hlt.le)
        _ ≤ M := le_max_left _ _
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * Real.exp (‖projFin2 d hd x‖ ^ ε) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) ε)) hM_nn
  rw [liftToDim_def, norm_inclFin2, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact hFy.trans (mul_le_mul_of_nonneg_left hexp_mono hM_nn)

/-- Lifting preserves the exact maximum modulus on every closed ball. -/
theorem maxModulus_liftToDim_eq (d : ℕ) (hd : 2 ≤ d)
    (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (r : ℝ) :
    maxModulus (liftToDim d hd F) r = maxModulus F r := by
  have himg : (fun x ↦ ‖liftToDim d hd F x‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin d)) r =
      (fun y ↦ ‖F y‖) '' Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) r := by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨projFin2 d hd x, mem_closedBall_zero_iff.2
        ((norm_projFin2_le d hd x).trans (mem_closedBall_zero_iff.1 hx)), ?_⟩
      dsimp only; rw [liftToDim_def, norm_inclFin2]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨inclFin2 d hd y, by
        rw [mem_closedBall_zero_iff, norm_inclFin2]; exact mem_closedBall_zero_iff.1 hy, ?_⟩
      dsimp only; rw [liftToDim_def, norm_inclFin2, projFin2_inclFin2]
  rw [maxModulus_def, maxModulus_def, himg]

/-- Maximum modulus of `liftToDim d hd F` is bounded above by `maxModulus F`. -/
theorem maxModulus_liftToDim_le (d : ℕ) (hd : 2 ≤ d)
    (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (r : ℝ) :
    maxModulus (liftToDim d hd F) r ≤ maxModulus F r :=
  (maxModulus_liftToDim_eq d hd F r).le

/-- Lifting preserves transcendence (no polynomial `O(‖x‖ ^ N)` growth bound). -/
theorem not_isBigO_pow_liftToDim (d : ℕ) (hd : 2 ≤ d)
    {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hF : ∀ N : ℕ, ¬ (F =O[cobounded (EuclideanSpace ℂ (Fin 2))] (fun y ↦ ‖y‖ ^ N)))
    (N : ℕ) :
    ¬ (liftToDim d hd F =O[cobounded (EuclideanSpace ℂ (Fin d))] (fun x ↦ ‖x‖ ^ N)) := by
  intro hbig
  apply hF N
  have ht : Tendsto (inclFin2 d hd)
      (cobounded (EuclideanSpace ℂ (Fin 2))) (cobounded (EuclideanSpace ℂ (Fin d))) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_norm_cobounded_atTop (E := EuclideanSpace ℂ (Fin 2))).congr fun y ↦
      (norm_inclFin2 d hd y).symm
  have h1 : (fun y ↦ ‖liftToDim d hd F (inclFin2 d hd y)‖)
      =O[cobounded (EuclideanSpace ℂ (Fin 2))] (fun y ↦ ‖inclFin2 d hd y‖ ^ N) :=
    (hbig.comp_tendsto ht).norm_left
  rw [← isBigO_norm_left]
  exact h1.congr (fun y ↦ by rw [liftToDim_def, norm_inclFin2, projFin2_inclFin2])
    (fun y ↦ by rw [norm_inclFin2])

private lemma liftToDim_iterate_pos (d : ℕ) (hd : 2 ≤ d)
    (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℂ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) :
    (liftToDim d hd F)^[k] x = inclFin2 d hd (F^[k] (projFin2 d hd x)) := by
  induction k, hk using Nat.le_induction with
  | base => simp [liftToDim_def]
  | succ k hk ih =>
    rw [Function.iterate_succ_apply', ih, liftToDim_def, projFin2_inclFin2,
      ← Function.iterate_succ_apply' F k]

/-- Lifting never decreases the count of isolated `p`-primitive periodic points in `ball 0 r`. -/
theorem isolatedPrimitivePeriodicCount_le_liftToDim (d : ℕ) (hd : 2 ≤ d)
    (F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (p : ℕ) (r : ℝ) :
    isolatedPrimitivePeriodicCount F p r ≤
      isolatedPrimitivePeriodicCount (liftToDim d hd F) p r := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [isolatedPrimitivePeriodicCount_def]
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
  rw [isolatedPrimitivePeriodicCount_def, isolatedPrimitivePeriodicCount_def]
  have hsub : inclFin2 d hd ''
      (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) r ∩
        {z | IsIsolatedPrimitivePeriodicPt F p z}) ⊆
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r ∩
        {x | IsIsolatedPrimitivePeriodicPt (liftToDim d hd F) p x} := by
    rintro _ ⟨z, ⟨hzb, hzper, hziso⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_inclFin2]; exact mem_ball_zero_iff.1 hzb
    · rw [isPrimitivePeriodicPt_iff_iterate]
      refine ⟨hp1, ?_, fun j hj1 hjp heq ↦ ?_⟩
      · rw [liftToDim_iterate_pos d hd F _ hp1, projFin2_inclFin2, hzper.iterate_eq]
      · rw [liftToDim_iterate_pos d hd F _ hj1, projFin2_inclFin2] at heq
        exact hzper.iterate_ne hj1 hjp (injective_inclFin2 d hd heq)
    · obtain ⟨hfix, U, hU, huniq⟩ := hziso
      refine ⟨?_, (projFin2 d hd) ⁻¹' U, ?_, fun w hw hfw ↦ ?_⟩
      · rw [liftToDim_iterate_pos d hd F _ hp1, projFin2_inclFin2, hfix]
      · exact (projFin2 d hd).continuous.continuousAt.preimage_mem_nhds
          (by rw [projFin2_inclFin2]; exact hU)
      · rw [liftToDim_iterate_pos d hd F _ hp1] at hfw
        have hproj_fix : F^[p] (projFin2 d hd w) = projFin2 d hd w := by
          have h := congrArg (projFin2 d hd) hfw
          rw [projFin2_inclFin2] at h; exact h
        rw [← hfw, huniq (projFin2 d hd w) hw hproj_fix, hfix]
  calc (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) r ∩
        {z | IsIsolatedPrimitivePeriodicPt F p z}).encard
      = (inclFin2 d hd '' (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) r ∩
          {z | IsIsolatedPrimitivePeriodicPt F p z})).encard :=
        ((injective_inclFin2 d hd).encard_image _).symm
    _ ≤ (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) r ∩
          {x | IsIsolatedPrimitivePeriodicPt (liftToDim d hd F) p x}).encard :=
        Set.encard_le_encard hsub

end HigherDimLift

/-! ### Main Theorems in `ℂ²` and `ℂ^d` (`2 ≤ d`) -/

section MainTheorem

/-- **Main Theorem in `ℂ²`, parametrized on singleton dispatcher existence.** Given a uniform
constant `C_D > 0` and entire singleton dispatcher functions `D_m` (`2 ≤ m`), for every period
sequence `p : ℕ → ℕ` with `∀ n, 1 ≤ p n` and every rate sequence `m : ℕ → ℕ`, there exists a
transcendental order-zero entire map `F : ℂ² → ℂ²` with at least `m n` isolated `(p n)`-primitive
periodic points in `Metric.ball 0 (2 ^ n)` for all `n : ℕ` and uniform growth bound
`log M_F(r) ≤ C * (log r)^2` (`2 ≤ r`), where `C` is independent of `p` and `m`. -/
private theorem exists_holomorphic_ppp_c2_of_dispatcher
    (hdisp : ∃ C_D : ℝ, 0 < C_D ∧ ∀ m : ℕ, 2 ≤ m → ∃ D_m : ℂ → ℂ,
      Differentiable ℂ D_m ∧
      (∀ w : ℂ, ‖D_m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2)) ∧
      (∀ n : ℕ, 2 ≤ n → D_m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p m : ℕ → ℕ), (∀ n, 1 ≤ p n) →
        ∃ F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
          Differentiable ℂ F ∧
          IsOrderZero F ∧
          (∀ N : ℕ, ¬ (F =O[cobounded (EuclideanSpace ℂ (Fin 2))] (fun x ↦ ‖x‖ ^ N))) ∧
          (∀ n : ℕ, (m n : ℕ∞) ≤ isolatedPrimitivePeriodicCount F (p n) ((2 : ℝ) ^ n)) ∧
          (∀ r : ℝ, 0 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log (r + 1)) ^ 2 + C) ∧
          (∀ r : ℝ, 2 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log r) ^ 2) := by
  classical
  obtain ⟨C_D, _, hD_exists⟩ := hdisp
  choose D_raw hD_raw using fun m (hm : 2 ≤ m) ↦ hD_exists m hm
  let D : ℕ → ℂ → ℂ := fun m ↦ if hm : 2 ≤ m then D_raw m hm else 0
  have hD_diff : ∀ m, 2 ≤ m → Differentiable ℂ (D m) := fun m hm ↦ by
    dsimp only [D]; rw [dite_eq_left hm]; exact (hD_raw m hm).1
  have hD_bound : ∀ m, 2 ≤ m → ∀ w : ℂ,
      ‖D m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2) := fun m hm w ↦ by
    dsimp only [D]; rw [dite_eq_left hm]; exact (hD_raw m hm).2.1 w
  have hD_eval : ∀ m, 2 ≤ m → ∀ n, 2 ≤ n →
      D m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0 := fun m hm n hn ↦ by
    dsimp only [D]; rw [dite_eq_left hm]; exact (hD_raw m hm).2.2 n hn
  let C₀ : ℝ := max C_D 1
  let K₁ : ℝ := Real.exp 5 + 2 * C₀ * Real.exp 1
  let K₂ : ℝ := C₀ + 2
  let A : ℝ := 2 * K₂
  let B : ℝ := Real.log K₁ + 2 * K₂ * (Real.log 8) ^ 2
  let C : ℝ := max (4 * A + B / (Real.log 2) ^ 2) (max A B)
  have hC_pos : 0 < C :=
    (log_maxModulus_scaledCombinedMap_le hD_diff hD_bound (fun _ ↦ le_refl 1) (fun _ ↦ 0)).1
  refine ⟨C, hC_pos, fun p m hp ↦ ⟨scaledCombinedMap D p m, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact differentiable_scaledCombinedMap hD_diff hD_bound hp m
  · exact isOrderZero_scaledCombinedMap hD_bound hp m
  · exact not_isBigO_pow_scaledCombinedMap D p m
  · exact isolatedPrimitivePeriodicCount_scaledCombinedMap_ge hD_diff hD_bound hD_eval hp m
  · exact (log_maxModulus_scaledCombinedMap_le hD_diff hD_bound hp m).2.1
  · exact (log_maxModulus_scaledCombinedMap_le hD_diff hD_bound hp m).2.2

/-- **Main Theorem in `ℂ^d` (`2 ≤ d`), parametrized on singleton dispatcher existence.** Lifting
the planar construction via `liftToDim` yields the analogous transcendental order-zero entire map
`F : ℂ^d → ℂ^d` with a uniform constant `C > 0` independent of `d`, `p`, and `m`. -/
private theorem exists_holomorphic_ppp_of_dispatcher
    (hdisp : ∃ C_D : ℝ, 0 < C_D ∧ ∀ m : ℕ, 2 ≤ m → ∃ D_m : ℂ → ℂ,
      Differentiable ℂ D_m ∧
      (∀ w : ℂ, ‖D_m w‖ ≤ C_D * Real.exp (C_D * (Real.log (‖w‖ + 1)) ^ 2)) ∧
      (∀ n : ℕ, 2 ≤ n → D_m ((2 : ℂ) ^ n) = if n = m then (m : ℂ) ^ 2 else 0)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 2 ≤ d → ∀ (p m : ℕ → ℕ), (∀ n, 1 ≤ p n) →
        ∃ F : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d),
          Differentiable ℂ F ∧
          IsOrderZero F ∧
          (∀ N : ℕ, ¬ (F =O[cobounded (EuclideanSpace ℂ (Fin d))] (fun x ↦ ‖x‖ ^ N))) ∧
          (∀ n : ℕ, (m n : ℕ∞) ≤ isolatedPrimitivePeriodicCount F (p n) ((2 : ℝ) ^ n)) ∧
          (∀ r : ℝ, 0 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log (r + 1)) ^ 2 + C) ∧
          (∀ r : ℝ, 2 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log r) ^ 2) := by
  obtain ⟨C, hC_pos, hc2⟩ := exists_holomorphic_ppp_c2_of_dispatcher hdisp
  refine ⟨C, hC_pos, fun d hd p m hp ↦ ?_⟩
  obtain ⟨F₀, hF₀_diff, hF₀_ord, hF₀_trans, hF₀_cnt, hF₀_log1, hF₀_log2⟩ := hc2 p m hp
  refine ⟨liftToDim d hd F₀, differentiable_liftToDim d hd hF₀_diff,
    isOrderZero_liftToDim d hd hF₀_diff.continuous hF₀_ord,
    not_isBigO_pow_liftToDim d hd hF₀_trans, fun n ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact (hF₀_cnt n).trans
      (isolatedPrimitivePeriodicCount_le_liftToDim d hd F₀ (p n) ((2 : ℝ) ^ n))
  · rw [maxModulus_liftToDim_eq d hd F₀ r]; exact hF₀_log1 r hr
  · rw [maxModulus_liftToDim_eq d hd F₀ r]; exact hF₀_log2 r hr

/-- **Main Theorem in `ℂ²`.** There exists a uniform
constant `C > 0` such that for every sequence of periods `p : ℕ → ℕ` (`1 ≤ p n`) and every rate
sequence `m : ℕ → ℕ`, there exists a transcendental order-zero entire map `F : ℂ² → ℂ²` having at
least `m n` isolated `(p n)`-primitive periodic points in `Metric.ball 0 (2 ^ n)` for all `n : ℕ`
and satisfying `log M_F(r) ≤ C * (log r)^2` for all `2 ≤ r`. -/
theorem exists_holomorphic_ppp_c2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p m : ℕ → ℕ), (∀ n, 1 ≤ p n) →
        ∃ F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2),
          Differentiable ℂ F ∧
          IsOrderZero F ∧
          (∀ N : ℕ, ¬ (F =O[cobounded (EuclideanSpace ℂ (Fin 2))] (fun x ↦ ‖x‖ ^ N))) ∧
          (∀ n : ℕ, (m n : ℕ∞) ≤ isolatedPrimitivePeriodicCount F (p n) ((2 : ℝ) ^ n)) ∧
          (∀ r : ℝ, 0 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log (r + 1)) ^ 2 + C) ∧
          (∀ r : ℝ, 2 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log r) ^ 2) :=
  exists_holomorphic_ppp_c2_of_dispatcher exists_singleton_dispatcher

/-- **Main Theorem in `ℂ^d` (`2 ≤ d`).**
There exists a uniform constant `C > 0` such that for every dimension `2 ≤ d`, every period sequence
`p : ℕ → ℕ` (`1 ≤ p n`), and every rate sequence `m : ℕ → ℕ`, there exists a transcendental
order-zero entire map `F : ℂ^d → ℂ^d` having at least `m n` isolated `(p n)`-primitive periodic
points in `Metric.ball 0 (2 ^ n)` for all `n : ℕ` and satisfying `log M_F(r) ≤ C * (log r)^2`
for all `2 ≤ r`. -/
theorem exists_holomorphic_ppp :
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 2 ≤ d → ∀ (p m : ℕ → ℕ), (∀ n, 1 ≤ p n) →
        ∃ F : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d),
          Differentiable ℂ F ∧
          IsOrderZero F ∧
          (∀ N : ℕ, ¬ (F =O[cobounded (EuclideanSpace ℂ (Fin d))] (fun x ↦ ‖x‖ ^ N))) ∧
          (∀ n : ℕ, (m n : ℕ∞) ≤ isolatedPrimitivePeriodicCount F (p n) ((2 : ℝ) ^ n)) ∧
          (∀ r : ℝ, 0 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log (r + 1)) ^ 2 + C) ∧
          (∀ r : ℝ, 2 ≤ r → Real.log (maxModulus F r) ≤ C * (Real.log r) ^ 2) :=
  exists_holomorphic_ppp_of_dispatcher exists_singleton_dispatcher

end MainTheorem

end Papers.arxiv_2503_20034

end
