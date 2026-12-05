/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson E. Schwertner, Francisco N. C.
   Sobral, "A derivative-free trust-region approach for Low Order-Value Optimization problems",
   arXiv:2511.20783, https://arxiv.org/abs/2511.20783. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20783.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Non-Vacuity and Counterexamples for Derivative-Free LOVO

Standing-hypothesis non-vacuity and concrete counterexamples in `Papers.«arxiv-2511.20783»`:
1. Concrete 2D `C^∞` LOVO instance establishing `standing_hypotheses_nonvacuous`,
   `lema_pi_converge_zero_refuted`, and `teorema_principal_part2_refuted`.
2. Concrete 1D LOVO instance establishing `corolario_Delta_min_literal_counterexample`.
3. Concrete 1D LOVO instance establishing
   `teorema_limitante_outras_iteracoes_literal_counterexample`.
-/

public section

open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2511_20783

section SharedHelpers

private lemma ite_of_pos {α : Sort*} {p : Prop} [Decidable p] {x y : α} (h : p) :
    (if p then x else y) = x := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_of_neg {α : Sort*} {p : Prop} [Decidable p] {x y : α} (h : ¬p) :
    (if p then x else y) = y := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma inner_fin1 (u v : EuclideanSpace ℝ (Fin 1)) : ⟪u, v⟫_ℝ = u 0 * v 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using inner_fin1 u u

private lemma norm_fin1 (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_fin1, Real.sqrt_sq_eq_abs]

private lemma ext_fin1 {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i; fin_cases i; exact h

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq, sq] using inner_fin2 u u

private lemma norm_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ = Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg u), norm_sq_fin2]

private lemma ext_fin2 {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma fmin_fin2 {n : ℕ} (f : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : fmin f x = min (f 0 x) (f 1 x) := by
  refine le_antisymm (le_min (fmin_le f x 0) (fmin_le f x 1)) (fmin_le_of_forall fun i ↦ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private lemma abs_coord_sub_le_of_mem_closedBall {n : ℕ} {p x : EuclideanSpace ℝ (Fin n)}
    {r : ℝ} (hp : p ∈ Metric.closedBall x r) (i : Fin n) : |p i - x i| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hp
  have hle : |(p - x) i| ≤ ‖p - x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p - x) i
  simpa only [PiLp.sub_apply] using hle.trans hp

private lemma isOpen_Ioo_fin1 (a b : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Ioo a b} :=
  isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)

private lemma isBounded_Ioo_fin1 (a b : ℝ) :
    Bornology.IsBounded {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Ioo a b} := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1)))
    (r := max |a| |b| + 1)).subset fun p hp ↦ ?_
  rw [Metric.mem_ball, dist_zero_right, norm_fin1]
  have h1 : -max |a| |b| ≤ p 0 := by linarith [hp.1, neg_abs_le a, le_max_left |a| |b|]
  have h2 : p 0 ≤ max |a| |b| := by linarith [hp.2, le_abs_self b, le_max_right |a| |b|]
  exact lt_of_le_of_lt (abs_le.mpr ⟨h1, h2⟩) (lt_add_one _)

private lemma clamp_vi {a b z y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    (z - min b (max a z)) * (y - min b (max a z)) ≤ 0 := by
  rcases le_total z a with hza | haz
  · rw [max_eq_left hza, min_eq_right hab]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hza) (sub_nonneg.mpr hy.1)
  · rcases le_total z b with hzb | hbz
    · rw [max_eq_right haz, min_eq_right hzb, sub_self, zero_mul]
    · rw [max_eq_right haz, min_eq_left hbz]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hbz) (sub_nonpos.mpr hy.2)

private lemma metricProj_Icc_fin1 {a b : ℝ} (hab : a ≤ b) (z : EuclideanSpace ℝ (Fin 1)) :
    Optimization.metricProj {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Icc a b} z =
      WithLp.toLp 2 ![min b (max a (z 0))] := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {p | p 0 ∈ Set.Icc a b}
  have hne : Ω.Nonempty := ⟨WithLp.toLp 2 ![a], by simp [Ω, hab]⟩
  have hcl : IsClosed Ω := isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hcv : Convex ℝ Ω := fun _ hx _ hy _ _ hu hv huv ↦ convex_Icc a b hx hy hu hv huv
  symm; rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨⟨le_min hab (le_max_left _ _), min_le_left _ _⟩, fun y hy ↦ ?_⟩
  rw [inner_fin1]; exact clamp_vi hab hy

private lemma metricProj_box_fin2 {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a₀ b₀ ∧ p 1 ∈ Set.Icc a₁ b₁} z =
      WithLp.toLp 2 ![min b₀ (max a₀ (z 0)), min b₁ (max a₁ (z 1))] := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc a₀ b₀ ∧ p 1 ∈ Set.Icc a₁ b₁}
  have hne : Ω.Nonempty := ⟨WithLp.toLp 2 ![a₀, a₁], by simp [Ω, h₀, h₁]⟩
  have hcl : IsClosed Ω :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hcv : Convex ℝ Ω := fun _ hx _ hy _ _ hu hv huv ↦
    ⟨convex_Icc a₀ b₀ hx.1 hy.1 hu hv huv, convex_Icc a₁ b₁ hx.2 hy.2 hu hv huv⟩
  symm; rw [Optimization.eq_metricProj_iff hne hcl hcv]
  refine ⟨⟨⟨le_min h₀ (le_max_left _ _), min_le_left _ _⟩,
      ⟨le_min h₁ (le_max_left _ _), min_le_left _ _⟩⟩, fun y hy ↦ ?_⟩
  rw [inner_fin2]; exact add_nonpos (clamp_vi h₀ hy.1) (clamp_vi h₁ hy.2)

private lemma contDiff_inner_add_const {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) ↦ ⟪w, p⟫_ℝ + c) :=
  (innerSL ℝ w).contDiff.add contDiff_const

private lemma gradient_inner_add_const {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun q : EuclideanSpace ℝ (Fin n) ↦ ⟪w, q⟫_ℝ + c) p = w := by
  have hg : HasGradientAt (fun q : EuclideanSpace ℝ (Fin n) ↦ ⟪w, q⟫_ℝ + c) w p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((innerSL ℝ w).hasFDerivAt.add (hasFDerivAt_const c p)).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  exact hg.gradient

private lemma quadModel_drop {n : ℕ} (b : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    Optimization.quadraticModel b g H x x - Optimization.quadraticModel b g H x (x + d) =
      -⟪g, d⟫_ℝ - (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by
  rw [Optimization.quadraticModel_self, Optimization.quadraticModel_add]; ring

private lemma model_drop {n r : ℕ} [NeZero r] {P : LovoProblem n r} {params : LowderParams}
    (run : LowderRun P params) (k : ℕ) :
    run.model k (run.x k) - run.model k (run.x k + run.d k) =
      -⟪run.g k, run.d k⟫_ℝ - (1 / 2 : ℝ) * ⟪run.d k, run.H k (run.d k)⟫_ℝ := by
  simp only [LowderRun.model_def, quadModel_drop]

private lemma gradient_model_eq {n r : ℕ} [NeZero r] {P : LovoProblem n r}
    {params : LowderParams} (run : LowderRun P params) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (run.model k) x = run.g k + run.H k (x - run.x k) := by
  have hm : run.model k =
      Optimization.quadraticModel (run.b k) (run.g k) (run.H k) (run.x k) :=
    funext fun y ↦ LowderRun.model_def run k y
  rw [hm, Optimization.gradient_quadraticModel _ _ (run.H_symm k)]

private noncomputable def mkParams (δ₀ Δ₀ τ₁ τ₂ : ℝ) (hδ : 0 < δ₀) (hδΔ : δ₀ ≤ Δ₀)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ < 1) : LowderParams where
  β := 1; δ₀ := δ₀; Δ₀ := Δ₀; τ₁ := τ₁; τ₂ := τ₂; τ₃ := 3 / 2; τ₄ := 2
  η := 1 / 4; η₁ := 1 / 2; η₂ := 3 / 4; Γ_max := 1
  β_pos := (by norm_num); δ₀_pos := hδ; δ₀_le_Δ₀ := hδΔ; τ₁_pos := hτ₁; τ₁_le_τ₂ := hτ₁₂
  τ₂_lt_one := hτ₂; one_le_τ₃ := (by norm_num); τ₃_le_τ₄ := (by norm_num)
  η_nonneg := (by norm_num); η_lt_η₁ := (by norm_num); η₁_lt_one := (by norm_num)
  η₁_le_η₂ := (by norm_num); Γ_max_pos := (by norm_num)

end SharedHelpers

section Construction1

private noncomputable def ce1_P : LovoProblem 2 2 where
  Ω := {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-10 : ℝ) 10 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
  Ω_nonempty := ⟨0, by norm_num⟩
  Ω_closed :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  Ω_convex := fun _ hx _ hy _ _ hu hv huv ↦
    ⟨convex_Icc (-10 : ℝ) 10 hx.1 hy.1 hu hv huv, convex_Icc (0 : ℝ) 1 hx.2 hy.2 hu hv huv⟩
  f i p := if i = 0 then p 0 - p 1 else -p 1

private lemma ce1_f_eq_inner (i : Fin 2) :
    ce1_P.f i = fun p ↦ ⟪if i = 0 then WithLp.toLp 2 ![(1 : ℝ), -1]
      else WithLp.toLp 2 ![(0 : ℝ), -1], p⟫_ℝ + 0 := by
  ext p; rw [inner_fin2]; fin_cases i <;> simp [ce1_P, sub_eq_add_neg]

private lemma ce1_grad (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (ce1_P.f i) p =
      if i = 0 then WithLp.toLp 2 ![(1 : ℝ), -1] else WithLp.toLp 2 ![(0 : ℝ), -1] := by
  rw [ce1_f_eq_inner i]; exact gradient_inner_add_const _ 0 p

private noncomputable def ce1_params : LowderParams :=
  mkParams (3 / 8) (1 / 2) (1 / 10) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private noncomputable def ce1_c (m : ℕ) : ℝ := (2 / 5 : ℝ) ^ m

private lemma ce1_c_pos (m : ℕ) : 0 < ce1_c m := by unfold ce1_c; positivity

private lemma ce1_c_le_one (m : ℕ) : ce1_c m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

private lemma ce1_c_succ (m : ℕ) : ce1_c (m + 1) = (2 / 5 : ℝ) * ce1_c m := by
  simp [ce1_c, pow_succ']

private noncomputable def ce1_x (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k % 3 = 0 then WithLp.toLp 2 ![0, 1 - ce1_c (k / 3)]
  else WithLp.toLp 2 ![0, 1 - ce1_c (k / 3) / 2]

private def ce1_idx (k : ℕ) : Fin 2 := if k % 3 = 0 then 0 else 1

private noncomputable def ce1_δ (k : ℕ) : ℝ :=
  if k % 3 = 0 then (3 / 8 : ℝ) * ce1_c (k / 3)
  else if k % 3 = 1 then (3 / 4 : ℝ) * ce1_c (k / 3) else (3 / 40 : ℝ) * ce1_c (k / 3)

private noncomputable def ce1_Δ (k : ℕ) : ℝ :=
  if k % 3 = 0 then (1 / 2 : ℝ) * ce1_c (k / 3)
  else if k % 3 = 1 then ce1_c (k / 3) else (1 / 10 : ℝ) * ce1_c (k / 3)

private def ce1_Γ (k : ℕ) : ℕ :=
  if k % 3 = 0 then (if k / 3 = 0 then 0 else 1) else 1

private noncomputable def ce1_g (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k % 3 = 0 then WithLp.toLp 2 ![(1 : ℝ), -1] else WithLp.toLp 2 ![(0 : ℝ), -1]

private noncomputable def ce1_d (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k % 3 = 0 then WithLp.toLp 2 ![0, ce1_c (k / 3) / 2]
  else if k % 3 = 1 then 0 else WithLp.toLp 2 ![0, ce1_c (k / 3) / 10]

private noncomputable def ce1_ρ (k : ℕ) : ℝ := if k % 3 = 1 then 0 else 1

private lemma ce1_fmin_x (k : ℕ) :
    fmin ce1_P.f (ce1_x k) =
      if k % 3 = 0 then ce1_c (k / 3) - 1 else ce1_c (k / 3) / 2 - 1 := by
  rw [fmin_fin2]; have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
  interval_cases hmod : k % 3 <;> simp [ce1_x, ce1_P, hmod]

private lemma ce1_idx_mem_Imin (k : ℕ) : ce1_idx k ∈ Imin ce1_P.f (ce1_x k) := by
  rw [mem_Imin_iff, ce1_fmin_x]; have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
  interval_cases hmod : k % 3 <;> simp [ce1_idx, ce1_x, ce1_P, hmod]

private lemma ce1_modelStat_val (k : ℕ) :
    modelStat ce1_P.Ω (ce1_x k) (ce1_g k) =
      if k % 3 = 0 then Real.sqrt (1 + (ce1_c (k / 3)) ^ 2) else ce1_c (k / 3) / 2 := by
  rw [modelStat_def]
  have hc0 : 0 < ce1_c (k / 3) := ce1_c_pos _
  have hc1 : ce1_c (k / 3) ≤ 1 := ce1_c_le_one _
  have hproj : Optimization.metricProj ce1_P.Ω (ce1_x k - ce1_g k) =
      if k % 3 = 0 then WithLp.toLp 2 ![(-1 : ℝ), 1] else WithLp.toLp 2 ![(0 : ℝ), 1] := by
    change Optimization.metricProj
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-10 : ℝ) 10 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
      (ce1_x k - ce1_g k) = _
    rw [metricProj_box_fin2 (by norm_num) (by norm_num)]
    have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases hmod : k % 3
    · rw [ite_of_pos rfl]; apply ext_fin2
      · simp only [ce1_x, ce1_g, hmod, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_zero]; norm_num
      · simp only [ce1_x, ce1_g, hmod, ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    all_goals
    · rw [ite_of_neg (by decide)]; apply ext_fin2
      · simp only [ce1_x, ce1_g, hmod, ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
          PiLp.sub_apply, Matrix.cons_val_zero]; norm_num
      · simp only [ce1_x, ce1_g, hmod, ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
          PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  rw [hproj, norm_fin2]; have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
  interval_cases hmod : k % 3
  · simp [ce1_x, hmod]
  all_goals
  · simp only [ce1_x, hmod, ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (0 - 0 : ℝ) ^ 2 + (1 - (1 - ce1_c (k / 3) / 2)) ^ 2 =
        (ce1_c (k / 3) / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private noncomputable def ce1_run : LowderRun ce1_P ce1_params where
  x := ce1_x; idx := ce1_idx; δ := ce1_δ; Δ := ce1_Δ; Γ := ce1_Γ
  b k := ce1_P.f (ce1_idx k) (ce1_x k); g := ce1_g; H _ := 0
  H_symm _ _ _ := by simp
  d := ce1_d; ρ := ce1_ρ
  x_zero_mem := by simp [ce1_P, ce1_x, ce1_c]
  idx_zero_mem := ce1_idx_mem_Imin 0
  δ_zero := by simp [ce1_δ, ce1_params, mkParams, ce1_c]
  Δ_zero := by simp [ce1_Δ, ce1_params, mkParams, ce1_c]
  Γ_zero := by simp [ce1_Γ]
  step_criticality k hcrit := by
    rw [ce1_modelStat_val] at hcrit
    have hc0 : 0 < ce1_c (k / 3) := ce1_c_pos _
    have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases hmod : k % 3
    · exfalso
      have h1le : (1 : ℝ) ≤ Real.sqrt (1 + (ce1_c (k / 3)) ^ 2) :=
        Real.one_le_sqrt.mpr (by linarith [sq_nonneg (ce1_c (k / 3))])
      simp only [ce1_δ, ce1_params, mkParams, hmod, ↓reduceIte] at hcrit
      linarith [ce1_c_le_one (k / 3)]
    · have hdiv : (k + 1) / 3 = k / 3 := by omega
      have hmod1 : (k + 1) % 3 = 2 := by omega
      refine ⟨by simp [ce1_x, hmod, hmod1, hdiv], by simp [ce1_idx, hmod, hmod1],
        by simp [ce1_ρ, hmod], by simp [ce1_d, hmod],
        by simp [ce1_δ, ce1_params, mkParams, hmod, hmod1, hdiv]; ring,
        by simp [ce1_Δ, ce1_params, mkParams, hmod, hmod1, hdiv],
        by simp [ce1_Δ, ce1_params, mkParams, hmod, hmod1, hdiv]; linarith,
        by simp [ce1_Γ, hmod, hmod1]⟩
    · exfalso; simp [ce1_δ, ce1_params, mkParams, hmod] at hcrit; linarith
  step_noncriticality k hncrit := by
    rw [ce1_modelStat_val] at hncrit
    have hc0 : 0 < ce1_c (k / 3) := ce1_c_pos _
    have hc1 : ce1_c (k / 3) ≤ 1 := ce1_c_le_one _
    have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases hmod : k % 3
    · have hdiv : (k + 1) / 3 = k / 3 := by omega
      have hmod1 : (k + 1) % 3 = 1 := by omega
      have hxadd : ce1_x k + ce1_d k = WithLp.toLp 2 ![0, 1 - ce1_c (k / 3) / 2] := by
        apply ext_fin2
        · simp [ce1_x, ce1_d, hmod]
        · simp [ce1_x, ce1_d, hmod]; ring
      have hxnext : ce1_x k + ce1_d k = ce1_x (k + 1) := by
        rw [hxadd]; simp [ce1_x, hmod1, hdiv]
      have hdrop : Optimization.quadraticModel (ce1_P.f (ce1_idx k) (ce1_x k)) (ce1_g k) 0
          (ce1_x k) (ce1_x k) - Optimization.quadraticModel (ce1_P.f (ce1_idx k) (ce1_x k))
          (ce1_g k) 0 (ce1_x k) (ce1_x k + ce1_d k) = ce1_c (k / 3) / 2 := by
        rw [quadModel_drop, inner_fin2]; simp [ce1_g, ce1_d, hmod]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hxadd]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · rw [norm_fin2]; simp [ce1_d, ce1_Δ, hmod,
          Real.sqrt_sq (by positivity : 0 ≤ ce1_c (k / 3) / 2)]; linarith
      · rw [hdrop, ce1_fmin_x, hxnext, ce1_fmin_x]
        simp [ce1_ρ, hmod, hmod1, hdiv]; field_simp; ring
      · rw [ite_of_pos (by norm_num [ce1_params, mkParams, ce1_ρ, hmod])]
        exact ⟨hxnext.symm, ce1_idx_mem_Imin (k + 1)⟩
      · dsimp only
        have hΓ : (if ce1_params.η₁ ≤ ce1_ρ k then 0 else ce1_Γ k) = 0 :=
          ite_of_pos (by norm_num [ce1_params, mkParams, ce1_ρ, hmod])
        rw [hΓ, ite_of_pos ⟨by norm_num [ce1_params, mkParams, ce1_ρ, hmod],
          by simp [ce1_idx, hmod, hmod1], by norm_num [ce1_params, mkParams]⟩]
        exact ⟨by simp [ce1_δ, ce1_params, mkParams, hmod, hmod1, hdiv]; ring,
          by simp [ce1_Δ, ce1_params, mkParams, hmod, hmod1, hdiv], by simp [ce1_Γ, hmod1]⟩
    · exfalso; simp [ce1_δ, ce1_params, mkParams, hmod] at hncrit; linarith
    · have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
      have hmod1 : (k + 1) % 3 = 0 := by omega
      have hxadd : ce1_x k + ce1_d k = WithLp.toLp 2 ![0, 1 - ce1_c (k / 3 + 1)] := by
        apply ext_fin2 <;> simp [ce1_x, ce1_d, hmod, ce1_c_succ]; ring
      have hxnext : ce1_x k + ce1_d k = ce1_x (k + 1) := by
        rw [hxadd]; simp [ce1_x, hmod1, hdiv]
      have hdrop : Optimization.quadraticModel (ce1_P.f (ce1_idx k) (ce1_x k)) (ce1_g k) 0
          (ce1_x k) (ce1_x k) - Optimization.quadraticModel (ce1_P.f (ce1_idx k) (ce1_x k))
          (ce1_g k) 0 (ce1_x k) (ce1_x k + ce1_d k) = ce1_c (k / 3) / 10 := by
        rw [quadModel_drop, inner_fin2]; simp [ce1_g, ce1_d, hmod]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hxadd]; have hcp := ce1_c_pos (k / 3 + 1); have hcle := ce1_c_le_one (k / 3 + 1)
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      · rw [norm_fin2]; simp [ce1_d, ce1_Δ, hmod,
          Real.sqrt_sq (by positivity : 0 ≤ ce1_c (k / 3) / 10)]; linarith
      · rw [hdrop, ce1_fmin_x, hxnext, ce1_fmin_x]
        simp [ce1_ρ, hmod, hmod1, hdiv, ce1_c_succ]; field_simp; ring
      · rw [ite_of_pos (by norm_num [ce1_params, mkParams, ce1_ρ, hmod])]
        exact ⟨hxnext.symm, ce1_idx_mem_Imin (k + 1)⟩
      · dsimp only
        have hΓ : (if ce1_params.η₁ ≤ ce1_ρ k then 0 else ce1_Γ k) = 0 :=
          ite_of_pos (by norm_num [ce1_params, mkParams, ce1_ρ, hmod])
        rw [hΓ, ite_of_pos ⟨by norm_num [ce1_params, mkParams, ce1_ρ, hmod],
          by simp [ce1_idx, hmod, hmod1], by norm_num [ce1_params, mkParams]⟩]
        exact ⟨by simp [ce1_δ, ce1_params, mkParams, hmod, hmod1, hdiv, ce1_c_succ]; ring,
          by simp [ce1_Δ, ce1_params, mkParams, hmod, hmod1, hdiv, ce1_c_succ]; ring,
          by simp [ce1_Γ, hmod1, hdiv]⟩

private noncomputable def ce1_asm : LovoAssumptions ce1_P ce1_params ce1_run where
  X := {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo (-12 : ℝ) 12 ∧ p 1 ∈ Set.Ioo (-2 : ℝ) 2}
  X_open :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  X_bdd := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 13)).subset
      fun p hp ↦ ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖p‖ ^ 2 < 13 ^ 2 := by
      rw [norm_sq_fin2]; nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    nlinarith [norm_nonneg p]
  balls_subset k p hp := by
    obtain ⟨h0l, h0r⟩ := abs_le.mp (abs_coord_sub_le_of_mem_closedBall hp 0)
    obtain ⟨h1l, h1r⟩ := abs_le.mp (abs_coord_sub_le_of_mem_closedBall hp 1)
    have hx0 : ce1_run.x k 0 = 0 := by
      change ce1_x k 0 = 0; by_cases h : k % 3 = 0 <;> simp [ce1_x, h]
    have hc0 := ce1_c_pos (k / 3); have hc1 := ce1_c_le_one (k / 3)
    have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
    have hΔ1 : ce1_run.Δ k ≤ 1 := by
      change ce1_Δ k ≤ 1; interval_cases h : k % 3 <;> simp [ce1_Δ, h] <;> linarith
    have hxΔ_lo : -1 / 2 ≤ ce1_run.x k 1 - ce1_run.Δ k := by
      change -1 / 2 ≤ ce1_x k 1 - ce1_Δ k
      interval_cases h : k % 3 <;> simp [ce1_x, ce1_Δ, h] <;> linarith
    have hxΔ_hi : ce1_run.x k 1 + ce1_run.Δ k ≤ 3 / 2 := by
      change ce1_x k 1 + ce1_Δ k ≤ 3 / 2
      interval_cases h : k % 3 <;> simp [ce1_x, ce1_Δ, h] <;> linarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  f_contDiff i := by rw [ce1_f_eq_inner i]; exact contDiff_inner_add_const _ 0
  L_comp := ![1, 1]; L_comp_pos i := by fin_cases i <;> norm_num
  grad_lip i u _ v _ := by
    rw [ce1_grad i u, ce1_grad i v, sub_self, norm_zero]
    exact mul_nonneg (by fin_cases i <;> norm_num) (norm_nonneg _)
  M_comp := ![-11, -1]
  f_bdd_below i x hx := by
    fin_cases i
    · change (-11 : ℝ) ≤ x 0 - x 1; linarith [hx.1.1, hx.2.2]
    · change (-1 : ℝ) ≤ -x 1; linarith [hx.2.2]
  κ_g := 1; κ_g_pos := by norm_num
  grad_error k x _ := by
    have h1 : ∇ (ce1_P.f (ce1_run.idx k)) x = ce1_run.g k := by
      change ∇ (ce1_P.f (ce1_idx k)) x = ce1_g k
      rw [ce1_grad]; by_cases h : k % 3 = 0 <;> simp [ce1_idx, ce1_g, h]
    have hH : ce1_run.H k = 0 := rfl
    rw [h1, gradient_model_eq ce1_run k x, hH, zero_apply, add_zero, sub_self, norm_zero, one_mul]
    exact (ce1_run.δ_pos k).le
  θ := 1 / 2; θ_pos := by norm_num
  sufficient_decrease k hncrit := by
    have hπ := ce1_modelStat_val k; change ce1_run.π k = _ at hπ
    have hlt3 := Nat.mod_lt k (by decide : 0 < 3)
    have hc0 : 0 < ce1_c (k / 3) := ce1_c_pos _; have hc1 : ce1_c (k / 3) ≤ 1 := ce1_c_le_one _
    have hH : ce1_run.H k = 0 := rfl
    interval_cases hmod : k % 3
    · have hdrop : ce1_run.model k (ce1_run.x k) - ce1_run.model k (ce1_run.x k + ce1_run.d k) =
          ce1_c (k / 3) / 2 := by
        rw [model_drop, hH, zero_apply, inner_zero_right, mul_zero, sub_zero, inner_fin2]
        dsimp only [ce1_run]; simp [ce1_g, ce1_d, hmod]
      have hmin_le : min (ce1_run.π k / (1 + ‖ce1_run.H k‖)) (min (ce1_run.Δ k) 1) ≤
          ce1_c (k / 3) / 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans
          (by change ce1_Δ k ≤ _; simp [ce1_Δ, hmod]; linarith))
      have hπ_le : ce1_run.π k ≤ 2 := by
        rw [hπ, ite_of_pos rfl, Real.sqrt_le_left (by norm_num)]
        nlinarith [sq_nonneg (ce1_c (k / 3))]
      rw [hdrop]; nlinarith [ce1_run.π_nonneg k]
    · exfalso; rw [LowderRun.π_def] at hncrit
      change ce1_δ k ≤ ce1_params.β * modelStat ce1_P.Ω (ce1_x k) (ce1_g k) at hncrit
      rw [ce1_modelStat_val] at hncrit
      simp [ce1_δ, ce1_params, mkParams, hmod] at hncrit; linarith
    · have hdrop : ce1_run.model k (ce1_run.x k) - ce1_run.model k (ce1_run.x k + ce1_run.d k) =
          ce1_c (k / 3) / 10 := by
        rw [model_drop, hH, zero_apply, inner_zero_right, mul_zero, sub_zero, inner_fin2]
        dsimp only [ce1_run]; simp [ce1_g, ce1_d, hmod]
      have hmin_le : min (ce1_run.π k / (1 + ‖ce1_run.H k‖)) (min (ce1_run.Δ k) 1) ≤
          ce1_c (k / 3) / 10 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans
          (by change ce1_Δ k ≤ _; simp [ce1_Δ, hmod]; linarith))
      have hπ_le : ce1_run.π k ≤ 1 := by rw [hπ, ite_of_neg (by decide)]; linarith
      rw [hdrop]; nlinarith [ce1_run.π_nonneg k]

private lemma ce1_idx_3m (m : ℕ) : ce1_run.idx (3 * m) = 0 := by
  change ce1_idx (3 * m) = 0; simp [ce1_idx]

private lemma ce1_subseq0_inf : (ce1_run.indexSubseq 0).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun m ↦ 3 * m) (fun a b hab ↦ by dsimp at hab; omega)
    fun m ↦ by simp [LowderRun.mem_indexSubseq_iff, ce1_idx_3m m]

private lemma ce1_one_le_π_3m (m : ℕ) : 1 ≤ ce1_run.π (3 * m) := by
  rw [LowderRun.π_def]; change 1 ≤ modelStat ce1_P.Ω (ce1_x (3 * m)) (ce1_g (3 * m))
  rw [ce1_modelStat_val]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 3)]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (ce1_c m)])

private lemma ce1_one_le_πf_3m (m : ℕ) : 1 ≤ ce1_run.πf (3 * m) := by
  rw [LowderRun.πf_def]
  change 1 ≤ modelStat ce1_P.Ω (ce1_x (3 * m)) (∇ (ce1_P.f (ce1_idx (3 * m))) (ce1_x (3 * m)))
  rw [ce1_grad]
  have hge : ce1_g (3 * m) =
      if ce1_idx (3 * m) = 0 then WithLp.toLp 2 ![(1 : ℝ), -1]
      else WithLp.toLp 2 ![(0 : ℝ), -1] := by simp [ce1_g, ce1_idx]
  rw [← hge, ce1_modelStat_val]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 3)]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (ce1_c m)])

/-- Standing-hypothesis non-vacuity: there exists a concrete `C^∞` LOVO problem, strict
algorithm parameters (`0 < η`, `τ₁ < τ₂`, `1 < τ₃ < τ₄`), and execution trace satisfying
all standing assumptions `LovoAssumptions`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (n r : ℕ) (_ : NeZero r) (P : LovoProblem n r) (params : LowderParams)
      (run : LowderRun P params), Nonempty (LovoAssumptions P params run) ∧
        0 < params.η ∧ params.τ₁ < params.τ₂ ∧ 1 < params.τ₃ ∧ params.τ₃ < params.τ₄ :=
  ⟨2, 2, inferInstance, ce1_P, ce1_params, ce1_run, ⟨ce1_asm⟩,
    by norm_num [ce1_params, mkParams], by norm_num [ce1_params, mkParams],
    by norm_num [ce1_params, mkParams], by norm_num [ce1_params, mkParams]⟩

/-- Refutation of componentwise convergence of model stationarity `π_k` to `0` along infinite
active-index subsequences `J(i)`, even with `0 < η` and all standing assumptions. -/
theorem lema_pi_converge_zero_refuted :
    ¬ (∀ (n r : ℕ) [NeZero r] (P : LovoProblem n r) (params : LowderParams)
        (run : LowderRun P params) (_asm : LovoAssumptions P params run),
        0 < params.η → ∀ i : Fin r, (run.indexSubseq i).Infinite →
          Filter.Tendsto run.π (Filter.atTop ⊓ Filter.principal (run.indexSubseq i))
            (nhds 0)) := by
  intro h
  have ht := h 2 2 ce1_P ce1_params ce1_run ce1_asm (by norm_num [ce1_params, mkParams]) 0
    ce1_subseq0_inf
  have hev := (Metric.tendsto_nhds.mp ht) 1 zero_lt_one
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlt := hN (3 * N) (by omega) (by simp [LowderRun.mem_indexSubseq_iff, ce1_idx_3m N])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ce1_run.π_nonneg (3 * N))] at hlt
  linarith [ce1_one_le_π_3m N]

/-- Refutation of componentwise convergence of objective stationarity `π_k^f` to `0` along
infinite active-index subsequences `J(i)`, even with `0 < η` and all standing assumptions. -/
theorem teorema_principal_part2_refuted :
    ¬ (∀ (n r : ℕ) [NeZero r] (P : LovoProblem n r) (params : LowderParams)
        (run : LowderRun P params) (_asm : LovoAssumptions P params run),
        0 < params.η → ∀ i : Fin r, (run.indexSubseq i).Infinite →
          Filter.Tendsto run.πf (Filter.atTop ⊓ Filter.principal (run.indexSubseq i))
            (nhds 0)) := by
  intro h
  have ht := h 2 2 ce1_P ce1_params ce1_run ce1_asm (by norm_num [ce1_params, mkParams]) 0
    ce1_subseq0_inf
  have hev := (Metric.tendsto_nhds.mp ht) 1 zero_lt_one
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlt := hN (3 * N) (by omega) (by simp [LowderRun.mem_indexSubseq_iff, ce1_idx_3m N])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ce1_run.πf_nonneg (3 * N))] at hlt
  linarith [ce1_one_le_πf_3m N]

end Construction1

section Construction2

private noncomputable def ce2_P : LovoProblem 1 2 where
  Ω := {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Icc (-10 : ℝ) 2}
  Ω_nonempty := ⟨0, by norm_num⟩
  Ω_closed := isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  Ω_convex := fun _ hx _ hy _ _ hu hv huv ↦ convex_Icc (-10 : ℝ) 2 hx hy hu hv huv
  f i p := if i = 0 then -(p 0) / 100 else 1 / 200 - p 0

private lemma ce2_f_eq_inner (i : Fin 2) :
    ce2_P.f i = fun p ↦ ⟪if i = 0 then WithLp.toLp 2 ![(-1 / 100 : ℝ)]
      else WithLp.toLp 2 ![(-1 : ℝ)], p⟫_ℝ + if i = 0 then (0 : ℝ) else 1 / 200 := by
  ext p; rw [inner_fin1]; fin_cases i <;> simp [ce2_P] <;> ring

private lemma ce2_grad (i : Fin 2) (p : EuclideanSpace ℝ (Fin 1)) :
    ∇ (ce2_P.f i) p =
      if i = 0 then WithLp.toLp 2 ![(-1 / 100 : ℝ)] else WithLp.toLp 2 ![(-1 : ℝ)] := by
  rw [ce2_f_eq_inner i]; exact gradient_inner_add_const _ _ p

private noncomputable def ce2_params : LowderParams :=
  mkParams 1 1 (1 / 10) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private noncomputable def ce2_tail : ℕ → ℝ × ℝ × ℝ × ℕ
  | 0 => (1 / 100, 1 / 50, 1 / 50, 1)
  | m + 1 =>
      let s := ce2_tail m
      if s.2.1 > min 1 (2 - s.1) then (s.1, (1 / 10) * s.2.1, (1 / 10) * s.2.2.1, s.2.2.2)
      else if s.2.2.1 ≤ 2 - s.1 then (s.1 + s.2.2.1, (3 / 2) * s.2.1, (3 / 2) * s.2.2.1, 0)
      else (2, s.2.1, s.2.2.1, 0)

private lemma ce2_tail_inv (m : ℕ) :
    let s := ce2_tail m
    1 / 100 ≤ s.1 ∧ s.1 ≤ 2 ∧ 0 < s.2.1 ∧ s.2.1 ≤ s.2.2.1 ∧ s.2.2.1 ≤ 3 := by
  induction m with
  | zero => dsimp [ce2_tail]; norm_num
  | succ m ih =>
      rcases ih with ⟨hx0, hx2, hδ0, hδΔ, hΔ3⟩; dsimp only [ce2_tail]
      split_ifs with h1 h2
      · exact ⟨hx0, hx2, by linarith, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · exact ⟨by norm_num, by norm_num, hδ0, hδΔ, hΔ3⟩

private noncomputable def ce2_x : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 | 1 | 2 => 0 | m + 3 => WithLp.toLp 2 ![(ce2_tail m).1]

private def ce2_idx (k : ℕ) : Fin 2 := if k < 3 then 0 else 1

private noncomputable def ce2_δ : ℕ → ℝ
  | 0 => 1 | 1 => 1 / 10 | 2 => 1 / 100 | m + 3 => (ce2_tail m).2.1

private noncomputable def ce2_Δ : ℕ → ℝ
  | 0 => 1 | 1 => 1 / 10 | 2 => 1 / 100 | m + 3 => (ce2_tail m).2.2.1

private noncomputable def ce2_Γ : ℕ → ℕ
  | 0 | 1 | 2 => 0 | m + 3 => (ce2_tail m).2.2.2

private noncomputable def ce2_g (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if k < 3 then WithLp.toLp 2 ![(-1 / 100 : ℝ)] else WithLp.toLp 2 ![(-1 : ℝ)]

private noncomputable def ce2_d : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 | 1 => 0 | 2 => WithLp.toLp 2 ![(1 / 100 : ℝ)]
  | m + 3 =>
      let s := ce2_tail m
      if s.2.1 > min 1 (2 - s.1) then 0 else WithLp.toLp 2 ![min s.2.2.1 (2 - s.1)]

private noncomputable def ce2_ρ : ℕ → ℝ
  | 0 | 1 => 0 | 2 => 50
  | m + 3 => if (ce2_tail m).2.1 > min 1 (2 - (ce2_tail m).1) then 0 else 1

private lemma ce2_fmin_ge {p : EuclideanSpace ℝ (Fin 1)} (hp : 1 / 100 ≤ p 0) :
    fmin ce2_P.f p = 1 / 200 - p 0 := by
  rw [fmin_fin2]; simp only [ce2_P, ↓reduceIte, one_ne_zero]; exact min_eq_right (by linarith)

private lemma ce2_modelStat_val (k : ℕ) :
    modelStat ce2_P.Ω (ce2_x k) (ce2_g k) =
      if k < 3 then 1 / 100 else min 1 (2 - ce2_x k 0) := by
  rw [modelStat_def]
  change ‖Optimization.metricProj {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Icc (-10 : ℝ) 2}
      (ce2_x k - ce2_g k) - ce2_x k‖ = _
  rw [metricProj_Icc_fin1 (by norm_num), norm_fin1]
  rcases k with _ | _ | _ | m
  · simp [ce2_x, ce2_g]; norm_num
  · simp [ce2_x, ce2_g]; norm_num
  · simp [ce2_x, ce2_g]; norm_num
  · obtain ⟨hx0, hx2, _⟩ := ce2_tail_inv m
    have hm3 : ¬ (m + 3 < 3) := by omega
    rw [ite_of_neg hm3]
    simp only [ce2_x, ce2_g, hm3, ↓reduceIte, PiLp.sub_apply, PiLp.toLp_apply,
      Matrix.cons_val_fin_one]
    rw [show (ce2_tail m).1 - (-1 : ℝ) = (ce2_tail m).1 + 1 by ring, max_eq_right (by linarith)]
    rcases le_total ((ce2_tail m).1 + 1) 2 with hle | hge
    · rw [min_eq_right hle, min_eq_left (by linarith), abs_of_nonneg (by norm_num)]; ring
    · rw [min_eq_left hge, min_eq_right (by linarith), abs_of_nonneg (by linarith)]

private noncomputable def ce2_run : LowderRun ce2_P ce2_params where
  x := ce2_x; idx := ce2_idx; δ := ce2_δ; Δ := ce2_Δ; Γ := ce2_Γ
  b k := ce2_P.f (ce2_idx k) (ce2_x k); g := ce2_g; H _ := 0
  H_symm _ _ _ := by simp
  d := ce2_d; ρ := ce2_ρ
  x_zero_mem := by simp [ce2_P, ce2_x]
  idx_zero_mem := by rw [mem_Imin_iff, fmin_fin2]; simp [ce2_P, ce2_idx, ce2_x]
  δ_zero := rfl; Δ_zero := rfl; Γ_zero := rfl
  step_criticality k hcrit := by
    rw [ce2_modelStat_val] at hcrit
    rcases k with _ | _ | _ | m
    · refine ⟨rfl, rfl, rfl, rfl, by norm_num [ce2_δ, ce2_params, mkParams],
        by norm_num [ce2_Δ, ce2_params, mkParams], by norm_num [ce2_Δ, ce2_params, mkParams], rfl⟩
    · refine ⟨rfl, rfl, rfl, rfl, by norm_num [ce2_δ, ce2_params, mkParams],
        by norm_num [ce2_Δ, ce2_params, mkParams], by norm_num [ce2_Δ, ce2_params, mkParams], rfl⟩
    · exfalso; simp [ce2_δ, ce2_params, mkParams] at hcrit
    · have hm3 : ¬ (m + 3 < 3) := by omega
      have hm4 : ¬ (m + 4 < 3) := by omega
      simp only [hm3, ↓reduceIte, ce2_x, ce2_δ, ce2_params, mkParams, PiLp.toLp_apply,
        Matrix.cons_val_fin_one, one_mul] at hcrit
      refine ⟨by simp [ce2_x, ce2_tail, hcrit], by simp [ce2_idx, hm3, hm4],
        by simp [ce2_ρ, hcrit], by simp [ce2_d, hcrit],
        by simp [ce2_δ, ce2_params, mkParams, ce2_tail, hcrit],
        by simp [ce2_Δ, ce2_params, mkParams, ce2_tail, hcrit],
        ?_, by simp [ce2_Γ, ce2_tail, hcrit]⟩
      simp only [ce2_Δ, ce2_params, mkParams, ce2_tail, hcrit, ↓reduceIte]
      linarith [(ce2_tail_inv m).2.2.1, (ce2_tail_inv m).2.2.2.1]
  step_noncriticality k hncrit := by
    rw [ce2_modelStat_val] at hncrit
    rcases k with _ | _ | _ | m
    · exfalso; simp [ce2_δ, ce2_params, mkParams] at hncrit; norm_num at hncrit
    · exfalso; simp [ce2_δ, ce2_params, mkParams] at hncrit; norm_num at hncrit
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [ce2_P, ce2_x, ce2_d]; norm_num
      · rw [norm_fin1]; simp [ce2_d, ce2_Δ]
      · rw [quadModel_drop, inner_fin1, fmin_fin2, fmin_fin2]
        simp [ce2_P, ce2_x, ce2_g, ce2_d, ce2_ρ]; norm_num
      · rw [ite_of_pos (by norm_num [ce2_params, mkParams, ce2_ρ])]
        refine ⟨ext_fin1 (by simp [ce2_x, ce2_d, ce2_tail]), ?_⟩
        rw [mem_Imin_iff, ce2_fmin_ge (by simp [ce2_x, ce2_tail])]
        simp [ce2_P, ce2_idx, ce2_x, ce2_tail]
      · dsimp only
        have hΓ : (if ce2_params.η₁ ≤ ce2_ρ 2 then 0 else ce2_Γ 2) = 0 :=
          ite_of_pos (by norm_num [ce2_params, mkParams, ce2_ρ])
        rw [hΓ, ite_of_pos ⟨by norm_num [ce2_params, mkParams, ce2_ρ],
          by simp [ce2_idx], by norm_num [ce2_params, mkParams]⟩]
        exact ⟨by norm_num [ce2_δ, ce2_params, mkParams, ce2_tail],
          by norm_num [ce2_Δ, ce2_params, mkParams, ce2_tail], by simp [ce2_Γ, ce2_tail]⟩
    · obtain ⟨hx0, hx2, hδ0, hδΔ, _⟩ := ce2_tail_inv m
      have hm3 : ¬ (m + 3 < 3) := by omega
      have hm4 : ¬ (m + 4 < 3) := by omega
      simp only [hm3, ↓reduceIte, ce2_x, ce2_δ, ce2_params, mkParams, PiLp.toLp_apply,
        Matrix.cons_val_fin_one, one_mul] at hncrit
      have hnot : ¬ (ce2_tail m).2.1 > min 1 (2 - (ce2_tail m).1) := not_lt.mpr hncrit
      have hρ_val : ce2_ρ (m + 3) = 1 := ite_of_neg hnot
      set s := ce2_tail m; set st := min s.2.2.1 (2 - s.1)
      have hst_pos : 0 < st := lt_min (hδ0.trans_le hδΔ) (by linarith [min_le_right 1 (2 - s.1)])
      have hadd0 : (ce2_x (m + 3) + ce2_d (m + 3)) 0 = s.1 + st := by
        simp [ce2_x, ce2_d, hnot, s, st]
      have hdrop : Optimization.quadraticModel (ce2_P.f (ce2_idx (m + 3)) (ce2_x (m + 3)))
          (ce2_g (m + 3)) 0 (ce2_x (m + 3)) (ce2_x (m + 3)) -
          Optimization.quadraticModel (ce2_P.f (ce2_idx (m + 3)) (ce2_x (m + 3)))
            (ce2_g (m + 3)) 0 (ce2_x (m + 3)) (ce2_x (m + 3) + ce2_d (m + 3)) = st := by
        rw [quadModel_drop, inner_fin1]; simp [ce2_g, ce2_d, hm3, hnot, s, st]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [ce2_P, Set.mem_ofPred_eq, Set.mem_Icc, hadd0]
        exact ⟨by linarith, by linarith [min_le_right s.2.2.1 (2 - s.1)]⟩
      · rw [norm_fin1]; simp only [ce2_d, hnot, ↓reduceIte, ce2_Δ, PiLp.toLp_apply,
          Matrix.cons_val_fin_one, abs_of_pos hst_pos, s, st]; exact min_le_left _ _
      · rw [hdrop, ce2_fmin_ge (by simp [ce2_x]; linarith), ce2_fmin_ge (by rw [hadd0]; linarith),
          hadd0, hρ_val]
        simp only [ce2_x, PiLp.toLp_apply, Matrix.cons_val_fin_one, s]
        rw [show 1 / 200 - s.1 - (1 / 200 - (s.1 + st)) = st by ring, div_self hst_pos.ne']
      · rw [ite_of_pos (by rw [hρ_val]; norm_num [ce2_params, mkParams])]
        refine ⟨ext_fin1 ?_, ?_⟩
        · rw [hadd0]; change (ce2_tail (m + 1)).1 = s.1 + st
          dsimp only [ce2_tail]; rw [ite_of_neg hnot]
          split_ifs with h2
          · simp [st, s, min_eq_left h2]
          · simp [st, s, min_eq_right (le_of_not_ge h2)]
        · rw [mem_Imin_iff, ce2_fmin_ge (by change _ ≤ (ce2_tail (m + 1)).1
                                            linarith [(ce2_tail_inv (m + 1)).1])]
          simp [ce2_P, ce2_idx, hm4]
      · dsimp only
        have hΓ : (if ce2_params.η₁ ≤ ce2_ρ (m + 3) then 0 else ce2_Γ (m + 3)) = 0 :=
          ite_of_pos (by rw [hρ_val]; norm_num [ce2_params, mkParams])
        have hidx : ce2_idx (m + 1 + 3) = ce2_idx (m + 3) := by simp [ce2_idx, hm3, hm4]
        have hcond : ¬ (ce2_params.η ≤ ce2_ρ (m + 3) ∧ ce2_idx (m + 1 + 3) ≠ ce2_idx (m + 3) ∧
            0 ≤ ce2_params.Γ_max) := by simp [hidx]
        rw [hΓ, ite_of_neg hcond, ite_of_neg (by rw [hρ_val]; norm_num [ce2_params, mkParams])]
        refine ⟨?_, ?_⟩
        · change (ce2_tail (m + 1)).2.2.2 = 0
          dsimp [ce2_tail]; rw [ite_of_neg hnot]; split_ifs <;> rfl
        · by_cases h2 : s.2.2.1 ≤ 2 - s.1
          · have hnorm : ‖ce2_d (m + 3)‖ = ce2_Δ (m + 3) := by
              rw [norm_fin1]; simp only [ce2_d, ce2_Δ, hnot, ↓reduceIte, PiLp.toLp_apply,
                Matrix.cons_val_fin_one, s]
              rw [min_eq_left h2, abs_of_pos (hδ0.trans_le hδΔ)]
            rw [ite_of_pos ⟨by rw [hρ_val]; norm_num [ce2_params, mkParams], hnorm⟩]
            change (ce2_tail (m + 1)).2.1 = _ ∧ (ce2_tail (m + 1)).2.2.1 = _
            dsimp [ce2_tail]; rw [ite_of_neg hnot, ite_of_pos h2]; exact ⟨rfl, rfl⟩
          · have hnorm : ‖ce2_d (m + 3)‖ ≠ ce2_Δ (m + 3) := by
              rw [norm_fin1]; simp [ce2_d, ce2_Δ, hnot, abs_of_pos hst_pos, st, s]
              linarith [min_eq_right (le_of_not_ge h2)]
            rw [ite_of_neg (fun h ↦ hnorm h.2)]
            change (ce2_tail (m + 1)).2.1 = _ ∧ (ce2_tail (m + 1)).2.2.1 = _
            dsimp [ce2_tail]; rw [ite_of_neg hnot, ite_of_neg h2]; exact ⟨rfl, rfl⟩

private noncomputable def ce2_asm : LovoAssumptions ce2_P ce2_params ce2_run where
  X := {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Ioo (-10 : ℝ) 10}
  X_open := isOpen_Ioo_fin1 (-10) 10; X_bdd := isBounded_Ioo_fin1 (-10) 10
  balls_subset k p hp := by
    obtain ⟨hl, hr⟩ := abs_le.mp (abs_coord_sub_le_of_mem_closedBall hp 0)
    have hxlo : 0 ≤ ce2_run.x k 0 := by
      rcases k with _ | _ | _ | m <;> try (simp [ce2_run, ce2_x]; done)
      change 0 ≤ (ce2_tail m).1; linarith [(ce2_tail_inv m).1]
    have hxhi : ce2_run.x k 0 ≤ 2 := by
      rcases k with _ | _ | _ | m <;> try (simp [ce2_run, ce2_x]; done)
      change (ce2_tail m).1 ≤ 2; exact (ce2_tail_inv m).2.1
    have hΔ3 : ce2_run.Δ k ≤ 3 := by
      rcases k with _ | _ | _ | m <;> try (norm_num [ce2_run, ce2_Δ]; done)
      change (ce2_tail m).2.2.1 ≤ 3; exact (ce2_tail_inv m).2.2.2.2
    exact ⟨by linarith, by linarith⟩
  f_contDiff i := by rw [ce2_f_eq_inner i]; exact contDiff_inner_add_const _ _
  L_comp := ![1 / 10, 1 / 10]; L_comp_pos i := by fin_cases i <;> norm_num
  grad_lip i u _ v _ := by
    rw [ce2_grad i u, ce2_grad i v, sub_self, norm_zero]
    exact mul_nonneg (by fin_cases i <;> norm_num) (norm_nonneg _)
  M_comp := ![-1, -2]
  f_bdd_below i x hx := by
    fin_cases i
    · change (-1 : ℝ) ≤ -(x 0) / 100; linarith [hx.2]
    · change (-2 : ℝ) ≤ 1 / 200 - x 0; linarith [hx.2]
  κ_g := 1 / 10; κ_g_pos := by norm_num
  grad_error k x _ := by
    have h1 : ∇ (ce2_P.f (ce2_run.idx k)) x = ce2_run.g k := by
      change ∇ (ce2_P.f (ce2_idx k)) x = ce2_g k
      rw [ce2_grad]; by_cases h : k < 3 <;> simp [ce2_idx, ce2_g, h]
    have hH : ce2_run.H k = 0 := rfl
    rw [h1, gradient_model_eq ce2_run k x, hH, zero_apply, add_zero, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (ce2_run.δ_pos k).le
  θ := 1 / 2; θ_pos := by norm_num
  sufficient_decrease k hncrit := by
    rw [LowderRun.π_def] at hncrit
    change ce2_δ k ≤ ce2_params.β * modelStat ce2_P.Ω (ce2_x k) (ce2_g k) at hncrit
    rw [ce2_modelStat_val] at hncrit
    rcases k with _ | _ | _ | m
    · exfalso; simp [ce2_δ, ce2_params, mkParams] at hncrit; norm_num at hncrit
    · exfalso; simp [ce2_δ, ce2_params, mkParams] at hncrit; norm_num at hncrit
    · have hH2 : ce2_run.H 2 = 0 := rfl
      have hdrop : ce2_run.model 2 (ce2_run.x 2) - ce2_run.model 2 (ce2_run.x 2 + ce2_run.d 2) =
          1 / 10000 := by
        rw [model_drop, hH2, zero_apply, inner_zero_right, mul_zero, sub_zero, inner_fin1]
        dsimp only [ce2_run]; simp [ce2_g, ce2_d]; norm_num
      have hπ2 : ce2_run.π 2 = 1 / 100 := by
        rw [LowderRun.π_def]; change modelStat ce2_P.Ω (ce2_x 2) (ce2_g 2) = _
        rw [ce2_modelStat_val]; simp
      have hΔ2 : ce2_run.Δ 2 = 1 / 100 := rfl
      have hH2n : ‖ce2_run.H 2‖ = 0 := norm_zero
      rw [hdrop, hπ2, hΔ2, hH2n]; norm_num
    · have hm3 : ¬ (m + 3 < 3) := by omega
      obtain ⟨_, hx2, hδ0, hδΔ, _⟩ := ce2_tail_inv m
      simp only [hm3, ↓reduceIte, ce2_x, ce2_δ, ce2_params, mkParams, PiLp.toLp_apply,
        Matrix.cons_val_fin_one, one_mul] at hncrit
      have hnot : ¬ (ce2_tail m).2.1 > min 1 (2 - (ce2_tail m).1) := not_lt.mpr hncrit
      have hπ : ce2_run.π (m + 3) = min 1 (2 - (ce2_tail m).1) := by
        rw [LowderRun.π_def]; change modelStat ce2_P.Ω (ce2_x (m + 3)) (ce2_g (m + 3)) = _
        rw [ce2_modelStat_val, ite_of_neg hm3]; simp [ce2_x]
      have hH : ce2_run.H (m + 3) = 0 := rfl
      have hdrop : ce2_run.model (m + 3) (ce2_run.x (m + 3)) -
          ce2_run.model (m + 3) (ce2_run.x (m + 3) + ce2_run.d (m + 3)) =
          min (ce2_tail m).2.2.1 (2 - (ce2_tail m).1) := by
        rw [model_drop, hH, zero_apply, inner_zero_right, mul_zero, sub_zero, inner_fin1]
        dsimp only [ce2_run]; simp [ce2_g, ce2_d, hm3, hnot]
      have hHn : ‖ce2_run.H (m + 3)‖ = 0 := norm_zero
      have hmin_le : min (ce2_run.π (m + 3) / (1 + ‖ce2_run.H (m + 3)‖))
          (min (ce2_run.Δ (m + 3)) 1) ≤ min (ce2_tail m).2.2.1 (2 - (ce2_tail m).1) :=
        le_min ((min_le_right _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (by rw [hHn, add_zero, div_one, hπ]; exact min_le_right _ _))
      have hmin_nn : 0 ≤ min (ce2_run.π (m + 3) / (1 + ‖ce2_run.H (m + 3)‖))
          (min (ce2_run.Δ (m + 3)) 1) :=
        le_min (div_nonneg (ce2_run.π_nonneg _) (by positivity))
          (le_min (ce2_run.Δ_pos _).le zero_le_one)
      have hπ_le : ce2_run.π (m + 3) ≤ 1 := by rw [hπ]; exact min_le_left _ _
      rw [hdrop]; nlinarith [ce2_run.π_nonneg (m + 3)]

/-- Refutation of the literal lower bound `Δ_min(ε) ≤ Δ_k` whenever `ε ≤ π_k`: at `k = 3`,
`π_3 = 1` while `Δ_3 = 1/50 < 1/34 = Δ_min(1)`. -/
theorem corolario_Delta_min_literal_counterexample :
    ¬ (∀ (n r : ℕ) [NeZero r] (P : LovoProblem n r) (params : LowderParams)
        (run : LowderRun P params) (asm : LovoAssumptions P params run) (ε : ℝ),
        0 < ε → ∀ k : ℕ, ε ≤ run.π k → asm.Δ_min ε ≤ run.Δ k) := by
  intro h
  have hle := h 1 2 ce2_P ce2_params ce2_run ce2_asm 1 zero_lt_one 3 ?_
  · have hL : ce2_asm.L = 1 / 10 := by
      rw [LovoAssumptions.L_def]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [ce2_asm])
        (ce2_asm.L_comp_le_L 0)
    have hκH : ce2_asm.κ_H = 13 / 10 := by
      rw [LovoAssumptions.κ_H_def, hL]; norm_num [ce2_asm]
    have hc1 : ce2_asm.c₁ = 17 / 10 := by
      rw [LovoAssumptions.c₁_def, hL, hκH]; norm_num [ce2_asm]
    have hΔmin : ce2_asm.Δ_min 1 = 1 / 34 := by
      rw [LovoAssumptions.Δ_min_def, hκH, hc1]; norm_num [ce2_params, mkParams]
    have hΔ3 : ce2_run.Δ 3 = 1 / 50 := by simp [ce2_run, ce2_Δ, ce2_tail]
    rw [hΔmin, hΔ3] at hle; norm_num at hle
  · rw [LowderRun.π_def]; change 1 ≤ modelStat ce2_P.Ω (ce2_x 3) (ce2_g 3)
    rw [ce2_modelStat_val]; norm_num [ce2_x, ce2_tail]

end Construction2

section Construction3

private noncomputable def ce3_c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(5 / 2 : ℝ)]

private noncomputable def ce3_P : LovoProblem 1 2 where
  Ω := {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Icc (-10 : ℝ) 10}
  Ω_nonempty := ⟨0, by norm_num⟩
  Ω_closed := isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  Ω_convex := fun _ hx _ hy _ _ hu hv huv ↦ convex_Icc (-10 : ℝ) 10 hx hy hu hv huv
  f _ p := (p 0 - 5 / 2) ^ 2 / 2

private lemma ce3_f_eq_norm_sq (i : Fin 2) :
    ce3_P.f i = fun p ↦ (1 / 2 : ℝ) * ‖p - ce3_c‖ ^ 2 := by
  ext p; rw [norm_sq_fin1]
  simp only [ce3_P, ce3_c, PiLp.sub_apply, Matrix.cons_val_fin_one]; ring

private lemma ce3_f_eq_quad (i : Fin 2) :
    ce3_P.f i = Optimization.quadraticModel 0 0
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ce3_c := by
  ext p; rw [Optimization.quadraticModel_def, inner_zero_left, zero_add, zero_add,
    ContinuousLinearMap.id_apply, inner_fin1]
  simp only [ce3_P, ce3_c, PiLp.sub_apply, Matrix.cons_val_fin_one]; ring

private lemma ce3_grad (i : Fin 2) (p : EuclideanSpace ℝ (Fin 1)) :
    ∇ (ce3_P.f i) p = p - ce3_c := by
  rw [ce3_f_eq_quad i, Optimization.gradient_quadraticModel _ _ (fun _ _ ↦ rfl), zero_add,
    ContinuousLinearMap.id_apply]

private noncomputable def ce3_params : LowderParams :=
  mkParams (1 / 4) (25 / 8) (1 / 10 ^ 6) (1 / 10 ^ 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private noncomputable def ce3_tail : ℕ → ℝ × ℝ × ℝ × ℕ
  | 0 => (19 / 8, 1 / 10 ^ 6, 25 / (2 * 10 ^ 6), 2)
  | m + 1 =>
      let s := ce3_tail m
      if s.2.1 > 5 / 2 - s.1 then
        (s.1, (1 / 10 ^ 6) * s.2.1, (1 / 10 ^ 6) * s.2.2.1, s.2.2.2)
      else if s.2.2.1 ≤ 5 / 2 - s.1 then
        (s.1 + s.2.2.1, (3 / 2) * s.2.1, (3 / 2) * s.2.2.1, 0)
      else (5 / 2, s.2.1, s.2.2.1, 0)

private lemma ce3_tail_inv (m : ℕ) :
    let s := ce3_tail m
    19 / 8 ≤ s.1 ∧ s.1 ≤ 5 / 2 ∧ 0 < s.2.1 ∧ s.2.1 ≤ s.2.2.1 ∧ s.2.2.1 ≤ 3 / 16 := by
  induction m with
  | zero => dsimp [ce3_tail]; norm_num
  | succ m ih =>
      rcases ih with ⟨hx0, hx2, hδ0, hδΔ, hΔ3⟩; dsimp only [ce3_tail]
      split_ifs with h1 h2
      · exact ⟨hx0, hx2, by positivity, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by positivity, by linarith, by linarith⟩
      · exact ⟨by norm_num, by norm_num, hδ0, hδΔ, hΔ3⟩

private noncomputable def ce3_x : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => 0 | 1 => WithLp.toLp 2 ![(25 / 8 : ℝ)] | 2 => WithLp.toLp 2 ![(19 / 8 : ℝ)]
  | m + 3 => WithLp.toLp 2 ![(ce3_tail m).1]

private def ce3_idx (k : ℕ) : Fin 2 := if k = 1 then 1 else 0

private noncomputable def ce3_δ : ℕ → ℝ
  | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 1 | m + 3 => (ce3_tail m).2.1

private noncomputable def ce3_Δ : ℕ → ℝ
  | 0 => 25 / 8 | 1 => 25 / 4 | 2 => 25 / 2 | m + 3 => (ce3_tail m).2.2.1

private noncomputable def ce3_Γ : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | m + 3 => (ce3_tail m).2.2.2

private noncomputable def ce3_g (k : ℕ) : EuclideanSpace ℝ (Fin 1) := ce3_x k - ce3_c

private noncomputable def ce3_H (k : ℕ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  if k ≤ 1 then 0 else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

private noncomputable def ce3_d : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![(25 / 8 : ℝ)] | 1 => WithLp.toLp 2 ![(-3 / 4 : ℝ)] | 2 => 0
  | m + 3 =>
      let s := ce3_tail m
      if s.2.1 > 5 / 2 - s.1 then 0 else WithLp.toLp 2 ![min s.2.2.1 (5 / 2 - s.1)]

private noncomputable def ce3_ρ : ℕ → ℝ
  | 0 => 3 / 8 | 1 => 2 / 5 | 2 => 0
  | m + 3 => if (ce3_tail m).2.1 > 5 / 2 - (ce3_tail m).1 then 0 else 1

private lemma ce3_fmin_eq (p : EuclideanSpace ℝ (Fin 1)) :
    fmin ce3_P.f p = (p 0 - 5 / 2) ^ 2 / 2 := by rw [fmin_fin2]; exact min_self _

private lemma ce3_modelStat_val (k : ℕ) :
    modelStat ce3_P.Ω (ce3_x k) (ce3_g k) = |5 / 2 - ce3_x k 0| := by
  rw [modelStat_def]
  change ‖Optimization.metricProj {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Icc (-10 : ℝ) 10}
      (ce3_x k - ce3_g k) - ce3_x k‖ = _
  rw [metricProj_Icc_fin1 (by norm_num), norm_fin1]
  have hdiff : (ce3_x k - ce3_g k) 0 = 5 / 2 := by simp [ce3_g, ce3_c]
  rw [hdiff]
  have hclamp : min (10 : ℝ) (max (-10 : ℝ) (5 / 2)) = 5 / 2 := by norm_num
  simp only [PiLp.sub_apply, Matrix.cons_val_fin_one, hclamp]

private noncomputable def ce3_run : LowderRun ce3_P ce3_params where
  x := ce3_x; idx := ce3_idx; δ := ce3_δ; Δ := ce3_Δ; Γ := ce3_Γ
  b k := ce3_P.f (ce3_idx k) (ce3_x k); g := ce3_g; H := ce3_H
  H_symm k u v := by dsimp [ce3_H]; split_ifs <;> simp
  d := ce3_d; ρ := ce3_ρ
  x_zero_mem := by simp [ce3_P, ce3_x]
  idx_zero_mem := by rw [mem_Imin_iff, ce3_fmin_eq]; simp [ce3_P]
  δ_zero := rfl; Δ_zero := rfl; Γ_zero := rfl
  step_criticality k hcrit := by
    rw [ce3_modelStat_val] at hcrit
    rcases k with _ | _ | _ | m
    · exfalso; simp [ce3_δ, ce3_x, ce3_params, mkParams] at hcrit; norm_num at hcrit
    · exfalso; simp [ce3_δ, ce3_x, ce3_params, mkParams] at hcrit; norm_num at hcrit
    · refine ⟨rfl, rfl, rfl, rfl, by norm_num [ce3_δ, ce3_params, mkParams, ce3_tail],
        by norm_num [ce3_Δ, ce3_params, mkParams, ce3_tail],
        by norm_num [ce3_Δ, ce3_params, mkParams, ce3_tail], rfl⟩
    · have hx2 := (ce3_tail_inv m).2.1
      simp only [ce3_x, ce3_δ, ce3_params, mkParams, PiLp.toLp_apply, Matrix.cons_val_fin_one,
        one_mul, abs_of_nonneg (sub_nonneg.mpr hx2)] at hcrit
      refine ⟨by simp [ce3_x, ce3_tail, hcrit], by simp [ce3_idx], by simp [ce3_ρ, hcrit],
        by simp [ce3_d, hcrit], by simp [ce3_δ, ce3_params, mkParams, ce3_tail, hcrit],
        by simp [ce3_Δ, ce3_params, mkParams, ce3_tail, hcrit], ?_,
        by simp [ce3_Γ, ce3_tail, hcrit]⟩
      simp only [ce3_Δ, ce3_params, mkParams, ce3_tail, hcrit, ↓reduceIte]
      linarith [(ce3_tail_inv m).2.2.1, (ce3_tail_inv m).2.2.2.1]
  step_noncriticality k hncrit := by
    rw [ce3_modelStat_val] at hncrit
    rcases k with _ | _ | _ | m
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [ce3_P, ce3_x, ce3_d]; norm_num
      · rw [norm_fin1]; simp [ce3_d, ce3_Δ]; norm_num
      · dsimp only [ce3_H]; rw [ite_of_pos (by decide), quadModel_drop, inner_fin1,
          ce3_fmin_eq, ce3_fmin_eq]; simp [ce3_x, ce3_g, ce3_c, ce3_d, ce3_ρ]; norm_num
      · rw [ite_of_pos (by norm_num [ce3_params, mkParams, ce3_ρ])]
        exact ⟨ext_fin1 (by simp [ce3_x, ce3_d]), by rw [mem_Imin_iff, ce3_fmin_eq]; simp [ce3_P]⟩
      · dsimp only
        have hΓ : (if ce3_params.η₁ ≤ ce3_ρ 0 then 0 else ce3_Γ 0) = 0 :=
          ite_of_neg (by norm_num [ce3_params, mkParams, ce3_ρ])
        rw [hΓ, ite_of_pos ⟨by norm_num [ce3_params, mkParams, ce3_ρ],
          by simp [ce3_idx], by norm_num [ce3_params, mkParams]⟩]
        exact ⟨by norm_num [ce3_δ, ce3_params, mkParams],
          by norm_num [ce3_Δ, ce3_params, mkParams], rfl⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [ce3_P, ce3_x, ce3_d]; norm_num
      · rw [norm_fin1]; simp [ce3_d, ce3_Δ]; norm_num
      · dsimp only [ce3_H]; rw [ite_of_pos (by decide), quadModel_drop, inner_fin1,
          ce3_fmin_eq, ce3_fmin_eq]; simp [ce3_x, ce3_g, ce3_c, ce3_d, ce3_ρ]; norm_num
      · rw [ite_of_pos (by norm_num [ce3_params, mkParams, ce3_ρ])]
        exact ⟨ext_fin1 (by simp [ce3_x, ce3_d]; norm_num),
          by rw [mem_Imin_iff, ce3_fmin_eq]; simp [ce3_P]⟩
      · dsimp only
        have hΓ : (if ce3_params.η₁ ≤ ce3_ρ 1 then 0 else ce3_Γ 1) = 1 :=
          ite_of_neg (by norm_num [ce3_params, mkParams, ce3_ρ])
        rw [hΓ, ite_of_pos ⟨by norm_num [ce3_params, mkParams, ce3_ρ],
          by simp [ce3_idx], by norm_num [ce3_params, mkParams, ce3_Γ]⟩]
        exact ⟨by norm_num [ce3_δ, ce3_params, mkParams],
          by norm_num [ce3_Δ, ce3_params, mkParams], rfl⟩
    · exfalso; simp [ce3_δ, ce3_x, ce3_params, mkParams] at hncrit; norm_num at hncrit
    · obtain ⟨_, hx2, hδ0, hδΔ, _⟩ := ce3_tail_inv m
      simp only [ce3_x, ce3_δ, ce3_params, mkParams, PiLp.toLp_apply, Matrix.cons_val_fin_one,
        one_mul, abs_of_nonneg (sub_nonneg.mpr hx2)] at hncrit
      have hnot : ¬ (ce3_tail m).2.1 > 5 / 2 - (ce3_tail m).1 := not_lt.mpr hncrit
      have hρ_val : ce3_ρ (m + 3) = 1 := ite_of_neg hnot
      set s := ce3_tail m; set st := min s.2.2.1 (5 / 2 - s.1)
      have hst_pos : 0 < st := lt_min (hδ0.trans_le hδΔ) (by linarith)
      have hadd0 : (ce3_x (m + 3) + ce3_d (m + 3)) 0 = s.1 + st := by
        simp [ce3_x, ce3_d, hnot, s, st]
      have hdrop : Optimization.quadraticModel (ce3_P.f (ce3_idx (m + 3)) (ce3_x (m + 3)))
          (ce3_g (m + 3)) (ce3_H (m + 3)) (ce3_x (m + 3)) (ce3_x (m + 3)) -
          Optimization.quadraticModel (ce3_P.f (ce3_idx (m + 3)) (ce3_x (m + 3)))
            (ce3_g (m + 3)) (ce3_H (m + 3)) (ce3_x (m + 3)) (ce3_x (m + 3) + ce3_d (m + 3)) =
          st * (5 / 2 - s.1) - st ^ 2 / 2 := by
        rw [quadModel_drop]; dsimp only [ce3_H]; rw [ite_of_neg (by omega)]
        simp only [ContinuousLinearMap.id_apply, inner_fin1, ce3_g, ce3_x, ce3_c, ce3_d, hnot,
          ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_fin_one, s, st]; ring
      have hdrop_pos : 0 < st * (5 / 2 - s.1) - st ^ 2 / 2 := by
        have hst_le : st ≤ 5 / 2 - s.1 := min_le_right _ _; nlinarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [ce3_P, Set.mem_ofPred_eq, Set.mem_Icc, hadd0]
        exact ⟨by linarith [(ce3_tail_inv m).1], by linarith [min_le_right s.2.2.1 (5 / 2 - s.1)]⟩
      · rw [norm_fin1]; simp only [ce3_d, hnot, ↓reduceIte, ce3_Δ, PiLp.toLp_apply,
          Matrix.cons_val_fin_one, abs_of_pos hst_pos, s, st]; exact min_le_left _ _
      · rw [hdrop, ce3_fmin_eq, ce3_fmin_eq, hadd0, hρ_val]
        simp only [ce3_x, PiLp.toLp_apply, Matrix.cons_val_fin_one, s]
        rw [show (s.1 - 5 / 2) ^ 2 / 2 - (s.1 + st - 5 / 2) ^ 2 / 2 =
            st * (5 / 2 - s.1) - st ^ 2 / 2 by ring, div_self hdrop_pos.ne']
      · rw [ite_of_pos (by rw [hρ_val]; norm_num [ce3_params, mkParams])]
        refine ⟨ext_fin1 ?_, by rw [mem_Imin_iff, ce3_fmin_eq]; simp [ce3_P]⟩
        rw [hadd0]; change (ce3_tail (m + 1)).1 = s.1 + st
        dsimp only [ce3_tail]; rw [ite_of_neg hnot]
        split_ifs with h2
        · simp [st, s, min_eq_left h2]
        · simp [st, s, min_eq_right (le_of_not_ge h2)]
      · dsimp only
        have hΓ : (if ce3_params.η₁ ≤ ce3_ρ (m + 3) then 0 else ce3_Γ (m + 3)) = 0 :=
          ite_of_pos (by rw [hρ_val]; norm_num [ce3_params, mkParams])
        have hidx : ce3_idx (m + 1 + 3) = ce3_idx (m + 3) := by simp [ce3_idx]
        have hcond : ¬ (ce3_params.η ≤ ce3_ρ (m + 3) ∧ ce3_idx (m + 1 + 3) ≠ ce3_idx (m + 3) ∧
            0 ≤ ce3_params.Γ_max) := by simp [hidx]
        rw [hΓ, ite_of_neg hcond, ite_of_neg (by rw [hρ_val]; norm_num [ce3_params, mkParams])]
        refine ⟨?_, ?_⟩
        · change (ce3_tail (m + 1)).2.2.2 = 0
          dsimp [ce3_tail]; rw [ite_of_neg hnot]; split_ifs <;> rfl
        · by_cases h2 : s.2.2.1 ≤ 5 / 2 - s.1
          · have hnorm : ‖ce3_d (m + 3)‖ = ce3_Δ (m + 3) := by
              rw [norm_fin1]; simp only [ce3_d, ce3_Δ, hnot, ↓reduceIte, PiLp.toLp_apply,
                Matrix.cons_val_fin_one, s]
              rw [min_eq_left h2, abs_of_pos (hδ0.trans_le hδΔ)]
            rw [ite_of_pos ⟨by rw [hρ_val]; norm_num [ce3_params, mkParams], hnorm⟩]
            change (ce3_tail (m + 1)).2.1 = _ ∧ (ce3_tail (m + 1)).2.2.1 = _
            dsimp [ce3_tail]; rw [ite_of_neg hnot, ite_of_pos h2]; exact ⟨rfl, rfl⟩
          · have hnorm : ‖ce3_d (m + 3)‖ ≠ ce3_Δ (m + 3) := by
              rw [norm_fin1]; simp [ce3_d, ce3_Δ, hnot, abs_of_pos hst_pos, st, s]
              linarith [min_eq_right (le_of_not_ge h2)]
            rw [ite_of_neg (fun h ↦ hnorm h.2)]
            change (ce3_tail (m + 1)).2.1 = _ ∧ (ce3_tail (m + 1)).2.2.1 = _
            dsimp [ce3_tail]; rw [ite_of_neg hnot, ite_of_neg h2]; exact ⟨rfl, rfl⟩

private noncomputable def ce3_asm : LovoAssumptions ce3_P ce3_params ce3_run where
  X := {p : EuclideanSpace ℝ (Fin 1) | p 0 ∈ Set.Ioo (-20 : ℝ) 20}
  X_open := isOpen_Ioo_fin1 (-20) 20; X_bdd := isBounded_Ioo_fin1 (-20) 20
  balls_subset k p hp := by
    obtain ⟨hl, hr⟩ := abs_le.mp (abs_coord_sub_le_of_mem_closedBall hp 0)
    rcases k with _ | _ | _ | m
    · simp [ce3_run, ce3_x, ce3_Δ] at hl hr; exact ⟨by linarith, by linarith⟩
    · simp [ce3_run, ce3_x, ce3_Δ] at hl hr; exact ⟨by linarith, by linarith⟩
    · simp [ce3_run, ce3_x, ce3_Δ] at hl hr; exact ⟨by linarith, by linarith⟩
    · obtain ⟨hx0, hx2, _, _, hΔ⟩ := ce3_tail_inv m
      simp only [ce3_run, ce3_x, ce3_Δ, PiLp.toLp_apply, Matrix.cons_val_fin_one] at hl hr
      exact ⟨by linarith, by linarith⟩
  f_contDiff i := by
    rw [ce3_f_eq_norm_sq i]
    exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).const_smul (1 / 2 : ℝ)
  L_comp := ![1, 1]; L_comp_pos i := by fin_cases i <;> norm_num
  grad_lip i u _ v _ := by
    rw [ce3_grad i u, ce3_grad i v]; fin_cases i <;> simp [sub_sub_sub_cancel_right]
  M_comp := ![0, 0]
  f_bdd_below i x _ := by
    have hsq : 0 ≤ (x 0 - 5 / 2) ^ 2 / 2 := by positivity
    fin_cases i <;> simpa [ce3_P] using hsq
  κ_g := 1; κ_g_pos := by norm_num
  grad_error k x hx := by
    rw [ce3_grad _ x, gradient_model_eq ce3_run k x, one_mul]
    rcases k with _ | _ | _ | m
    · have := abs_coord_sub_le_of_mem_closedBall hx.2 0
      rw [norm_fin1]; simpa [ce3_run, ce3_x, ce3_g, ce3_H, ce3_c, ce3_δ] using this
    · have := abs_coord_sub_le_of_mem_closedBall hx.2 0
      rw [norm_fin1]; simpa [ce3_run, ce3_x, ce3_g, ce3_H, ce3_c, ce3_δ] using this
    · have h0 : x - ce3_c - (ce3_run.g 2 + ce3_run.H 2 (x - ce3_run.x 2)) = 0 := by
        simp [ce3_run, ce3_g, ce3_H]
      rw [h0, norm_zero]; exact (ce3_run.δ_pos 2).le
    · have h0 : x - ce3_c -
          (ce3_run.g (m + 3) + ce3_run.H (m + 3) (x - ce3_run.x (m + 3))) = 0 := by
        simp [ce3_run, ce3_g, ce3_H]
      rw [h0, norm_zero]; exact (ce3_run.δ_pos (m + 3)).le
  θ := 1 / 2; θ_pos := by norm_num
  sufficient_decrease k hncrit := by
    rw [LowderRun.π_def] at hncrit
    change ce3_δ k ≤ ce3_params.β * modelStat ce3_P.Ω (ce3_x k) (ce3_g k) at hncrit
    rw [ce3_modelStat_val] at hncrit
    rcases k with _ | _ | _ | m
    · have hdrop : ce3_run.model 0 (ce3_run.x 0) - ce3_run.model 0 (ce3_run.x 0 + ce3_run.d 0) =
          125 / 16 := by
        rw [model_drop]; dsimp only [ce3_run, ce3_H]; rw [ite_of_pos (by decide)]
        rw [zero_apply, inner_zero_right, mul_zero, sub_zero, inner_fin1]
        change -(_ * _) = _; simp [ce3_x, ce3_g, ce3_c, ce3_d]; norm_num
      have hπ0 : ce3_run.π 0 = 5 / 2 := by
        rw [LowderRun.π_def]; change modelStat ce3_P.Ω (ce3_x 0) (ce3_g 0) = _
        rw [ce3_modelStat_val]; simp [ce3_x]; norm_num
      have hΔ0 : ce3_run.Δ 0 = 25 / 8 := rfl
      have hH0 : ‖ce3_run.H 0‖ = 0 := by simp [ce3_run, ce3_H]
      rw [hdrop, hπ0, hΔ0, hH0]; norm_num
    · have hdrop : ce3_run.model 1 (ce3_run.x 1) - ce3_run.model 1 (ce3_run.x 1 + ce3_run.d 1) =
          15 / 32 := by
        rw [model_drop]; dsimp only [ce3_run, ce3_H]; rw [ite_of_pos (by decide)]
        rw [zero_apply, inner_zero_right, mul_zero, sub_zero, inner_fin1]
        change -(_ * _) = _; simp [ce3_x, ce3_g, ce3_c, ce3_d]; norm_num
      have hπ1 : ce3_run.π 1 = 5 / 8 := by
        rw [LowderRun.π_def]; change modelStat ce3_P.Ω (ce3_x 1) (ce3_g 1) = _
        rw [ce3_modelStat_val]; simp [ce3_x]; norm_num
      have hΔ1 : ce3_run.Δ 1 = 25 / 4 := rfl
      have hH1 : ‖ce3_run.H 1‖ = 0 := by simp [ce3_run, ce3_H]
      rw [hdrop, hπ1, hΔ1, hH1]; norm_num
    · exfalso; simp [ce3_δ, ce3_x, ce3_params, mkParams] at hncrit; norm_num at hncrit
    · obtain ⟨_, hx2, hδ0, hδΔ, _⟩ := ce3_tail_inv m
      simp only [ce3_x, ce3_δ, ce3_params, mkParams, PiLp.toLp_apply, Matrix.cons_val_fin_one,
        one_mul, abs_of_nonneg (sub_nonneg.mpr hx2)] at hncrit
      have hnot : ¬ (ce3_tail m).2.1 > 5 / 2 - (ce3_tail m).1 := not_lt.mpr hncrit
      set s := ce3_tail m; set r := 5 / 2 - s.1; set st := min s.2.2.1 r
      have hdrop : ce3_run.model (m + 3) (ce3_run.x (m + 3)) -
          ce3_run.model (m + 3) (ce3_run.x (m + 3) + ce3_run.d (m + 3)) =
          st * r - st ^ 2 / 2 := by
        rw [model_drop]; dsimp only [ce3_run, ce3_H]; rw [ite_of_neg (by omega)]
        simp only [ContinuousLinearMap.id_apply, inner_fin1, ce3_g, ce3_x, ce3_c, ce3_d, hnot,
          ↓reduceIte, PiLp.sub_apply, Matrix.cons_val_fin_one, s, r, st]; ring
      have hπm : ce3_run.π (m + 3) = r := by
        rw [LowderRun.π_def]; change modelStat ce3_P.Ω (ce3_x (m + 3)) (ce3_g (m + 3)) = _
        rw [ce3_modelStat_val]; simp [ce3_x, abs_of_nonneg (sub_nonneg.mpr hx2), s, r]
      have hHm : ‖ce3_run.H (m + 3)‖ = 1 := by
        change ‖ce3_H (m + 3)‖ = 1; dsimp only [ce3_H]; rw [ite_of_neg (by omega)]
        exact ContinuousLinearMap.norm_id
      have hmin_le : min (r / 2) (min (ce3_run.Δ (m + 3)) 1) ≤ st :=
        le_min ((min_le_right _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (by linarith [sub_nonneg.mpr hx2]))
      have hmin_nn : 0 ≤ min (r / 2) (min (ce3_run.Δ (m + 3)) 1) :=
        le_min (by linarith [sub_nonneg.mpr hx2]) (le_min (ce3_run.Δ_pos _).le zero_le_one)
      have hst_le : st ≤ r := min_le_right _ _
      have hr0 : 0 ≤ r := sub_nonneg.mpr hx2
      have hst0 : 0 ≤ st := le_min (hδ0.trans_le hδΔ).le hr0
      rw [hdrop, hπm, hHm]; norm_num only; nlinarith

private lemma ce3_πf_val (k : ℕ) : ce3_run.πf k = |5 / 2 - ce3_x k 0| := by
  rw [LowderRun.πf_def]
  change modelStat ce3_P.Ω (ce3_x k) (∇ (ce3_P.f (ce3_idx k)) (ce3_x k)) = _
  rw [ce3_grad]; exact ce3_modelStat_val k

/-- Refutation of the literal bound on `|N_ε|` for `k_ε`: at `ε = 1/2` and `k_ε = 2`,
`|(succFinset run 2)| = 0` and `|(nonSuccFinset run 2)| = 2`, while the literal RHS is
`8/5 + log 2 / (5 log 10) < 9/5 < 2`. -/
theorem teorema_limitante_outras_iteracoes_literal_counterexample :
    ¬ (∀ (n r : ℕ) [NeZero r] (P : LovoProblem n r) (params : LowderParams)
        (run : LowderRun P params) (asm : LovoAssumptions P params run) (ε : ℝ),
        0 < ε → ∀ k_ε : ℕ, (∀ k < k_ε, ε ≤ run.πf k) → run.πf k_ε < ε →
          ((nonSuccFinset run k_ε).card : ℝ) ≤
            (Real.log params.Δ₀ - Real.log (asm.Δ_min (asm.c₂ * ε))) / |Real.log params.τ₂| +
              ((params.Γ_max : ℝ) + ((params.Γ_max : ℝ) + 1) *
                (Real.log params.τ₄ / |Real.log params.τ₂|)) *
                ((succFinset run k_ε).card : ℝ)) := by
  intro h
  have hlt : ∀ k < 2, (1 / 2 : ℝ) ≤ ce3_run.πf k := by
    intro k hk; interval_cases k <;> (rw [ce3_πf_val]; simp [ce3_x]; norm_num)
  have hge : ce3_run.πf 2 < (1 / 2 : ℝ) := by rw [ce3_πf_val]; simp [ce3_x]; norm_num
  have hineq := h 1 2 ce3_P ce3_params ce3_run ce3_asm (1 / 2) (by norm_num) 2 hlt hge
  have hsucc0 : (succFinset ce3_run 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [mem_succFinset_iff, mem_succAdjFinset_iff, mem_succNonAdjFinset_iff] at hk
    rcases hk with ⟨hk2, _, hρ, _⟩ | ⟨hk2, _, hρ, _⟩ <;>
      · interval_cases k <;> norm_num [ce3_run, ce3_ρ, ce3_params, mkParams] at hρ
  have hacc : ∀ k < 2, k ∈ nonSuccFinset ce3_run 2 := by
    intro k hk; rw [mem_nonSuccFinset_iff]; right; right; rw [mem_accAdjFinset_iff]
    have hnc : ce3_run.isNonCrit k := by
      rw [LowderRun.isNonCrit_def, LowderRun.π_def]
      change ce3_δ k ≤ ce3_params.β * modelStat ce3_P.Ω (ce3_x k) (ce3_g k)
      rw [ce3_modelStat_val]; interval_cases k <;> norm_num [ce3_x, ce3_δ, ce3_params, mkParams]
    refine ⟨hk, hnc, ?_, ?_, ?_⟩
    · interval_cases k <;> norm_num [ce3_run, ce3_ρ, ce3_params, mkParams]
    · interval_cases k <;> norm_num [ce3_run, ce3_ρ, ce3_params, mkParams]
    · rw [LowderRun.isAdjust_def, LowderRun.Γ_mid_def]
      refine ⟨hnc, ?_, ?_, ?_⟩
      · interval_cases k <;> norm_num [ce3_run, ce3_ρ, ce3_params, mkParams]
      · interval_cases k <;> decide
      · interval_cases k <;> simp [ce3_run, ce3_ρ, ce3_Γ, ce3_params, mkParams]; norm_num
  have hnon_ge : (2 : ℝ) ≤ ((nonSuccFinset ce3_run 2).card : ℝ) := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ nonSuccFinset ce3_run 2 := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact hacc _ (by decide)
    exact_mod_cast (by decide : 2 ≤ ({0, 1} : Finset ℕ).card).trans (Finset.card_le_card hsub)
  have hL : ce3_asm.L = 1 := by
    rw [LovoAssumptions.L_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [ce3_asm])
      (ce3_asm.L_comp_le_L 0)
  have hκH : ce3_asm.κ_H = 4 := by rw [LovoAssumptions.κ_H_def, hL]; norm_num [ce3_asm]
  have hc1 : ce3_asm.c₁ = 8 := by rw [LovoAssumptions.c₁_def, hL, hκH]; norm_num [ce3_asm]
  have hc2 : ce3_asm.c₂ = 1 / 2 := by
    rw [LovoAssumptions.c₂_def]; norm_num [ce3_asm, ce3_params, mkParams]
  have hΔmin : ce3_asm.Δ_min (ce3_asm.c₂ * (1 / 2)) = 1 / (64 * 10 ^ 6) := by
    rw [LovoAssumptions.Δ_min_def, hc2, hκH, hc1]; norm_num [ce3_params, mkParams]
  rw [hsucc0, hΔmin] at hineq
  simp only [Nat.cast_zero, mul_zero, add_zero] at hineq
  have hΔ₀ : ce3_params.Δ₀ = 25 / 8 := rfl
  have hτ₂ : ce3_params.τ₂ = 1 / 10 ^ 5 := rfl
  rw [hΔ₀, hτ₂] at hineq
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < Real.log 10 := Real.log_lt_log zero_lt_two (by norm_num)
  have hnum : Real.log (25 / 8 : ℝ) - Real.log (1 / (64 * 10 ^ 6) : ℝ) =
      Real.log 2 + 8 * Real.log 10 := by
    rw [← Real.log_div (by norm_num) (by norm_num),
      show ((25 / 8 : ℝ) / (1 / (64 * 10 ^ 6))) = 2 * (10 : ℝ) ^ 8 by norm_num,
      Real.log_mul zero_lt_two.ne' (by positivity), Real.log_pow]; ring
  have hden : |Real.log (1 / 10 ^ 5 : ℝ)| = 5 * Real.log 10 := by
    rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (by positivity), Real.log_pow]; ring
  rw [hnum, hden] at hineq
  have hrhs : (Real.log 2 + 8 * Real.log 10) / (5 * Real.log 10) < 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

end Construction3

end Papers.arxiv_2511_20783
