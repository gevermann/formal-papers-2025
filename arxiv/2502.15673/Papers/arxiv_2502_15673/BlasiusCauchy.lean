module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, Alice Contat, "Blow-up
   rate of solution to generalised Blasius equation", arXiv:2502.15673,
   https://arxiv.org/abs/2502.15673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Generalised Blasius Cauchy Problem, Dichotomy, and Absolute Monotonicity

Formalizes `y^(d+1) = y * y^(d)` (`y^(k)(0) = 0` for `k < d`, `y^(d)(0) = 1`), its primitive
`x^(d+1) = exp x`, local Lipschitz continuity and uniqueness, the Cauchy–Lipschitz dichotomy,
the explicit `d = 1` solution `√2 * tan(t / √2)`, absolute monotonicity, and the exponential
integration-by-parts identity.

## Main declarations

- **Vector fields**: `ODE.blasiusVF`, `ODE.blasiusInit`, `ODE.contDiff_blasiusVF`,
  `ODE.locallyLipschitz_blasiusVF`, `ODE.blasiusXVF`, `ODE.blasiusXInit`,
  `ODE.contDiff_blasiusXVF`, `ODE.locallyLipschitz_blasiusXVF`.
- **Predicates & uniqueness**: `ODE.IsBlasiusSolIco`, `ODE.IsBlasiusSolGlobal`,
  `ODE.IsMaximalBlasiusSol`, `ODE.IsBlasiusXSolIco`, `ODE.IsBlasiusXSolGlobal`,
  `ODE.IsBlasiusSolIco.eqOn`, `ODE.IsBlasiusSolGlobal.eqOn`, `ODE.IsMaximalBlasiusSol.eq`.
- **Monotonicity, IBP, `eq:cauchyx`**: `ODE.IsBlasiusSolIco.iteratedDerivWithin_nonneg_of_lt`,
  `ODE.IsBlasiusSolIco.one_le_iteratedDerivWithin_last`,
  `ODE.IsBlasiusSolIco.strictMonoOn_iteratedDerivWithin`,
  `ODE.iteratedDerivWithin_blasius_last_eq_exp_integral`, `ODE.integral_blasius_ibp`,
  `ODE.IsBlasiusSolIco.to_isBlasiusXSolIco`, `ODE.IsBlasiusXSolIco.to_isBlasiusSolIco`,
  `ODE.IsBlasiusSolGlobal.to_isBlasiusXSolGlobal`.
- **Dichotomy & `d = 1` benchmark**: `ODE.exists_isBlasiusSolGlobal_or_isMaximalBlasiusSol`,
  `ODE.IsMaximalBlasiusSol.tendsto_atTop`, `ODE.blasiusSolOne`, `ODE.isBlasiusSolIco_one`,
  `ODE.isMaximalBlasiusSol_one`, `ODE.tendsto_blasiusSolOne_mul_sub`.

## Source correspondence

`blasiusVbis.tex`: `\label{eq:cauchy}`, lines 58–62,
142–144, 227, `\label{prop:absmon}`, `\label{eq:cauchyx}`.
-/

@[expose] public section
noncomputable section
open Filter Function intervalIntegral MeasureTheory Set ODE
open scoped Interval Nat Topology
namespace Papers.arxiv_2502_15673.ODE

/-! ## 1. Vector Fields and Local Lipschitz Continuity -/
section VectorFields

/-- Companion vector field on `Fin (d + 1) → ℝ` for `y^(d+1) = y * y^(d)`. -/
def blasiusVF (d : ℕ) (Y : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := fun i ↦
  if h : i.1 < d then Y ⟨i.1 + 1, by omega⟩ else Y 0 * Y ⟨d, Nat.lt_succ_self d⟩

/-- Definitional equation for `ODE.blasiusVF`. -/
theorem blasiusVF_def (d : ℕ) : blasiusVF d = fun Y i ↦
    if h : i.1 < d then Y ⟨i.1 + 1, by omega⟩ else Y 0 * Y ⟨d, Nat.lt_succ_self d⟩ := rfl
@[simp, grind =] theorem blasiusVF_apply_castSucc (d : ℕ) (Y : Fin (d + 1) → ℝ) (i : Fin d) :
    blasiusVF d Y i.castSucc = Y i.succ := by
  simp only [blasiusVF, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rfl
@[simp, grind =] theorem blasiusVF_apply_last (d : ℕ) (Y : Fin (d + 1) → ℝ) :
    blasiusVF d Y (Fin.last d) = Y 0 * Y (Fin.last d) := by
  simp only [blasiusVF, Fin.val_last, lt_self_iff_false, ↓reduceDIte]; rfl

/-- Initial vector `e_d = (0, ..., 0, 1)` for the generalised Blasius Cauchy problem. -/
def blasiusInit (d : ℕ) : Fin (d + 1) → ℝ := Pi.single (Fin.last d) 1
/-- Definitional equation for `ODE.blasiusInit`. -/
theorem blasiusInit_def (d : ℕ) : blasiusInit d = Pi.single (Fin.last d) 1 := rfl
@[simp, grind =] theorem blasiusInit_castSucc (d : ℕ) (i : Fin d) :
    blasiusInit d i.castSucc = 0 := by simp [blasiusInit, Fin.castSucc_ne_last]
@[simp, grind =] theorem blasiusInit_last (d : ℕ) : blasiusInit d (Fin.last d) = 1 := by
  simp [blasiusInit]

/-- Smoothness (`C^∞`) of `ODE.blasiusVF`. -/
theorem contDiff_blasiusVF (d : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (blasiusVF d) := by
  refine contDiff_pi' fun i ↦ ?_; by_cases h : i.1 < d
  · simpa [blasiusVF, h] using contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) ⟨i.1 + 1, by omega⟩
  · simpa [blasiusVF, h] using (contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) 0).mul
      (contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) ⟨d, Nat.lt_succ_self d⟩)

/-- `ODE.blasiusVF d` is locally Lipschitz everywhere. -/
theorem locallyLipschitz_blasiusVF (d : ℕ) : LocallyLipschitz (blasiusVF d) :=
  (contDiff_blasiusVF d (n := 1)).locallyLipschitz

/-- Companion vector field on `Fin (d + 1) → ℝ` for `x^(d+1) = exp x`. -/
def blasiusXVF (d : ℕ) (X : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := fun i ↦
  if h : i.1 < d then X ⟨i.1 + 1, by omega⟩ else Real.exp (X 0)

/-- Definitional equation for `ODE.blasiusXVF`. -/
theorem blasiusXVF_def (d : ℕ) : blasiusXVF d = fun X i ↦
    if h : i.1 < d then X ⟨i.1 + 1, by omega⟩ else Real.exp (X 0) := rfl
@[simp, grind =] theorem blasiusXVF_apply_castSucc (d : ℕ) (X : Fin (d + 1) → ℝ) (i : Fin d) :
    blasiusXVF d X i.castSucc = X i.succ := by
  simp only [blasiusXVF, Fin.val_castSucc, i.isLt, ↓reduceDIte]; rfl
@[simp, grind =] theorem blasiusXVF_apply_last (d : ℕ) (X : Fin (d + 1) → ℝ) :
    blasiusXVF d X (Fin.last d) = Real.exp (X 0) := by
  simp only [blasiusXVF, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- Initial vector `0` for `x^(d+1) = exp x`. -/
def blasiusXInit (d : ℕ) : Fin (d + 1) → ℝ := 0
/-- Definitional equation for `ODE.blasiusXInit`. -/
theorem blasiusXInit_def (d : ℕ) : blasiusXInit d = 0 := rfl
@[simp, grind =] theorem blasiusXInit_apply (d : ℕ) (i : Fin (d + 1)) : blasiusXInit d i = 0 := rfl

/-- Smoothness (`C^∞`) of `ODE.blasiusXVF`. -/
theorem contDiff_blasiusXVF (d : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (blasiusXVF d) := by
  refine contDiff_pi' fun i ↦ ?_; by_cases h : i.1 < d
  · simpa [blasiusXVF, h] using contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) ⟨i.1 + 1, by omega⟩
  · simpa [blasiusXVF, h] using (contDiff_apply ℝ (fun _ : Fin (d + 1) ↦ ℝ) 0).exp

/-- `ODE.blasiusXVF d` is locally Lipschitz everywhere. -/
theorem locallyLipschitz_blasiusXVF (d : ℕ) : LocallyLipschitz (blasiusXVF d) :=
  (contDiff_blasiusXVF d (n := 1)).locallyLipschitz

end VectorFields

/-! ## 2. Private Iterated-Derivative, Integration, and Bridge Helpers -/
section Helpers

private lemma cont_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b := (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable

private lemma mono_Icc_of_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Icc a b, HasDerivWithinAt f (f' r) (Icc a b) r)
    (hnn : ∀ r ∈ Ioo a b, 0 ≤ f' r) {u : ℝ} (hu : u ∈ Icc a b) : f a ≤ f u :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (fun r hr ↦ (hd r hr).continuousWithinAt)
    (fun r hr ↦ (hd r (interior_subset hr)).mono interior_subset)
    (fun r hr ↦ by rw [interior_Icc] at hr; exact hnn r hr) ⟨le_rfl, hab⟩ hu hu.1

private lemma eqOn_iteratedDerivWithin_of_isOpen {f : ℝ → ℝ} {s U : Set ℝ}
    (hU : IsOpen U) (hUs : U ⊆ s) (k : ℕ) :
    EqOn (iteratedDerivWithin k f s) (iteratedDeriv k f) U := by
  induction k with
  | zero => intro t _; simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ k ih =>
    intro t ht; have hev : iteratedDerivWithin k f s =ᶠ[𝓝 t] iteratedDeriv k f :=
      eventually_of_mem (hU.mem_nhds ht) fun _ hu ↦ ih hu
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds ht) hUs), hev.deriv_eq]

private lemma eqOn_iteratedDerivWithin_inter_Iio (f : ℝ → ℝ) (s : Set ℝ) (T : ℝ) (k : ℕ) :
    EqOn (iteratedDerivWithin k f (s ∩ Iio T)) (iteratedDerivWithin k f s) (s ∩ Iio T) := by
  induction k with
  | zero => intro t _; simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro t ht; rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hc : iteratedDerivWithin k f (s ∩ Iio T) =ᶠ[𝓝[s ∩ Iio T] t] iteratedDerivWithin k f s :=
      eventually_nhdsWithin_of_forall fun _ hu ↦ ih hu
    rw [hc.derivWithin_eq (ih ht), derivWithin_inter (Iio_mem_nhds ht.2)]

private lemma continuousOn_iteratedDerivWithin_of_ode {d : ℕ} {s : Set ℝ} {y : ℝ → ℝ}
    (hdiff : ∀ k ≤ d, ∀ t ∈ s, DifferentiableWithinAt ℝ (iteratedDerivWithin k y s) s t)
    (hode : ∀ t ∈ s, iteratedDerivWithin (d + 1) y s t = y t * iteratedDerivWithin d y s t)
    {k : ℕ} (hk : k ≤ d + 1) : ContinuousOn (iteratedDerivWithin k y s) s := by
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · exact fun t ht ↦ (hdiff k (Nat.lt_succ_iff.mp hlt) t ht).continuousWithinAt
  · have hc0 : ContinuousOn y s := fun t ht ↦ by
      simpa [iteratedDerivWithin_zero] using (hdiff 0 (Nat.zero_le d) t ht).continuousWithinAt
    exact (hc0.mul fun t ht ↦ (hdiff d le_rfl t ht).continuousWithinAt).congr fun t ht ↦ hode t ht

private lemma blasius_init_vec_eq {d : ℕ} {s : Set ℝ} {y : ℝ → ℝ}
    (h0 : ∀ k < d, iteratedDerivWithin k y s 0 = 0) (h1 : iteratedDerivWithin d y s 0 = 1) :
    (fun i : Fin (d + 1) ↦ iteratedDerivWithin i.1 y s 0) = blasiusInit d := by
  ext i; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hlt | heq
  · rw [show i = Fin.castSucc ⟨i.1, hlt⟩ from Fin.ext rfl, blasiusInit_castSucc]; exact h0 i.1 hlt
  · rw [show i = Fin.last d from Fin.ext heq, blasiusInit_last, Fin.val_last]; exact h1

private lemma hasDerivWithinAt_vec_of_scalar {d : ℕ} {s : Set ℝ}
    (F : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hF_lt : ∀ Y (i : Fin d), F Y i.castSucc = Y i.succ) {y : ℝ → ℝ}
    (hdiff : ∀ k ≤ d, ∀ t ∈ s, DifferentiableWithinAt ℝ (iteratedDerivWithin k y s) s t)
    (hode : ∀ t ∈ s, iteratedDerivWithin (d + 1) y s t =
      F (fun i ↦ iteratedDerivWithin i.1 y s t) (Fin.last d)) :
    ∀ t ∈ s, HasDerivWithinAt (fun u i ↦ iteratedDerivWithin i.1 y s u)
      (F (fun i ↦ iteratedDerivWithin i.1 y s t)) s t := fun t ht ↦ by
  rw [hasDerivWithinAt_pi]; intro i
  have hd : HasDerivWithinAt (iteratedDerivWithin i.1 y s)
      (iteratedDerivWithin (i.1 + 1) y s t) s t := by
    rw [iteratedDerivWithin_succ]; exact (hdiff i.1 (Nat.lt_succ_iff.mp i.2) t ht).hasDerivWithinAt
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hlt | heq
  · rw [show i = Fin.castSucc ⟨i.1, hlt⟩ from Fin.ext rfl, hF_lt]; simpa [Fin.succ] using hd
  · rw [show i = Fin.last d from Fin.ext heq, ← hode t ht]; simpa [heq] using hd

private lemma scalar_of_hasDerivWithinAt_vec {d : ℕ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (F : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hF_lt : ∀ Y (i : Fin d), F Y i.castSucc = Y i.succ) {Y : ℝ → Fin (d + 1) → ℝ}
    (hderiv : ∀ t ∈ s, HasDerivWithinAt Y (F (Y t)) s t) :
    (∀ (k : ℕ) (hk : k ≤ d), ∀ t ∈ s,
      iteratedDerivWithin k (fun u ↦ Y u 0) s t = Y t ⟨k, Nat.lt_succ_of_le hk⟩) ∧
    (∀ k ≤ d, ∀ t ∈ s, DifferentiableWithinAt ℝ (iteratedDerivWithin k (fun u ↦ Y u 0) s) s t) ∧
    (∀ t ∈ s, iteratedDerivWithin (d + 1) (fun u ↦ Y u 0) s t = F (Y t) (Fin.last d)) := by
  have heq : ∀ (k : ℕ) (hk : k ≤ d), ∀ t ∈ s,
      iteratedDerivWithin k (fun u ↦ Y u 0) s t = Y t ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k; induction k with
    | zero => intro _ t _; simp [iteratedDerivWithin_zero]
    | succ k ih =>
      intro hk t ht; have hkd : k < d := hk
      have hih : EqOn (iteratedDerivWithin k (fun u ↦ Y u 0) s)
          (fun u ↦ Y u ⟨k, Nat.lt_succ_of_le hkd.le⟩) s := fun u hu ↦ ih hkd.le u hu
      have hYi := (Iff.mp hasDerivWithinAt_pi (hderiv t ht)) ⟨k, Nat.lt_succ_of_le hkd.le⟩
      have hFl : F (Y t) ⟨k, Nat.lt_succ_of_le hkd.le⟩ = Y t ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
        simpa [Fin.castSucc, Fin.succ] using hF_lt (Y t) ⟨k, hkd⟩
      rw [hFl] at hYi; rw [iteratedDerivWithin_succ]
      exact (hYi.congr (fun u hu ↦ hih hu) (hih ht)).derivWithin (hs t ht)
  have hlast : ∀ (k : ℕ) (hk : k ≤ d), ∀ t ∈ s, HasDerivWithinAt
      (iteratedDerivWithin k (fun u ↦ Y u 0) s) (F (Y t) ⟨k, Nat.lt_succ_of_le hk⟩) s t :=
    fun k hk t ht ↦ ((Iff.mp hasDerivWithinAt_pi (hderiv t ht)) ⟨k, Nat.lt_succ_of_le hk⟩).congr
      (fun u hu ↦ heq k hk u hu) (heq k hk t ht)
  refine ⟨heq, fun k hk t ht ↦ (hlast k hk t ht).differentiableWithinAt, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_succ]; exact (hlast d le_rfl t ht).derivWithin (hs t ht)

private lemma intervalIntegral_hasDerivWithinAt_Ico {g : ℝ → ℝ} {T : ℝ}
    (hg : ContinuousOn g (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Ico 0 T) t := by
  intro t ht; let b : ℝ := (t + T) / 2
  have hg_Icc : ContinuousOn g (Icc 0 b) :=
    hg.mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (by dsimp [b]; linarith [ht.2])⟩
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have : Fact (t ∈ Icc 0 b) := ⟨⟨ht.1, htb.le⟩⟩
  exact (integral_hasDerivWithinAt_right (s := Icc 0 b) (t := Icc 0 b)
    (cont_int ht.1 (hg_Icc.mono (Icc_subset_Icc_right htb.le)))
    (hg_Icc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hg_Icc t ⟨ht.1, htb.le⟩)).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Ico 0 T) (Iio_mem_nhds htb))
      fun u (hu : u ∈ Ico 0 T ∩ Iio b) ↦ ⟨hu.1.1, hu.2.le⟩)

private lemma intervalIntegral_hasDerivWithinAt_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    ∀ t ∈ Ici 0, HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Ici 0) t :=
  fun t ht ↦ (intervalIntegral_hasDerivWithinAt_Ico (hg.mono Ico_subset_Ici_self) t
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith : t < t + 1)))
      fun u (hu : u ∈ Ici 0 ∩ Iio (t + 1)) ↦ ⟨hu.1, hu.2⟩)

private lemma integral_hasDerivWithinAt_eq_sub {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt g (g' t) (Ico a b) t) :
    ∫ t in a..b, g' t = g b - g a := by
  refine integral_eq_sub_of_hasDeriv_right (by rwa [uIcc_of_le hab]) (fun t ht ↦ ?_)
    (cont_int hab hg')
  rw [min_eq_left hab, max_eq_right hab] at ht
  exact ((hderiv t (Ioo_subset_Ico_self ht)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)).hasDerivWithinAt

private lemma tendsto_nhdsLT_atTop_of_monotoneOn {f : ℝ → ℝ} {T : ℝ}
    (hmono : MonotoneOn f (Ico 0 T)) (hunb : ¬ BddAbove (f '' Ico 0 T)) :
    Tendsto f (𝓝[<] T) atTop := by
  rw [Filter.tendsto_atTop]; intro R; rw [not_bddAbove_iff] at hunb
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hR⟩ := hunb R
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  exact hR.le.trans (hmono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1.le)

end Helpers

/-! ## 3. Scalar Solution Predicates, Bridges, and Uniqueness -/
section ScalarPredicates

/-- Solution predicate on `[0, T)` for `y^(d+1) = y * y^(d)`, `y^(k)(0) = 0` (`k < d`),
`y^(d)(0) = 1`. -/
def IsBlasiusSolIco (d : ℕ) (T : ℝ) (y : ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ k ≤ d, ∀ t ∈ Ico 0 T, DifferentiableWithinAt ℝ (iteratedDerivWithin k y (Ico 0 T))
    (Ico 0 T) t) ∧ (∀ t ∈ Ico 0 T, iteratedDerivWithin (d + 1) y (Ico 0 T) t =
    y t * iteratedDerivWithin d y (Ico 0 T) t) ∧ (∀ k < d, iteratedDerivWithin k y (Ico 0 T) 0 = 0)
    ∧ iteratedDerivWithin d y (Ico 0 T) 0 = 1

/-- Definitional equation for `ODE.IsBlasiusSolIco`. -/
theorem isBlasiusSolIco_def (d : ℕ) (T : ℝ) (y : ℝ → ℝ) : IsBlasiusSolIco d T y = (0 < T ∧
    (∀ k ≤ d, ∀ t ∈ Ico 0 T, DifferentiableWithinAt ℝ (iteratedDerivWithin k y (Ico 0 T))
      (Ico 0 T) t) ∧ (∀ t ∈ Ico 0 T, iteratedDerivWithin (d + 1) y (Ico 0 T) t =
      y t * iteratedDerivWithin d y (Ico 0 T) t) ∧
    (∀ k < d, iteratedDerivWithin k y (Ico 0 T) 0 = 0) ∧
    iteratedDerivWithin d y (Ico 0 T) 0 = 1) := rfl

@[simp, grind =] theorem isBlasiusSolIco_iff {d : ℕ} {T : ℝ} {y : ℝ → ℝ} :
    IsBlasiusSolIco d T y ↔ 0 < T ∧ (∀ k ≤ d, ∀ t ∈ Ico 0 T, DifferentiableWithinAt ℝ
      (iteratedDerivWithin k y (Ico 0 T)) (Ico 0 T) t) ∧ (∀ t ∈ Ico 0 T,
      iteratedDerivWithin (d + 1) y (Ico 0 T) t = y t * iteratedDerivWithin d y (Ico 0 T) t) ∧
    (∀ k < d, iteratedDerivWithin k y (Ico 0 T) 0 = 0) ∧
    iteratedDerivWithin d y (Ico 0 T) 0 = 1 := Iff.rfl

/-- Global Blasius solution predicate on `[0, ∞)`. -/
def IsBlasiusSolGlobal (d : ℕ) (y : ℝ → ℝ) : Prop :=
  (∀ k ≤ d, ∀ t ∈ Ici 0, DifferentiableWithinAt ℝ (iteratedDerivWithin k y (Ici 0)) (Ici 0) t) ∧
  (∀ t ∈ Ici 0, iteratedDerivWithin (d + 1) y (Ici 0) t = y t * iteratedDerivWithin d y (Ici 0) t) ∧
  (∀ k < d, iteratedDerivWithin k y (Ici 0) 0 = 0) ∧ iteratedDerivWithin d y (Ici 0) 0 = 1

/-- Definitional equation for `ODE.IsBlasiusSolGlobal`. -/
theorem isBlasiusSolGlobal_def (d : ℕ) (y : ℝ → ℝ) : IsBlasiusSolGlobal d y = (
    (∀ k ≤ d, ∀ t ∈ Ici 0, DifferentiableWithinAt ℝ (iteratedDerivWithin k y (Ici 0)) (Ici 0) t) ∧
    (∀ t ∈ Ici 0, iteratedDerivWithin (d + 1) y (Ici 0) t =
      y t * iteratedDerivWithin d y (Ici 0) t) ∧
    (∀ k < d, iteratedDerivWithin k y (Ici 0) 0 = 0) ∧
    iteratedDerivWithin d y (Ici 0) 0 = 1) := rfl

@[simp, grind =] theorem isBlasiusSolGlobal_iff {d : ℕ} {y : ℝ → ℝ} : IsBlasiusSolGlobal d y ↔
    (∀ k ≤ d, ∀ t ∈ Ici 0, DifferentiableWithinAt ℝ (iteratedDerivWithin k y (Ici 0)) (Ici 0) t) ∧
    (∀ t ∈ Ici 0, iteratedDerivWithin (d + 1) y (Ici 0) t =
      y t * iteratedDerivWithin d y (Ici 0) t) ∧
    (∀ k < d, iteratedDerivWithin k y (Ici 0) 0 = 0) ∧
    iteratedDerivWithin d y (Ici 0) 0 = 1 := Iff.rfl

/-- Maximal Blasius solution predicate `(T, y)` on `[0, T)`. -/
def IsMaximalBlasiusSol (d : ℕ) (T : ℝ) (y : ℝ → ℝ) : Prop :=
  IsBlasiusSolIco d T y ∧ ¬ ∃ (T' : ℝ) (y' : ℝ → ℝ), T < T' ∧ IsBlasiusSolIco d T' y'

/-- Definitional equation for `ODE.IsMaximalBlasiusSol`. -/
theorem isMaximalBlasiusSol_def (d : ℕ) (T : ℝ) (y : ℝ → ℝ) : IsMaximalBlasiusSol d T y =
    (IsBlasiusSolIco d T y ∧ ¬ ∃ (T' : ℝ) (y' : ℝ → ℝ), T < T' ∧ IsBlasiusSolIco d T' y') := rfl
@[simp, grind =] theorem isMaximalBlasiusSol_iff {d : ℕ} {T : ℝ} {y : ℝ → ℝ} :
    IsMaximalBlasiusSol d T y ↔
      IsBlasiusSolIco d T y ∧ ¬ ∃ (T' : ℝ) (y' : ℝ → ℝ), T < T' ∧ IsBlasiusSolIco d T' y' :=
  Iff.rfl

/-- Solution predicate for `x^(d+1) = exp x`, `x(0) = ... = x^(d)(0) = 0` on `[0, T)`. -/
def IsBlasiusXSolIco (d : ℕ) (T : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < T ∧ (∀ k ≤ d, ∀ t ∈ Ico 0 T,
    DifferentiableWithinAt ℝ (iteratedDerivWithin k x (Ico 0 T)) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, iteratedDerivWithin (d + 1) x (Ico 0 T) t = Real.exp (x t)) ∧
    (∀ k ≤ d, iteratedDerivWithin k x (Ico 0 T) 0 = 0)

/-- Definitional equation for `ODE.IsBlasiusXSolIco`. -/
theorem isBlasiusXSolIco_def (d : ℕ) (T : ℝ) (x : ℝ → ℝ) : IsBlasiusXSolIco d T x =
    (0 < T ∧ (∀ k ≤ d, ∀ t ∈ Ico 0 T, DifferentiableWithinAt ℝ
      (iteratedDerivWithin k x (Ico 0 T)) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, iteratedDerivWithin (d + 1) x (Ico 0 T) t = Real.exp (x t)) ∧
    (∀ k ≤ d, iteratedDerivWithin k x (Ico 0 T) 0 = 0)) := rfl

@[simp, grind =] theorem isBlasiusXSolIco_iff {d : ℕ} {T : ℝ} {x : ℝ → ℝ} :
    IsBlasiusXSolIco d T x ↔ 0 < T ∧ (∀ k ≤ d, ∀ t ∈ Ico 0 T, DifferentiableWithinAt ℝ
      (iteratedDerivWithin k x (Ico 0 T)) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, iteratedDerivWithin (d + 1) x (Ico 0 T) t = Real.exp (x t)) ∧
    (∀ k ≤ d, iteratedDerivWithin k x (Ico 0 T) 0 = 0) := Iff.rfl

/-- Global solution predicate on `[0, ∞)` for `x^(d+1) = exp x` with zero initial jet. -/
def IsBlasiusXSolGlobal (d : ℕ) (x : ℝ → ℝ) : Prop :=
  (∀ k ≤ d, ∀ t ∈ Ici 0, DifferentiableWithinAt ℝ (iteratedDerivWithin k x (Ici 0)) (Ici 0) t) ∧
  (∀ t ∈ Ici 0, iteratedDerivWithin (d + 1) x (Ici 0) t = Real.exp (x t)) ∧
  (∀ k ≤ d, iteratedDerivWithin k x (Ici 0) 0 = 0)

/-- Definitional equation for `ODE.IsBlasiusXSolGlobal`. -/
theorem isBlasiusXSolGlobal_def (d : ℕ) (x : ℝ → ℝ) : IsBlasiusXSolGlobal d x = (
    (∀ k ≤ d, ∀ t ∈ Ici 0, DifferentiableWithinAt ℝ (iteratedDerivWithin k x (Ici 0)) (Ici 0) t) ∧
    (∀ t ∈ Ici 0, iteratedDerivWithin (d + 1) x (Ici 0) t = Real.exp (x t)) ∧
    (∀ k ≤ d, iteratedDerivWithin k x (Ici 0) 0 = 0)) := rfl

@[simp, grind =] theorem isBlasiusXSolGlobal_iff {d : ℕ} {x : ℝ → ℝ} : IsBlasiusXSolGlobal d x ↔
    (∀ k ≤ d, ∀ t ∈ Ici 0, DifferentiableWithinAt ℝ (iteratedDerivWithin k x (Ici 0)) (Ici 0) t) ∧
    (∀ t ∈ Ici 0, iteratedDerivWithin (d + 1) x (Ici 0) t = Real.exp (x t)) ∧
    (∀ k ≤ d, iteratedDerivWithin k x (Ici 0) 0 = 0) := Iff.rfl

namespace IsBlasiusSolIco
variable {d : ℕ} {T T' : ℝ} {y : ℝ → ℝ}

/-- Positivity of the blow-up horizon `T > 0` for `ODE.IsBlasiusSolIco d T y`. -/
theorem pos (hy : IsBlasiusSolIco d T y) : 0 < T := hy.1
/-- Differentiability within `[0, T)` of `y^(k)` for `k ≤ d`. -/
theorem differentiableWithinAt (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    DifferentiableWithinAt ℝ (iteratedDerivWithin k y (Ico 0 T)) (Ico 0 T) t := hy.2.1 k hk t ht
/-- The `(d + 1)`-derivative identity `y^(d+1) = y * y^(d)` on `[0, T)`. -/
theorem ode (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ico 0 T) :
    iteratedDerivWithin (d + 1) y (Ico 0 T) t = y t * iteratedDerivWithin d y (Ico 0 T) t :=
  hy.2.2.1 t ht
/-- Vanishing initial condition `y^(k)(0) = 0` for `k < d`. -/
theorem init_lt (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k < d) :
    iteratedDerivWithin k y (Ico 0 T) 0 = 0 := hy.2.2.2.1 k hk
/-- Unit initial condition `y^(d)(0) = 1`. -/
theorem init_last (hy : IsBlasiusSolIco d T y) : iteratedDerivWithin d y (Ico 0 T) 0 = 1 :=
  hy.2.2.2.2
/-- Derivative within `[0, T)` of `y^(k)` equals `y^(k+1)` for `k ≤ d`. -/
theorem hasDerivWithinAt_iteratedDerivWithin (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d)
    {t : ℝ} (ht : t ∈ Ico 0 T) : HasDerivWithinAt (iteratedDerivWithin k y (Ico 0 T))
      (iteratedDerivWithin (k + 1) y (Ico 0 T) t) (Ico 0 T) t := by
  rw [iteratedDerivWithin_succ]; exact (hy.differentiableWithinAt hk ht).hasDerivWithinAt
/-- Continuity on `[0, T)` of `y^(k)` for `k ≤ d + 1`. -/
theorem continuousOn_iteratedDerivWithin (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d + 1) :
    ContinuousOn (iteratedDerivWithin k y (Ico 0 T)) (Ico 0 T) :=
  continuousOn_iteratedDerivWithin_of_ode hy.2.1 hy.2.2.1 hk
/-- Continuity on `[0, T)` of a half-open Blasius solution `y`. -/
theorem continuousOn (hy : IsBlasiusSolIco d T y) : ContinuousOn y (Ico 0 T) := by
  simpa [iteratedDerivWithin_zero] using hy.continuousOn_iteratedDerivWithin (Nat.zero_le (d + 1))
/-- Derivative within `[0, T)` of `u ↦ ∫ s in 0..u, y s` equals `y t`. -/
theorem hasDerivWithinAt_integral (hy : IsBlasiusSolIco d T y) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, y s) (y t) (Ico 0 T) t :=
  intervalIntegral_hasDerivWithinAt_Ico hy.continuousOn

/-- Restriction of a half-open Blasius solution from `[0, T)` to `[0, T')` (`0 < T' ≤ T`). -/
theorem restrict_Ico (hy : IsBlasiusSolIco d T y) (hT' : 0 < T') (hT'T : T' ≤ T) :
    IsBlasiusSolIco d T' y := by
  have hsub : Ico 0 T' ⊆ Ico 0 T := Ico_subset_Ico_right hT'T
  have heq : Ico 0 T ∩ Iio T' = Ico 0 T' := by
    ext u; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_le hT'T⟩, h.2⟩⟩
  have hcon : ∀ k, EqOn (iteratedDerivWithin k y (Ico 0 T'))
      (iteratedDerivWithin k y (Ico 0 T)) (Ico 0 T') := fun k ↦ by
    simpa [heq] using eqOn_iteratedDerivWithin_inter_Iio y (Ico 0 T) T' k
  refine ⟨hT', fun k hk t ht ↦ ((hy.differentiableWithinAt hk (hsub ht)).mono hsub).congr
    (fun u hu ↦ hcon k hu) (hcon k ht), fun t ht ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [hcon (d + 1) ht, hcon d ht]; exact hy.ode (hsub ht)
  · rw [hcon k ⟨le_rfl, hT'⟩]; exact hy.init_lt hk
  · rw [hcon d ⟨le_rfl, hT'⟩]; exact hy.init_last

/-- Bridge from scalar `IsBlasiusSolIco` to vector `ODE.IsForwardODESolIco (blasiusVF d)`. -/
theorem to_isForwardODESolIco (hy : IsBlasiusSolIco d T y) :
    IsForwardODESolIco (blasiusVF d) univ (blasiusInit d) T
      (fun t i ↦ iteratedDerivWithin i.1 y (Ico 0 T) t) :=
  ⟨hy.pos, blasius_init_vec_eq hy.2.2.2.1 hy.2.2.2.2, fun _ _ ↦ trivial,
    hasDerivWithinAt_vec_of_scalar (blasiusVF d) (blasiusVF_apply_castSucc d) hy.2.1
      fun t ht ↦ by rw [blasiusVF_apply_last]; exact hy.ode ht⟩
end IsBlasiusSolIco

private lemma blasius_of_forward_ode {d : ℕ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (h0 : (0 : ℝ) ∈ s) {Y : ℝ → Fin (d + 1) → ℝ} (hY0 : Y 0 = blasiusInit d)
    (hYd : ∀ t ∈ s, HasDerivWithinAt Y (blasiusVF d (Y t)) s t) :
    (∀ k ≤ d, ∀ t ∈ s, DifferentiableWithinAt ℝ (iteratedDerivWithin k (fun u ↦ Y u 0) s) s t) ∧
    (∀ t ∈ s, iteratedDerivWithin (d + 1) (fun u ↦ Y u 0) s t =
      (fun u ↦ Y u 0) t * iteratedDerivWithin d (fun u ↦ Y u 0) s t) ∧
    (∀ k < d, iteratedDerivWithin k (fun u ↦ Y u 0) s 0 = 0) ∧
    iteratedDerivWithin d (fun u ↦ Y u 0) s 0 = 1 ∧
    ∀ (k : Fin (d + 1)) (t : ℝ), t ∈ s →
      iteratedDerivWithin k.1 (fun u ↦ Y u 0) s t = Y t k := by
  obtain ⟨heq, hdiff, hode⟩ := scalar_of_hasDerivWithinAt_vec hs (blasiusVF d)
    (blasiusVF_apply_castSucc d) hYd
  have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
  refine ⟨hdiff, fun t ht ↦ ?_, fun k hk ↦ ?_, ?_, fun k t ht ↦ ?_⟩
  · rw [hode t ht, blasiusVF_apply_last, ← hlast, ← heq d le_rfl t ht]
  · rw [heq k hk.le 0 h0, hY0]; exact blasiusInit_castSucc d ⟨k, hk⟩
  · rw [heq d le_rfl 0 h0, hY0, hlast]; exact blasiusInit_last d
  · exact heq k.1 (Nat.lt_succ_iff.mp k.2) t ht

/-- Bridge from vector `ODE.IsForwardODESolIco (blasiusVF d)` to scalar `IsBlasiusSolIco`. -/
theorem isBlasiusSolIco_of_isForwardODESolIco {d : ℕ} {T : ℝ} {Y : ℝ → Fin (d + 1) → ℝ}
    (hY : IsForwardODESolIco (blasiusVF d) univ (blasiusInit d) T Y) :
    IsBlasiusSolIco d T (fun t ↦ Y t 0) ∧ ∀ (k : Fin (d + 1)) (t : ℝ), t ∈ Ico 0 T →
      iteratedDerivWithin k.1 (fun u ↦ Y u 0) (Ico 0 T) t = Y t k := by
  have h := blasius_of_forward_ode (uniqueDiffOn_Ico 0 T) ⟨le_rfl, hY.pos⟩ hY.apply_zero hY.2.2.2
  exact ⟨⟨hY.pos, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

namespace IsBlasiusSolGlobal
variable {d : ℕ} {y : ℝ → ℝ}

/-- Differentiability within `[0, ∞)` of `y^(k)` for `k ≤ d`. -/
theorem differentiableWithinAt (hy : IsBlasiusSolGlobal d y) {k : ℕ} (hk : k ≤ d)
    {t : ℝ} (ht : t ∈ Ici 0) :
    DifferentiableWithinAt ℝ (iteratedDerivWithin k y (Ici 0)) (Ici 0) t := hy.1 k hk t ht
/-- The `(d + 1)`-derivative identity `y^(d+1) = y * y^(d)` on `[0, ∞)`. -/
theorem ode (hy : IsBlasiusSolGlobal d y) {t : ℝ} (ht : t ∈ Ici 0) :
    iteratedDerivWithin (d + 1) y (Ici 0) t = y t * iteratedDerivWithin d y (Ici 0) t :=
  hy.2.1 t ht
/-- Vanishing initial condition `y^(k)(0) = 0` for `k < d`. -/
theorem init_lt (hy : IsBlasiusSolGlobal d y) {k : ℕ} (hk : k < d) :
    iteratedDerivWithin k y (Ici 0) 0 = 0 := hy.2.2.1 k hk
/-- Unit initial condition `y^(d)(0) = 1`. -/
theorem init_last (hy : IsBlasiusSolGlobal d y) : iteratedDerivWithin d y (Ici 0) 0 = 1 :=
  hy.2.2.2
/-- Continuity on `[0, ∞)` of `y^(k)` for `k ≤ d + 1`. -/
theorem continuousOn_iteratedDerivWithin (hy : IsBlasiusSolGlobal d y) {k : ℕ} (hk : k ≤ d + 1) :
    ContinuousOn (iteratedDerivWithin k y (Ici 0)) (Ici 0) :=
  continuousOn_iteratedDerivWithin_of_ode hy.1 hy.2.1 hk
/-- Continuity on `[0, ∞)` of a global Blasius solution `y`. -/
theorem continuousOn (hy : IsBlasiusSolGlobal d y) : ContinuousOn y (Ici 0) := by
  simpa [iteratedDerivWithin_zero] using hy.continuousOn_iteratedDerivWithin (Nat.zero_le (d + 1))
/-- Derivative within `[0, ∞)` of `u ↦ ∫ s in 0..u, y s` equals `y t`. -/
theorem hasDerivWithinAt_integral (hy : IsBlasiusSolGlobal d y) :
    ∀ t ∈ Ici 0, HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, y s) (y t) (Ici 0) t :=
  intervalIntegral_hasDerivWithinAt_Ici hy.continuousOn

/-- Restriction of a global Blasius solution to `[0, T)` (`0 < T`). -/
theorem restrict_Ico (hy : IsBlasiusSolGlobal d y) {T : ℝ} (hT : 0 < T) :
    IsBlasiusSolIco d T y := by
  have hcon : ∀ k, EqOn (iteratedDerivWithin k y (Ico 0 T))
      (iteratedDerivWithin k y (Ici 0)) (Ico 0 T) := fun k ↦ by
    simpa [Ici_inter_Iio] using eqOn_iteratedDerivWithin_inter_Iio y (Ici 0) T k
  refine ⟨hT, fun k hk t ht ↦ ((hy.differentiableWithinAt hk ht.1).mono Ico_subset_Ici_self).congr
    (fun u hu ↦ hcon k hu) (hcon k ht), fun t ht ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rw [hcon (d + 1) ht, hcon d ht]; exact hy.ode ht.1
  · rw [hcon k ⟨le_rfl, hT⟩]; exact hy.init_lt hk
  · rw [hcon d ⟨le_rfl, hT⟩]; exact hy.init_last

/-- Bridge from scalar `IsBlasiusSolGlobal` to vector `ODE.IsGlobalForwardODESol`. -/
theorem to_isGlobalForwardODESol (hy : IsBlasiusSolGlobal d y) :
    IsGlobalForwardODESol (blasiusVF d) univ (blasiusInit d)
      (fun t i ↦ iteratedDerivWithin i.1 y (Ici 0) t) :=
  ⟨blasius_init_vec_eq hy.2.2.1 hy.2.2.2, fun _ _ ↦ trivial,
    hasDerivWithinAt_vec_of_scalar (blasiusVF d) (blasiusVF_apply_castSucc d) hy.1
      fun t ht ↦ by rw [blasiusVF_apply_last]; exact hy.ode ht⟩
end IsBlasiusSolGlobal

/-- Bridge from vector `ODE.IsGlobalForwardODESol (blasiusVF d)` to scalar `IsBlasiusSolGlobal`. -/
theorem isBlasiusSolGlobal_of_isGlobalForwardODESol {d : ℕ} {Y : ℝ → Fin (d + 1) → ℝ}
    (hY : IsGlobalForwardODESol (blasiusVF d) univ (blasiusInit d) Y) :
    IsBlasiusSolGlobal d (fun t ↦ Y t 0) ∧ ∀ (k : Fin (d + 1)) (t : ℝ), t ∈ Ici 0 →
      iteratedDerivWithin k.1 (fun u ↦ Y u 0) (Ici 0) t = Y t k := by
  have h := blasius_of_forward_ode (uniqueDiffOn_Ici 0) le_rfl hY.apply_zero hY.2.2
  exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

/-- Uniqueness of half-open Blasius solutions on `[0, min T₁ T₂)`. -/
theorem IsBlasiusSolIco.eqOn {d : ℕ} {T₁ T₂ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsBlasiusSolIco d T₁ y₁) (hy₂ : IsBlasiusSolIco d T₂ y₂) :
    EqOn y₁ y₂ (Ico 0 (min T₁ T₂)) := by
  have hT := lt_min hy₁.pos hy₂.pos
  have hvec := eqOn_Ico_of_locallyLipschitzOn (locallyLipschitz_blasiusVF d).locallyLipschitzOn
    (hy₁.restrict_Ico hT (min_le_left _ _)).to_isForwardODESolIco
    (hy₂.restrict_Ico hT (min_le_right _ _)).to_isForwardODESolIco
  intro t ht; simpa [iteratedDerivWithin_zero] using congrFun (hvec ht) 0

/-- Uniqueness of global Blasius solutions on `[0, ∞)`. -/
theorem IsBlasiusSolGlobal.eqOn {d : ℕ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsBlasiusSolGlobal d y₁) (hy₂ : IsBlasiusSolGlobal d y₂) : EqOn y₁ y₂ (Ici 0) := by
  have hvec := eqOn_Ici_of_locallyLipschitzOn (locallyLipschitz_blasiusVF d).locallyLipschitzOn
    hy₁.to_isGlobalForwardODESol hy₂.to_isGlobalForwardODESol
  intro t ht; simpa [iteratedDerivWithin_zero] using congrFun (hvec ht) 0

/-- Uniqueness of maximal Blasius solutions on `[0, T₁)`. -/
theorem IsMaximalBlasiusSol.eq {d : ℕ} {T₁ T₂ : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsMaximalBlasiusSol d T₁ y₁) (hy₂ : IsMaximalBlasiusSol d T₂ y₂) :
    T₁ = T₂ ∧ EqOn y₁ y₂ (Ico 0 T₁) := by
  have hT : T₁ = T₂ := le_antisymm
    (by by_contra h; exact hy₂.2 ⟨T₁, y₁, not_le.mp h, hy₁.1⟩)
    (by by_contra h; exact hy₁.2 ⟨T₂, y₂, not_le.mp h, hy₂.1⟩)
  refine ⟨hT, ?_⟩; have h := hy₁.1.eqOn hy₂.1; rw [← hT, min_self] at h; exact h

end ScalarPredicates

/-! ## 4. Absolute Monotonicity (`prop:absmon`), Integral Identities, and `eq:cauchyx` -/
section AbsMonAndIBP

/-- **Absolute monotonicity**: on `[0, T)`, `y^(k) ≥ 0` for `k < d` and `y^(d) ≥ 1`. -/
theorem IsBlasiusSolIco.iteratedDerivWithin_nonneg_and_one_le {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : ∀ t ∈ Ico 0 T,
      (∀ k < d, 0 ≤ iteratedDerivWithin k y (Ico 0 T) t) ∧
        1 ≤ iteratedDerivWithin d y (Ico 0 T) t := by
  intro t₀ ht₀
  let P : ℝ → Prop := fun s ↦ (∀ k < d, 0 ≤ iteratedDerivWithin k y (Ico 0 T) s) ∧
    1 ≤ iteratedDerivWithin d y (Ico 0 T) s
  let A : Set ℝ := {t ∈ Icc 0 t₀ | ∀ s ∈ Icc 0 t, P s}
  have h0P : P 0 := ⟨fun k hk ↦ (hy.init_lt hk).ge, hy.init_last.ge⟩
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht₀.1⟩, fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1; exact h0P⟩
  have hAbdd : BddAbove A := ⟨t₀, fun _ ha ↦ ha.1.2⟩; let t₁ : ℝ := sSup A
  have ht₁_Icc : t₁ ∈ Icc 0 t₀ := ⟨le_csSup hAbdd h0A, csSup_le ⟨0, h0A⟩ fun _ ha ↦ ha.1.2⟩
  have ht₁_sub : ∀ s ∈ Ico 0 t₁, P s := fun s hs ↦ by
    obtain ⟨a, haA, hsa⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hs.2; exact haA.2 s ⟨hs.1, hsa.le⟩
  have ht₁_P : P t₁ := by
    rcases eq_or_lt_of_le ht₁_Icc.1 with h0 | hpos
    · simpa [← h0] using h0P
    · have hcont : ∀ k ≤ d,
          ContinuousWithinAt (iteratedDerivWithin k y (Ico 0 T)) (Ico 0 t₁) t₁ := fun k hk ↦
        ((hy.continuousOn_iteratedDerivWithin (hk.trans (Nat.le_succ d))).continuousWithinAt
          ⟨ht₁_Icc.1, lt_of_le_of_lt ht₁_Icc.2 ht₀.2⟩).mono
          ((Ico_subset_Ico_right ht₁_Icc.2).trans (Ico_subset_Ico_right ht₀.2.le))
      have : (𝓝[Ico 0 t₁] t₁).NeBot := right_nhdsWithin_Ico_neBot hpos
      refine ⟨fun k hk ↦ ge_of_tendsto (hcont k hk.le)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (ht₁_sub s hs).1 k hk),
        ge_of_tendsto (hcont d le_rfl)
          (eventually_nhdsWithin_of_forall fun s hs ↦ (ht₁_sub s hs).2)⟩
  have ht₁_A : t₁ ∈ A := ⟨ht₁_Icc, fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ ht₁_P) fun hlt ↦ ht₁_sub s ⟨hs.1, hlt⟩⟩
  have ht₁_eq : t₁ = t₀ := by
    by_contra hne; have ht₁_lt : t₁ < t₀ := lt_of_le_of_ne ht₁_Icc.2 hne
    have hd_cont : ContinuousWithinAt (iteratedDerivWithin d y (Ico 0 T)) (Ico 0 T) t₁ :=
      (hy.differentiableWithinAt le_rfl ⟨ht₁_Icc.1, lt_trans ht₁_lt ht₀.2⟩).continuousWithinAt
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hd_cont.eventually (Ioi_mem_nhds (by linarith [ht₁_P.2] : (0 : ℝ) < _))).mono
        fun _ h ↦ h.le)
    let ε : ℝ := min (δ / 2) (t₀ - t₁)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (sub_pos.mpr ht₁_lt)
    have hε_le : t₁ + ε ≤ t₀ := by linarith [min_le_right (δ / 2) (t₀ - t₁)]
    have hIcc : Icc t₁ (t₁ + ε) ⊆ Ico 0 T := fun s hs ↦
      ⟨ht₁_Icc.1.trans hs.1, lt_of_le_of_lt (le_trans hs.2 hε_le) ht₀.2⟩
    have hd_nonneg : ∀ s ∈ Icc t₁ (t₁ + ε), 0 ≤ iteratedDerivWithin d y (Ico 0 T) s :=
      fun s hs ↦ hδ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have hsle : s ≤ t₁ + ε := hs.2; linarith [min_le_left (δ / 2) (t₀ - t₁)], hIcc hs⟩
    have hrev : ∀ m ≤ d, ∀ s ∈ Icc t₁ (t₁ + ε),
        0 ≤ iteratedDerivWithin (d - m) y (Ico 0 T) s := by
      intro m; induction m with
      | zero => intro _ s hs; simpa using hd_nonneg s hs
      | succ m ih =>
        intro hm s hs; have hdm : d - (m + 1) < d := by omega
        exact (ht₁_P.1 _ hdm).trans (mono_Icc_of_deriv_nonneg (by linarith)
          (fun u hu ↦ (hy.hasDerivWithinAt_iteratedDerivWithin hdm.le (hIcc hu)).mono hIcc)
          (fun u hu ↦ by
            have hih := ih (Nat.le_of_succ_le hm) u (Ioo_subset_Icc_self hu)
            rwa [show d - m = d - (m + 1) + 1 by omega] at hih) hs)
    have hd_ge : ∀ s ∈ Icc t₁ (t₁ + ε), 1 ≤ iteratedDerivWithin d y (Ico 0 T) s := fun s hs ↦
      ht₁_P.2.trans (mono_Icc_of_deriv_nonneg (by linarith)
        (fun u hu ↦ (hy.hasDerivWithinAt_iteratedDerivWithin le_rfl (hIcc hu)).mono hIcc)
        (fun u hu ↦ by
          rw [hy.ode (hIcc (Ioo_subset_Icc_self hu))]
          have h0 : 0 ≤ y u := by
            simpa [iteratedDerivWithin_zero] using hrev d le_rfl u (Ioo_subset_Icc_self hu)
          exact mul_nonneg h0 (hd_nonneg u (Ioo_subset_Icc_self hu))) hs)
    have ht₁_eps_A : t₁ + ε ∈ A := ⟨⟨by linarith [ht₁_Icc.1], hε_le⟩, fun s hs ↦
      (le_or_gt s t₁).elim (fun hle ↦ ht₁_A.2 s ⟨hs.1, hle⟩) fun hgt ↦
        ⟨fun k hk ↦ (by
          rw [show k = d - (d - k) by omega]; exact hrev (d - k) (Nat.sub_le d k) s ⟨hgt.le, hs.2⟩),
         hd_ge s ⟨hgt.le, hs.2⟩⟩⟩
    linarith [le_csSup hAbdd ht₁_eps_A]
  dsimp only [P] at ht₁_P; rwa [← ht₁_eq]

/-- Nonnegativity of `y^(k)` on `[0, T)` for `k < d`. -/
theorem IsBlasiusSolIco.iteratedDerivWithin_nonneg_of_lt {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k < d) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ iteratedDerivWithin k y (Ico 0 T) t :=
  (hy.iteratedDerivWithin_nonneg_and_one_le t ht).1 k hk

/-- Lower bound `1 ≤ y^(d)` on `[0, T)`. -/
theorem IsBlasiusSolIco.one_le_iteratedDerivWithin_last {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ico 0 T) :
    1 ≤ iteratedDerivWithin d y (Ico 0 T) t := (hy.iteratedDerivWithin_nonneg_and_one_le t ht).2

/-- Strict monotonicity and positivity on `(0, T)` for all `k ≤ d`. -/
theorem IsBlasiusSolIco.strictMonoOn_and_pos_of_le {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : ∀ k ≤ d,
      StrictMonoOn (iteratedDerivWithin k y (Ico 0 T)) (Ico 0 T) ∧
        ∀ t ∈ Ioo 0 T, 0 < iteratedDerivWithin k y (Ico 0 T) t := by
  have hrev : ∀ m ≤ d,
      (m = 0 ∨ StrictMonoOn (iteratedDerivWithin (d - m) y (Ico 0 T)) (Ico 0 T)) ∧
        ∀ t ∈ Ioo 0 T, 0 < iteratedDerivWithin (d - m) y (Ico 0 T) t := by
    intro m; induction m with
    | zero => intro _; exact ⟨Or.inl rfl, fun t ht ↦ by
        simpa using lt_of_lt_of_le zero_lt_one
          (hy.one_le_iteratedDerivWithin_last (Ioo_subset_Ico_self ht))⟩
    | succ m ih =>
      intro hm; have hdm : d - (m + 1) < d := by omega
      have hstrict := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
        (hy.continuousOn_iteratedDerivWithin (hdm.le.trans (Nat.le_succ d)))
        (fun t ht ↦ (hy.hasDerivWithinAt_iteratedDerivWithin hdm.le
          (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ by
          rw [interior_Ico] at ht; rw [show d - (m + 1) + 1 = d - m by omega]
          exact (ih (Nat.le_of_succ_le hm)).2 t ht)
      refine ⟨Or.inr hstrict, fun t ht ↦ ?_⟩
      calc (0 : ℝ) = iteratedDerivWithin (d - (m + 1)) y (Ico 0 T) 0 := (hy.init_lt hdm).symm
        _ < iteratedDerivWithin (d - (m + 1)) y (Ico 0 T) t :=
          hstrict ⟨le_rfl, hy.pos⟩ (Ioo_subset_Ico_self ht) ht.1
  have hy_pos : ∀ t ∈ Ioo 0 T, 0 < y t := fun t ht ↦ by
    simpa [iteratedDerivWithin_zero] using (hrev d le_rfl).2 t ht
  have hd_strict := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
    (hy.continuousOn_iteratedDerivWithin (Nat.le_succ d))
    (fun t ht ↦ (hy.hasDerivWithinAt_iteratedDerivWithin le_rfl
      (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ by
      rw [interior_Ico] at ht; rw [hy.ode (Ioo_subset_Ico_self ht)]
      exact mul_pos (hy_pos t ht) ((hrev 0 (Nat.zero_le d)).2 t (by simpa using ht)))
  intro k hk; rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · have hkeq : k = d - (d - k) := by omega
    rcases hrev (d - k) (Nat.sub_le d k) with ⟨h0 | hs, hp⟩
    · exact absurd h0 (by omega)
    · exact ⟨hkeq ▸ hs, hkeq ▸ hp⟩
  · exact ⟨hd_strict, fun t ht ↦ lt_of_lt_of_le zero_lt_one
      (hy.one_le_iteratedDerivWithin_last (Ioo_subset_Ico_self ht))⟩

/-- Strict monotonicity of `iteratedDerivWithin k y (Ico 0 T)` on `[0, T)` (`k ≤ d`). -/
theorem IsBlasiusSolIco.strictMonoOn_iteratedDerivWithin {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d) :
    StrictMonoOn (iteratedDerivWithin k y (Ico 0 T)) (Ico 0 T) :=
  (hy.strictMonoOn_and_pos_of_le k hk).1

/-- Monotonicity of `y` on `[0, T)`. -/
theorem IsBlasiusSolIco.monotoneOn {d : ℕ} {T : ℝ} {y : ℝ → ℝ} (hy : IsBlasiusSolIco d T y) :
    MonotoneOn y (Ico 0 T) := by
  simpa [iteratedDerivWithin_zero] using
    (hy.strictMonoOn_iteratedDerivWithin (Nat.zero_le d)).monotoneOn

/-- Positivity of `iteratedDerivWithin k y (Ico 0 T)` on `(0, T)` (`k ≤ d`). -/
theorem IsBlasiusSolIco.iteratedDerivWithin_pos_of_mem_Ioo {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < iteratedDerivWithin k y (Ico 0 T) t := (hy.strictMonoOn_and_pos_of_le k hk).2 t ht

/-- Positivity of `y` on `(0, T)`. -/
theorem IsBlasiusSolIco.pos_of_mem_Ioo {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < y t := by
  simpa [iteratedDerivWithin_zero] using hy.iteratedDerivWithin_pos_of_mem_Ioo (Nat.zero_le d) ht

/-- Strict monotonicity of un-relativized `iteratedDeriv k y` on `(0, T)` (`k ≤ d`). -/
theorem IsBlasiusSolIco.strictMonoOn_iteratedDeriv {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d) :
    StrictMonoOn (iteratedDeriv k y) (Ioo 0 T) := fun a ha b hb hab ↦ by
  rw [← eqOn_iteratedDerivWithin_of_isOpen isOpen_Ioo Ioo_subset_Ico_self k ha,
    ← eqOn_iteratedDerivWithin_of_isOpen isOpen_Ioo Ioo_subset_Ico_self k hb]
  exact hy.strictMonoOn_iteratedDerivWithin hk (Ioo_subset_Ico_self ha)
    (Ioo_subset_Ico_self hb) hab

/-- Positivity of un-relativized `iteratedDeriv k y` on `(0, T)` (`k ≤ d`). -/
theorem IsBlasiusSolIco.iteratedDeriv_pos_of_mem_Ioo {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < iteratedDeriv k y t := by
  rw [← eqOn_iteratedDerivWithin_of_isOpen isOpen_Ioo Ioo_subset_Ico_self k ht]
  exact hy.iteratedDerivWithin_pos_of_mem_Ioo hk ht

/-- Integrating `y^(d+1) = y * y^(d)` yields `y^(d)(t) = exp (∫_0^t y(s) ds)` on `[0, T)`. -/
theorem iteratedDerivWithin_blasius_last_eq_exp_integral {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ico 0 T) :
    iteratedDerivWithin d y (Ico 0 T) t = Real.exp (∫ s in (0 : ℝ)..t, y s) := by
  let x : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, y s
  let g : ℝ → ℝ := fun u ↦ iteratedDerivWithin d y (Ico 0 T) u * Real.exp (-x u)
  have hx_deriv := hy.hasDerivWithinAt_integral
  have hg_deriv : ∀ u ∈ Ico 0 T, HasDerivWithinAt g 0 (Ico 0 T) u := fun u hu ↦ by
    refine ((hy.hasDerivWithinAt_iteratedDerivWithin le_rfl hu).mul
      ((hx_deriv u hu).neg.exp)).congr_deriv ?_; rw [hy.ode hu]; ring
  have hg_cont : ContinuousOn g (Ico 0 T) := fun u hu ↦ (hg_deriv u hu).continuousWithinAt
  have hgt : g t = g 0 := le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T) hg_cont
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).mono interior_subset) (fun _ _ ↦ le_rfl)
      ⟨le_rfl, hy.pos⟩ ht ht.1)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hg_cont
      (fun u hu ↦ (hg_deriv u (interior_subset hu)).mono interior_subset) (fun _ _ ↦ le_rfl)
      ⟨le_rfl, hy.pos⟩ ht ht.1)
  have hg0 : g 0 = 1 := by simp [g, x, hy.init_last]
  rw [hg0] at hgt
  calc iteratedDerivWithin d y (Ico 0 T) t = g t * Real.exp (x t) := by
        simp [g, mul_assoc, ← Real.exp_add]
    _ = Real.exp (x t) := by rw [hgt, one_mul]

/-- Successive integration by parts: for any solution of the Blasius Cauchy problem on `[0, T)`,
`∫_0^t ((t - s)^d / d!) * y^(d)(s) ds = ∫_0^t y(s) ds`. -/
theorem integral_blasius_ibp {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫ s in (0 : ℝ)..t, ((t - s) ^ d / (d ! : ℝ)) * iteratedDerivWithin d y (Ico 0 T) s =
      ∫ s in (0 : ℝ)..t, y s := by
  have hind : ∀ k ≤ d,
      ∫ s in (0 : ℝ)..t, ((t - s) ^ k / (k ! : ℝ)) * iteratedDerivWithin k y (Ico 0 T) s =
        ∫ s in (0 : ℝ)..t, y s := by
    intro k; induction k with
    | zero => intro _; simp [iteratedDerivWithin_zero]
    | succ k ih =>
      intro hk; have hkd : k < d := hk; have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
      have huIcc : [[(0 : ℝ), t]] = Icc 0 t := uIcc_of_le ht.1
      let u : ℝ → ℝ := fun s ↦ (t - s) ^ (k + 1) / ((k + 1)! : ℝ)
      let u' : ℝ → ℝ := fun s ↦ -((t - s) ^ k / (k ! : ℝ))
      let v : ℝ → ℝ := iteratedDerivWithin k y (Ico 0 T)
      have hu_deriv : ∀ s ∈ [[(0 : ℝ), t]], HasDerivWithinAt u (u' s) [[(0 : ℝ), t]] s :=
        fun s _ ↦ by
          refine ((((hasDerivAt_id' s).const_sub t).fun_pow (k + 1)).div_const
            (((k + 1)! : ℝ))).hasDerivWithinAt.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hkf : (k ! : ℝ) ≠ 0 := by positivity
          simp only [u']; field_simp [hk1, hkf]
      have hv_deriv : ∀ s ∈ [[(0 : ℝ), t]],
          HasDerivWithinAt v (iteratedDerivWithin (k + 1) y (Ico 0 T) s) [[(0 : ℝ), t]] s := by
        intro s hs; rw [huIcc] at hs
        exact (hy.hasDerivWithinAt_iteratedDerivWithin hkd.le (hsub hs)).mono (huIcc ▸ hsub)
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        hu_deriv hv_deriv
        (cont_int ht.1 ((continuousOn_const.sub continuousOn_id).pow k |>.div_const _ |>.neg))
        (cont_int ht.1 ((hy.continuousOn_iteratedDerivWithin (hk.trans (Nat.le_succ d))).mono hsub))
      have hneg : ∫ s in (0 : ℝ)..t, u' s * v s =
          -(∫ s in (0 : ℝ)..t, ((t - s) ^ k / (k ! : ℝ)) * v s) := by
        simp only [u', neg_mul, intervalIntegral.integral_neg]
      change ∫ s in (0 : ℝ)..t, u s * iteratedDerivWithin (k + 1) y (Ico 0 T) s =
        ∫ s in (0 : ℝ)..t, y s
      rw [hibp, show u t = 0 by simp [u], show v 0 = 0 from hy.init_lt hkd, zero_mul, mul_zero,
        sub_self, zero_sub, hneg, neg_neg]
      exact ih hkd.le
  exact hind d le_rfl

private lemma to_blasiusX_on {d : ℕ} {s : Set ℝ} {y : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hx_deriv : ∀ t ∈ s, HasDerivWithinAt (fun u ↦ ∫ r in (0 : ℝ)..u, y r) (y t) s t)
    (hdiff : ∀ k ≤ d, ∀ t ∈ s, DifferentiableWithinAt ℝ (iteratedDerivWithin k y s) s t)
    (hinit : ∀ k < d, iteratedDerivWithin k y s 0 = 0)
    (hlast : ∀ t ∈ s, iteratedDerivWithin d y s t = Real.exp (∫ r in (0 : ℝ)..t, y r)) :
    (∀ k ≤ d, ∀ t ∈ s, DifferentiableWithinAt ℝ
      (iteratedDerivWithin k (fun u ↦ ∫ r in (0 : ℝ)..u, y r) s) s t) ∧
    (∀ t ∈ s, iteratedDerivWithin (d + 1) (fun u ↦ ∫ r in (0 : ℝ)..u, y r) s t =
      Real.exp (∫ r in (0 : ℝ)..t, y r)) ∧
    (∀ k ≤ d, iteratedDerivWithin k (fun u ↦ ∫ r in (0 : ℝ)..u, y r) s 0 = 0) := by
  let x : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, y r
  have hshift : ∀ k : ℕ, EqOn (iteratedDerivWithin (k + 1) x s) (iteratedDerivWithin k y s) s :=
    fun k t ht ↦ by
      rw [iteratedDerivWithin_succ']
      exact iteratedDerivWithin_congr (fun u hu ↦ (hx_deriv u hu).derivWithin (hs u hu)) ht
  refine ⟨fun k hk t ht ↦ ?_, fun t ht ↦ ?_, fun k hk ↦ ?_⟩
  · cases k with
    | zero => simpa [iteratedDerivWithin_zero] using (hx_deriv t ht).differentiableWithinAt
    | succ k =>
      exact (hdiff k (Nat.le_of_succ_le hk) t ht).congr (fun _ hu ↦ hshift k hu) (hshift k ht)
  · rw [hshift d ht]; exact hlast t ht
  · cases k with
    | zero => simp [iteratedDerivWithin_zero]
    | succ k => rw [hshift k h0]; exact hinit k hk

/-- Forward equivalence on `[0, T)`: `y` solves `y^(d+1) = y * y^(d)` implies `x(t) = ∫_0^t y`
solves `x^(d+1) = exp x`. -/
theorem IsBlasiusSolIco.to_isBlasiusXSolIco {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) : IsBlasiusXSolIco d T (fun t ↦ ∫ s in (0 : ℝ)..t, y s) :=
  ⟨hy.pos, to_blasiusX_on (uniqueDiffOn_Ico 0 T) ⟨le_rfl, hy.pos⟩ hy.hasDerivWithinAt_integral
    hy.2.1 hy.2.2.2.1 fun _ ht ↦ iteratedDerivWithin_blasius_last_eq_exp_integral hy ht⟩

/-- Backward equivalence on `[0, T)`: `x` solves `x^(d+1) = exp x` implies
`y = derivWithin x (Ico 0 T)` solves `y^(d+1) = y * y^(d)` and `x t = ∫_0^t y`. -/
theorem IsBlasiusXSolIco.to_isBlasiusSolIco {d : ℕ} {T : ℝ} {x : ℝ → ℝ}
    (hx : IsBlasiusXSolIco d T x) : IsBlasiusSolIco d T (derivWithin x (Ico 0 T)) ∧
      ∀ t ∈ Ico 0 T, x t = ∫ s in (0 : ℝ)..t, derivWithin x (Ico 0 T) s := by
  let y : ℝ → ℝ := derivWithin x (Ico 0 T)
  have hshift : ∀ k : ℕ, EqOn (iteratedDerivWithin k y (Ico 0 T))
      (iteratedDerivWithin (k + 1) x (Ico 0 T)) (Ico 0 T) := fun k _ _ ↦ by
    rw [← iteratedDerivWithin_succ']
  have hdx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (y t) (Ico 0 T) t := fun t ht ↦ by
    have := hx.2.1 0 (Nat.zero_le d) t ht; rw [iteratedDerivWithin_zero] at this
    exact this.hasDerivWithinAt
  have he : EqOn (iteratedDerivWithin d y (Ico 0 T)) (fun u ↦ Real.exp (x u)) (Ico 0 T) :=
    fun u hu ↦ by rw [hshift d hu, hx.2.2.1 u hu]
  have hx0 : x 0 = 0 := by simpa [iteratedDerivWithin_zero] using hx.2.2.2 0 (Nat.zero_le d)
  have hy_sol : IsBlasiusSolIco d T y := by
    refine ⟨hx.1, fun k hk t ht ↦ ?_, fun t ht ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hk with hlt | hkd
      · exact (hx.2.1 (k + 1) hlt t ht).congr (fun u hu ↦ hshift k hu) (hshift k ht)
      · subst k; exact ((hdx t ht).exp.differentiableWithinAt).congr (fun _ hu ↦ he hu) (he ht)
    · have hd := ((hdx t ht).exp).congr (fun _ hu ↦ he hu) (he ht)
      rw [iteratedDerivWithin_succ, hd.derivWithin (uniqueDiffOn_Ico 0 T t ht), he ht, mul_comm]
    · rw [hshift k ⟨le_rfl, hx.1⟩]; exact hx.2.2.2 (k + 1) hk
    · rw [he ⟨le_rfl, hx.1⟩]; dsimp only; rw [hx0, Real.exp_zero]
  refine ⟨hy_sol, fun t ht ↦ ?_⟩
  have hx_cont : ContinuousOn x (Icc 0 t) := fun u hu ↦
    ((hdx u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩).continuousWithinAt).mono (Icc_subset_Ico_right ht.2)
  have hint := integral_hasDerivWithinAt_eq_sub ht.1 hx_cont
    (hy_sol.continuousOn.mono (Icc_subset_Ico_right ht.2))
    fun u hu ↦ (hdx u ⟨hu.1, lt_trans hu.2 ht.2⟩).mono (Ico_subset_Ico_right ht.2.le)
  linarith

/-- Global forward equivalence on `[0, ∞)`: `y` solves `y^(d+1) = y * y^(d)` implies
`x(t) = ∫_0^t y` solves `x^(d+1) = exp x`. -/
theorem IsBlasiusSolGlobal.to_isBlasiusXSolGlobal {d : ℕ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolGlobal d y) : IsBlasiusXSolGlobal d (fun t ↦ ∫ s in (0 : ℝ)..t, y s) :=
  to_blasiusX_on (uniqueDiffOn_Ici 0) le_rfl hy.hasDerivWithinAt_integral hy.1 hy.2.2.1
    fun t ht ↦ by
      have ht0 : (0 : ℝ) ≤ t := ht
      have hcon : EqOn (iteratedDerivWithin d y (Ico 0 (t + 1)))
          (iteratedDerivWithin d y (Ici 0)) (Ico 0 (t + 1)) := by
        simpa [Ici_inter_Iio] using eqOn_iteratedDerivWithin_inter_Iio y (Ici 0) (t + 1) d
      rw [← hcon ⟨ht0, by linarith⟩]
      exact iteratedDerivWithin_blasius_last_eq_exp_integral (hy.restrict_Ico (by linarith))
        ⟨ht0, by linarith⟩

/-- FTC for iterated derivatives of a half-open Blasius solution. -/
theorem IsBlasiusSolIco.integral_iteratedDerivWithin_succ {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫ s in (0 : ℝ)..t, iteratedDerivWithin (k + 1) y (Ico 0 T) s =
      iteratedDerivWithin k y (Ico 0 T) t - iteratedDerivWithin k y (Ico 0 T) 0 := by
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  exact integral_hasDerivWithinAt_eq_sub ht.1
    ((hy.continuousOn_iteratedDerivWithin (hk.trans (Nat.le_succ d))).mono hsub)
    ((hy.continuousOn_iteratedDerivWithin (Nat.succ_le_succ hk)).mono hsub)
    fun u hu ↦ (hy.hasDerivWithinAt_iteratedDerivWithin hk (hsub (Ico_subset_Icc_self hu))).mono
      (Ico_subset_Ico_right ht.2.le)

/-- `∫_0^t y(s) y'(s) ds = y(t)^2 / 2` for a Blasius solution with `d ≥ 1`. -/
theorem IsBlasiusSolIco.integral_self_mul_deriv_eq {d : ℕ} (hd : 1 ≤ d) {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∫ s in (0 : ℝ)..t, y s * iteratedDerivWithin 1 y (Ico 0 T) s = y t ^ 2 / 2 := by
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hc0 := hy.continuousOn.mono hsub
  have hc1 := (hy.continuousOn_iteratedDerivWithin (by omega : 1 ≤ d + 1)).mono hsub
  have heq := integral_hasDerivWithinAt_eq_sub ht.1 ((hc0.pow 2).div_const 2) (hc0.mul hc1)
    fun s hs ↦ by
      have hy0 : HasDerivWithinAt y (iteratedDerivWithin 1 y (Ico 0 T) s) (Ico 0 T) s := by
        simpa [iteratedDerivWithin_zero] using
          hy.hasDerivWithinAt_iteratedDerivWithin (Nat.zero_le d) (hsub (Ico_subset_Icc_self hs))
      refine (((hy0.mono (Ico_subset_Ico_right ht.2.le)).fun_pow 2).div_const 2).congr_deriv ?_
      change 2 * y s ^ (2 - 1) * iteratedDerivWithin 1 y (Ico 0 T) s / 2 =
        y s * iteratedDerivWithin 1 y (Ico 0 T) s; ring
  have hy0 : y 0 = 0 := by simpa [iteratedDerivWithin_zero] using hy.init_lt hd
  change _ = y t ^ 2 / 2 - y 0 ^ 2 / 2 at heq
  rw [hy0] at heq; simp only [zero_pow two_ne_zero, zero_div, sub_zero] at heq; exact heq

end AbsMonAndIBP

/-! ## 5. Dichotomy and the Explicit `d = 1` Benchmark Solution -/
section DichotomyAndBenchmark

/-- Backward integral propagation of a uniform upper bound on `y^(k)` to lower derivatives. -/
theorem IsBlasiusSolIco.iteratedDerivWithin_le_of_bound {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) {k : ℕ} (hk : k ≤ d) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Ico 0 T, iteratedDerivWithin k y (Ico 0 T) t ≤ B) :
    ∀ m ≤ k, ∀ t ∈ Ico 0 T, 0 ≤ iteratedDerivWithin (k - m) y (Ico 0 T) t ∧
      iteratedDerivWithin (k - m) y (Ico 0 T) t ≤ B * (max T 1) ^ m := by
  intro m; induction m with
  | zero =>
    intro _ t ht; refine ⟨?_, by simpa using hbound t ht⟩
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact hy.iteratedDerivWithin_nonneg_of_lt hlt ht
    · exact zero_le_one.trans (hy.one_le_iteratedDerivWithin_last ht)
  | succ m ih =>
    intro hm t ht; have hkm : k - (m + 1) < d := by omega
    have ih' := ih (Nat.le_of_succ_le hm); refine ⟨hy.iteratedDerivWithin_nonneg_of_lt hkm ht, ?_⟩
    have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
    have hc1 := (hy.continuousOn_iteratedDerivWithin
      ((Nat.sub_le k m).trans hk |>.trans (Nat.le_succ d))).mono hsub
    have hint := hy.integral_iteratedDerivWithin_succ hkm.le ht
    rw [show k - (m + 1) + 1 = k - m by omega, hy.init_lt hkm, sub_zero] at hint
    have hle := intervalIntegral.integral_mono_on ht.1 (cont_int ht.1 hc1)
      (intervalIntegrable_const (μ := volume)) fun u hu ↦ (ih' u (hsub hu)).2
    rw [hint] at hle; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    calc iteratedDerivWithin (k - (m + 1)) y (Ico 0 T) t ≤ t * (B * (max T 1) ^ m) := hle
      _ ≤ max T 1 * (B * (max T 1) ^ m) :=
          mul_le_mul_of_nonneg_right (ht.2.le.trans (le_max_left T 1)) (by positivity)
      _ = B * (max T 1) ^ (m + 1) := by rw [pow_succ]; ring

private theorem tendsto_atTop_of_tendsto_norm_vec {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsBlasiusSolIco d T y) (hnorm : Tendsto (fun t ↦ ‖fun i : Fin (d + 1) ↦
      iteratedDerivWithin i.1 y (Ico 0 T) t‖) (𝓝[<] T) atTop) : Tendsto y (𝓝[<] T) atTop := by
  refine tendsto_nhdsLT_atTop_of_monotoneOn hy.monotoneOn ?_; rintro ⟨M, hM⟩
  have hy_le : ∀ t ∈ Ico 0 T, y t ≤ M := fun t ht ↦ hM ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (zero_le_one.trans (by simpa [iteratedDerivWithin_zero] using
        hy.one_le_iteratedDerivWithin_last ⟨le_rfl, hy.pos⟩)).trans (hy_le 0 ⟨le_rfl, hy.pos⟩)
    · exact ((by simpa [iteratedDerivWithin_zero] using
        hy.iteratedDerivWithin_nonneg_of_lt hd ⟨le_rfl, hy.pos⟩) : 0 ≤ y 0).trans
        (hy_le 0 ⟨le_rfl, hy.pos⟩)
  let B : ℝ := Real.exp (M * T)
  have hd_bd : ∀ t ∈ Ico 0 T, iteratedDerivWithin d y (Ico 0 T) t ≤ B := fun t ht ↦ by
    rw [iteratedDerivWithin_blasius_last_eq_exp_integral hy ht, Real.exp_le_exp]
    have hint_le := intervalIntegral.integral_mono_on ht.1
      (cont_int ht.1 (hy.continuousOn.mono (Icc_subset_Ico_right ht.2)))
      (intervalIntegrable_const (μ := volume)) fun s hs ↦ hy_le s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    exact hint_le.trans ((mul_le_mul_of_nonneg_right ht.2.le hM0).trans_eq (mul_comm T M))
  have hbd_rev := hy.iteratedDerivWithin_le_of_bound le_rfl (Real.exp_pos _).le hd_bd
  have hnorm_bd : ∀ t ∈ Ico 0 T,
      ‖fun i : Fin (d + 1) ↦ iteratedDerivWithin i.1 y (Ico 0 T) t‖ ≤ B * (max T 1) ^ d := by
    intro t ht; rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    have hpair := hbd_rev (d - i.1) (Nat.sub_le d i.1) t ht
    rw [show d - (d - i.1) = i.1 by omega] at hpair; rw [Real.norm_of_nonneg hpair.1]
    exact hpair.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_right T 1) (Nat.sub_le d i.1)) (Real.exp_pos _).le)
  rw [Filter.tendsto_atTop] at hnorm
  obtain ⟨t, ht_gt, ht_ico⟩ := ((hnorm (B * (max T 1) ^ d + 1)).and (Ico_mem_nhdsLT hy.pos)).exists
  linarith [hnorm_bd t ht_ico]

/-- **Cauchy–Lipschitz dichotomy**: either a unique global Blasius solution exists on `[0, ∞)`,
or a unique finite maximal horizon `T > 0` and solution `y` on `[0, T)` exist with
`y(t) → ∞` as `t → T⁻`. -/
theorem exists_isBlasiusSolGlobal_or_isMaximalBlasiusSol (d : ℕ) :
    (∃ y : ℝ → ℝ, IsBlasiusSolGlobal d y ∧
      ∀ y' : ℝ → ℝ, IsBlasiusSolGlobal d y' → EqOn y' y (Ici 0)) ∨
    (∃ T > (0 : ℝ), ∃ y : ℝ → ℝ, IsMaximalBlasiusSol d T y ∧ Tendsto y (𝓝[<] T) atTop ∧
      ∀ (T' : ℝ) (y' : ℝ → ℝ), IsBlasiusSolIco d T' y' → T' ≤ T ∧ EqOn y' y (Ico 0 T')) := by
  rcases exists_globalForwardODESol_or_compact_exit isOpen_univ
      (locallyLipschitz_blasiusVF d).locallyLipschitzOn (mem_univ (blasiusInit d)) with
    ⟨Y, hY, _⟩ | ⟨T_max, hT_pos, Y, hS_eq, hY, _, hexit⟩
  · left; obtain ⟨hy, _⟩ := isBlasiusSolGlobal_of_isGlobalForwardODESol hY
    exact ⟨fun t ↦ Y t 0, hy, fun y' hy' ↦ hy'.eqOn hy⟩
  · right; obtain ⟨hy, hy_eq⟩ := isBlasiusSolIco_of_isForwardODESolIco hY
    have hmax : IsMaximalBlasiusSol d T_max (fun t ↦ Y t 0) := by
      refine ⟨hy, ?_⟩; rintro ⟨T', y', hTT', hy'⟩
      have hmem : T_max ∈ forwardExistenceSet (blasiusVF d) univ (blasiusInit d) :=
        mem_forwardExistenceSet_iff.mpr ⟨_, hy'.to_isForwardODESolIco.restrict_Icc hT_pos.le hTT'⟩
      rw [hS_eq] at hmem; exact lt_irrefl T_max hmem.2
    have hnorm := tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)
    have hnorm' : Tendsto (fun t ↦ ‖fun i : Fin (d + 1) ↦
        iteratedDerivWithin i.1 (fun u ↦ Y u 0) (Ico 0 T_max) t‖) (𝓝[<] T_max) atTop := by
      refine hnorm.congr' ?_; filter_upwards [Ico_mem_nhdsLT hT_pos] with t ht
      congr 1; ext i; exact (hy_eq i t ht).symm
    refine ⟨T_max, hT_pos, fun t ↦ Y t 0, hmax, tendsto_atTop_of_tendsto_norm_vec hy hnorm',
      fun T' y' hy' ↦ ?_⟩
    have hle : T' ≤ T_max := by by_contra hlt; exact hmax.2 ⟨T', y', not_le.mp hlt, hy'⟩
    have heq := hy'.eqOn hy; exact ⟨hle, by rwa [min_eq_left hle] at heq⟩

/-- Any maximal Blasius solution `(T, y)` blows up: `y(t) → ∞` as `t → T⁻`. -/
theorem IsMaximalBlasiusSol.tendsto_atTop {d : ℕ} {T : ℝ} {y : ℝ → ℝ}
    (hy : IsMaximalBlasiusSol d T y) : Tendsto y (𝓝[<] T) atTop := by
  rcases exists_isBlasiusSolGlobal_or_isMaximalBlasiusSol d with
    ⟨y_glob, hy_glob, _⟩ | ⟨T', _, y', hy', hlim, _⟩
  · exact False.elim
      (hy.2 ⟨T + 1, y_glob, lt_add_one T, hy_glob.restrict_Ico (by linarith [hy.1.pos])⟩)
  · obtain ⟨rfl, heq⟩ := hy.eq hy'; refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hy.1.pos] with t ht; exact (heq ht).symm

/-- Explicit `d = 1` solution `t ↦ √2 * tan (t / √2)` on `[0, π / √2)`. -/
def blasiusSolOne (t : ℝ) : ℝ := Real.sqrt 2 * Real.tan (t / Real.sqrt 2)
/-- Definitional equation for `ODE.blasiusSolOne`. -/
theorem blasiusSolOne_def : blasiusSolOne = fun t ↦ Real.sqrt 2 * Real.tan (t / Real.sqrt 2) := rfl
@[simp, grind =] theorem blasiusSolOne_apply (t : ℝ) :
    blasiusSolOne t = Real.sqrt 2 * Real.tan (t / Real.sqrt 2) := rfl

private lemma mem_Ioo_pi_div_two_of_mem_Ico {t : ℝ} (ht : t ∈ Ico 0 (Real.pi / Real.sqrt 2)) :
    t / Real.sqrt 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  refine ⟨by have := div_nonneg ht.1 hs.le; linarith [Real.pi_pos], ?_⟩
  have h2 : (Real.pi / 2) * Real.sqrt 2 = Real.pi / Real.sqrt 2 := by
    field_simp [hs.ne']; rw [Real.sq_sqrt zero_le_two]
  rw [div_lt_iff₀ hs, h2]; exact ht.2

/-- `ODE.blasiusSolOne` solves the `d = 1` Blasius Cauchy problem on `[0, π / √2)`. -/
theorem isBlasiusSolIco_one : IsBlasiusSolIco 1 (Real.pi / Real.sqrt 2) blasiusSolOne := by
  let T₁ := Real.pi / Real.sqrt 2; have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hT₁ : 0 < T₁ := div_pos Real.pi_pos hs
  let d1 : ℝ → ℝ := fun t ↦ 1 + Real.tan (t / Real.sqrt 2) ^ 2
  have hd0 : ∀ t ∈ Ico 0 T₁, HasDerivAt blasiusSolOne (d1 t) t := fun t ht ↦ by
    have hmem := mem_Ioo_pi_div_two_of_mem_Ico ht
    have hcos : Real.cos (t / Real.sqrt 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hmem).ne'
    refine (((Real.hasDerivAt_tan_of_mem_Ioo hmem).comp t
      ((hasDerivAt_id' t).div_const _)).const_mul (Real.sqrt 2)).congr_deriv ?_
    dsimp [d1]; rw [one_div, ← Real.inv_one_add_tan_sq hcos, inv_inv]; field_simp [hs.ne']
  have hd1 : ∀ t ∈ Ico 0 T₁, HasDerivAt d1 (blasiusSolOne t * d1 t) t := fun t ht ↦ by
    have hmem := mem_Ioo_pi_div_two_of_mem_Ico ht
    have hcos : Real.cos (t / Real.sqrt 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hmem).ne'
    refine ((((Real.hasDerivAt_tan_of_mem_Ioo hmem).comp t
      ((hasDerivAt_id' t).div_const _)).pow 2).const_add 1).congr_deriv ?_
    dsimp [d1, blasiusSolOne]; rw [one_div, ← Real.inv_one_add_tan_sq hcos, inv_inv]
    field_simp [hs.ne']; rw [Real.sq_sqrt zero_le_two]
  have h1_eq : EqOn (iteratedDerivWithin 1 blasiusSolOne (Ico 0 T₁)) d1 (Ico 0 T₁) := fun t ht ↦ by
    rw [iteratedDerivWithin_one]
    exact (hd0 t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 T₁ t ht)
  refine ⟨hT₁, fun k hk t ht ↦ ?_, fun t ht ↦ ?_, fun k hk ↦ ?_, ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [iteratedDerivWithin_zero]; exact (hd0 t ht).hasDerivWithinAt.differentiableWithinAt
    · exact ((hd1 t ht).hasDerivWithinAt.differentiableWithinAt).congr
        (fun _ hu ↦ h1_eq hu) (h1_eq ht)
  · rw [iteratedDerivWithin_succ]
    rw [((hd1 t ht).hasDerivWithinAt.congr (fun _ hu ↦ h1_eq hu) (h1_eq ht)).derivWithin
      (uniqueDiffOn_Ico 0 T₁ t ht), h1_eq ht]
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simp [iteratedDerivWithin_zero, blasiusSolOne]
  · rw [h1_eq ⟨le_rfl, hT₁⟩]; simp [d1]

/-- **Maximal `d = 1` solution**: `(π / √2, √2 * tan(· / √2))` is maximal for `d = 1`. -/
theorem isMaximalBlasiusSol_one : IsMaximalBlasiusSol 1 (Real.pi / Real.sqrt 2) blasiusSolOne := by
  let T₁ := Real.pi / Real.sqrt 2; have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hT₁ : 0 < T₁ := div_pos Real.pi_pos hs; refine ⟨isBlasiusSolIco_one, ?_⟩
  rintro ⟨T', y', hT₁T', hy'⟩
  have heq : EqOn y' blasiusSolOne (Ico 0 T₁) := by
    have h := hy'.eqOn isBlasiusSolIco_one; rwa [min_eq_right hT₁T'.le] at h
  have hlim_y' : Tendsto y' (𝓝[<] T₁) (𝓝 (y' T₁)) := by
    have hc : ContinuousWithinAt y' (Ico 0 T') T₁ := by
      simpa [iteratedDerivWithin_zero] using
        (hy'.differentiableWithinAt (Nat.zero_le 1) ⟨hT₁.le, hT₁T'⟩).continuousWithinAt
    exact hc.tendsto.mono_left (by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hT₁]
      exact nhdsWithin_mono T₁ fun _ ht ↦ ⟨ht.1.le, ht.2.trans hT₁T'⟩)
  have hdiv : Tendsto (fun t ↦ t / Real.sqrt 2) (𝓝[<] T₁) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : T₁ / Real.sqrt 2 = Real.pi / 2 := by
        dsimp [T₁]; rw [div_div, Real.mul_self_sqrt zero_le_two]
      have h1 : Tendsto (fun t ↦ t / Real.sqrt 2) (𝓝[<] T₁) (𝓝 (T₁ / Real.sqrt 2)) :=
        ((continuous_id.div_const _).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rwa [h0] at h1
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T₁)
      change t / Real.sqrt 2 < Real.pi / 2
      have h2 : (Real.pi / 2) * Real.sqrt 2 = T₁ := by
        dsimp [T₁]; field_simp [hs.ne']; rw [Real.sq_sqrt zero_le_two]
      rw [div_lt_iff₀ hs, h2]; exact ht
  have hlim_top : Tendsto y' (𝓝[<] T₁) atTop :=
    ((Real.tendsto_tan_pi_div_two.comp hdiv).const_mul_atTop hs).congr' <| by
      filter_upwards [Ico_mem_nhdsLT hT₁] with t ht; exact (heq ht).symm
  exact not_tendsto_atTop_of_tendsto_nhds hlim_y' hlim_top

/-- Exact `d = 1` blow-up rate: `(π / √2 - t) * blasiusSolOne t → 2` as `t → (π / √2)⁻`. -/
theorem tendsto_blasiusSolOne_mul_sub :
    Tendsto (fun t ↦ (Real.pi / Real.sqrt 2 - t) * blasiusSolOne t)
      (𝓝[<] (Real.pi / Real.sqrt 2)) (𝓝 2) := by
  let T₁ := Real.pi / Real.sqrt 2; have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hT₁ : 0 < T₁ := div_pos Real.pi_pos hs; let θ : ℝ → ℝ := fun t ↦ (T₁ - t) / Real.sqrt 2
  have hθ_ne : Tendsto θ (𝓝[<] T₁) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun t ↦ (T₁ - t) / Real.sqrt 2) (𝓝 T₁) (𝓝 ((T₁ - T₁) / Real.sqrt 2)) :=
        ((continuous_const.sub continuous_id).div_const (Real.sqrt 2)).tendsto T₁
      rw [sub_self, zero_div] at hc; exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < T₁)
      exact (div_pos (sub_pos.mpr ht) hs).ne'
  have hsin_div := Real.tendsto_sin_div_nhdsNE_zero.comp hθ_ne
  have hcos : Tendsto (fun t ↦ Real.cos (θ t)) (𝓝[<] T₁) (𝓝 1) := by
    simpa [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.tendsto 0).comp (hθ_ne.mono_right nhdsWithin_le_nhds)
  have hlim : Tendsto (fun t ↦ 2 * Real.cos (θ t) * (Real.sin (θ t) / θ t)⁻¹) (𝓝[<] T₁) (𝓝 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hcos).mul (hsin_div.inv₀ one_ne_zero)
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsLT hT₁] with t ht
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hθ_eq : t / Real.sqrt 2 = Real.pi / 2 - θ t := by
    dsimp [θ, T₁]; field_simp [hs.ne']; rw [hsq2]; ring
  have hθ_pos : 0 < θ t := div_pos (sub_pos.mpr ht.2) hs
  have h2T : Real.pi * Real.sqrt 2 = 2 * T₁ := by dsimp [T₁]; field_simp [hs.ne']; rw [hsq2]
  have hsin_pos : 0 < Real.sin (θ t) := Real.sin_pos_of_pos_of_lt_pi hθ_pos
    (by dsimp [θ, T₁]; rw [div_lt_iff₀ hs, h2T]; linarith [ht.1])
  rw [blasiusSolOne_apply, Real.tan_eq_sin_div_cos, hθ_eq, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub]
  have hTsub : T₁ - t = Real.sqrt 2 * θ t := by dsimp [θ]; field_simp [hs.ne']
  change 2 * Real.cos (θ t) * (Real.sin (θ t) / θ t)⁻¹ = (T₁ - t) * (Real.sqrt 2 * _)
  rw [hTsub]; field_simp [hsin_pos.ne', hθ_pos.ne']; rw [hsq2]; ring

end DichotomyAndBenchmark
end Papers.arxiv_2502_15673.ODE
