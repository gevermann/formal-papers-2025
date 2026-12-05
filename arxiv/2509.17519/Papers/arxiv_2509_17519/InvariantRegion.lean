module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruqaya Hussein, Sergey Kryzhevich, Khosro
   Tajbakhsh, "Residual fertility and delay in sterile insect population dynamics",
   arXiv:2509.17519v1, https://arxiv.org/abs/2509.17519. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2509_17519.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Positive Invariance and Globally Attracting Region of the Sterile Insect Model

Formalization of Section 3 positive invariance and attractivity results for the three-dimensional
sterile insect delay differential equation (DDE) model with residual fertility, together with
counterexamples showing failure of invariance and exit across the upper `w`- and `s`-faces of the
box `Ω` stated in the paper when `a ≠ r` and the sharp repaired invariant attracting box.

## Main declarations

* **Nonnegative octant, RFDE carrier bridges, and DDE invariance**:
  `Papers.arxiv_2509_17519.nonnegOctant`,
  `Papers.arxiv_2509_17519.IsSitDdeSolOn`, `Papers.arxiv_2509_17519.IsSitDdeSol`,
  `Papers.arxiv_2509_17519.sitRetardedField_historySegment`,
  `Papers.arxiv_2509_17519.IsSitDdeSol.of_isGlobalRetardedSol`,
  `Papers.arxiv_2509_17519.IsSitDdeSol.isGlobalRetardedSol`,
  `Papers.arxiv_2509_17519.sitField_zero_of_zero`,
  `Papers.arxiv_2509_17519.sitField_one_of_zero`,
  `Papers.arxiv_2509_17519.sitField_two_of_zero`,
  `Papers.arxiv_2509_17519.nonnegOctant_invariant_on`,
  `Papers.arxiv_2509_17519.nonnegOctant_invariant`.
* **Invariant and attracting boxes**: `Papers.arxiv_2509_17519.paperOmega`,
  `Papers.arxiv_2509_17519.wUpper`, `Papers.arxiv_2509_17519.gUpper`,
  `Papers.arxiv_2509_17519.sUpper`, `Papers.arxiv_2509_17519.repairedOmega`,
  `Papers.arxiv_2509_17519.repairedOmega_eq_paperOmega_of_a_eq_r`,
  `Papers.arxiv_2509_17519.paperOmega_subset_repairedOmega`,
  `Papers.arxiv_2509_17519.sitField_zero_le_logistic`,
  `Papers.arxiv_2509_17519.sitField_one_le_riccati`,
  `Papers.arxiv_2509_17519.sitField_two_le_riccati`,
  `Papers.arxiv_2509_17519.repairedOmega_invariant_on`,
  `Papers.arxiv_2509_17519.repairedOmega_invariant`,
  `Papers.arxiv_2509_17519.limsup_w_le`, `Papers.arxiv_2509_17519.limsup_g_le`,
  `Papers.arxiv_2509_17519.limsup_s_le`, `Papers.arxiv_2509_17519.repairedOmega_attracting`,
  and conditional `paperOmega` corollaries.
* **Outward-drift and exit counterexamples**: `Papers.arxiv_2509_17519.paperOmega_not_inward_w`,
  `Papers.arxiv_2509_17519.paperOmega_exit_w`,
  `Papers.arxiv_2509_17519.paperOmega_not_inward_s`,
  `Papers.arxiv_2509_17519.paperOmega_exit_s`.

## Source correspondence

References to Ruqaya Hussein, Sergey Kryzhevich, and Khosro Tajbakhsh, *Residual fertility and
delay in sterile insect population dynamics* (arXiv:2509.17519v1), Section 3:
- Nonnegative octant invariance (lines 118–126): `nonnegOctant`, `nonnegOctant_invariant_on`,
  `nonnegOctant_invariant`.
- Bounding box `Ω` and attractivity estimates (lines 127–148): `paperOmega`, `repairedOmega`,
  `repairedOmega_invariant_on`, `repairedOmega_invariant`, `limsup_w_le`, `limsup_g_le`,
  `limsup_s_le`, `repairedOmega_attracting`, `paperOmega_invariant_on_of_a_eq_r`,
  `paperOmega_attracting_of_a_eq_r`.

## Formalization Notes

In Section 3 of `arXiv:2509.17519v1`, the bounding box `Ω` uses `a / ξ₁` for `w` and
`(r + √(r² + 4 ξ₃ c)) / (2 ξ₃)` for `s` and claims `Ω` is positively invariant and attracting for
all positive parameters. When `r > a`, trajectories in `Ω` can point outward across `w = a / ξ₁`
and exit immediately (`paperOmega_not_inward_w`, `paperOmega_exit_w`); symmetrically when `a > r`,
trajectories can exit across the `s`-upper face (`paperOmega_not_inward_s`, `paperOmega_exit_s`).
Replacing `a` and `r` in those upper bounds by `max a r` defines `repairedOmega`, which is
positively invariant, globally attracting, and coincides with `paperOmega` when `a = r`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2509_17519

noncomputable section

section NonnegOctant

/-- The closed nonnegative octant in `Fin 3 → ℝ`. -/
def nonnegOctant : Set (Fin 3 → ℝ) := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2}

lemma nonnegOctant_def :
    nonnegOctant = {u : Fin 3 → ℝ | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2} := by
  rfl

@[simp, grind =] lemma mem_nonnegOctant (u : Fin 3 → ℝ) :
    u ∈ nonnegOctant ↔ 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := by
  rfl

/-- Componentwise nonnegativity characterization of `nonnegOctant`. -/
lemma mem_nonnegOctant_iff_forall (u : Fin 3 → ℝ) :
    u ∈ nonnegOctant ↔ ∀ i : Fin 3, 0 ≤ u i := by
  rw [mem_nonnegOctant]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- The nonnegative octant is closed in `Fin 3 → ℝ`. -/
lemma isClosed_nonnegOctant : IsClosed nonnegOctant := by
  have heq : nonnegOctant = ((fun u : Fin 3 → ℝ ↦ u 0) ⁻¹' Ici 0 ∩
      (fun u ↦ u 1) ⁻¹' Ici 0) ∩ (fun u ↦ u 2) ⁻¹' Ici 0 := by
    ext u; simp [and_assoc]
  rw [heq]
  exact ((isClosed_Ici.preimage (continuous_apply 0)).inter
    (isClosed_Ici.preimage (continuous_apply 1))).inter (isClosed_Ici.preimage (continuous_apply 2))

/-- Classical finite-horizon DDE solution on `[-τ, T]` satisfying
`x'(t) = sitField p (x t) (x (t - τ))` on `(0, T)`. -/
def IsSitDdeSolOn (p : Parameters) (τ T : ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn x (Icc (-τ) T) ∧ ∀ t ∈ Ioo 0 T, HasDerivAt x (sitField p (x t) (x (t - τ))) t

lemma isSitDdeSolOn_def (p : Parameters) (τ T : ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsSitDdeSolOn p τ T x = (ContinuousOn x (Icc (-τ) T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt x (sitField p (x t) (x (t - τ))) t) := by
  rfl

@[simp, grind =] lemma isSitDdeSolOn_iff (p : Parameters) (τ T : ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsSitDdeSolOn p τ T x ↔ ContinuousOn x (Icc (-τ) T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt x (sitField p (x t) (x (t - τ))) t := by
  rfl

/-- Classical global forward DDE solution on `[-τ, ∞)`. -/
def IsSitDdeSol (p : Parameters) (τ : ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn x (Ici (-τ)) ∧ ∀ t ∈ Ioi 0, HasDerivAt x (sitField p (x t) (x (t - τ))) t

lemma isSitDdeSol_def (p : Parameters) (τ : ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsSitDdeSol p τ x = (ContinuousOn x (Ici (-τ)) ∧
      ∀ t ∈ Ioi 0, HasDerivAt x (sitField p (x t) (x (t - τ))) t) := by
  rfl

@[simp, grind =] lemma isSitDdeSol_iff (p : Parameters) (τ : ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsSitDdeSol p τ x ↔ ContinuousOn x (Ici (-τ)) ∧
      ∀ t ∈ Ioi 0, HasDerivAt x (sitField p (x t) (x (t - τ))) t := by
  rfl

/-- Restriction of a global DDE solution to any finite horizon `[-τ, T]`. -/
lemma IsSitDdeSol.isSitDdeSolOn {p : Parameters} {τ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSol p τ x) (T : ℝ) : IsSitDdeSolOn p τ T x :=
  ⟨hx.1.mono Icc_subset_Ici_self, fun t ht ↦ hx.2 t ht.1⟩

/-- Evaluation of `sitRetardedField` on `ODE.historySegment x t` recovers `sitField` at
`(x t, x (t - τ))`. -/
@[grind =] lemma sitRetardedField_historySegment (p : Parameters) (τ : ℝ)
    (x : ℝ → Fin 3 → ℝ) (t : ℝ) :
    sitRetardedField p τ (ODE.historySegment x t) = sitField p (x t) (x (t - τ)) := by
  simp [sub_eq_add_neg]

/-- Every `ODE.IsGlobalRetardedSol` of `sitRetardedField p τ` defines a classical global DDE
solution `IsSitDdeSol p τ x`. -/
theorem IsSitDdeSol.of_isGlobalRetardedSol {p : Parameters} {τ : ℝ} {φ x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalRetardedSol τ (sitRetardedField p τ) φ x) : IsSitDdeSol p τ x := by
  refine ⟨hx.2.1, fun t ht ↦ ?_⟩
  have hd := (hx.2.2 t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)
  rwa [sitRetardedField_historySegment] at hd

/-- Every `IsSitDdeSol p τ x` that is right-differentiable at `t = 0` defines an
`ODE.IsGlobalRetardedSol` of `sitRetardedField p τ`. -/
theorem IsSitDdeSol.isGlobalRetardedSol {p : Parameters} {τ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSol p τ x) (h0 : HasDerivWithinAt x (sitField p (x 0) (x (-τ))) (Ici 0) 0) :
    ODE.IsGlobalRetardedSol τ (sitRetardedField p τ) x x := by
  refine ⟨eqOn_refl x _, hx.1, fun t ht ↦ ?_⟩
  rw [sitRetardedField_historySegment]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [zero_sub] using h0
  · exact (hx.2 t ht_pos).hasDerivWithinAt

/-- On the wild-population boundary `u 0 = 0`, the wild component of `sitField` vanishes. -/
theorem sitField_zero_of_zero (p : Parameters) {u v : Fin 3 → ℝ} (hu0 : u 0 = 0) :
    sitField p u v 0 = 0 := by simp [hu0]

/-- On `u 1 = 0`, the sterile component of `sitField` equals `p.b * u 0 / (1 + u 0)`. -/
theorem sitField_one_of_zero (p : Parameters) {u v : Fin 3 → ℝ} (hu1 : u 1 = 0) :
    sitField p u v 1 = p.b * u 0 / (1 + u 0) := by simp [hu1]

/-- Nonnegativity of `sitField p u v 1` at `u 1 = 0` when `0 ≤ u 0` and `0 ≤ p.b`. -/
theorem sitField_one_nonneg_of_zero (p : Parameters) {u v : Fin 3 → ℝ}
    (hb : 0 ≤ p.b) (hu0 : 0 ≤ u 0) (hu1 : u 1 = 0) : 0 ≤ sitField p u v 1 := by
  rw [sitField_one_of_zero p hu1]; positivity

/-- Strict positivity of `sitField p u v 1` at `u 1 = 0` when `0 < u 0` and `0 < p.b`. -/
theorem sitField_one_pos_of_zero (p : Parameters) {u v : Fin 3 → ℝ}
    (hb : 0 < p.b) (hu0 : 0 < u 0) (hu1 : u 1 = 0) : 0 < sitField p u v 1 := by
  rw [sitField_one_of_zero p hu1]; positivity

/-- On `u 2 = 0`, the non-sterile component of `sitField` equals `p.c * u 0 / (1 + u 0)`. -/
theorem sitField_two_of_zero (p : Parameters) {u v : Fin 3 → ℝ} (hu2 : u 2 = 0) :
    sitField p u v 2 = p.c * u 0 / (1 + u 0) := by simp [hu2]

/-- Nonnegativity of `sitField p u v 2` at `u 2 = 0` when `0 ≤ u 0` and `0 ≤ p.c`. -/
theorem sitField_two_nonneg_of_zero (p : Parameters) {u v : Fin 3 → ℝ}
    (hc : 0 ≤ p.c) (hu0 : 0 ≤ u 0) (hu2 : u 2 = 0) : 0 ≤ sitField p u v 2 := by
  rw [sitField_two_of_zero p hu2]; positivity

/-- Strict positivity of `sitField p u v 2` at `u 2 = 0` when `0 < u 0` and `0 < p.c`. -/
theorem sitField_two_pos_of_zero (p : Parameters) {u v : Fin 3 → ℝ}
    (hc : 0 < p.c) (hu0 : 0 < u 0) (hu2 : u 2 = 0) : 0 < sitField p u v 2 := by
  rw [sitField_two_of_zero p hu2]; positivity

private lemma nonneg_on_Icc_of_deriv_add_mul_nonneg {a b : ℝ}
    {f f' : ℝ → ℝ} (q : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ f' t + q t * f t) (ha : 0 ≤ f a) :
    ∀ t ∈ Icc a b, 0 ≤ f t := fun _ ht ↦
  le_trans (mul_nonneg ha (Real.exp_pos _).le) <|
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
      (hf.mono (Icc_subset_Icc_right ht.2))
      (hq.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
      ((hq.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (fun u hu ↦ hf' u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩)
      (fun u hu ↦ hineq u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩)

private lemma continuousOn_coord {x : ℝ → Fin 3 → ℝ} {a b : ℝ} (hx : ContinuousOn x (Icc a b))
    (i : Fin 3) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
  (continuous_apply i).comp_continuousOn hx

private lemma continuousOn_delay_coord {x : ℝ → Fin 3 → ℝ} {τ a b c d : ℝ}
    (hx : ContinuousOn x (Icc c d)) (hca : c ≤ a - τ) (hbd : b - τ ≤ d) (i : Fin 3) :
    ContinuousOn (fun t ↦ x (t - τ) i) (Icc a b) :=
  (continuousOn_coord hx i).comp (continuous_id.sub continuous_const).continuousOn
    (fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Positive invariance of `nonnegOctant` on `[0, T]` for every classical DDE solution with
nonnegative initial history on `[-τ, 0]`. -/
theorem nonnegOctant_invariant_on {p : Parameters} (hp : p.IsPositive)
    {τ T : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSolOn p τ T x) (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    ∀ t ∈ Icc 0 T, x t ∈ nonnegOctant := by
  by_contra hcon; push Not at hcon; rcases hcon with ⟨t₁, ht₁, hxt₁⟩
  let S : Set ℝ := {t ∈ Icc 0 T | x t ∉ nonnegOctant}
  have hS_ne : S.Nonempty := ⟨t₁, ht₁, hxt₁⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have ht₀_le_T : t₀ ≤ T := (csInf_le hS_bdd ⟨ht₁, hxt₁⟩).trans ht₁.2
  have h_before : ∀ t ∈ Ico 0 t₀, x t ∈ nonnegOctant := fun t ht ↦ by
    by_contra hnt
    exact absurd (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_le_T⟩, hnt⟩) (not_le_of_gt ht.2)
  have hxt₀ : x t₀ ∈ nonnegOctant := by
    by_cases ht₀_zero : t₀ = 0
    · exact ht₀_zero ▸ hinit 0 ⟨neg_nonpos.mpr hτ, le_refl 0⟩
    · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀_zero)
      refine (mem_nonnegOctant_iff_forall (x t₀)).mpr fun i ↦ ?_
      by_contra hneg; push Not at hneg
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (continuousOn_coord hx.1 i) t₀
        ⟨by linarith, ht₀_le_T⟩ (-x t₀ i / 2) (by linarith)
      let s : ℝ := max (t₀ / 2) (t₀ - δ / 2)
      have hs_Ico : s ∈ Ico 0 t₀ := ⟨by positivity, max_lt (half_lt_self ht₀_pos) (by linarith)⟩
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_Ico.2)]
        linarith [le_max_right (t₀ / 2) (t₀ - δ / 2)]
      have hm := hδ s ⟨by linarith [hs_Ico.1], hs_Ico.2.le.trans ht₀_le_T⟩ hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hm
      linarith [(mem_nonnegOctant_iff_forall (x s)).mp (h_before s hs_Ico) i, hm.1]
  have hx_delay_t₀ : x (t₀ - τ) ∈ nonnegOctant := by
    by_cases hdel : t₀ - τ ≤ 0
    · exact hinit (t₀ - τ) ⟨by linarith, hdel⟩
    · by_cases hτ0 : τ = 0
      · simpa [hτ0] using hxt₀
      · exact h_before (t₀ - τ) ⟨by linarith, by linarith [lt_of_le_of_ne hτ (Ne.symm hτ0)]⟩
  have ht₀_lt_T : t₀ < T := by
    refine lt_of_le_of_ne ht₀_le_T fun heq ↦ ?_
    exact hxt₁ ((le_antisymm (by linarith [ht₁.2, heq]) (csInf_le hS_bdd ⟨ht₁, hxt₁⟩)) ▸ hxt₀)
  let D₁ : ℝ → ℝ := fun t ↦ 1 + x t 0
  let D₂ : ℝ → ℝ := fun t ↦ 1 + x t 0 + x t 1 + x (t - τ) 2
  let D₃ : ℝ → ℝ := fun t ↦ 1 + x (t - τ) 0 + x t 1 + x t 2
  have hc : ∀ i, ContinuousOn (fun t ↦ x t i) (Icc t₀ T) := fun i ↦
    (continuousOn_coord hx.1 i).mono (Icc_subset_Icc_left (by linarith))
  have hcd : ∀ i, ContinuousOn (fun t ↦ x (t - τ) i) (Icc t₀ T) := fun i ↦
    continuousOn_delay_coord hx.1 (by linarith) (by linarith) i
  have hD₁_cont : ContinuousOn D₁ (Icc t₀ T) := continuousOn_const.add (hc 0)
  have hD₂_cont : ContinuousOn D₂ (Icc t₀ T) :=
    ((continuousOn_const.add (hc 0)).add (hc 1)).add (hcd 2)
  have hD₃_cont : ContinuousOn D₃ (Icc t₀ T) :=
    ((continuousOn_const.add (hcd 0)).add (hc 1)).add (hc 2)
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀_lt_T.le
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hD₁_cont t₀ ht₀_mem (1 / 2) (by norm_num)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hD₂_cont t₀ ht₀_mem (1 / 2) (by norm_num)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousOn_iff.mp hD₃_cont t₀ ht₀_mem (1 / 2) (by norm_num)
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  let b : ℝ := min T (t₀ + δ / 2)
  have ht₀_lt_b : t₀ < b := lt_min ht₀_lt_T (by linarith)
  have hb_le_T : b ≤ T := min_le_left _ _
  have hsub_T : Icc t₀ b ⊆ Icc t₀ T := Icc_subset_Icc_right hb_le_T
  have hD_pos : ∀ t ∈ Icc t₀ b, 0 < D₁ t ∧ 0 < D₂ t ∧ 0 < D₃ t := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right T (t₀ + δ / 2)]
    have hm1 := hδ₁ t (hsub_T ht) (hdist.trans_le (min_le_left _ _))
    have hm2 := hδ₂ t (hsub_T ht) (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hm3 := hδ₃ t (hsub_T ht) (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, abs_sub_lt_iff] at hm1 hm2 hm3
    rw [mem_nonnegOctant] at hxt₀ hx_delay_t₀
    have h10 : 1 ≤ D₁ t₀ := by dsimp [D₁]; linarith [hxt₀.1]
    have h20 : 1 ≤ D₂ t₀ := by dsimp [D₂]; linarith [hxt₀.1, hxt₀.2.1, hx_delay_t₀.2.2]
    have h30 : 1 ≤ D₃ t₀ := by dsimp [D₃]; linarith [hx_delay_t₀.1, hxt₀.2.1, hxt₀.2.2]
    exact ⟨by linarith [hm1.2], by linarith [hm2.2], by linarith [hm3.2]⟩
  have hderiv : ∀ t ∈ Ioo t₀ b, ∀ i : Fin 3,
      HasDerivAt (fun s ↦ x s i) (sitField p (x t) (x (t - τ)) i) t := fun t ht i ↦
    hasDerivAt_pi.mp (hx.2 t ⟨lt_of_le_of_lt ht₀_nonneg ht.1, lt_of_lt_of_le ht.2 hb_le_T⟩) i
  rw [mem_nonnegOctant] at hxt₀
  have hw_nonneg : ∀ t ∈ Icc t₀ b, 0 ≤ x t 0 := by
    let q : ℝ → ℝ := fun t ↦
      -((p.a * x t 0 + p.r * x (t - τ) 2) / D₂ t - p.ξ₁ * (x t 0 + x t 1 + x (t - τ) 2))
    refine nonneg_on_Icc_of_deriv_add_mul_nonneg q ((hc 0).mono hsub_T) ?_
      (fun t ht ↦ hderiv t ht 0) (fun t _ ↦ ?_) hxt₀.1
    · exact ContinuousOn.neg (((((continuousOn_const.mul ((hc 0).mono hsub_T)).add
        (continuousOn_const.mul ((hcd 2).mono hsub_T))).div (hD₂_cont.mono hsub_T)
        fun t ht ↦ (hD_pos t ht).2.1.ne').sub
        (continuousOn_const.mul ((((hc 0).mono hsub_T).add ((hc 1).mono hsub_T)).add
          ((hcd 2).mono hsub_T)))))
    · rw [sitField_zero]; dsimp [q, D₂]; linarith
  have hg_nonneg : ∀ t ∈ Icc t₀ b, 0 ≤ x t 1 := by
    let q : ℝ → ℝ := fun t ↦ p.ξ₂ * (x t 0 + x t 1 + x t 2)
    refine nonneg_on_Icc_of_deriv_add_mul_nonneg q ((hc 1).mono hsub_T)
      (continuousOn_const.mul ((((hc 0).mono hsub_T).add ((hc 1).mono hsub_T)).add
        ((hc 2).mono hsub_T))) (fun t ht ↦ hderiv t ht 1) (fun t ht ↦ ?_) hxt₀.2.1
    have hden : 0 < 1 + x t 0 := (hD_pos t (Ioo_subset_Icc_self ht)).1
    have hw : 0 ≤ x t 0 := hw_nonneg t (Ioo_subset_Icc_self ht)
    rw [sitField_one]; dsimp [q]; rw [sub_add_cancel]
    exact div_nonneg (mul_nonneg hp.b_pos.le hw) hden.le
  have hs_nonneg : ∀ t ∈ Icc t₀ b, 0 ≤ x t 2 := by
    let q : ℝ → ℝ := fun t ↦
      -((p.r * x t 2 + p.a * x (t - τ) 0) / D₃ t - p.ξ₃ * (x (t - τ) 0 + x t 1 + x t 2))
    refine nonneg_on_Icc_of_deriv_add_mul_nonneg q ((hc 2).mono hsub_T) ?_
      (fun t ht ↦ hderiv t ht 2) (fun t ht ↦ ?_) hxt₀.2.2
    · exact ContinuousOn.neg (((((continuousOn_const.mul ((hc 2).mono hsub_T)).add
        (continuousOn_const.mul ((hcd 0).mono hsub_T))).div (hD₃_cont.mono hsub_T)
        fun t ht ↦ (hD_pos t ht).2.2.ne').sub
        (continuousOn_const.mul ((((hcd 0).mono hsub_T).add ((hc 1).mono hsub_T)).add
          ((hc 2).mono hsub_T)))))
    · have hden : 0 < 1 + x t 0 := (hD_pos t (Ioo_subset_Icc_self ht)).1
      have hw : 0 ≤ x t 0 := hw_nonneg t (Ioo_subset_Icc_self ht)
      rw [sitField_two]; dsimp [q, D₃]
      have hcalc : p.c * x t 0 / (1 + x t 0) +
          ((p.r * x t 2 + p.a * x (t - τ) 0) / (1 + x (t - τ) 0 + x t 1 + x t 2) -
            p.ξ₃ * (x (t - τ) 0 + x t 1 + x t 2)) * x t 2 +
          -((p.r * x t 2 + p.a * x (t - τ) 0) / (1 + x (t - τ) 0 + x t 1 + x t 2) -
            p.ξ₃ * (x (t - τ) 0 + x t 1 + x t 2)) * x t 2 =
          p.c * x t 0 / (1 + x t 0) := by
        ring
      rw [hcalc]
      exact div_nonneg (mul_nonneg hp.c_pos.le hw) hden.le
  have hb_le_S : b ≤ t₀ := le_csInf hS_ne fun t ht ↦ by
    by_contra hlt
    have hle : t ≤ b := (not_le.mp hlt).le
    by_cases hpre : t < t₀
    · exact ht.2 (h_before t ⟨ht.1.1, hpre⟩)
    · have hge : t₀ ≤ t := le_of_not_gt hpre
      exact ht.2 ((mem_nonnegOctant (x t)).mpr
        ⟨hw_nonneg t ⟨hge, hle⟩, hg_nonneg t ⟨hge, hle⟩, hs_nonneg t ⟨hge, hle⟩⟩)
  exact absurd hb_le_S (not_le_of_gt ht₀_lt_b)

/-- Positive invariance of `nonnegOctant` on `[0, ∞)` for every global classical DDE solution with
nonnegative initial history on `[-τ, 0]`. -/
theorem nonnegOctant_invariant {p : Parameters} (hp : p.IsPositive)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSol p τ x) (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    ∀ t ∈ Ici 0, x t ∈ nonnegOctant := fun t ht ↦
  nonnegOctant_invariant_on hp hτ (hx.isSitDdeSolOn t) hinit t ⟨ht, le_refl t⟩

end NonnegOctant

section InvariantAndAttractingBoxes

/-- The bounding box `Ω` written in Section 3 of the source paper. -/
def paperOmega (p : Parameters) : Set (Fin 3 → ℝ) :=
  {u | (0 ≤ u 0 ∧ u 0 ≤ p.a / p.ξ₁) ∧
    (0 ≤ u 1 ∧ u 1 ≤ Real.sqrt (p.b / p.ξ₂)) ∧
    (0 ≤ u 2 ∧ u 2 ≤ (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃))}

lemma paperOmega_def (p : Parameters) :
    paperOmega p = {u : Fin 3 → ℝ | (0 ≤ u 0 ∧ u 0 ≤ p.a / p.ξ₁) ∧
      (0 ≤ u 1 ∧ u 1 ≤ Real.sqrt (p.b / p.ξ₂)) ∧
      (0 ≤ u 2 ∧ u 2 ≤ (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃))} := by
  rfl

@[simp, grind =]
lemma mem_paperOmega (p : Parameters) (u : Fin 3 → ℝ) :
    u ∈ paperOmega p ↔ (0 ≤ u 0 ∧ u 0 ≤ p.a / p.ξ₁) ∧
      (0 ≤ u 1 ∧ u 1 ≤ Real.sqrt (p.b / p.ξ₂)) ∧
      (0 ≤ u 2 ∧ u 2 ≤ (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃)) := by
  rfl

/-- Every point of `paperOmega p` lies in `nonnegOctant`. -/
lemma paperOmega_subset_nonnegOctant (p : Parameters) : paperOmega p ⊆ nonnegOctant :=
  fun _ hu ↦ by rw [mem_paperOmega] at hu; rw [mem_nonnegOctant]; exact ⟨hu.1.1, hu.2.1.1, hu.2.2.1⟩

/-- Sharp upper bound `max a r / ξ₁` on the wild population `w`. -/
def wUpper (p : Parameters) : ℝ := max p.a p.r / p.ξ₁

lemma wUpper_def (p : Parameters) : wUpper p = max p.a p.r / p.ξ₁ := by rfl

/-- Strict positivity of `wUpper` under `Parameters.IsPositive`. -/
lemma wUpper_pos {p : Parameters} (hp : p.IsPositive) : 0 < wUpper p := by
  rw [wUpper_def]; exact div_pos (lt_max_of_lt_left hp.a_pos) hp.ξ₁_pos

/-- Sharp upper bound `√(b / ξ₂)` on the sterile population `g`. -/
def gUpper (p : Parameters) : ℝ := Real.sqrt (p.b / p.ξ₂)

lemma gUpper_def (p : Parameters) : gUpper p = Real.sqrt (p.b / p.ξ₂) := by rfl

/-- Strict positivity of `gUpper` under `Parameters.IsPositive`. -/
lemma gUpper_pos {p : Parameters} (hp : p.IsPositive) : 0 < gUpper p := by
  rw [gUpper_def]; exact Real.sqrt_pos.mpr (div_pos hp.b_pos hp.ξ₂_pos)

/-- Sharp upper bound `(max a r + √((max a r)^2 + 4 ξ₃ c)) / (2 ξ₃)` on `s`. -/
def sUpper (p : Parameters) : ℝ :=
  (max p.a p.r + Real.sqrt ((max p.a p.r) ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃)

lemma sUpper_def (p : Parameters) :
    sUpper p =
      (max p.a p.r + Real.sqrt ((max p.a p.r) ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) := by
  rfl

/-- Strict positivity of `sUpper` under `Parameters.IsPositive`. -/
lemma sUpper_pos {p : Parameters} (hp : p.IsPositive) : 0 < sUpper p := by
  have hM : 0 < max p.a p.r := lt_max_of_lt_left hp.a_pos
  have hsq : 0 ≤ Real.sqrt ((max p.a p.r) ^ 2 + 4 * p.ξ₃ * p.c) := Real.sqrt_nonneg _
  rw [sUpper_def]; exact div_pos (by linarith) (by linarith [hp.ξ₃_pos])

/-- Sharp repaired positively invariant and globally attracting box replacing `a` and `r` in the
`w` and `s` bounds by `max p.a p.r`. -/
def repairedOmega (p : Parameters) : Set (Fin 3 → ℝ) :=
  {u | (0 ≤ u 0 ∧ u 0 ≤ wUpper p) ∧ (0 ≤ u 1 ∧ u 1 ≤ gUpper p) ∧ (0 ≤ u 2 ∧ u 2 ≤ sUpper p)}

lemma repairedOmega_def (p : Parameters) :
    repairedOmega p =
      {u : Fin 3 → ℝ |
        (0 ≤ u 0 ∧ u 0 ≤ wUpper p) ∧ (0 ≤ u 1 ∧ u 1 ≤ gUpper p) ∧ (0 ≤ u 2 ∧ u 2 ≤ sUpper p)} := by
  rfl

@[simp, grind =]
lemma mem_repairedOmega (p : Parameters) (u : Fin 3 → ℝ) :
    u ∈ repairedOmega p ↔
      (0 ≤ u 0 ∧ u 0 ≤ wUpper p) ∧ (0 ≤ u 1 ∧ u 1 ≤ gUpper p) ∧ (0 ≤ u 2 ∧ u 2 ≤ sUpper p) := by
  rfl

/-- Every point of `repairedOmega p` lies in `nonnegOctant`. -/
lemma repairedOmega_subset_nonnegOctant (p : Parameters) : repairedOmega p ⊆ nonnegOctant :=
  fun _ hu ↦ by
    rw [mem_repairedOmega] at hu; rw [mem_nonnegOctant]; exact ⟨hu.1.1, hu.2.1.1, hu.2.2.1⟩

/-- When `p.a = p.r`, the sharp repaired box coincides with `paperOmega p`. -/
theorem repairedOmega_eq_paperOmega_of_a_eq_r {p : Parameters} (har : p.a = p.r) :
    repairedOmega p = paperOmega p := by
  ext u; simp [repairedOmega_def, paperOmega_def, wUpper_def, gUpper_def, sUpper_def, har]

/-- For positive parameters, `paperOmega p` is always contained in `repairedOmega p`. -/
theorem paperOmega_subset_repairedOmega {p : Parameters} (hp : p.IsPositive) :
    paperOmega p ⊆ repairedOmega p := fun _ hu ↦ by
  rw [mem_paperOmega] at hu; rw [mem_repairedOmega]
  refine ⟨⟨hu.1.1, hu.1.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) hp.ξ₁_pos.le)⟩,
    ⟨hu.2.1.1, hu.2.1.2⟩, ⟨hu.2.2.1, hu.2.2.2.trans ?_⟩⟩
  refine div_le_div_of_nonneg_right (add_le_add (le_max_right _ _) ?_) (by linarith [hp.ξ₃_pos])
  refine Real.sqrt_le_sqrt ?_
  have hr : p.r ≤ max p.a p.r := le_max_right p.a p.r
  nlinarith [hp.r_pos]

/-- Logistic upper differential inequality for the wild population on `nonnegOctant`. -/
theorem sitField_zero_le_logistic {p : Parameters} (hp : p.IsPositive) {u v : Fin 3 → ℝ}
    (hu : u ∈ nonnegOctant) (hv : v ∈ nonnegOctant) :
    sitField p u v 0 ≤ (max p.a p.r - p.ξ₁ * u 0) * u 0 := by
  rw [mem_nonnegOctant] at hu hv
  let M : ℝ := max p.a p.r
  have hM : 0 ≤ M := le_trans hp.a_pos.le (le_max_left _ _)
  have hden : 0 < 1 + u 0 + u 1 + v 2 := by linarith [hu.1, hu.2.1, hv.2.2]
  have hfrac : (p.a * u 0 + p.r * v 2) / (1 + u 0 + u 1 + v 2) ≤ M := by
    rw [div_le_iff₀ hden]
    have hnum : p.a * u 0 + p.r * v 2 ≤ M * u 0 + M * v 2 :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.1)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hv.2.2)
    nlinarith [hu.2.1]
  have hdeath : -p.ξ₁ * (u 0 + u 1 + v 2) ≤ -p.ξ₁ * u 0 := by nlinarith [hp.ξ₁_pos, hu.2.1, hv.2.2]
  rw [sitField_zero]
  exact mul_le_mul_of_nonneg_right (by linarith) hu.1

/-- Riccati upper differential inequality for the sterile population on `nonnegOctant`. -/
theorem sitField_one_le_riccati {p : Parameters} (hp : p.IsPositive) {u v : Fin 3 → ℝ}
    (hu : u ∈ nonnegOctant) : sitField p u v 1 ≤ p.b - p.ξ₂ * u 1 ^ 2 := by
  rw [mem_nonnegOctant] at hu
  have hden : 0 < 1 + u 0 := by linarith [hu.1]
  have hfrac : p.b * u 0 / (1 + u 0) ≤ p.b := by rw [div_le_iff₀ hden]; nlinarith [hp.b_pos]
  have hsum : u 1 ≤ u 0 + u 1 + u 2 := by linarith [hu.1, hu.2.2]
  have hdeath : p.ξ₂ * u 1 ^ 2 ≤ p.ξ₂ * (u 0 + u 1 + u 2) * u 1 := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hu.2.1) hp.ξ₂_pos.le
  rw [sitField_one]; linarith

/-- Riccati upper differential inequality for the non-sterile population on `nonnegOctant`. -/
theorem sitField_two_le_riccati {p : Parameters} (hp : p.IsPositive) {u v : Fin 3 → ℝ}
    (hu : u ∈ nonnegOctant) (hv : v ∈ nonnegOctant) :
    sitField p u v 2 ≤ p.c + (max p.a p.r - p.ξ₃ * u 2) * u 2 := by
  rw [mem_nonnegOctant] at hu hv
  let M : ℝ := max p.a p.r
  have hM : 0 ≤ M := le_trans hp.a_pos.le (le_max_left _ _)
  have hden1 : 0 < 1 + u 0 := by linarith [hu.1]
  have hfrac1 : p.c * u 0 / (1 + u 0) ≤ p.c := by rw [div_le_iff₀ hden1]; nlinarith [hp.c_pos]
  have hden2 : 0 < 1 + v 0 + u 1 + u 2 := by linarith [hv.1, hu.2.1, hu.2.2]
  have hfrac2 : (p.r * u 2 + p.a * v 0) / (1 + v 0 + u 1 + u 2) ≤ M := by
    rw [div_le_iff₀ hden2]
    have hnum : p.r * u 2 + p.a * v 0 ≤ M * u 2 + M * v 0 :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.2.2)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hv.1)
    nlinarith [hu.2.1]
  have hdeath : -p.ξ₃ * (v 0 + u 1 + u 2) ≤ -p.ξ₃ * u 2 := by nlinarith [hp.ξ₃_pos, hv.1, hu.2.1]
  rw [sitField_two]
  have hmul : ((p.r * u 2 + p.a * v 0) / (1 + v 0 + u 1 + u 2) - p.ξ₃ * (v 0 + u 1 + u 2)) * u 2 ≤
      (M - p.ξ₃ * u 2) * u 2 := mul_le_mul_of_nonneg_right (by linarith) hu.2.2
  linarith

private lemma logistic_drift_bound {p : Parameters} (hp : p.IsPositive)
    {ε y : ℝ} (hε : 0 ≤ ε) (hy : wUpper p + ε ≤ y) :
    (max p.a p.r - p.ξ₁ * y) * y ≤ -p.ξ₁ * ε * (wUpper p + ε) := by
  have hM : max p.a p.r = p.ξ₁ * wUpper p := by rw [wUpper_def, mul_div_cancel₀ _ hp.ξ₁_pos.ne']
  have h1 : max p.a p.r - p.ξ₁ * y ≤ -p.ξ₁ * ε := by
    rw [hM]; nlinarith [hp.ξ₁_pos]
  have hy_nn : 0 ≤ y := by linarith [wUpper_pos hp]
  calc (max p.a p.r - p.ξ₁ * y) * y ≤ (-p.ξ₁ * ε) * y := mul_le_mul_of_nonneg_right h1 hy_nn
    _ ≤ -p.ξ₁ * ε * (wUpper p + ε) := by
        have hneg : -p.ξ₁ * ε ≤ 0 := by nlinarith [hp.ξ₁_pos]
        exact mul_le_mul_of_nonpos_left hy hneg

private lemma g_riccati_drift_bound {p : Parameters} (hp : p.IsPositive)
    {ε y : ℝ} (hε : 0 ≤ ε) (hy : gUpper p + ε ≤ y) :
    p.b - p.ξ₂ * y ^ 2 ≤ -p.ξ₂ * ε * (2 * gUpper p + ε) := by
  have hb : p.b = p.ξ₂ * gUpper p ^ 2 := by
    rw [gUpper_def, Real.sq_sqrt (div_pos hp.b_pos hp.ξ₂_pos).le, mul_div_cancel₀ _ hp.ξ₂_pos.ne']
  have hg : 0 ≤ gUpper p := (gUpper_pos hp).le
  have h1 : ε * (2 * gUpper p + ε) ≤ y ^ 2 - gUpper p ^ 2 := by
    calc ε * (2 * gUpper p + ε) ≤ (y - gUpper p) * (y + gUpper p) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = y ^ 2 - gUpper p ^ 2 := by ring
  rw [hb]; nlinarith [hp.ξ₂_pos]

private lemma s_riccati_drift_bound {p : Parameters} (hp : p.IsPositive)
    {ε y : ℝ} (hε : 0 ≤ ε) (hy : sUpper p + ε ≤ y) :
    p.c + (max p.a p.r - p.ξ₃ * y) * y ≤
      -ε * Real.sqrt ((max p.a p.r) ^ 2 + 4 * p.ξ₃ * p.c) := by
  set M : ℝ := max p.a p.r
  set R : ℝ := Real.sqrt (M ^ 2 + 4 * p.ξ₃ * p.c)
  have hrad : 0 ≤ M ^ 2 + 4 * p.ξ₃ * p.c := by nlinarith [sq_nonneg M, hp.ξ₃_pos, hp.c_pos]
  have hRsq : R ^ 2 = M ^ 2 + 4 * p.ξ₃ * p.c := Real.sq_sqrt hrad
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg M, hp.ξ₃_pos, hp.c_pos])
  have hs_def : sUpper p = (M + R) / (2 * p.ξ₃) := sUpper_def p
  have hfact : p.c + (M - p.ξ₃ * y) * y =
      -p.ξ₃ * (y - sUpper p) * (y - (M - R) / (2 * p.ξ₃)) := by
    rw [hs_def]; field_simp [hp.ξ₃_pos.ne']; nlinarith [hRsq]
  have hsub2 : R / p.ξ₃ ≤ y - (M - R) / (2 * p.ξ₃) := by
    have hdiff : sUpper p - (M - R) / (2 * p.ξ₃) = R / p.ξ₃ := by
      rw [hs_def]; field_simp [hp.ξ₃_pos.ne']; ring
    linarith
  have hmul : ε * (R / p.ξ₃) ≤ (y - sUpper p) * (y - (M - R) / (2 * p.ξ₃)) :=
    mul_le_mul (by linarith) hsub2 (div_nonneg hRpos.le hp.ξ₃_pos.le) (by linarith)
  rw [hfact]
  have hfin : -p.ξ₃ * ((y - sUpper p) * (y - (M - R) / (2 * p.ξ₃))) ≤
      -p.ξ₃ * (ε * (R / p.ξ₃)) := mul_le_mul_of_nonpos_left hmul (by linarith [hp.ξ₃_pos])
  have hsimp : -p.ξ₃ * (ε * (R / p.ξ₃)) = -ε * R := by field_simp [hp.ξ₃_pos.ne']
  linarith

private lemma le_thresh_on_Icc_of_deriv_nonpos {a T B : ℝ}
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc a T))
    (hf' : ∀ t ∈ Ioo a T, HasDerivAt f (f' t) t)
    (hinit : f a ≤ B) (hneg : ∀ t ∈ Ioo a T, B < f t → f' t ≤ 0) :
    ∀ t ∈ Icc a T, f t ≤ B := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨t₁, ht₁, hft₁⟩
  let S : Set ℝ := {t ∈ Icc a t₁ | f t ≤ B}
  have ha_mem : a ∈ S := ⟨⟨le_refl a, ht₁.1⟩, hinit⟩
  have hbdd : BddAbove S := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge : a ≤ t₀ := le_csSup hbdd ha_mem
  have ht₀_le : t₀ ≤ t₁ := csSup_le ⟨a, ha_mem⟩ fun _ ht ↦ ht.1.2
  have hft₀ : f t₀ ≤ B := by
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp
      (hf.mono (Icc_subset_Icc_right ht₁.2)) t₀ ⟨ht₀_ge, ht₀_le⟩ (f t₀ - B) (sub_pos.mpr hgt)
    have hupper : ∀ t ∈ S, t ≤ t₀ - δ := fun t ht ↦ by
      have hdist : ¬ dist t t₀ < δ := fun hlt ↦ by
        have hm := hδ t ht.1 hlt
        rw [Real.dist_eq, abs_sub_lt_iff] at hm; linarith [ht.2]
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hbdd ht))] at hdist
      linarith
    linarith [csSup_le ⟨a, ha_mem⟩ hupper]
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_le fun heq ↦ by linarith [heq ▸ hft₀]
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' ht₀_lt
    (hf.mono (Icc_subset_Icc ht₀_ge ht₁.2))
    (fun s hs ↦ hf' s ⟨lt_of_le_of_lt ht₀_ge hs.1, lt_of_lt_of_le hs.2 ht₁.2⟩)
  have hfc_gt : B < f c := by
    by_contra hle; push Not at hle
    exact absurd (le_csSup hbdd ⟨⟨(lt_of_le_of_lt ht₀_ge hc.1).le, hc.2.le⟩, hle⟩)
      (not_le_of_gt hc.1)
  have hslope : (f t₁ - f t₀) / (t₁ - t₀) ≤ 0 :=
    hc_eq ▸ hneg c ⟨lt_of_le_of_lt ht₀_ge hc.1, lt_of_lt_of_le hc.2 ht₁.2⟩ hfc_gt
  have hnum_le : f t₁ - f t₀ ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg hslope (sub_pos.mpr ht₀_lt).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr ht₀_lt).ne'] at hmul
  linarith

private lemma limsup_le_of_uniform_neg_drift {B : ℝ}
    {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hf' : ∀ t ∈ Ioi 0, HasDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ Ici 0, 0 ≤ f t)
    (hdrift : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioi 0, B + ε ≤ f t → f' t ≤ -δ) :
    Filter.IsBoundedUnder (· ≤ ·) atTop f ∧
      (∀ ε > 0, ∀ᶠ t in atTop, f t ≤ B + ε) ∧
      Filter.limsup f atTop ≤ B := by
  have hev : ∀ ε > 0, ∀ᶠ t in atTop, f t ≤ B + ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hneg⟩ := hdrift (ε / 2) (half_pos hε)
    have hex : ∃ t₀ ≥ 0, f t₀ ≤ B + ε := by
      by_contra hall; push Not at hall
      let T : ℝ := (f 0 - B) / δ + 1
      have hT_pos : 0 < T := by
        have h0 : B + ε < f 0 := hall 0 (le_refl 0)
        linarith [div_pos (by linarith : 0 < f 0 - B) hδ_pos]
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hT_pos
        (hf.mono Icc_subset_Ici_self) (fun s hs ↦ hf' s hs.1)
      have hslope : (f T - f 0) / (T - 0) ≤ -δ :=
        hc_eq ▸ hneg c hc.1 (by linarith [hall c hc.1.le])
      have hmul : f T - f 0 ≤ -δ * T := (div_le_iff₀ hT_pos).mp (by simpa using hslope)
      have hcancel : -δ * T = -(f 0 - B) - δ := by
        dsimp [T]; field_simp [hδ_pos.ne']; ring
      exact absurd (hall T hT_pos.le) (not_lt_of_gt (by linarith))
    rcases hex with ⟨t₀, ht₀, hft₀⟩
    refine (eventually_ge_atTop t₀).mono fun t ht ↦
      le_thresh_on_Icc_of_deriv_nonpos
        (hf.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₀)))
        (fun s hs ↦ hf' s (lt_of_le_of_lt ht₀ hs.1)) hft₀
        (fun s hs hgt ↦ (hneg s (lt_of_le_of_lt ht₀ hs.1) (by linarith)).trans (by linarith))
        t ⟨ht, le_refl t⟩
  have hco : Filter.IsCoboundedUnder (· ≤ ·) atTop f :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
      ((Filter.eventually_ge_atTop 0).mono hnonneg).frequently
  exact ⟨⟨B + 1, hev 1 zero_lt_one⟩, hev,
    _root_.le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le hco (hev ε hε)⟩

private lemma delayed_nonneg_on_Icc {p : Parameters} (hp : p.IsPositive)
    {τ T : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSolOn p τ T x) (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ∈ nonnegOctant ∧ x (t - τ) ∈ nonnegOctant := by
  have hnn := nonnegOctant_invariant_on hp hτ hx hinit
  refine ⟨hnn t ht, ?_⟩
  by_cases hdel : t - τ ≤ 0
  · exact hinit (t - τ) ⟨by linarith [ht.1], hdel⟩
  · exact hnn (t - τ) ⟨by linarith, by linarith [ht.2]⟩

/-- Positive invariance of `repairedOmega p` on `[0, T]` for every classical DDE solution with
initial history in `repairedOmega p`. -/
theorem repairedOmega_invariant_on {p : Parameters} (hp : p.IsPositive)
    {τ T : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSolOn p τ T x) (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ repairedOmega p) :
    ∀ t ∈ Icc 0 T, x t ∈ repairedOmega p := by
  have hinit_nn : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant :=
    fun s hs ↦ repairedOmega_subset_nonnegOctant p (hinit s hs)
  have hx_nn := nonnegOctant_invariant_on hp hτ hx hinit_nn
  have hx0 : x 0 ∈ repairedOmega p := hinit 0 ⟨neg_nonpos.mpr hτ, le_refl 0⟩
  rw [mem_repairedOmega] at hx0
  have hderiv : ∀ i : Fin 3, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ x s i) (sitField p (x t) (x (t - τ)) i) t :=
    fun i t ht ↦ hasDerivAt_pi.mp (hx.2 t ht) i
  have hcont : ∀ i : Fin 3, ContinuousOn (fun t ↦ x t i) (Icc 0 T) := fun i ↦
    (continuousOn_coord hx.1 i).mono (Icc_subset_Icc_left (by linarith))
  have hw_le : ∀ t ∈ Icc 0 T, x t 0 ≤ wUpper p :=
    le_thresh_on_Icc_of_deriv_nonpos (hcont 0) (hderiv 0) hx0.1.2 fun t ht hgt ↦ by
      obtain ⟨hu, hv⟩ := delayed_nonneg_on_Icc hp hτ hx hinit_nn (Ioo_subset_Icc_self ht)
      exact (sitField_zero_le_logistic hp hu hv).trans
        ((logistic_drift_bound hp le_rfl (by linarith)).trans (by norm_num))
  have hg_le : ∀ t ∈ Icc 0 T, x t 1 ≤ gUpper p :=
    le_thresh_on_Icc_of_deriv_nonpos (hcont 1) (hderiv 1) hx0.2.1.2 fun t ht hgt ↦
      (sitField_one_le_riccati hp (hx_nn t (Ioo_subset_Icc_self ht))).trans
        ((g_riccati_drift_bound hp le_rfl (by linarith)).trans (by norm_num))
  have hs_le : ∀ t ∈ Icc 0 T, x t 2 ≤ sUpper p :=
    le_thresh_on_Icc_of_deriv_nonpos (hcont 2) (hderiv 2) hx0.2.2.2 fun t ht hgt ↦ by
      obtain ⟨hu, hv⟩ := delayed_nonneg_on_Icc hp hτ hx hinit_nn (Ioo_subset_Icc_self ht)
      exact (sitField_two_le_riccati hp hu hv).trans
        ((s_riccati_drift_bound hp le_rfl (by linarith)).trans (by norm_num))
  exact fun t ht ↦ by
    have hmem := (mem_nonnegOctant (x t)).mp (hx_nn t ht)
    exact (mem_repairedOmega p (x t)).mpr
      ⟨⟨hmem.1, hw_le t ht⟩, ⟨hmem.2.1, hg_le t ht⟩, ⟨hmem.2.2, hs_le t ht⟩⟩

/-- Global forward positive invariance of `repairedOmega p` on `[0, ∞)`. -/
theorem repairedOmega_invariant {p : Parameters} (hp : p.IsPositive)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSol p τ x) (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ repairedOmega p) :
    ∀ t ∈ Ici 0, x t ∈ repairedOmega p := fun t ht ↦
  repairedOmega_invariant_on hp hτ (hx.isSitDdeSolOn t) hinit t ⟨ht, le_refl t⟩

private lemma delayed_nonneg_global {p : Parameters} (hp : p.IsPositive) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x) (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ nonnegOctant ∧ x (t - τ) ∈ nonnegOctant := by
  have hnn := nonnegOctant_invariant hp hτ hx hinit
  refine ⟨hnn t ht, ?_⟩
  by_cases hs0 : t - τ ≤ 0
  · exact hinit (t - τ) ⟨by linarith, hs0⟩
  · exact hnn (t - τ) (le_of_not_ge hs0)

/-- Global eventual boundedness and `limsup` upper bound on the wild population `w(t)`. -/
theorem limsup_w_le {p : Parameters} (hp : p.IsPositive) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 0) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, x t 0 ≤ wUpper p + ε) ∧
      Filter.limsup (fun t ↦ x t 0) atTop ≤ wUpper p := by
  have hnn := nonnegOctant_invariant hp hτ hx hinit
  refine limsup_le_of_uniform_neg_drift
    ((continuous_apply 0).comp_continuousOn (hx.1.mono (Ici_subset_Ici.mpr (by linarith))))
    (fun t ht ↦ hasDerivAt_pi.mp (hx.2 t ht) 0)
    (fun t ht ↦ ((mem_nonnegOctant (x t)).mp (hnn t ht)).1) fun ε hε ↦
    ⟨p.ξ₁ * ε * (wUpper p + ε), mul_pos (mul_pos hp.ξ₁_pos hε) (by linarith [wUpper_pos hp]),
      fun t ht hge ↦ ?_⟩
  have ⟨hu, hv⟩ := delayed_nonneg_global hp hτ hx hinit ht.le
  linarith [sitField_zero_le_logistic hp hu hv, logistic_drift_bound hp hε.le hge]

/-- Global eventual boundedness and `limsup` upper bound on the sterile population `g(t)`. -/
theorem limsup_g_le {p : Parameters} (hp : p.IsPositive) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 1) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, x t 1 ≤ gUpper p + ε) ∧
      Filter.limsup (fun t ↦ x t 1) atTop ≤ gUpper p := by
  have hnn := nonnegOctant_invariant hp hτ hx hinit
  refine limsup_le_of_uniform_neg_drift
    ((continuous_apply 1).comp_continuousOn (hx.1.mono (Ici_subset_Ici.mpr (by linarith))))
    (fun t ht ↦ hasDerivAt_pi.mp (hx.2 t ht) 1)
    (fun t ht ↦ ((mem_nonnegOctant (x t)).mp (hnn t ht)).2.1) fun ε hε ↦
    ⟨p.ξ₂ * ε * (2 * gUpper p + ε),
      mul_pos (mul_pos hp.ξ₂_pos hε) (by linarith [gUpper_pos hp]), fun t ht hge ↦ ?_⟩
  linarith [sitField_one_le_riccati hp (v := x (t - τ)) (hnn t ht.le),
    g_riccati_drift_bound hp hε.le hge]

/-- Global eventual boundedness and `limsup` upper bound on the non-sterile population `s(t)`. -/
theorem limsup_s_le {p : Parameters} (hp : p.IsPositive) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 2) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, x t 2 ≤ sUpper p + ε) ∧
      Filter.limsup (fun t ↦ x t 2) atTop ≤ sUpper p := by
  have hnn := nonnegOctant_invariant hp hτ hx hinit
  let R : ℝ := Real.sqrt ((max p.a p.r) ^ 2 + 4 * p.ξ₃ * p.c)
  have hRpos : 0 < R := Real.sqrt_pos.mpr
    (by nlinarith [sq_nonneg (max p.a p.r), hp.ξ₃_pos, hp.c_pos])
  refine limsup_le_of_uniform_neg_drift
    ((continuous_apply 2).comp_continuousOn (hx.1.mono (Ici_subset_Ici.mpr (by linarith))))
    (fun t ht ↦ hasDerivAt_pi.mp (hx.2 t ht) 2)
    (fun t ht ↦ ((mem_nonnegOctant (x t)).mp (hnn t ht)).2.2) fun ε hε ↦
    ⟨ε * R, mul_pos hε hRpos, fun t ht hge ↦ ?_⟩
  have ⟨hu, hv⟩ := delayed_nonneg_global hp hτ hx hinit ht.le
  linarith [sitField_two_le_riccati hp hu hv, s_riccati_drift_bound hp hε.le hge]

/-- Full global attractivity of `repairedOmega p` for all global nonnegative DDE trajectories:
eventual boundedness, guarded `limsup` coordinate bounds, and finite-time entry into every positive
`ε`-enlargement of `repairedOmega p`. -/
theorem repairedOmega_attracting {p : Parameters} (hp : p.IsPositive) {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    (∀ t ∈ Ici 0, x t ∈ nonnegOctant) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 0) ∧
      Filter.limsup (fun t ↦ x t 0) atTop ≤ wUpper p ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 1) ∧
      Filter.limsup (fun t ↦ x t 1) atTop ≤ gUpper p ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 2) ∧
      Filter.limsup (fun t ↦ x t 2) atTop ≤ sUpper p ∧
      (∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T,
        (0 ≤ x t 0 ∧ x t 0 ≤ wUpper p + ε) ∧
        (0 ≤ x t 1 ∧ x t 1 ≤ gUpper p + ε) ∧
        (0 ≤ x t 2 ∧ x t 2 ≤ sUpper p + ε)) := by
  have hnn := nonnegOctant_invariant hp hτ hx hinit
  obtain ⟨hbw, hevw, hlw⟩ := limsup_w_le hp hτ hx hinit
  obtain ⟨hbg, hevg, hlg⟩ := limsup_g_le hp hτ hx hinit
  obtain ⟨hbs, hevs, hls⟩ := limsup_s_le hp hτ hx hinit
  refine ⟨hnn, hbw, hlw, hbg, hlg, hbs, hls, fun ε hε ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (((hevw ε hε).and (hevg ε hε)).and (hevs ε hε))
  refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hmem := (mem_nonnegOctant (x t)).mp (hnn t ht0)
  obtain ⟨⟨hw, hg⟩, hs⟩ := hT₀ t ((le_max_left T₀ 0).trans ht)
  exact ⟨⟨hmem.1, hw⟩, ⟨hmem.2.1, hg⟩, ⟨hmem.2.2, hs⟩⟩

/-- When `p.a = p.r`, `paperOmega p` is positively invariant on `[0, T]`. -/
theorem paperOmega_invariant_on_of_a_eq_r {p : Parameters} (hp : p.IsPositive) (har : p.a = p.r)
    {τ T : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSolOn p τ T x) (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ paperOmega p) :
    ∀ t ∈ Icc 0 T, x t ∈ paperOmega p := by
  rw [← repairedOmega_eq_paperOmega_of_a_eq_r har] at hinit ⊢
  exact repairedOmega_invariant_on hp hτ hx hinit

/-- When `p.r ≤ p.a`, the paper's `w`-upper bound `p.a / p.ξ₁` holds asymptotically. -/
theorem limsup_w_le_paper_of_r_le_a {p : Parameters} (hp : p.IsPositive) (hra : p.r ≤ p.a)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 0) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, x t 0 ≤ p.a / p.ξ₁ + ε) ∧
      Filter.limsup (fun t ↦ x t 0) atTop ≤ p.a / p.ξ₁ := by
  simpa [wUpper_def, max_eq_left hra] using limsup_w_le hp hτ hx hinit

/-- When `p.a ≤ p.r`, the paper's `s`-upper bound holds asymptotically. -/
theorem limsup_s_le_paper_of_a_le_r {p : Parameters} (hp : p.IsPositive) (har : p.a ≤ p.r)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 2) ∧
      (∀ ε > 0, ∀ᶠ t in atTop,
        x t 2 ≤ (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) + ε) ∧
      Filter.limsup (fun t ↦ x t 2) atTop ≤
        (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) := by
  simpa [sUpper_def, max_eq_right har] using limsup_s_le hp hτ hx hinit

/-- When `p.a = p.r`, `paperOmega p` is globally attracting. -/
theorem paperOmega_attracting_of_a_eq_r {p : Parameters} (hp : p.IsPositive) (har : p.a = p.r)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → Fin 3 → ℝ} (hx : IsSitDdeSol p τ x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant) :
    (∀ t ∈ Ici 0, x t ∈ nonnegOctant) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 0) ∧
      Filter.limsup (fun t ↦ x t 0) atTop ≤ p.a / p.ξ₁ ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 1) ∧
      Filter.limsup (fun t ↦ x t 1) atTop ≤ Real.sqrt (p.b / p.ξ₂) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun t ↦ x t 2) ∧
      Filter.limsup (fun t ↦ x t 2) atTop ≤
        (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) ∧
      (∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T,
        (0 ≤ x t 0 ∧ x t 0 ≤ p.a / p.ξ₁ + ε) ∧
        (0 ≤ x t 1 ∧ x t 1 ≤ Real.sqrt (p.b / p.ξ₂) + ε) ∧
        (0 ≤ x t 2 ∧
          x t 2 ≤ (p.r + Real.sqrt (p.r ^ 2 + 4 * p.ξ₃ * p.c)) / (2 * p.ξ₃) + ε)) := by
  simpa [wUpper_def, gUpper_def, sUpper_def, har] using repairedOmega_attracting hp hτ hx hinit

end InvariantAndAttractingBoxes

section InvarianceCounterexamples

private lemma exists_gt_of_sitField_pos_at_const {p : Parameters} (hp : p.IsPositive)
    {u : Fin 3 → ℝ} (hu : u ∈ nonnegOctant) {i : Fin 3} (hpos : 0 < sitField p u u i)
    {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSolOn p τ T x) (hinit : ∀ s ∈ Icc (-τ) 0, x s = u) :
    ∃ ε > 0, ε ≤ T ∧ ∀ t ∈ Ioo 0 ε, u i < x t i := by
  have hinit_nn : ∀ s ∈ Icc (-τ) 0, x s ∈ nonnegOctant := fun s hs ↦ hinit s hs ▸ hu
  let f' : ℝ → ℝ := fun t ↦ sitField p (x t) (x (t - τ)) i
  have hmaps : MapsTo (fun t ↦ (x t, x (t - τ))) (Icc 0 T)
      {y : (Fin 3 → ℝ) × (Fin 3 → ℝ) | (∀ j, 0 ≤ y.1 j) ∧ (∀ j, 0 ≤ y.2 j)} := fun t ht ↦
    let ⟨hn1, hn2⟩ := delayed_nonneg_on_Icc hp hτ hx hinit_nn ht
    ⟨(mem_nonnegOctant_iff_forall _).mp hn1, (mem_nonnegOctant_iff_forall _).mp hn2⟩
  have hpair : ContinuousOn (fun t ↦ (x t, x (t - τ))) (Icc 0 T) :=
    (hx.1.mono (Icc_subset_Icc_left (by linarith))).prodMk
      (hx.1.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hf'_cont : ContinuousOn f' (Icc 0 T) :=
    continuousOn_coord ((continuousOn_sitField_nonneg p).comp hpair hmaps) i
  have hf'0 : f' 0 = sitField p u u i := by
    dsimp [f']; rw [hinit 0 ⟨neg_nonpos.mpr hτ, le_refl 0⟩, zero_sub,
      hinit (-τ) ⟨le_refl (-τ), neg_nonpos.mpr hτ⟩]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf'_cont 0 (left_mem_Icc.mpr hT.le)
    (sitField p u u i / 2) (half_pos hpos)
  refine ⟨min T (δ / 2), lt_min hT (half_pos hδ_pos), min_le_left _ _, fun t ht ↦ ?_⟩
  have ht_T : t ≤ T := ht.2.le.trans (min_le_left _ _)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ x s i) f' ht.1
    ((continuousOn_coord hx.1 i).mono (Icc_subset_Icc (by linarith) ht_T))
    (fun s hs ↦ hasDerivAt_pi.mp (hx.2 s ⟨hs.1, lt_of_lt_of_le hs.2 ht_T⟩) i)
  have hm := hδ c ⟨hc.1.le, hc.2.le.trans ht_T⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2, ht.2, min_le_right T (δ / 2)])
  rw [hf'0, Real.dist_eq, abs_sub_lt_iff] at hm
  have hmul : 0 < x t i - x 0 i := (div_pos_iff_of_pos_right (by linarith [ht.1])).mp
    (hc_eq ▸ (by linarith [hm.2] : 0 < f' c))
  linarith [congrFun (hinit 0 ⟨neg_nonpos.mpr hτ, le_refl 0⟩) i]

/-- Erratum counterexample (invariance at upper `w`-face): for `r > a`, `sitField` points outward
across `w = a / ξ₁` inside `paperOmega`. -/
theorem paperOmega_not_inward_w :
    let p : Parameters := ⟨1, 1, 1, 100, 1, 1, 1⟩
    let u : Fin 3 → ℝ := ![1, 0, 1]
    p.IsPositive ∧ u ∈ paperOmega p ∧ sitField p u u 0 = 95 / 3 ∧ 0 < sitField p u u 0 := by
  intro p u
  have hp : p.IsPositive := by rw [Parameters.isPositive_iff]; norm_num [p]
  have hu : u ∈ paperOmega p := by
    rw [mem_paperOmega]
    refine ⟨by norm_num [p, u], ⟨by norm_num [u], by norm_num [p, u]⟩, ⟨by norm_num [u], ?_⟩⟩
    change (1 : ℝ) ≤ (100 + Real.sqrt (100 ^ 2 + 4 * 1 * 1)) / (2 * 1)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * 1)]
    linarith [Real.sqrt_nonneg ((100 : ℝ) ^ 2 + 4 * 1 * 1)]
  have hval : sitField p u u 0 = 95 / 3 := by rw [sitField_zero]; norm_num [p, u]
  exact ⟨hp, hu, hval, by rw [hval]; norm_num⟩

/-- Trajectory exit corollary at the upper `w`-face of `paperOmega`: any DDE solution with
constant initial history `![1, 0, 1] ∈ paperOmega p` exits `paperOmega p` immediately. -/
theorem paperOmega_exit_w {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSolOn ⟨1, 1, 1, 100, 1, 1, 1⟩ τ T x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s = ![1, 0, 1]) :
    (![1, 0, 1] : Fin 3 → ℝ) ∈ paperOmega ⟨1, 1, 1, 100, 1, 1, 1⟩ ∧
      ∃ ε > 0, ε ≤ T ∧ ∀ t ∈ Ioo 0 ε, x t ∉ paperOmega ⟨1, 1, 1, 100, 1, 1, 1⟩ := by
  have ⟨hp, hu, _, hpos⟩ := paperOmega_not_inward_w
  obtain ⟨ε, hε_pos, hε_le, hgt⟩ := exists_gt_of_sitField_pos_at_const hp
    (paperOmega_subset_nonnegOctant _ hu) (i := 0) hpos hτ hT hx hinit
  exact ⟨hu, ε, hε_pos, hε_le, fun t ht hmem ↦ by
    rw [mem_paperOmega] at hmem
    have hlt := hgt t ht; have hle := hmem.1.2; norm_num at hlt hle; linarith⟩

/-- Erratum counterexample (invariance at upper `s`-face): for `a > r`, `sitField` points outward
across the paper's `s`-upper face inside `paperOmega`. -/
theorem paperOmega_not_inward_s :
    let p : Parameters := ⟨100, 1, 4, 3, 1, 1, 1⟩
    let u : Fin 3 → ℝ := ![10, 0, 4]
    p.IsPositive ∧ u ∈ paperOmega p ∧ 0 < sitField p u u 2 := by
  intro p u
  have hp : p.IsPositive := by rw [Parameters.isPositive_iff]; norm_num [p]
  have hu : u ∈ paperOmega p := by
    rw [mem_paperOmega]
    refine ⟨by norm_num [p, u], ⟨by norm_num [u], by norm_num [p, u]⟩, ⟨by norm_num [u], ?_⟩⟩
    have hsq : Real.sqrt ((3 : ℝ) ^ 2 + 4 * 1 * 4) = 5 := by
      rw [show (3 : ℝ) ^ 2 + 4 * 1 * 4 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [p, u]; rw [hsq]; norm_num
  exact ⟨hp, hu, by rw [sitField_two]; norm_num [p, u]⟩

/-- Trajectory exit corollary at the upper `s`-face of `paperOmega`: any DDE solution with
constant initial history `![10, 0, 4] ∈ paperOmega p` exits `paperOmega p` immediately. -/
theorem paperOmega_exit_s {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) {x : ℝ → Fin 3 → ℝ}
    (hx : IsSitDdeSolOn ⟨100, 1, 4, 3, 1, 1, 1⟩ τ T x)
    (hinit : ∀ s ∈ Icc (-τ) 0, x s = ![10, 0, 4]) :
    (![10, 0, 4] : Fin 3 → ℝ) ∈ paperOmega ⟨100, 1, 4, 3, 1, 1, 1⟩ ∧
      ∃ ε > 0, ε ≤ T ∧ ∀ t ∈ Ioo 0 ε, x t ∉ paperOmega ⟨100, 1, 4, 3, 1, 1, 1⟩ := by
  have ⟨hp, hu, hpos⟩ := paperOmega_not_inward_s
  obtain ⟨ε, hε_pos, hε_le, hgt⟩ := exists_gt_of_sitField_pos_at_const hp
    (paperOmega_subset_nonnegOctant _ hu) (i := 2) hpos hτ hT hx hinit
  refine ⟨hu, ε, hε_pos, hε_le, fun t ht hmem ↦ ?_⟩
  rw [mem_paperOmega] at hmem
  have hlt := hgt t ht; have hle := hmem.2.2.2
  have hsq : Real.sqrt ((3 : ℝ) ^ 2 + 4 * 1 * 4) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 * 1 * 4 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp at hlt hle; rw [hsq] at hle; linarith

end InvarianceCounterexamples

end

end Papers.arxiv_2509_17519
