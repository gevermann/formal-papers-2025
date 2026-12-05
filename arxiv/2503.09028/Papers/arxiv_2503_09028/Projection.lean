module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, "Degradation-based Energy
   Management for Microgrids in the Presence of Energy Storage Elements", arXiv:2503.09028 (v1),
   https://arxiv.org/abs/2503.09028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09028.Preliminaries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Projection Operator, Linear Comparison Lemma, and Reference Model Tracking

Core analytical primitives for Chapter 6 of Satish Vedula, *Degradation-based Energy Management
for Microgrids in the Presence of Energy Storage Elements* (`arXiv:2503.09028v1`):

- Smooth scalar projection operator `smoothProj` associated with the convex boundary function
  `projBoundary rBar ε r = (r² - rBar²) / (2 ε rBar + ε²)`, its Lyapunov dissipation inequality
  `(r - r*) (Proj_f(r, -y) + y) ≤ 0` for `|r*| ≤ rBar`, sharpness when `|r*| > rBar + ε`, and
  forward invariance of `[-(rBar + ε), rBar + ε]` along differentiable update trajectories.
- Scalar linear differential-inequality comparison lemma (`V' ≤ -a V + b`) via integrating factor.
- Fault-free reference model (`Model Reference`, `chapter6.tex` line 51) exact exponential current
  and power tracking (`chapter6.tex` line 55), together with a counterexample showing that the
  `+J` sign in `chapter6.tex` line 47 violates line 55 when `q_ref ≠ 0`.
- Exact algebraic derivation of the closed-loop error dynamics (`chapter6.tex` lines 59-82),
  identifying the `(l_m - l_g) i_m'` term omitted in line 66 when `l_g ≠ l_m`.

## Main declarations

- `Papers.«arxiv-2503.09028».projBoundary`, `Papers.«arxiv-2503.09028».smoothProj`: smooth
  adaptive projection boundary and projection operator.
- `Papers.«arxiv-2503.09028».smoothProj_lyapunov_nonpos`: fundamental Lyapunov inequality for
  `smoothProj`.
- `Papers.«arxiv-2503.09028».smoothProj_abs_le_of_ode`: forward invariance of
  `[-(rBar + ε), rBar + ε]` under `rHat' = γ Proj_f(rHat, u)`.
- `Papers.«arxiv-2503.09028».linear_comparison_le`: integrating-factor bound for `V' ≤ -a V + b`.
- `Papers.«arxiv-2503.09028».refModel_norm_eq`,
  `Papers.«arxiv-2503.09028».refModel_power_tracking_eq`,
  `Papers.«arxiv-2503.09028».refModel_power_tracking_le`: exponential tracking of the reference
  model.
- `Papers.«arxiv-2503.09028».paperRefCurrent_power_tracking_counterexample`: refutation of
  `chapter6.tex` line 55 under the `+J` sign in line 47.
- `Papers.«arxiv-2503.09028».error_dynamics_exact`,
  `Papers.«arxiv-2503.09028».error_dynamics_of_eq_inductance`,
  `Papers.«arxiv-2503.09028».error_dynamics_mismatch_counterexample`: exact closed-loop error
  dynamics and `l_g ≠ l_m` discrepancy witness.

## Source correspondence

From `chapter6.tex` (`arXiv:2503.09028v1`):
- Lines 33-35 (`\label{Inverter_Model}`), 46-57 (`\label{Model Reference}`):
  `refModel_norm_eq`, `refModel_power_tracking_le`.
- Lines 59-82 (`\label{measurement_tracking_2}`, `\label{closed_loop_error}`):
  `error_dynamics_exact`, `error_dynamics_of_eq_inductance`.
- Lines 86-100 (`\label{update_laws}`): `projBoundary`, `smoothProj`,
  `smoothProj_lyapunov_nonpos`, `smoothProj_abs_le_of_ode`.
- Lines 127-129 (comparison lemma): `linear_comparison_le`.
-/

public section

namespace Papers.arxiv_2503_09028

open Real Set
open scoped RealInnerProductSpace

/-! ### Smooth scalar projection operator (`chapter6.tex` lines 86-100) -/

/-- Convex boundary function `f(r) = (r² - rBar²) / (2 ε rBar + ε²)` (`chapter6.tex` line 89). -/
noncomputable def projBoundary (rBar ε r : ℝ) : ℝ :=
  (r ^ 2 - rBar ^ 2) / (2 * ε * rBar + ε ^ 2)

theorem projBoundary_def (rBar ε r : ℝ) :
    projBoundary rBar ε r = (r ^ 2 - rBar ^ 2) / (2 * ε * rBar + ε ^ 2) := by rfl

/-- Standard scalar smooth projection operator `Proj_f(r, y)` associated with `projBoundary`. -/
noncomputable def smoothProj (rBar ε r y : ℝ) : ℝ :=
  if 0 < projBoundary rBar ε r ∧ 0 < r * y then
    (1 - projBoundary rBar ε r) * y
  else y

theorem smoothProj_def (rBar ε r y : ℝ) :
    smoothProj rBar ε r y =
      if 0 < projBoundary rBar ε r ∧ 0 < r * y then
        (1 - projBoundary rBar ε r) * y
      else y := by rfl

private lemma projBoundary_denom_pos {rBar ε : ℝ} (hrBar : 0 < rBar) (hε : 0 < ε) :
    0 < 2 * ε * rBar + ε ^ 2 := by
  nlinarith

theorem projBoundary_le_zero_iff {rBar ε r : ℝ} (hrBar : 0 < rBar) (hε : 0 < ε) :
    projBoundary rBar ε r ≤ 0 ↔ |r| ≤ rBar := by
  have hden := projBoundary_denom_pos hrBar hε
  rw [projBoundary_def, div_le_iff₀ hden, zero_mul, sub_nonpos]
  constructor
  · intro h
    nlinarith [sq_abs r, abs_nonneg r]
  · intro h
    nlinarith [sq_abs r, abs_nonneg r]

theorem projBoundary_pos_iff {rBar ε r : ℝ} (hrBar : 0 < rBar) (hε : 0 < ε) :
    0 < projBoundary rBar ε r ↔ rBar < |r| := by
  rw [← not_le, ← not_le, projBoundary_le_zero_iff hrBar hε]

theorem projBoundary_le_one_iff {rBar ε r : ℝ} (hrBar : 0 < rBar) (hε : 0 < ε) :
    projBoundary rBar ε r ≤ 1 ↔ |r| ≤ rBar + ε := by
  have hden := projBoundary_denom_pos hrBar hε
  rw [projBoundary_def, div_le_one hden]
  constructor
  · intro h
    nlinarith [sq_abs r, abs_nonneg r]
  · intro h
    nlinarith [sq_abs r, abs_nonneg r]

@[simp]
theorem smoothProj_zero_arg (rBar ε r : ℝ) : smoothProj rBar ε r 0 = 0 := by
  rw [smoothProj_def]
  split_ifs <;> simp

theorem smoothProj_of_abs_le {rBar ε r y : ℝ} (hrBar : 0 < rBar) (hε : 0 < ε)
    (hr : |r| ≤ rBar) :
    smoothProj rBar ε r y = y := by
  have hle : projBoundary rBar ε r ≤ 0 := (projBoundary_le_zero_iff hrBar hε).mpr hr
  rw [smoothProj_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hle)

/-- Key Lyapunov projection inequality (`chapter6.tex` line 100): whenever `|r*| ≤ rBar`,
`(r - r*) (Proj_f(r, -y) + y) ≤ 0` for all `r, y ∈ ℝ`. -/
theorem smoothProj_lyapunov_nonpos {rBar ε rStar : ℝ} (hrBar : 0 < rBar) (hε : 0 < ε)
    (hrStar : |rStar| ≤ rBar) (r y : ℝ) :
    (r - rStar) * (smoothProj rBar ε r (-y) + y) ≤ 0 := by
  rw [smoothProj_def]
  split_ifs with h
  · rcases h with ⟨hfpos, hsign⟩
    have hrgt : rBar < |r| := (projBoundary_pos_iff hrBar hε).mp hfpos
    have hrew : (1 - projBoundary rBar ε r) * (-y) + y = projBoundary rBar ε r * y := by ring
    rw [hrew]
    have hsame : 0 < (r - rStar) * r := by
      have hprod : rStar * r ≤ |rStar| * |r| := by
        calc rStar * r ≤ |rStar * r| := le_abs_self _
          _ = |rStar| * |r| := abs_mul rStar r
      have hlt : |rStar| * |r| < |r| * |r| := by nlinarith
      have hsq : |r| * |r| = r * r := by nlinarith [sq_abs r]
      nlinarith
    have hry : r * y < 0 := by linarith
    have hneg : (r - rStar) * y < 0 := by
      rcases lt_trichotomy r 0 with hrneg | rfl | hrpos
      · have hypos : 0 < y := by nlinarith
        have hdiff : r - rStar < 0 := by nlinarith
        nlinarith
      · linarith
      · have hyneg : y < 0 := by nlinarith
        have hdiff : 0 < r - rStar := by nlinarith
        nlinarith
    have hprod : (r - rStar) * (projBoundary rBar ε r * y) =
        projBoundary rBar ε r * ((r - rStar) * y) := by ring
    rw [hprod]
    nlinarith
  · ring_nf
    exact le_rfl

/-- Sharpness of `|r*| ≤ rBar`: if `r* > rBar + ε`, there exist `r, y` violating the Lyapunov
projection inequality. -/
theorem smoothProj_lyapunov_sharpness {rBar ε rStar : ℝ} (hrBar : 0 < rBar) (hε : 0 < ε)
    (hrStar : rBar + ε < rStar) :
    ∃ r y : ℝ, 0 < (r - rStar) * (smoothProj rBar ε r (-y) + y) := by
  refine ⟨rBar + ε / 2, -1, ?_⟩
  have hrpos : 0 < rBar + ε / 2 := by linarith
  have hfpos : 0 < projBoundary rBar ε (rBar + ε / 2) := by
    rw [projBoundary_pos_iff hrBar hε, abs_of_pos hrpos]
    linarith
  have hcond : 0 < projBoundary rBar ε (rBar + ε / 2) ∧ 0 < (rBar + ε / 2) * (-(-1 : ℝ)) := by
    exact ⟨hfpos, by linarith⟩
  have hsp : smoothProj rBar ε (rBar + ε / 2) (-(-1 : ℝ)) =
      (1 - projBoundary rBar ε (rBar + ε / 2)) * (-(-1 : ℝ)) := by
    rw [smoothProj_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  rw [hsp]
  have hrew : (rBar + ε / 2 - rStar) * ((1 - projBoundary rBar ε (rBar + ε / 2)) * -(-1) + -1) =
      (rStar - (rBar + ε / 2)) * projBoundary rBar ε (rBar + ε / 2) := by ring
  rw [hrew]
  exact mul_pos (by linarith) hfpos

/-- Forward invariance of `[-(rBar + ε), rBar + ε]` under `rHat'(t) = γ Proj_f(rHat(t), u(t))`
for any `γ > 0` and any forcing signal `u`. -/
theorem smoothProj_abs_le_of_ode {rBar ε γ : ℝ} {rHat u : ℝ → ℝ}
    (hrBar : 0 < rBar) (hε : 0 < ε) (hγ : 0 < γ)
    (h0 : |rHat 0| ≤ rBar + ε)
    (hode : ∀ t ≥ 0, HasDerivAt rHat (γ * smoothProj rBar ε (rHat t) (u t)) t) :
    ∀ t ≥ 0, |rHat t| ≤ rBar + ε := by
  intro t₁ ht₁
  by_contra hgt
  push Not at hgt
  have ht₁pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun h0eq ↦ by
    subst h0eq
    linarith
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) t₁ | |rHat t| ≤ rBar + ε}
  have hSne : S.Nonempty := ⟨0, ⟨left_mem_Icc.mpr ht₁, h0⟩⟩
  have hSbdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge : 0 ≤ t₀ := le_csSup hSbdd ⟨left_mem_Icc.mpr ht₁, h0⟩
  have ht₀_le : t₀ ≤ t₁ := csSup_le hSne fun t ht ↦ ht.1.2
  have hcont : ContinuousOn rHat (Icc 0 t₁) := fun t ht ↦
    (hode t ht.1).continuousAt.continuousWithinAt
  have hSclosed : IsClosed S := by
    have h1 : IsClosed (Icc (0 : ℝ) t₁) := isClosed_Icc
    have h2 : ContinuousOn (fun t ↦ |rHat t|) (Icc 0 t₁) := hcont.abs
    have hpre : S = Icc 0 t₁ ∩ (fun t ↦ |rHat t|) ⁻¹' Iic (rBar + ε) := rfl
    rw [hpre]
    exact h2.preimage_isClosed_of_isClosed h1 isClosed_Iic
  have ht₀_mem : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_le fun heq ↦ by
    have := ht₀_mem.2
    rw [heq] at this
    linarith
  have habs_gt : ∀ t ∈ Ioc t₀ t₁, rBar + ε < |rHat t| := fun t ht ↦ by
    by_contra hle
    push Not at hle
    have hmem : t ∈ S := ⟨⟨le_trans ht₀_ge ht.1.le, ht.2⟩, hle⟩
    exact not_le_of_gt ht.1 (le_csSup hSbdd hmem)
  let g : ℝ → ℝ := fun t ↦ (rHat t) ^ 2
  have hg_cont : ContinuousOn g (Icc t₀ t₁) := by
    refine ContinuousOn.pow ?_ 2
    exact hcont.mono (Icc_subset_Icc ht₀_ge le_rfl)
  have hg_nonpos : ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt g (2 * rHat t * (γ * smoothProj rBar ε (rHat t) (u t))) t ∧
        2 * rHat t * (γ * smoothProj rBar ε (rHat t) (u t)) ≤ 0 := fun t ht ↦ by
    have ht_ge : 0 ≤ t := le_trans ht₀_ge ht.1.le
    have hd : HasDerivAt g (2 * rHat t * (γ * smoothProj rBar ε (rHat t) (u t))) t := by
      have hmul := (hode t ht_ge).mul (hode t ht_ge)
      have hfn : rHat * rHat = g := by
        ext s
        exact (sq (rHat s)).symm
      have hval : γ * smoothProj rBar ε (rHat t) (u t) * rHat t +
          rHat t * (γ * smoothProj rBar ε (rHat t) (u t)) =
          2 * rHat t * (γ * smoothProj rBar ε (rHat t) (u t)) := by ring
      rw [hfn, hval] at hmul
      exact hmul
    refine ⟨hd, ?_⟩
    have habs : rBar + ε < |rHat t| := habs_gt t ⟨ht.1, ht.2.le⟩
    have hfgt1 : 1 < projBoundary rBar ε (rHat t) := by
      rw [← not_le, projBoundary_le_one_iff hrBar hε]
      exact not_le.mpr habs
    have hfpos : 0 < projBoundary rBar ε (rHat t) := by linarith
    rw [smoothProj_def]
    split_ifs with hc
    · have h1mf : 1 - projBoundary rBar ε (rHat t) < 0 := by linarith
      have hrew : 2 * rHat t * (γ * ((1 - projBoundary rBar ε (rHat t)) * u t)) =
          (2 * γ * (1 - projBoundary rBar ε (rHat t))) * (rHat t * u t) := by ring
      rw [hrew]
      have hneg1 : 2 * γ * (1 - projBoundary rBar ε (rHat t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) h1mf.le
      exact mul_nonpos_of_nonpos_of_nonneg hneg1 hc.2.le
    · have hle : rHat t * u t ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hc ⟨hfpos, hpos⟩
      have hrew : 2 * rHat t * (γ * u t) = (2 * γ) * (rHat t * u t) := by ring
      rw [hrew]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
  have hanti : AntitoneOn g (Icc t₀ t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hg_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_nonpos t ht).1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hg_nonpos t ht).1.deriv]
        exact (hg_nonpos t ht).2)
  have hgle : g t₁ ≤ g t₀ := hanti (left_mem_Icc.mpr ht₀_lt.le) (right_mem_Icc.mpr ht₀_lt.le)
    ht₀_lt.le
  have hsq_t₀ : g t₀ ≤ (rBar + ε) ^ 2 := by
    dsimp only [g]
    nlinarith [sq_abs (rHat t₀), ht₀_mem.2, abs_nonneg (rHat t₀)]
  have hsq_t₁ : (rBar + ε) ^ 2 < g t₁ := by
    dsimp only [g]
    nlinarith [sq_abs (rHat t₁), abs_nonneg (rHat t₁)]
  linarith

/-! ### Scalar linear differential-inequality comparison lemma (`chapter6.tex` lines 127-129) -/

/-- Integrating-factor comparison lemma: if `V'(t) ≤ -a V(t) + b` on `[0, ∞)` with `a > 0`, then
`V(t) ≤ exp(-a t) V(0) + (b / a) (1 - exp(-a t))` for all `t ≥ 0`. -/
theorem linear_comparison_le {V V' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hderiv : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hineq : ∀ t ≥ 0, V' t ≤ -a * V t + b) :
    ∀ t ≥ 0, V t ≤ Real.exp (-a * t) * V 0 + (b / a) * (1 - Real.exp (-a * t)) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ Real.exp (a * s) * (V s - b / a)
  have hg_deriv : ∀ s ≥ 0,
      HasDerivAt g (Real.exp (a * s) * (V' s + a * V s - b)) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (a * u)) (Real.exp (a * s) * a) s := by
      have hmul : HasDerivAt (fun u ↦ a * u) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      simpa using hmul.exp
    have hV : HasDerivAt (fun u ↦ V u - b / a) (V' s) s := (hderiv s hs).sub_const (b / a)
    have hprod := hexp.mul hV
    have hval : Real.exp (a * s) * a * (V s - b / a) + Real.exp (a * s) * V' s =
        Real.exp (a * s) * (V' s + a * V s - b) := by
      field_simp
      ring
    rwa [hval] at hprod
  have hg_cont : ContinuousOn g (Icc 0 t) := fun s hs ↦
    (hg_deriv s hs.1).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_deriv s hs.1.le).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hg_deriv s hs.1.le).deriv]
        have hi := hineq s hs.1.le
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hle : g t ≤ g 0 := hg_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hmul_le : V t - b / a ≤ Real.exp (-a * t) * (V 0 - b / a) := by
    have h0 : g 0 = V 0 - b / a := by simp [g]
    rw [h0] at hle
    have hneg : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
      rw [← Real.exp_add]
      simp
    have h := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-a * t)).le
    dsimp only [g] at h
    rw [← mul_assoc, hneg, one_mul] at h
    exact h
  linarith

/-! ### Fault-free reference model exponential tracking (`chapter6.tex` lines 46-57) -/

/-- Exact exponential norm decay of `i_m(t) - i_ref` along the reference model
`l_m i_m' = -((r_m + k) I - l_m ω_g J)(i_m - i_ref)` (`chapter6.tex` line 51). -/
theorem refModel_norm_sq_eq {l_m r_m k ω_g : ℝ}
    {i_m i_m' : ℝ → EuclideanSpace ℝ (Fin 2)} {i_ref : EuclideanSpace ℝ (Fin 2)}
    (hlm : 0 < l_m)
    (hderiv : ∀ t ≥ 0, HasDerivAt i_m (i_m' t) t)
    (hode : ∀ t ≥ 0,
      l_m • i_m' t = -((r_m + k) • (i_m t - i_ref) - (l_m * ω_g) • skewJVec (i_m t - i_ref))) :
    ∀ t ≥ 0,
      ‖i_m t - i_ref‖ ^ 2 =
        ‖i_m 0 - i_ref‖ ^ 2 * Real.exp (-2 * ((r_m + k) / l_m) * t) := by
  intro t ht
  let c : ℝ := 2 * ((r_m + k) / l_m)
  let h : ℝ → ℝ := fun s ↦ Real.exp (c * s) * ‖i_m s - i_ref‖ ^ 2
  have hh_deriv : ∀ s ≥ 0, HasDerivAt h 0 s := fun s hs ↦ by
    have he : HasDerivAt (fun u ↦ i_m u - i_ref) (i_m' s) s := (hderiv s hs).sub_const i_ref
    have hsq : HasDerivAt (fun u ↦ ‖i_m u - i_ref‖ ^ 2) (2 * ⟪i_m s - i_ref, i_m' s⟫) s := by
      have h1 := he.inner ℝ he
      have hfn : (fun u ↦ ⟪i_m u - i_ref, i_m u - i_ref⟫) =
          (fun u ↦ ‖i_m u - i_ref‖ ^ 2) := by
        ext u
        exact real_inner_self_eq_norm_sq _
      rw [hfn] at h1
      have h2 : ⟪i_m s - i_ref, i_m' s⟫ + ⟪i_m' s, i_m s - i_ref⟫ =
          2 * ⟪i_m s - i_ref, i_m' s⟫ := by
        rw [real_inner_comm (i_m' s)]
        ring
      rwa [h2] at h1
    have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (Real.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).const_mul c).exp
    have hprod := hexp.mul hsq
    have hinner : l_m * ⟪i_m s - i_ref, i_m' s⟫ = -(r_m + k) * ‖i_m s - i_ref‖ ^ 2 := by
      have h1 : ⟪i_m s - i_ref, l_m • i_m' s⟫ = l_m * ⟪i_m s - i_ref, i_m' s⟫ :=
        inner_smul_right _ _ _
      rw [← h1, hode s hs, inner_neg_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_skewJVec_self, mul_zero, sub_zero, real_inner_self_eq_norm_sq]
      ring
    have hzero : Real.exp (c * s) * c * ‖i_m s - i_ref‖ ^ 2 +
        Real.exp (c * s) * (2 * ⟪i_m s - i_ref, i_m' s⟫) = 0 := by
      have hdiv : ⟪i_m s - i_ref, i_m' s⟫ = -((r_m + k) / l_m) * ‖i_m s - i_ref‖ ^ 2 := by
        field_simp [hlm.ne']
        linarith
      rw [hdiv]
      dsimp only [c]
      ring
    rwa [hzero] at hprod
  have hconst : h t = h 0 := by
    have hcont : ContinuousOn h (Icc 0 t) := fun s hs ↦
      (hh_deriv s hs.1).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ h (interior (Icc 0 t)) := fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hh_deriv s hs.1.le).differentiableAt.differentiableWithinAt
    have hle : h t ≤ h 0 :=
      (antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont hdiff
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hh_deriv s hs.1.le).deriv]))
        (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hge : h 0 ≤ h t :=
      (monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hh_deriv s hs.1.le).deriv]))
        (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    linarith
  have h0 : h 0 = ‖i_m 0 - i_ref‖ ^ 2 := by simp [h]
  rw [h0] at hconst
  dsimp only [h] at hconst
  have hexp_mul : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hres := congr_arg (fun z ↦ Real.exp (-c * t) * z) hconst
  rw [← mul_assoc, hexp_mul, one_mul, mul_comm] at hres
  simpa [c, neg_mul] using hres

/-- Exact exponential decay of `‖i_m(t) - i_ref‖` (`chapter6.tex` line 51). -/
theorem refModel_norm_eq {l_m r_m k ω_g : ℝ}
    {i_m i_m' : ℝ → EuclideanSpace ℝ (Fin 2)} {i_ref : EuclideanSpace ℝ (Fin 2)}
    (hlm : 0 < l_m)
    (hderiv : ∀ t ≥ 0, HasDerivAt i_m (i_m' t) t)
    (hode : ∀ t ≥ 0,
      l_m • i_m' t = -((r_m + k) • (i_m t - i_ref) - (l_m * ω_g) • skewJVec (i_m t - i_ref))) :
    ∀ t ≥ 0,
      ‖i_m t - i_ref‖ = ‖i_m 0 - i_ref‖ * Real.exp (-((r_m + k) / l_m) * t) := by
  intro t ht
  have hsq := refModel_norm_sq_eq hlm hderiv hode t ht
  have hexp_sq : Real.exp (-2 * ((r_m + k) / l_m) * t) =
      (Real.exp (-((r_m + k) / l_m) * t)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hexp_sq] at hsq
  have hnonneg : 0 ≤ ‖i_m 0 - i_ref‖ * Real.exp (-((r_m + k) / l_m) * t) :=
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  nlinarith [norm_nonneg (i_m t - i_ref)]

/-- Exact exponential active/reactive power tracking for the fault-free reference model using the
sign-repaired reference current `refCurrent` (`chapter6.tex` line 55). -/
theorem refModel_power_tracking_eq {l_m r_m k ω_g p_ref q_ref : ℝ}
    {v_g : EuclideanSpace ℝ (Fin 2)} {i_m i_m' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlm : 0 < l_m) (hv : v_g ≠ 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt i_m (i_m' t) t)
    (hode : ∀ t ≥ 0,
      l_m • i_m' t =
        -((r_m + k) • (i_m t - refCurrent v_g p_ref q_ref) -
          (l_m * ω_g) • skewJVec (i_m t - refCurrent v_g p_ref q_ref))) :
    ∀ t ≥ 0,
      Real.sqrt ((activePower v_g (i_m t) - p_ref) ^ 2 +
          (reactivePower v_g (i_m t) - q_ref) ^ 2) =
        Real.sqrt ((activePower v_g (i_m 0) - p_ref) ^ 2 +
          (reactivePower v_g (i_m 0) - q_ref) ^ 2) *
          Real.exp (-((r_m + k) / l_m) * t) := by
  intro t ht
  have hpow : ∀ s : ℝ,
      Real.sqrt ((activePower v_g (i_m s) - p_ref) ^ 2 +
        (reactivePower v_g (i_m s) - q_ref) ^ 2) =
        ‖v_g‖ * ‖i_m s - refCurrent v_g p_ref q_ref‖ := fun s ↦ by
    have hp : activePower v_g (i_m s) - p_ref =
        ⟪v_g, i_m s - refCurrent v_g p_ref q_ref⟫ := by
      rw [activePower_def, inner_sub_right, ← activePower_def v_g (refCurrent v_g p_ref q_ref),
        activePower_refCurrent hv]
    have hq : reactivePower v_g (i_m s) - q_ref =
        ⟪v_g, skewJVec (i_m s - refCurrent v_g p_ref q_ref)⟫ := by
      rw [reactivePower_def, skewJVec_sub, inner_sub_right,
        ← reactivePower_def v_g (refCurrent v_g p_ref q_ref), reactivePower_refCurrent hv]
    rw [hp, hq, inner_sq_add_inner_skewJVec_sq,
      ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hpow t, hpow 0, refModel_norm_eq hlm hderiv hode t ht, mul_assoc]

/-- Exponential power tracking inequality (`chapter6.tex` line 55) for `refCurrent`. -/
theorem refModel_power_tracking_le {l_m r_m k ω_g p_ref q_ref : ℝ}
    {v_g : EuclideanSpace ℝ (Fin 2)} {i_m i_m' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlm : 0 < l_m) (hv : v_g ≠ 0)
    (hderiv : ∀ t ≥ 0, HasDerivAt i_m (i_m' t) t)
    (hode : ∀ t ≥ 0,
      l_m • i_m' t =
        -((r_m + k) • (i_m t - refCurrent v_g p_ref q_ref) -
          (l_m * ω_g) • skewJVec (i_m t - refCurrent v_g p_ref q_ref))) :
    ∀ t ≥ 0,
      Real.sqrt ((activePower v_g (i_m t) - p_ref) ^ 2 +
          (reactivePower v_g (i_m t) - q_ref) ^ 2) ≤
        Real.sqrt ((activePower v_g (i_m 0) - p_ref) ^ 2 +
          (reactivePower v_g (i_m 0) - q_ref) ^ 2) *
          Real.exp (-((r_m + k) / l_m) * t) :=
  fun t ht ↦ le_of_eq (refModel_power_tracking_eq hlm hv hderiv hode t ht)

/-- Counterexample showing `chapter6.tex` line 55 fails under the `+J` formula `paperRefCurrent`
from line 47: taking constant `i_m(t) = paperRefCurrent v_g 0 1` solves line 51 identically, yet
the power error remains constant `2` while the RHS decays as `2 exp(-2 t) < 2` for all `t > 0`. -/
theorem paperRefCurrent_power_tracking_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let i_ref := paperRefCurrent v_g 0 1
    let i_m : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ i_ref
    (∀ t ≥ 0, HasDerivAt i_m 0 t) ∧
      (∀ t ≥ 0, (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) =
        -(((1 : ℝ) + 1) • (i_m t - i_ref) - ((1 : ℝ) * 1) • skewJVec (i_m t - i_ref))) ∧
      ∀ t > 0,
        Real.sqrt ((activePower v_g (i_m 0) - 0) ^ 2 + (reactivePower v_g (i_m 0) - 1) ^ 2) *
            Real.exp (-((1 + 1) / (1 : ℝ)) * t) <
          Real.sqrt ((activePower v_g (i_m t) - 0) ^ 2 + (reactivePower v_g (i_m t) - 1) ^ 2) := by
  dsimp only
  refine ⟨fun t _ ↦ hasDerivAt_const t _, fun t _ ↦ by simp, fun t ht ↦ ?_⟩
  have hv : (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    norm_num at h0
  have hp : activePower (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
      (paperRefCurrent (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) 0 1) = 0 := by
    rw [activePower_def, paperRefCurrent_def, inner_add_right, inner_smul_right, inner_smul_right,
      inner_skewJVec_self]
    simp
  have hq := reactivePower_paperRefCurrent hv 0 1
  rw [hp, hq]
  have hsqrt : Real.sqrt ((0 - 0 : ℝ) ^ 2 + (-1 - 1 : ℝ) ^ 2) = 2 := by
    rw [show (0 - 0 : ℝ) ^ 2 + (-1 - 1 : ℝ) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  have hexp : Real.exp (-((1 + 1) / (1 : ℝ)) * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-! ### Exact closed-loop error dynamics derivation (`chapter6.tex` lines 59-82) -/

/-- Exact closed-loop error dynamics obtained from the inverter ODE (`Inverter_Model`, line 34),
reference model (`Model Reference`, line 51), control law (line 76), and `l_g = l_g0 + Δl_g`.
The extra term `(l_m - l_g) • i_m'` vanishes identically iff `l_g = l_m` or `i_m' = 0`. -/
theorem error_dynamics_exact {l_g l_g0 Δl_g l_m r_g r_m k ω_g r_hat : ℝ}
    {i i' i_m i_m' i_ref v v_g : EuclideanSpace ℝ (Fin 2)}
    (hlg : l_g = l_g0 + Δl_g)
    (hinv : l_g • i' = -((r_g • i) - (l_g * ω_g) • skewJVec i) + v - v_g)
    (href : l_m • i_m' = -((r_m + k) • (i_m - i_ref) - (l_m * ω_g) • skewJVec (i_m - i_ref)))
    (hctrl : v = (r_hat - r_m - k) • i - (l_g0 * ω_g) • skewJVec i +
      (l_m * ω_g) • skewJVec i_m + ((r_m + k) • i_ref - (l_m * ω_g) • skewJVec i_ref) + v_g) :
    l_g • (i' - i_m') =
      -(r_m + k) • (i - i_m) + (r_hat - r_g) • i + (Δl_g * ω_g) • skewJVec i +
        (l_m - l_g) • i_m' := by
  have h1 : l_g • (i' - i_m') = l_g • i' - l_m • i_m' + (l_m - l_g) • i_m' := by
    rw [smul_sub, sub_smul]
    abel
  rw [h1, hinv, href, hctrl, hlg]
  simp only [smul_sub, sub_smul, add_smul, skewJVec_sub]
  ext j
  fin_cases j <;> simp <;> ring

/-- When `l_g = l_m`, the exact closed-loop error dynamics reduce to `closed_loop_error`
(`chapter6.tex` line 81). -/
theorem error_dynamics_of_eq_inductance {l_g l_g0 Δl_g l_m r_g r_m k ω_g r_hat : ℝ}
    {i i' i_m i_m' i_ref v v_g : EuclideanSpace ℝ (Fin 2)}
    (hlg : l_g = l_g0 + Δl_g) (hlm : l_g = l_m)
    (hinv : l_g • i' = -((r_g • i) - (l_g * ω_g) • skewJVec i) + v - v_g)
    (href : l_m • i_m' = -((r_m + k) • (i_m - i_ref) - (l_m * ω_g) • skewJVec (i_m - i_ref)))
    (hctrl : v = (r_hat - r_m - k) • i - (l_g0 * ω_g) • skewJVec i +
      (l_m * ω_g) • skewJVec i_m + ((r_m + k) • i_ref - (l_m * ω_g) • skewJVec i_ref) + v_g) :
    l_g • (i' - i_m') =
      -(r_m + k) • (i - i_m) + (r_hat - r_g) • i + (Δl_g * ω_g) • skewJVec i := by
  rw [error_dynamics_exact hlg hinv href hctrl, hlm, sub_self, zero_smul, add_zero]

/-- Counterexample showing `chapter6.tex` line 81 fails to follow from lines 34, 51, and 76 when
`l_g ≠ l_m` and `i_m' ≠ 0`. -/
theorem error_dynamics_mismatch_counterexample :
    let i_m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let i_ref : EuclideanSpace ℝ (Fin 2) := 0
    let i : EuclideanSpace ℝ (Fin 2) := i_m
    let i_m' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -1]
    let v_g : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) :=
      ((1 : ℝ) - 1 - 1) • i - ((1 : ℝ) * 1) • skewJVec i +
        ((1 : ℝ) * 1) • skewJVec i_m + (((1 : ℝ) + 1) • i_ref - ((1 : ℝ) * 1) • skewJVec i_ref) +
        v_g
    let i' : EuclideanSpace ℝ (Fin 2) :=
      ((2 : ℝ)⁻¹) • (-((1 : ℝ) • i - ((2 : ℝ) * 1) • skewJVec i) + v - v_g)
    ((2 : ℝ) = 1 + 1) ∧
      ((2 : ℝ) • i' = -((1 : ℝ) • i - ((2 : ℝ) * 1) • skewJVec i) + v - v_g) ∧
      ((1 : ℝ) • i_m' = -(((1 : ℝ) + 1) • (i_m - i_ref) -
        ((1 : ℝ) * 1) • skewJVec (i_m - i_ref))) ∧
      (2 : ℝ) • (i' - i_m') ≠
        -(((1 : ℝ) + 1) • (i - i_m)) + ((1 : ℝ) - 1) • i + ((1 : ℝ) * 1) • skewJVec i := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · rw [smul_smul]
    norm_num
  · ext j
    fin_cases j
    · simp [skewJVec_apply_zero]
      norm_num
    · simp [skewJVec_apply_one]
  · intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h
    simp [skewJVec_apply_zero] at h0
    norm_num at h0

end Papers.arxiv_2503_09028
