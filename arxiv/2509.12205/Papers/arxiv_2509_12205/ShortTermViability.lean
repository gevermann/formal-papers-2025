module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Mustapha Serhani, Nadia
   Raissi, "Dynamic Decision Modeling for Viable Short and Long Term Production Policies: An HJB
   Approach", arXiv:2509.12205 (2025-09-15), https://arxiv.org/abs/2509.12205. Original paper
   copyright (c) 2025 Achraf Bouhmady, Mustapha Serhani, and Nadia Raissi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.ObstacleHJB
public import Papers.arxiv_2509_12205.Hamiltonians

import PaperLib.Analysis.Viscosity.ObstacleComparison
import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-Term Capture Basin, Penalty Value Function, and Dynamic Programming

Formalizes Section 4.1 (`main.tex` lines 318–457) of Bouhmady–Serhani–Raissi:

1. **Signed-distance penalties, capture basin, and value function**:
   `shortTermConstraintPenalty`, `shortTermTargetPenalty`, `shortTermCaptureBasin`, and
   `shortTermValue`, with exact terminal and open-interval characterizations and unconditional
   boundedness.
2. **Capture basin theorem (`thm1`)**: `shortTermCaptureBasin_eq` proving
   `Cap_c(t) = {y ∈ Ω | v(t, y) ≤ 0}` for all `0 ≤ t ≤ T` via control-affine weak compactness
   and an explicit measurable demand right-inverse.
3. **Dynamic programming principle (`Lemma 3`)**: `shortTermValue_dpp` and the obstacle bound
   `shortTermConstraintPenalty_le_shortTermValue`.

Regularity (`Proposition 4.5` and its global-Lipschitz counterexample witness), the evolutionary
obstacle HJB characterization (`Theorem main`), and the Table 1 / Figure 3 trajectory witness live
in `Papers/arxiv_2509_12205/ShortTermHJB.lean`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Section 4.1 (`lines 318–457`).

## Formalization notes

None in this module (the Section 4.1 global-Lipschitz counterexample lives in
`Papers/arxiv_2509_12205/ShortTermHJB.lean`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2509_12205

/-! ### 1. Signed-Distance Penalties, Capture Basin, and Value Function -/

section PenaltiesAndValue

/-- Signed distance penalty `g` for the short-term constraint set `K̂` relative to `Ω = ℝ_+^2`. -/
noncomputable def shortTermConstraintPenalty (S : ShortTermConstraints) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  HamiltonJacobi.signedDist (shortTermConstraintSet S) shortTermStateDomain

/-- Definitional unfolding of `shortTermConstraintPenalty`. -/
theorem shortTermConstraintPenalty_def (S : ShortTermConstraints)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shortTermConstraintPenalty S x =
      HamiltonJacobi.signedDist (shortTermConstraintSet S) shortTermStateDomain x := by
  rw [shortTermConstraintPenalty]

/-- Under `S.Valid`, `g x ≤ 0` if and only if `x ∈ shortTermConstraintSet S`. -/
theorem shortTermConstraintPenalty_nonpos_iff {S : ShortTermConstraints} (hS : S.Valid)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shortTermConstraintPenalty S x ≤ 0 ↔ x ∈ shortTermConstraintSet S :=
  HamiltonJacobi.signedDist_nonpos_iff (isClosed_shortTermConstraintSet S)
    (nonempty_shortTermConstraintSet hS) x

/-- When `0 < S.prodMin` and `0 < S.invMin`, `K̂ ⊆ interior ℝ_+^2`, so `g` agrees with the
unrestricted signed distance to `K̂`. -/
theorem shortTermConstraintPenalty_eq_univ {S : ShortTermConstraints} (hp : 0 < S.prodMin)
    (hi : 0 < S.invMin) :
    shortTermConstraintPenalty S =
      HamiltonJacobi.signedDist (shortTermConstraintSet S) Set.univ :=
  HamiltonJacobi.signedDist_eq_univ_of_subset_interior (isClosed_shortTermConstraintSet S)
    (shortTermConstraintSet_subset_interior_domain hp hi)

/-- When `0 < S.prodMin` and `0 < S.invMin`, `shortTermConstraintPenalty S` is globally
`1`-Lipschitz. -/
theorem lipschitzWith_shortTermConstraintPenalty {S : ShortTermConstraints} (hp : 0 < S.prodMin)
    (hi : 0 < S.invMin) :
    LipschitzWith 1 (shortTermConstraintPenalty S) := by
  rw [shortTermConstraintPenalty_eq_univ hp hi]
  exact HamiltonJacobi.lipschitzWith_signedDist_univ (isClosed_shortTermConstraintSet S)

/-- Global continuity of `shortTermConstraintPenalty S` when `0 < S.prodMin` and
`0 < S.invMin`. -/
theorem continuous_shortTermConstraintPenalty {S : ShortTermConstraints} (hp : 0 < S.prodMin)
    (hi : 0 < S.invMin) :
    Continuous (shortTermConstraintPenalty S) :=
  (lipschitzWith_shortTermConstraintPenalty hp hi).continuous

/-- Unconditional `1`-Lipschitz continuity of `shortTermConstraintPenalty S` on
`shortTermStateDomain`. -/
theorem lipschitzOnWith_shortTermConstraintPenalty_domain (S : ShortTermConstraints) :
    LipschitzOnWith 1 (shortTermConstraintPenalty S) shortTermStateDomain :=
  HamiltonJacobi.lipschitzOnWith_signedDist convex_shortTermStateDomain
    (isClosed_shortTermConstraintSet S)

/-- Signed distance penalty `v₀` for the short-term target set `C` relative to `Ω = ℝ_+^2`. -/
noncomputable def shortTermTargetPenalty (S : ShortTermConstraints) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  HamiltonJacobi.signedDist (shortTermTargetSet S) shortTermStateDomain

/-- Definitional unfolding of `shortTermTargetPenalty`. -/
theorem shortTermTargetPenalty_def (S : ShortTermConstraints)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shortTermTargetPenalty S x =
      HamiltonJacobi.signedDist (shortTermTargetSet S) shortTermStateDomain x := by
  rw [shortTermTargetPenalty]

/-- Under `S.Valid`, `v₀ x ≤ 0` if and only if `x ∈ shortTermTargetSet S`. -/
theorem shortTermTargetPenalty_nonpos_iff {S : ShortTermConstraints} (hS : S.Valid)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shortTermTargetPenalty S x ≤ 0 ↔ x ∈ shortTermTargetSet S :=
  HamiltonJacobi.signedDist_nonpos_iff (isClosed_shortTermTargetSet S)
    (nonempty_shortTermTargetSet hS) x

/-- Under `S.Valid`, `0 < S.prodMin`, and `0 < S.invMin`, `C ⊆ interior ℝ_+^2`. -/
theorem shortTermTargetSet_subset_interior_domain {S : ShortTermConstraints} (hS : S.Valid)
    (hp : 0 < S.prodMin) (hi : 0 < S.invMin) :
    shortTermTargetSet S ⊆ interior shortTermStateDomain :=
  (shortTermTargetSet_subset_constraintSet hS).trans
    (shortTermConstraintSet_subset_interior_domain hp hi)

/-- Under `S.Valid`, `0 < S.prodMin`, and `0 < S.invMin`, `v₀` agrees with the unrestricted
signed distance to `C`. -/
theorem shortTermTargetPenalty_eq_univ {S : ShortTermConstraints} (hS : S.Valid)
    (hp : 0 < S.prodMin) (hi : 0 < S.invMin) :
    shortTermTargetPenalty S =
      HamiltonJacobi.signedDist (shortTermTargetSet S) Set.univ :=
  HamiltonJacobi.signedDist_eq_univ_of_subset_interior (isClosed_shortTermTargetSet S)
    (shortTermTargetSet_subset_interior_domain hS hp hi)

/-- Under `S.Valid`, `0 < S.prodMin`, and `0 < S.invMin`, `shortTermTargetPenalty S` is globally
`1`-Lipschitz. -/
theorem lipschitzWith_shortTermTargetPenalty {S : ShortTermConstraints} (hS : S.Valid)
    (hp : 0 < S.prodMin) (hi : 0 < S.invMin) :
    LipschitzWith 1 (shortTermTargetPenalty S) := by
  rw [shortTermTargetPenalty_eq_univ hS hp hi]
  exact HamiltonJacobi.lipschitzWith_signedDist_univ (isClosed_shortTermTargetSet S)

/-- Global continuity of `shortTermTargetPenalty S` under `S.Valid`, `0 < S.prodMin`, and
`0 < S.invMin`. -/
theorem continuous_shortTermTargetPenalty {S : ShortTermConstraints} (hS : S.Valid)
    (hp : 0 < S.prodMin) (hi : 0 < S.invMin) :
    Continuous (shortTermTargetPenalty S) :=
  (lipschitzWith_shortTermTargetPenalty hS hp hi).continuous

/-- Short-term capture basin `Cap_c(t)` at time `t` for terminal horizon `T`. -/
def shortTermCaptureBasin (P : ProductionParameters) (hP : P.Nonneg)
    (S : ShortTermConstraints) (q T t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y ∈ shortTermStateDomain |
    ∃ (ht0 : 0 ≤ t) (htT : t ≤ T) (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleShortTermControl P ω),
      shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y T ∈ shortTermTargetSet S ∧
      ∀ s ∈ Ioo t T,
        shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y s ∈ shortTermConstraintSet S}

/-- Definitional unfolding of `shortTermCaptureBasin`. -/
theorem shortTermCaptureBasin_def (P : ProductionParameters) (hP : P.Nonneg)
    (S : ShortTermConstraints) (q T t : ℝ) :
    shortTermCaptureBasin P hP S q T t =
      {y ∈ shortTermStateDomain |
        ∃ (ht0 : 0 ≤ t) (htT : t ≤ T) (ω : ℝ → ℝ × ℝ)
          (hω : IsAdmissibleShortTermControl P ω),
          shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y T ∈ shortTermTargetSet S ∧
          ∀ s ∈ Ioo t T,
            shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y s ∈ shortTermConstraintSet S} := by
  rw [shortTermCaptureBasin]

/-- Membership characterization for `shortTermCaptureBasin`. -/
@[simp, grind =]
theorem mem_shortTermCaptureBasin_iff (P : ProductionParameters) (hP : P.Nonneg)
    (S : ShortTermConstraints) (q T t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ shortTermCaptureBasin P hP S q T t ↔
      y ∈ shortTermStateDomain ∧
      ∃ (ht0 : 0 ≤ t) (htT : t ≤ T) (ω : ℝ → ℝ × ℝ) (hω : IsAdmissibleShortTermControl P ω),
        shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y T ∈ shortTermTargetSet S ∧
        ∀ s ∈ Ioo t T,
          shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y s ∈ shortTermConstraintSet S := by
  rw [shortTermCaptureBasin_def, Set.mem_ofPred_eq]

/-- Short-term value function `v(t, y)` penalized on `[t, T]` (`0` outside `0 ≤ t ≤ T`). -/
noncomputable def shortTermValue (P : ProductionParameters) (hP : P.Nonneg)
    (S : ShortTermConstraints) (q T t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : 0 ≤ t ∧ t ≤ T then
    sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermTargetPenalty S
            (shortTermTraj P hP q t T h.2 ω.1 (ω.2.on_Icc h.1) y T))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t T h.2 ω.1 (ω.2.on_Icc h.1) y '' Icc t T)))
  else 0

/-- Definitional unfolding of `shortTermValue`. -/
theorem shortTermValue_def (P : ProductionParameters) (hP : P.Nonneg)
    (S : ShortTermConstraints) (q T t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    shortTermValue P hP S q T t y =
      if h : 0 ≤ t ∧ t ≤ T then
        sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
          max (shortTermTargetPenalty S
                (shortTermTraj P hP q t T h.2 ω.1 (ω.2.on_Icc h.1) y T))
            (sSup (shortTermConstraintPenalty S ∘
              shortTermTraj P hP q t T h.2 ω.1 (ω.2.on_Icc h.1) y '' Icc t T)))
      else 0 := by
  rw [shortTermValue]

/-- Unfolding `shortTermValue` on `[0, T]`. -/
theorem shortTermValue_of_mem_Icc {P : ProductionParameters} {hP : P.Nonneg}
    {S : ShortTermConstraints} {q T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (y : EuclideanSpace ℝ (Fin 2)) :
    shortTermValue P hP S q T t y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
        max (shortTermTargetPenalty S
              (shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y T))
          (sSup (shortTermConstraintPenalty S ∘
            shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y '' Icc t T))) := by
  rw [shortTermValue_def]; split_ifs with h
  · rfl
  · exact absurd ⟨ht0, htT⟩ h

private lemma abs_signedDist_shortTerm_le (M : Set (EuclideanSpace ℝ (Fin 2)))
    (z : EuclideanSpace ℝ (Fin 2)) :
    |HamiltonJacobi.signedDist M shortTermStateDomain z| ≤
      |HamiltonJacobi.signedDist M shortTermStateDomain 0| + ‖z‖ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ shortTermStateDomain := by
    rw [mem_shortTermStateDomain_iff]; exact ⟨le_rfl, le_rfl⟩
  simpa only [dist_zero_right] using HamiltonJacobi.abs_signedDist_le_add_dist (M := M) h0

/-- Origin triangle bound for `shortTermConstraintPenalty`. -/
theorem abs_shortTermConstraintPenalty_le (S : ShortTermConstraints)
    (z : EuclideanSpace ℝ (Fin 2)) :
    |shortTermConstraintPenalty S z| ≤ |shortTermConstraintPenalty S 0| + ‖z‖ := by
  simpa only [shortTermConstraintPenalty_def] using
    abs_signedDist_shortTerm_le (shortTermConstraintSet S) z

/-- Origin triangle bound for `shortTermTargetPenalty`. -/
theorem abs_shortTermTargetPenalty_le (S : ShortTermConstraints)
    (z : EuclideanSpace ℝ (Fin 2)) :
    |shortTermTargetPenalty S z| ≤ |shortTermTargetPenalty S 0| + ‖z‖ := by
  simpa only [shortTermTargetPenalty_def] using
    abs_signedDist_shortTerm_le (shortTermTargetSet S) z

/-- Uniform trajectory norm bound on `[t, T]` for `shortTermTraj`. -/
theorem norm_shortTermTraj_le {P : ProductionParameters} (hP : P.Nonneg) (q : ℝ)
    {t T : ℝ} (htT : t ≤ T) {ω : ℝ → ℝ × ℝ} (hω : IsAdmissibleShortTermControlOn P t T ω)
    (y : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ∈ Icc t T) :
    ‖shortTermTraj P hP q t T htT ω hω y s‖ ≤
      ‖y‖ + (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
        Real.exp (shortTermFieldLip P * (T - t)) * (T - t) := by
  have hdisp := norm_shortTermTraj_sub_initial_le P hP q t T htT ω hω y s hs
  have hC_nn : 0 ≤ shortTermFieldBound P q + shortTermFieldLip P * ‖y‖ :=
    add_nonneg (shortTermFieldBound_nonneg hP q)
      (mul_nonneg (shortTermFieldLip_nonneg P) (norm_nonneg y))
  have hexp_le : Real.exp (shortTermFieldLip P * (s - t)) ≤
      Real.exp (shortTermFieldLip P * (T - t)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t)
      (shortTermFieldLip_nonneg P))
  have hst_nn : 0 ≤ s - t := sub_nonneg.mpr hs.1
  have hstep : (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
      Real.exp (shortTermFieldLip P * (s - t)) * (s - t) ≤
      (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
        Real.exp (shortTermFieldLip P * (T - t)) * (T - t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_nn) (sub_le_sub_right hs.2 t) hst_nn
      (mul_nonneg hC_nn (Real.exp_nonneg _))
  have htri : ‖shortTermTraj P hP q t T htT ω hω y s‖ ≤
      ‖y‖ + ‖shortTermTraj P hP q t T htT ω hω y s - y‖ := by
    simpa only [add_sub_cancel] using norm_add_le y (shortTermTraj P hP q t T htT ω hω y s - y)
  linarith

/-- Upper boundedness of the running constraint penalty along any short-term trajectory. -/
theorem bddAbove_shortTermConstraint_image {P : ProductionParameters} (hP : P.Nonneg)
    (S : ShortTermConstraints) (q t T : ℝ) (htT : t ≤ T) {ω : ℝ → ℝ × ℝ}
    (hω : IsAdmissibleShortTermControlOn P t T ω) (y : EuclideanSpace ℝ (Fin 2)) :
    BddAbove (shortTermConstraintPenalty S ∘
      shortTermTraj P hP q t T htT ω hω y '' Icc t T) := by
  let R := ‖y‖ + (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
    Real.exp (shortTermFieldLip P * (T - t)) * (T - t)
  refine ⟨|shortTermConstraintPenalty S 0| + R, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have h1 := abs_shortTermConstraintPenalty_le S (shortTermTraj P hP q t T htT ω hω y s)
  have h2 := norm_shortTermTraj_le hP q htT hω y hs
  have h3 := le_abs_self (shortTermConstraintPenalty S
    (shortTermTraj P hP q t T htT ω hω y s))
  dsimp only [Function.comp_apply] at h3 ⊢
  linarith

/-- Uniform absolute bound for the penalized short-term cost functional. -/
theorem abs_shortTermCost_le {P : ProductionParameters} (hP : P.Nonneg)
    (S : ShortTermConstraints) (q t T : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω})
    (y : EuclideanSpace ℝ (Fin 2)) :
    |max (shortTermTargetPenalty S
            (shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y T))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y '' Icc t T))| ≤
      max |shortTermTargetPenalty S 0| |shortTermConstraintPenalty S 0| +
        (‖y‖ + (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
          Real.exp (shortTermFieldLip P * (T - t)) * (T - t)) := by
  let x := shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y
  let R := ‖y‖ + (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
    Real.exp (shortTermFieldLip P * (T - t)) * (T - t)
  let B := max |shortTermTargetPenalty S 0| |shortTermConstraintPenalty S 0| + R
  have hv₀ : |shortTermTargetPenalty S (x T)| ≤ B := by
    have h1 := abs_shortTermTargetPenalty_le S (x T)
    have h2 := norm_shortTermTraj_le hP q htT (ω.2.on_Icc ht0) y ⟨htT, le_rfl⟩
    have h3 : |shortTermTargetPenalty S 0| ≤
        max |shortTermTargetPenalty S 0| |shortTermConstraintPenalty S 0| := le_max_left _ _
    linarith
  have hg_mem : ∀ s ∈ Icc t T, |shortTermConstraintPenalty S (x s)| ≤ B := fun s hs ↦ by
    have h1 := abs_shortTermConstraintPenalty_le S (x s)
    have h2 := norm_shortTermTraj_le hP q htT (ω.2.on_Icc ht0) y hs
    have h3 : |shortTermConstraintPenalty S 0| ≤
        max |shortTermTargetPenalty S 0| |shortTermConstraintPenalty S 0| := le_max_right _ _
    linarith
  have hg_sup : |sSup (shortTermConstraintPenalty S ∘ x '' Icc t T)| ≤ B := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have ht_mem : shortTermConstraintPenalty S (x t) ∈
          shortTermConstraintPenalty S ∘ x '' Icc t T :=
        ⟨t, ⟨le_rfl, htT⟩, rfl⟩
      have hle := le_csSup (bddAbove_shortTermConstraint_image hP S q t T htT
        (ω.2.on_Icc ht0) y) ht_mem
      have h0 := (abs_le.mp (hg_mem t ⟨le_rfl, htT⟩)).1
      linarith
    · refine csSup_le ⟨shortTermConstraintPenalty S (x t), ⟨t, ⟨le_rfl, htT⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (abs_le.mp (hg_mem s hs)).2
  exact abs_le.mpr
    ⟨le_max_of_le_left (abs_le.mp hv₀).1, max_le (abs_le.mp hv₀).2 (abs_le.mp hg_sup).2⟩

/-- The image minimized in `shortTermValue` is bounded below for any `0 ≤ t ≤ T`. -/
theorem bddBelow_shortTermValue_range {P : ProductionParameters} (hP : P.Nonneg)
    (S : ShortTermConstraints) (q T t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (y : EuclideanSpace ℝ (Fin 2)) :
    BddBelow (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermTargetPenalty S
            (shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y T))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y '' Icc t T))) := by
  let R := ‖y‖ + (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
    Real.exp (shortTermFieldLip P * (T - t)) * (T - t)
  refine ⟨-(max |shortTermTargetPenalty S 0| |shortTermConstraintPenalty S 0| + R), ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact (abs_le.mp (abs_shortTermCost_le hP S q t T ht0 htT ω y)).1

/-- Nonemptiness of the admissible short-term control type under `P.Nonneg` and
`P.pMin ≤ P.pMax`. -/
theorem nonempty_admissibleShortTermControl {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) :
    Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} :=
  ⟨⟨fun _ ↦ (P.pMin, 0), isBoxControl_const ⟨⟨le_rfl, hp⟩, ⟨le_rfl, hP.2.2.2.2.2.2.2.2.2.2⟩⟩⟩⟩

/-- At terminal time `t = T` (`0 ≤ T`), `shortTermValue ... T y = max (v₀ y) (g y)`. -/
theorem shortTermValue_terminal {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (S : ShortTermConstraints) (q T : ℝ) (hT : 0 ≤ T)
    (y : EuclideanSpace ℝ (Fin 2)) :
    shortTermValue P hP S q T T y =
      max (shortTermTargetPenalty S y) (shortTermConstraintPenalty S y) := by
  rw [shortTermValue_of_mem_Icc hT le_rfl]
  have hne : Nonempty {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} :=
    nonempty_admissibleShortTermControl hP hp
  have hconst : (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
      max (shortTermTargetPenalty S
            (shortTermTraj P hP q T T le_rfl ω.1 (ω.2.on_Icc hT) y T))
        (sSup (shortTermConstraintPenalty S ∘
          shortTermTraj P hP q T T le_rfl ω.1 (ω.2.on_Icc hT) y '' Icc T T))) =
      {max (shortTermTargetPenalty S y) (shortTermConstraintPenalty S y)} := by
    ext r
    simp only [Set.mem_range, Set.mem_singleton_iff, Icc_self, image_singleton,
      Function.comp_apply, shortTermTraj_initial, csSup_singleton, exists_const, eq_comm]
  rw [hconst, csInf_singleton]

/-- Lower bound `g y ≤ v(t, y)` for all `0 ≤ t ≤ T`. -/
theorem shortTermConstraintPenalty_le_shortTermValue {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (S : ShortTermConstraints) (q T t : ℝ) (ht0 : 0 ≤ t)
    (htT : t ≤ T) (y : EuclideanSpace ℝ (Fin 2)) :
    shortTermConstraintPenalty S y ≤ shortTermValue P hP S q T t y := by
  rw [shortTermValue_of_mem_Icc ht0 htT]
  obtain ⟨ω₀⟩ := nonempty_admissibleShortTermControl hP hp
  refine le_csInf ⟨_, ω₀, rfl⟩ ?_
  rintro _ ⟨ω, rfl⟩
  refine le_max_of_le_right ?_
  have ht_mem : shortTermConstraintPenalty S y ∈
      shortTermConstraintPenalty S ∘
        shortTermTraj P hP q t T htT ω.1 (ω.2.on_Icc ht0) y '' Icc t T := by
    refine ⟨t, ⟨le_rfl, htT⟩, ?_⟩
    simp only [Function.comp_apply, shortTermTraj_initial]
  exact le_csSup (bddAbove_shortTermConstraint_image hP S q t T htT (ω.2.on_Icc ht0) y) ht_mem

/-- For `0 ≤ t < T` with `0 < S.prodMin` and `0 < S.invMin`, replacing `Icc t T` by `Ioo t T` in
`shortTermValue` gives the same value (matching `eq. (utility)`). -/
theorem shortTermValue_eq_Ioo {P : ProductionParameters} (hP : P.Nonneg)
    (S : ShortTermConstraints) (hp_min : 0 < S.prodMin) (hi_min : 0 < S.invMin)
    (q T t : ℝ) (ht0 : 0 ≤ t) (htT : t < T) (y : EuclideanSpace ℝ (Fin 2)) :
    shortTermValue P hP S q T t y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
        max (shortTermTargetPenalty S
              (shortTermTraj P hP q t T htT.le ω.1 (ω.2.on_Icc ht0) y T))
          (sSup (shortTermConstraintPenalty S ∘
            shortTermTraj P hP q t T htT.le ω.1 (ω.2.on_Icc ht0) y '' Ioo t T))) := by
  rw [shortTermValue_of_mem_Icc ht0 htT.le]
  congr 1
  ext r
  simp only [Set.mem_range]
  refine exists_congr fun ω ↦ ?_
  let x := shortTermTraj P hP q t T htT.le ω.1 (ω.2.on_Icc ht0) y
  have hsup_eq : sSup (shortTermConstraintPenalty S ∘ x '' Icc t T) =
      sSup (shortTermConstraintPenalty S ∘ x '' Ioo t T) := by
    have hIoo_ne : (shortTermConstraintPenalty S ∘ x '' Ioo t T).Nonempty :=
      ⟨shortTermConstraintPenalty S (x ((t + T) / 2)),
        (t + T) / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hBdd_Icc := bddAbove_shortTermConstraint_image hP S q t T htT.le (ω.2.on_Icc ht0) y
    have hBdd_Ioo : BddAbove (shortTermConstraintPenalty S ∘ x '' Ioo t T) :=
      hBdd_Icc.mono (image_mono Ioo_subset_Icc_self)
    refine le_antisymm ?_ (csSup_le_csSup hBdd_Icc hIoo_ne (image_mono Ioo_subset_Icc_self))
    refine csSup_le ⟨shortTermConstraintPenalty S (x t), t, ⟨le_rfl, htT.le⟩, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hcont : ContinuousOn (shortTermConstraintPenalty S ∘ x) (closure (Ioo t T)) := by
      rw [closure_Ioo htT.ne]
      exact (continuous_shortTermConstraintPenalty hp_min hi_min).comp_continuousOn
        (continuousOn_shortTermTraj P hP q t T htT.le ω.1 (ω.2.on_Icc ht0) y)
    have himg : shortTermConstraintPenalty S (x s) ∈
        closure (shortTermConstraintPenalty S ∘ x '' Ioo t T) := by
      have hs_cl : s ∈ closure (Ioo t T) := by rwa [closure_Ioo htT.ne]
      exact hcont.image_closure ⟨s, hs_cl, rfl⟩
    have hsub_Iic : closure (shortTermConstraintPenalty S ∘ x '' Ioo t T) ⊆
        Iic (sSup (shortTermConstraintPenalty S ∘ x '' Ioo t T)) :=
      isClosed_Iic.closure_subset_iff.mpr fun _ hz ↦ le_csSup hBdd_Ioo hz
    exact hsub_Iic himg
  rw [hsup_eq]

end PenaltiesAndValue

/-! ### 2. Capture Basin Characterization (Theorem `thm1`) -/

section CaptureBasin

private lemma shortTermField_controlAffine_eq (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (ω : ℝ × ℝ) :
    shortTermField P q x ω =
      shortTermField P q x (0, 0) +
        (linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q) • !₂[P.α, -1] := by
  ext i; fin_cases i <;>
    simp [shortTermField_apply_zero, shortTermField_apply_one, linearDemand_def] <;> ring

private lemma linearDemand_mem_Icc_of_mem_box {P : ProductionParameters} (hP : P.Nonneg)
    (q : ℝ) {ω : ℝ × ℝ} (hω : ω ∈ shortTermControlBox P) :
    linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q ∈
      Icc (min 0 (min (linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q)
            (linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q)))
        (max 0 (max (linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q)
            (linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q))) := by
  have hρ : 0 ≤ P.ρ := hP.1
  have hb : 0 ≤ P.b := hP.2.2.1
  have hu : 0 ≤ P.uMax := hP.2.2.2.2.2.2.2.2.2.2
  have hlin_lo : P.a - P.b * P.pMax + P.c * q ≤ P.a - P.b * ω.1 + P.c * q := by
    nlinarith [hω.1.2]
  have hlin_hi : P.a - P.b * ω.1 + P.c * q ≤ P.a - P.b * P.pMin + P.c * q := by
    nlinarith [hω.1.1]
  rcases le_total 0 (P.a - P.b * ω.1 + P.c * q) with hA | hA
  · have hd0 : 0 ≤ linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q := by
      rw [linearDemand_def]; exact mul_nonneg (mul_nonneg hρ hω.2.1) hA
    have hd1 : linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q ≤
        linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q := by
      rw [linearDemand_def, linearDemand_def]
      calc P.ρ * ω.2 * (P.a - P.b * ω.1 + P.c * q)
        _ ≤ P.ρ * P.uMax * (P.a - P.b * ω.1 + P.c * q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hω.2.2 hρ) hA
        _ ≤ P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q) :=
            mul_le_mul_of_nonneg_left hlin_hi (mul_nonneg hρ hu)
    exact ⟨(min_le_left _ _).trans hd0, hd1.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have hd0 : linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q ≤ 0 := by
      rw [linearDemand_def]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hρ hω.2.1) hA
    have hd1 : linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q ≤
        linearDemand P.ρ P.a P.b P.c ω.1 ω.2 q := by
      rw [linearDemand_def, linearDemand_def]
      calc P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q)
        _ ≤ P.ρ * P.uMax * (P.a - P.b * ω.1 + P.c * q) :=
            mul_le_mul_of_nonneg_left hlin_lo (mul_nonneg hρ hu)
        _ ≤ P.ρ * ω.2 * (P.a - P.b * ω.1 + P.c * q) :=
            mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hω.2.2 hρ) hA
    exact ⟨((min_le_right _ _).trans (min_le_right _ _)).trans hd1, hd0.trans (le_max_left _ _)⟩

private noncomputable def liftShortTermDemand (P : ProductionParameters) (q d : ℝ) :
    ℝ × ℝ :=
  let D₀ := linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q
  let D₁ := linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q
  if 0 < d then (P.pMin, (d / D₀) * P.uMax)
  else if d < 0 then (P.pMax, (d / D₁) * P.uMax)
  else (P.pMin, 0)

private lemma measurable_liftShortTermDemand (P : ProductionParameters) (q : ℝ) :
    Measurable (liftShortTermDemand P q) := by
  unfold liftShortTermDemand
  refine Measurable.ite measurableSet_Ioi
    (measurable_const.prodMk ((measurable_id.div_const _).mul_const _))
    (Measurable.ite measurableSet_Iio
      (measurable_const.prodMk ((measurable_id.div_const _).mul_const _))
      measurable_const)

private lemma liftShortTermDemand_mem_and_eq {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (q : ℝ) {d : ℝ}
    (hd : d ∈ Icc
      (min 0 (min (linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q)
          (linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q)))
      (max 0 (max (linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q)
          (linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q)))) :
    liftShortTermDemand P q d ∈ shortTermControlBox P ∧
      linearDemand P.ρ P.a P.b P.c
        (liftShortTermDemand P q d).1 (liftShortTermDemand P q d).2 q = d := by
  set D₀ := linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q
  set D₁ := linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q
  have hu : 0 ≤ P.uMax := hP.2.2.2.2.2.2.2.2.2.2
  have hD1_le_D0 : D₁ ≤ D₀ := by
    dsimp [D₀, D₁]; rw [linearDemand_def, linearDemand_def]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hP.2.2.1]) (mul_nonneg hP.1 hu)
  by_cases hpos : 0 < d
  · have hD0_ge : d ≤ D₀ := by
      have hmax : max 0 (max D₀ D₁) = max 0 D₀ := by rw [max_eq_left hD1_le_D0]
      have hd_le := hd.2; rw [hmax] at hd_le
      rcases le_max_iff.mp hd_le with hd0 | hd0
      · linarith
      · exact hd0
    have hD0_pos : 0 < D₀ := hpos.trans_le hD0_ge
    have hratio : (d / D₀) * P.uMax ∈ Icc 0 P.uMax :=
      ⟨mul_nonneg (div_nonneg hpos.le hD0_pos.le) hu,
        mul_le_of_le_one_left hu ((div_le_one hD0_pos).mpr hD0_ge)⟩
    simp only [liftShortTermDemand, hpos, ↓reduceIte, mem_shortTermControlBox_iff,
      linearDemand_def]
    refine ⟨⟨⟨le_rfl, hp⟩, hratio⟩, ?_⟩
    dsimp only [D₀] at hD0_pos; rw [linearDemand_def] at hD0_pos
    calc P.ρ * (d / (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q)) * P.uMax) *
          (P.a - P.b * P.pMin + P.c * q)
      _ = d * ((P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q)) /
            (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q))) := by ring
      _ = d := by rw [div_self hD0_pos.ne', mul_one]
  · by_cases hneg : d < 0
    · have hD1_le : D₁ ≤ d := by
        have hmin : min 0 (min D₀ D₁) = min 0 D₁ := by rw [min_eq_right hD1_le_D0]
        have hd_ge := hd.1; rw [hmin] at hd_ge
        rcases min_le_iff.mp hd_ge with hd0 | hd0
        · linarith
        · exact hd0
      have hD1_neg : D₁ < 0 := hD1_le.trans_lt hneg
      have hratio0 : 0 ≤ d / D₁ := div_nonneg_of_nonpos hneg.le hD1_neg.le
      have hratio1 : d / D₁ ≤ 1 := by
        rw [div_le_iff_of_neg hD1_neg, one_mul]; exact hD1_le
      have hratio : (d / D₁) * P.uMax ∈ Icc 0 P.uMax :=
        ⟨mul_nonneg hratio0 hu, mul_le_of_le_one_left hu hratio1⟩
      simp only [liftShortTermDemand, hpos, hneg, ↓reduceIte, mem_shortTermControlBox_iff,
        linearDemand_def]
      refine ⟨⟨⟨hp, le_rfl⟩, hratio⟩, ?_⟩
      dsimp only [D₁] at hD1_neg; rw [linearDemand_def] at hD1_neg
      calc P.ρ * (d / (P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q)) * P.uMax) *
            (P.a - P.b * P.pMax + P.c * q)
        _ = d * ((P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q)) /
              (P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q))) := by ring
        _ = d := by rw [div_self hD1_neg.ne, mul_one]
    · have hd0 : d = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hd0
      simp [liftShortTermDemand, hp, hu, linearDemand_def]

private lemma infDist_le_max_signedDist {E : Type*} [PseudoMetricSpace E]
    (M Ω : Set E) (z : E) :
    Metric.infDist z M ≤ max (HamiltonJacobi.signedDist M Ω z) 0 := by
  by_cases hz : z ∈ M
  · rw [Metric.infDist_zero_of_mem hz]; exact le_max_right _ _
  · rw [← HamiltonJacobi.signedDist_of_notMem (Ω := Ω) hz]; exact le_max_left _ _

/-- Theorem `thm1`: for every `0 ≤ t ≤ T`, the capture basin `Cap_c(t)` equals the sublevel set
`{y ∈ Ω | v(t, y) ≤ 0}` under `P.Nonneg`, `P.pMin ≤ P.pMax`, and `S.Valid`. -/
theorem shortTermCaptureBasin_eq {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {S : ShortTermConstraints} (hS : S.Valid) (q T t : ℝ)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    shortTermCaptureBasin P hP S q T t =
      {y ∈ shortTermStateDomain | shortTermValue P hP S q T t y ≤ 0} := by
  ext y
  rw [mem_shortTermCaptureBasin_iff, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, _, ω, hω, hxT, hxK⟩
    rw [shortTermValue_of_mem_Icc ht0 htT]
    have hv0 : shortTermTargetPenalty S
        (shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y T) ≤ 0 :=
      (shortTermTargetPenalty_nonpos_iff hS _).mpr hxT
    have hg : sSup (shortTermConstraintPenalty S ∘
        shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y '' Icc t T) ≤ 0 := by
      refine csSup_le ⟨shortTermConstraintPenalty S y, t, ⟨le_rfl, htT⟩,
        by simp only [Function.comp_apply, shortTermTraj_initial]⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      refine (shortTermConstraintPenalty_nonpos_iff hS _).mpr ?_
      rcases eq_or_lt_of_le htT with rfl | hlt
      · obtain rfl : s = t := le_antisymm hs.2 hs.1
        rw [shortTermTraj_initial]
        exact shortTermTargetSet_subset_constraintSet hS (by simpa using hxT)
      · have hclosed : IsClosed (Icc t T ∩
            shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y ⁻¹' shortTermConstraintSet S) :=
          (continuousOn_shortTermTraj P hP q t T htT ω (hω.on_Icc ht0)
            y).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_shortTermConstraintSet S)
        have hcl : closure (Ioo t T) ⊆ Icc t T ∩
            shortTermTraj P hP q t T htT ω (hω.on_Icc ht0) y ⁻¹' shortTermConstraintSet S :=
          hclosed.closure_subset_iff.mpr fun r hr ↦ ⟨⟨hr.1.le, hr.2.le⟩, hxK r hr⟩
        rw [closure_Ioo hlt.ne] at hcl
        exact (hcl hs).2
    exact (csInf_le (bddBelow_shortTermValue_range hP S q T t ht0 htT y)
      ⟨⟨ω, hω⟩, rfl⟩).trans (max_le hv0 hg)
  · intro hv_le
    rcases eq_or_lt_of_le htT with rfl | hlt
    · rw [shortTermValue_terminal hP hp S q t ht0] at hv_le
      obtain ⟨ω₀⟩ := nonempty_admissibleShortTermControl hP hp
      refine ⟨ht0, le_rfl, ω₀.1, ω₀.2, ?_, fun s hs ↦ False.elim (not_lt_of_ge hs.1.le hs.2)⟩
      rw [shortTermTraj_initial]
      exact (shortTermTargetPenalty_nonpos_iff hS y).mp ((max_le_iff.mp hv_le).1)
    · have hS_pos : 0 < T - t := sub_pos.mpr hlt
      let d₀ := linearDemand P.ρ P.a P.b P.c P.pMin P.uMax q
      let d₁ := linearDemand P.ρ P.a P.b P.c P.pMax P.uMax q
      let dLo := min 0 (min d₀ d₁)
      let dHi := max 0 (max d₀ d₁)
      have hdLo_le : dLo ≤ dHi := (min_le_left _ _).trans (le_max_left _ _)
      let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Icc dLo dHi
      have hU_comp : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Icc _ _
      let F₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun x ↦ shortTermField P q x (0, 0)
      let F₁ : EuclideanSpace ℝ (Fin 2) := !₂[P.α, -1]
      have hF₀ : Continuous F₀ :=
        (continuous_shortTermField P q).comp (continuous_id.prodMk continuous_const)
      have hF : ∀ _ : Fin 1, Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ F₁) :=
        fun _ ↦ continuous_const
      have hseq : ∀ j : ℕ, ∃ ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω},
          max (shortTermTargetPenalty S
                (shortTermTraj P hP q t T hlt.le ω.1 (ω.2.on_Icc ht0) y T))
            (sSup (shortTermConstraintPenalty S ∘
              shortTermTraj P hP q t T hlt.le ω.1 (ω.2.on_Icc ht0) y '' Icc t T)) <
            1 / ((j : ℝ) + 1) := fun j ↦ by
        have hlt_j : shortTermValue P hP S q T t y < 1 / ((j : ℝ) + 1) :=
          lt_of_le_of_lt hv_le (by positivity)
        rw [shortTermValue_of_mem_Icc ht0 hlt.le] at hlt_j
        obtain ⟨ω₀⟩ := nonempty_admissibleShortTermControl hP hp
        have hne : (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
            max (shortTermTargetPenalty S
                  (shortTermTraj P hP q t T hlt.le ω.1 (ω.2.on_Icc ht0) y T))
              (sSup (shortTermConstraintPenalty S ∘
                shortTermTraj P hP q t T hlt.le ω.1 (ω.2.on_Icc ht0) y '' Icc t T))).Nonempty :=
          ⟨_, ω₀, rfl⟩
        obtain ⟨r, ⟨ω, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hlt_j
        exact ⟨ω, hr⟩
      choose ωs hωs using hseq
      let traj (j : ℕ) := shortTermTraj P hP q t T hlt.le (ωs j).1 ((ωs j).2.on_Icc ht0) y
      let ySeq (j : ℕ) (τ : ℝ) : EuclideanSpace ℝ (Fin 2) := traj j (t + τ)
      let uSeq (j : ℕ) (τ : ℝ) (_ : Fin 1) : ℝ :=
        linearDemand P.ρ P.a P.b P.c ((ωs j).1 (t + τ)).1 ((ωs j).1 (t + τ)).2 q
      have hu_meas : ∀ j, AEStronglyMeasurable (uSeq j) (volume.restrict (Icc 0 (T - t))) :=
        fun j ↦ by
          refine Measurable.aestronglyMeasurable ?_
          rw [measurable_pi_iff]
          intro _
          have hωm : Measurable (fun τ : ℝ ↦ (ωs j).1 (t + τ)) :=
            (ωs j).2.1.comp (measurable_const.add measurable_id)
          dsimp only [uSeq]
          simp_rw [linearDemand_def]
          exact ((measurable_const.mul (measurable_snd.comp hωm)).mul
            (((measurable_const.sub (measurable_const.mul (measurable_fst.comp hωm))).add_const
              (P.c * q))))
      have hu_mem : ∀ j, ∀ᵐ τ ∂volume.restrict (Icc 0 (T - t)), uSeq j τ ∈ U := fun j ↦
        (ae_restrict_iff' measurableSet_Icc).mpr <| Eventually.of_forall fun τ hτ _ _ ↦
          linearDemand_mem_Icc_of_mem_box hP q ((ωs j).2.2 (t + τ) (add_nonneg ht0 hτ.1))
      have hy_bdd : ∃ R, ∀ j, ∀ τ ∈ Icc 0 (T - t), ‖ySeq j τ‖ ≤ R := by
        refine ⟨‖y‖ + (shortTermFieldBound P q + shortTermFieldLip P * ‖y‖) *
            Real.exp (shortTermFieldLip P * (T - t)) * (T - t), fun j τ hτ ↦ ?_⟩
        exact norm_shortTermTraj_le hP q hlt.le ((ωs j).2.on_Icc ht0) y
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hy_eq : ∀ j, ∀ τ ∈ Icc 0 (T - t), ySeq j τ = ySeq j 0 +
          ∫ s in (0 : ℝ)..τ, (F₀ (ySeq j s) + ∑ k : Fin 1, uSeq j s k • F₁) := fun j τ hτ ↦ by
        have h0 : ySeq j 0 = y := by simp only [ySeq, traj, add_zero, shortTermTraj_initial]
        rw [h0]
        have heq_t : shortTermTraj P hP q t T hlt.le (ωs j).1 ((ωs j).2.on_Icc ht0) y (t + τ) =
            y + ∫ r in t..(t + τ), shortTermField P q (traj j r) ((ωs j).1 r) :=
          shortTermTraj_eq_add_intervalIntegral P hP q t T hlt.le (ωs j).1 ((ωs j).2.on_Icc ht0)
            y (t + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hshift := intervalIntegral.integral_comp_add_left
          (fun r ↦ shortTermField P q (traj j r) ((ωs j).1 r)) t (a := 0) (b := τ)
        simp only [add_zero] at hshift
        dsimp only [ySeq, traj]
        rw [heq_t, ← hshift]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [Fin.sum_univ_one, uSeq]
        exact shortTermField_controlAffine_eq P q (traj j (t + s)) ((ωs j).1 (t + s))
      obtain ⟨φ, yLim, uLim, hφ_mono, huLim_m, _, hyLim_ac, hy_unif, hyLim_sol⟩ :=
        Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hS_pos hU_comp hU_conv hF₀ hF
          hu_meas hu_mem hy_bdd hy_eq
      let uRep : ℝ → Fin 1 → ℝ := huLim_m.mk uLim
      let dLim : ℝ → ℝ := fun τ ↦ max dLo (min dHi (uRep τ 0))
      have hdLim_meas : Measurable dLim :=
        measurable_const.max (measurable_const.min
          ((measurable_pi_apply 0).comp huLim_m.stronglyMeasurable_mk.measurable))
      have hdLim_mem : ∀ τ : ℝ, dLim τ ∈ Icc dLo dHi := fun τ ↦
        ⟨le_max_left _ _, max_le hdLo_le (min_le_left _ _)⟩
      let ωLim : ℝ → ℝ × ℝ := fun s ↦ liftShortTermDemand P q (dLim (s - t))
      have hωLim_adm : IsAdmissibleShortTermControl P ωLim :=
        ⟨(measurable_liftShortTermDemand P q).comp (hdLim_meas.comp (measurable_id.sub_const t)),
          fun s _ ↦ (liftShortTermDemand_mem_and_eq hP hp q (hdLim_mem (s - t))).1⟩
      have hyLim_0 : yLim 0 = y := by
        have htend := hy_unif.tendsto_at (left_mem_Icc.mpr hS_pos.le)
        have hconst : (fun r ↦ ySeq (φ r) 0) = fun _ ↦ y := funext fun r ↦ by
          simp only [ySeq, traj, add_zero, shortTermTraj_initial]
        rw [hconst] at htend
        exact tendsto_nhds_unique htend tendsto_const_nhds
      have hae_u : ∀ᵐ τ ∂volume.restrict (Icc 0 (T - t)), uLim τ 0 = dLim τ := by
        filter_upwards [huLim_m.ae_eq_mk, ‹∀ᵐ τ ∂volume.restrict (Icc 0 (T - t)), uLim τ ∈ U›]
          with τ hmk hτU
        have hτ0 : uLim τ 0 ∈ Icc dLo dHi := hτU 0 (mem_univ 0)
        dsimp only [dLim, uRep]
        rw [← congrFun hmk 0, min_eq_right hτ0.2, max_eq_right hτ0.1]
      let xLim := shortTermTraj P hP q t T hlt.le ωLim (hωLim_adm.on_Icc ht0) y
      have hEq_traj : EqOn (fun s ↦ yLim (s - t)) xLim (Icc t T) := by
        refine eqOn_shortTermTraj P hP q t T hlt.le ωLim (hωLim_adm.on_Icc ht0) ?_ ?_
        · have hyLim_cont := hyLim_ac.continuousOn
          rw [uIcc_of_le hS_pos.le] at hyLim_cont
          exact hyLim_cont.comp (continuous_id.sub continuous_const).continuousOn
            fun s hs ↦ ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t⟩
        · intro s hs
          have hτ : s - t ∈ Icc 0 (T - t) := ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t⟩
          have hsol := hyLim_sol (s - t) hτ
          rw [hyLim_0] at hsol
          have hcongr : (∫ σ in (0 : ℝ)..(s - t), (F₀ (yLim σ) + ∑ k : Fin 1, uLim σ k • F₁)) =
              ∫ σ in (0 : ℝ)..(s - t), (F₀ (yLim σ) + dLim σ • F₁) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hsub : uIoc 0 (s - t) ⊆ Icc 0 (T - t) := by
              rw [uIoc_of_le hτ.1]; exact fun σ hσ ↦ ⟨hσ.1.le, hσ.2.trans hτ.2⟩
            have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae_u
            filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp hae'] with σ hσ hmem
            simp only [Fin.sum_univ_one, Fin.isValue, hσ hmem]
          have hfield : (fun σ ↦ F₀ (yLim σ) + dLim σ • F₁) =
              fun σ ↦ shortTermField P q (yLim σ) (ωLim (t + σ)) := by
            ext σ
            have hd_eq : linearDemand P.ρ P.a P.b P.c (ωLim (t + σ)).1 (ωLim (t + σ)).2 q =
                dLim σ := by
              simpa [ωLim, add_sub_cancel_left] using
                (liftShortTermDemand_mem_and_eq hP hp q (hdLim_mem σ)).2
            rw [shortTermField_controlAffine_eq, hd_eq]
          have hshift := intervalIntegral.integral_comp_add_left
            (fun r ↦ shortTermField P q (yLim (r - t)) (ωLim r)) t (a := 0) (b := s - t)
          simp only [add_zero, add_sub_cancel, add_sub_cancel_left] at hshift
          rw [hsol, hcongr, hfield, hshift]
      have hxLim_tend : ∀ s ∈ Icc t T,
          Tendsto (fun r ↦ traj (φ r) s) atTop (𝓝 (xLim s)) := fun s hs ↦ by
        have hτ : s - t ∈ Icc 0 (T - t) := ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t⟩
        have h1 := hy_unif.tendsto_at hτ
        simpa only [ySeq, add_sub_cancel, hEq_traj hs] using h1
      have hinv_tend : Tendsto (fun r : ℕ ↦ 1 / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      refine ⟨ht0, hlt.le, ωLim, hωLim_adm, ?_, ?_⟩
      · have hdist_le : ∀ r, Metric.infDist (traj (φ r) T) (shortTermTargetSet S) ≤
            1 / ((φ r : ℝ) + 1) := fun r ↦ by
          have hle := (hωs (φ r)).le
          have hv0_le : shortTermTargetPenalty S (traj (φ r) T) ≤ 1 / ((φ r : ℝ) + 1) :=
            (le_max_left _ _).trans hle
          exact (infDist_le_max_signedDist (shortTermTargetSet S) shortTermStateDomain
            (traj (φ r) T)).trans (max_le hv0_le (by positivity))
        have hdist_tend : Tendsto (fun r ↦ Metric.infDist (traj (φ r) T) (shortTermTargetSet S))
            atTop (𝓝 (Metric.infDist (xLim T) (shortTermTargetSet S))) :=
          ((Metric.continuous_infDist_pt (shortTermTargetSet S)).continuousAt.tendsto).comp
            (hxLim_tend T ⟨hlt.le, le_rfl⟩)
        have h0 : Metric.infDist (xLim T) (shortTermTargetSet S) = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto' hdist_tend hinv_tend hdist_le)
            Metric.infDist_nonneg
        rw [← (isClosed_shortTermTargetSet S).closure_eq]
        exact (Metric.mem_closure_iff_infDist_zero (nonempty_shortTermTargetSet hS)).mpr h0
      · intro s hs
        have hsIcc : s ∈ Icc t T := ⟨hs.1.le, hs.2.le⟩
        have hdist_le : ∀ r, Metric.infDist (traj (φ r) s) (shortTermConstraintSet S) ≤
            1 / ((φ r : ℝ) + 1) := fun r ↦ by
          have hle := (hωs (φ r)).le
          have hg_mem : shortTermConstraintPenalty S (traj (φ r) s) ∈
              shortTermConstraintPenalty S ∘ traj (φ r) '' Icc t T := ⟨s, hsIcc, rfl⟩
          have hg_le : shortTermConstraintPenalty S (traj (φ r) s) ≤ 1 / ((φ r : ℝ) + 1) :=
            ((le_csSup (bddAbove_shortTermConstraint_image hP S q t T hlt.le
              ((ωs (φ r)).2.on_Icc ht0) y) hg_mem).trans (le_max_right _ _)).trans hle
          exact (infDist_le_max_signedDist (shortTermConstraintSet S) shortTermStateDomain
            (traj (φ r) s)).trans (max_le hg_le (by positivity))
        have hdist_tend : Tendsto
            (fun r ↦ Metric.infDist (traj (φ r) s) (shortTermConstraintSet S))
            atTop (𝓝 (Metric.infDist (xLim s) (shortTermConstraintSet S))) :=
          ((Metric.continuous_infDist_pt (shortTermConstraintSet S)).continuousAt.tendsto).comp
            (hxLim_tend s hsIcc)
        have h0 : Metric.infDist (xLim s) (shortTermConstraintSet S) = 0 :=
          le_antisymm (le_of_tendsto_of_tendsto' hdist_tend hinv_tend hdist_le)
            Metric.infDist_nonneg
        rw [← (isClosed_shortTermConstraintSet S).closure_eq]
        exact (Metric.mem_closure_iff_infDist_zero (nonempty_shortTermConstraintSet hS)).mpr h0

end CaptureBasin

/-! ### 3. Dynamic Programming Principle (Lemma `3`) -/

section DPP

/-- Dynamic Programming Principle (`Lemma 3`) for `shortTermValue`. -/
theorem shortTermValue_dpp {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (S : ShortTermConstraints) (q T t h : ℝ)
    (ht0 : 0 ≤ t) (hh : 0 ≤ h) (htT : t + h ≤ T) (y : EuclideanSpace ℝ (Fin 2)) :
    shortTermValue P hP S q T t y =
      sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
        max (shortTermValue P hP S q T (t + h)
              (shortTermTraj P hP q t (t + h) (le_add_of_nonneg_right hh)
                ω.1 (ω.2.on_Icc ht0) y (t + h)))
          (sSup (shortTermConstraintPenalty S ∘
            shortTermTraj P hP q t (t + h) (le_add_of_nonneg_right hh)
              ω.1 (ω.2.on_Icc ht0) y '' Icc t (t + h)))) := by
  have ht_le_T : t ≤ T := (le_add_of_nonneg_right hh).trans htT
  have hth_nn : 0 ≤ t + h := add_nonneg ht0 hh
  have hth_le : t ≤ t + h := le_add_of_nonneg_right hh
  obtain ⟨ω₀⟩ := nonempty_admissibleShortTermControl hP hp
  let D : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} → ℝ := fun ω ↦
    max (shortTermValue P hP S q T (t + h)
          (shortTermTraj P hP q t (t + h) hth_le ω.1 (ω.2.on_Icc ht0) y (t + h)))
      (sSup (shortTermConstraintPenalty S ∘
        shortTermTraj P hP q t (t + h) hth_le ω.1 (ω.2.on_Icc ht0) y '' Icc t (t + h)))
  have hD_bdd : BddBelow (Set.range D) := by
    refine ⟨shortTermConstraintPenalty S y, ?_⟩
    rintro _ ⟨ω, rfl⟩
    refine le_max_of_le_right ?_
    have hy_mem : shortTermConstraintPenalty S y ∈
        shortTermConstraintPenalty S ∘
          shortTermTraj P hP q t (t + h) hth_le ω.1 (ω.2.on_Icc ht0) y '' Icc t (t + h) :=
      ⟨t, ⟨le_rfl, hth_le⟩, by simp only [Function.comp_apply, shortTermTraj_initial]⟩
    exact le_csSup (bddAbove_shortTermConstraint_image hP S q t (t + h) hth_le
      (ω.2.on_Icc ht0) y) hy_mem
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω₁, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let x₁ := shortTermTraj P hP q t (t + h) hth_le ω₁.1 (ω₁.2.on_Icc ht0) y
    let z := x₁ (t + h)
    have hlt_z : shortTermValue P hP S q T (t + h) z <
        shortTermValue P hP S q T (t + h) z + ε :=
      lt_add_of_pos_right _ hε
    have hlt_z' : sInf (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
          max (shortTermTargetPenalty S
                (shortTermTraj P hP q (t + h) T htT ω.1 (ω.2.on_Icc hth_nn) z T))
            (sSup (shortTermConstraintPenalty S ∘
              shortTermTraj P hP q (t + h) T htT ω.1 (ω.2.on_Icc hth_nn) z '' Icc (t + h) T))) <
        shortTermValue P hP S q T (t + h) z + ε := by
      rwa [← shortTermValue_of_mem_Icc hth_nn htT]
    have hne₂ : (Set.range fun ω : {ω : ℝ → ℝ × ℝ // IsAdmissibleShortTermControl P ω} ↦
          max (shortTermTargetPenalty S
                (shortTermTraj P hP q (t + h) T htT ω.1 (ω.2.on_Icc hth_nn) z T))
            (sSup (shortTermConstraintPenalty S ∘
              shortTermTraj P hP q (t + h) T htT ω.1 (ω.2.on_Icc hth_nn) z ''
                Icc (t + h) T))).Nonempty := ⟨_, ω₀, rfl⟩
    obtain ⟨_, ⟨ω₂, rfl⟩, hω₂_lt⟩ := exists_lt_of_csInf_lt hne₂ hlt_z'
    let ω_glued : ℝ → ℝ × ℝ := fun s ↦ if s < t + h then ω₁.1 s else ω₂.1 s
    have hωg : IsAdmissibleShortTermControl P ω_glued :=
      isBoxControl_piecewise (t + h) ω₁.2 ω₂.2
    have hpw := shortTermTraj_piecewise P hP q t (t + h) T hth_le htT
      (ω₁.2.on_Icc ht0) (ω₂.2.on_Icc hth_nn) y
    have hpw_congr : EqOn (shortTermTraj P hP q t T ht_le_T ω_glued (hωg.on_Icc ht0) y)
        (shortTermTraj P hP q t T (hth_le.trans htT) ω_glued
          ((ω₁.2.on_Icc ht0).piecewise (ω₂.2.on_Icc hth_nn)) y) (Icc t T) :=
      shortTermTraj_congr_control P hP q t T ht_le_T (hωg.on_Icc ht0)
        ((ω₁.2.on_Icc ht0).piecewise (ω₂.2.on_Icc hth_nn)) EventuallyEq.rfl y
    let x_g := shortTermTraj P hP q t T ht_le_T ω_glued (hωg.on_Icc ht0) y
    let x₂ := shortTermTraj P hP q (t + h) T htT ω₂.1 (ω₂.2.on_Icc hth_nn) z
    have hx_T : x_g T = x₂ T := by
      have h1 := hpw_congr ⟨ht_le_T, le_rfl⟩
      have h2 := hpw.2 ⟨htT, le_rfl⟩
      exact h1.trans h2
    have hv_le_D : shortTermValue P hP S q T (t + h) z ≤ D ω₁ := le_max_left _ _
    have hv₀_le : shortTermTargetPenalty S (x_g T) ≤ D ω₁ + ε := by
      rw [hx_T]
      have hle1 : shortTermTargetPenalty S (x₂ T) ≤ shortTermValue P hP S q T (t + h) z + ε :=
        (le_max_left _ _).trans hω₂_lt.le
      exact hle1.trans (add_le_add hv_le_D le_rfl)
    have hg_le : sSup (shortTermConstraintPenalty S ∘ x_g '' Icc t T) ≤ D ω₁ + ε := by
      refine csSup_le ⟨shortTermConstraintPenalty S (x_g t), t, ⟨le_rfl, ht_le_T⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      rcases le_or_gt s (t + h) with hs1 | hs2
      · have heq : x_g s = x₁ s :=
          (hpw_congr hs).trans (hpw.1 ⟨hs.1, hs1⟩)
        rw [Function.comp_apply, heq]
        have hmem : shortTermConstraintPenalty S (x₁ s) ∈
            shortTermConstraintPenalty S ∘ x₁ '' Icc t (t + h) := ⟨s, ⟨hs.1, hs1⟩, rfl⟩
        have hsup := le_csSup (bddAbove_shortTermConstraint_image hP S q t (t + h) hth_le
          (ω₁.2.on_Icc ht0) y) hmem
        exact (hsup.trans (le_max_right _ _)).trans (le_add_of_nonneg_right hε.le)
      · have heq : x_g s = x₂ s :=
          (hpw_congr hs).trans (hpw.2 ⟨hs2.le, hs.2⟩)
        rw [Function.comp_apply, heq]
        have hmem : shortTermConstraintPenalty S (x₂ s) ∈
            shortTermConstraintPenalty S ∘ x₂ '' Icc (t + h) T := ⟨s, ⟨hs2.le, hs.2⟩, rfl⟩
        have hsup := le_csSup (bddAbove_shortTermConstraint_image hP S q (t + h) T htT
          (ω₂.2.on_Icc hth_nn) z) hmem
        exact (hsup.trans (le_max_right _ _)).trans
          (hω₂_lt.le.trans (add_le_add hv_le_D le_rfl))
    rw [shortTermValue_of_mem_Icc ht0 ht_le_T]
    exact (csInf_le (bddBelow_shortTermValue_range hP S q T t ht0 ht_le_T y)
      ⟨⟨ω_glued, hωg⟩, rfl⟩).trans (max_le hv₀_le hg_le)
  · rw [shortTermValue_of_mem_Icc ht0 ht_le_T]
    refine le_csInf ⟨_, ω₀, rfl⟩ ?_
    rintro _ ⟨ω, rfl⟩
    let x_full := shortTermTraj P hP q t T ht_le_T ω.1 (ω.2.on_Icc ht0) y
    let x_left := shortTermTraj P hP q t (t + h) hth_le ω.1 (ω.2.on_Icc ht0) y
    have hrest : EqOn x_left x_full (Icc t (t + h)) := fun s hs ↦ by
      have h1 := shortTermTraj_restrict P hP q t (t + h) T hth_le htT ω.1 (ω.2.on_Icc ht0) y hs
      have h2 := shortTermTraj_congr_control P hP q t (t + h) hth_le
        ((ω.2.on_Icc ht0).mono_Icc le_rfl htT) (ω.2.on_Icc ht0) EventuallyEq.rfl y hs
      exact h2.symm.trans h1
    have hconcat : EqOn (shortTermTraj P hP q (t + h) T htT ω.1 (ω.2.on_Icc hth_nn)
        (x_full (t + h))) x_full (Icc (t + h) T) := fun s hs ↦ by
      have h1 := shortTermTraj_concat P hP q t (t + h) T T hth_le htT le_rfl ω.1
        (ω.2.on_Icc ht0) y hs
      have h2 := shortTermTraj_congr_control P hP q (t + h) T htT
        ((ω.2.on_Icc ht0).mono_Icc hth_le le_rfl) (ω.2.on_Icc hth_nn) EventuallyEq.rfl
        (x_full (t + h)) hs
      exact h2.symm.trans h1
    have hleft_eq : x_left (t + h) = x_full (t + h) := hrest ⟨hth_le, le_rfl⟩
    have hv_le : shortTermValue P hP S q T (t + h) (x_left (t + h)) ≤
        max (shortTermTargetPenalty S (x_full T))
          (sSup (shortTermConstraintPenalty S ∘ x_full '' Icc t T)) := by
      rw [hleft_eq, shortTermValue_of_mem_Icc hth_nn htT]
      refine (csInf_le (bddBelow_shortTermValue_range hP S q T (t + h) hth_nn htT
        (x_full (t + h))) ⟨ω, rfl⟩).trans ?_
      dsimp only
      have hxT : shortTermTraj P hP q (t + h) T htT ω.1 (ω.2.on_Icc hth_nn)
          (x_full (t + h)) T = x_full T := hconcat ⟨htT, le_rfl⟩
      rw [hxT]
      refine max_le (le_max_left _ _) ?_
      refine le_max_of_le_right ?_
      refine csSup_le ⟨shortTermConstraintPenalty S (x_full (t + h)),
          t + h, ⟨le_rfl, htT⟩, by simp only [Function.comp_apply, shortTermTraj_initial]⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [Function.comp_apply, hconcat hs]
      exact le_csSup (bddAbove_shortTermConstraint_image hP S q t T ht_le_T
        (ω.2.on_Icc ht0) y) ⟨s, ⟨hth_le.trans hs.1, hs.2⟩, rfl⟩
    have hg_le : sSup (shortTermConstraintPenalty S ∘ x_left '' Icc t (t + h)) ≤
        max (shortTermTargetPenalty S (x_full T))
          (sSup (shortTermConstraintPenalty S ∘ x_full '' Icc t T)) := by
      refine le_max_of_le_right ?_
      refine csSup_le ⟨shortTermConstraintPenalty S (x_left t), t, ⟨le_rfl, hth_le⟩, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [Function.comp_apply, hrest hs]
      exact le_csSup (bddAbove_shortTermConstraint_image hP S q t T ht_le_T
        (ω.2.on_Icc ht0) y) ⟨s, ⟨hs.1, hs.2.trans htT⟩, rfl⟩
    exact (csInf_le hD_bdd ⟨ω, rfl⟩).trans (max_le hv_le hg_le)

end DPP

end Papers.arxiv_2509_12205

end
